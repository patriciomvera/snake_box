import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2546919 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 286744) (lf 90119) (lf 90119)) (lf 11879653543) (lf 14564335817) (lf 202317388120112)) (node (node (lf 82209907429036952849072140) (lf 15435874339) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 792729753094504590) (lf 5436465225) (lf 3211535)) (node (node (lf 1269787) (lf 119861129461846) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 118761685827734) (lf 3309885)) (node (lf 1318945) (lf 103916399599773) (lf 1089999767986790562) (lf 3441003))) (node (node (node (lf 22541129293831) (lf 86871887822876) (lf 22541129293831) (lf 22541129293831)) (lf 58827026554891) (lf 99740291179273090748661770) (lf 133605831098546)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 11879702673) (lf 63227623530515) (lf 3473695)) (node (node (lf 85232590957988797898440714) (lf 15436914790) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101167352135830) (lf 990912328639266970) (lf 3162443)) (node (lf 88521290514576) (lf 1515681) (lf 128108608643271) (lf 3473779))) (node (node (node (lf 95118293082253) (lf 10469998620) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 7315628109) (lf 206716307144808)) (node (node (lf 10182981046451145187346) (lf 133053121708086) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 133602945179827) (lf 133605361344659) (lf 3309867)) (node (node (lf 33537051025429) (lf 16241328242) (lf 33537051025429) (lf 33537051025429)) (lf 1531963) (lf 105181121517887267174711324) (lf 3473751)) (node (lf 1482915) (lf 125358554317000) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 81605370723237347941498886) (lf 10604216350) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8707709976289488486540) (lf 44535523106831) (lf 3195139)) (node (node (lf 47832446984211) (lf 14630469699) (lf 47832446984211) (lf 47832446984211)) (lf 7852171315) (lf 14564368533) (lf 3473719)) (node (lf 18144022454287) (lf 103366643826858) (lf 6375989279) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 127008023060679) (lf 129207784521898) (lf 10939924496)))) (node (node (node (node (lf 9518817198302440800262) (lf 12482723864) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 14564270217) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 16241279011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96218677297294) (lf 663629) (lf 3227925)) (node (node (lf 50029859676187) (lf 128657222615126) (lf 50029859676187) (lf 50029859676187)) (lf 34638441930775) (lf 14564360392) (lf 3547567)) (node (lf 18144022437905) (lf 4228341815) (lf 893029) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 100066027552796) (lf 40134926082057) (lf 40134926082057)) (lf 90068884532266470469812234) (lf 129207314784459) (lf 68727329415253)) (node (node (lf 14161191059) (lf 133052584837166) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 63228026183699) (lf 3178789)) (node (node (lf 102814874558611) (lf 16242221170) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 120410617757850) (lf 3359055)) (node (lf 811043) (lf 614467) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 14832738507) (lf 68727329366109)) (node (node (lf 116560313360530) (lf 113262180548666) (lf 116560313360530) (lf 116560313360530)) (lf 102816619585683) (lf 1744981) (lf 3408175)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 121510666338460) (lf 3391835)) (node (lf 1482925) (lf 43435608825863) (lf 59930565173323) (lf 3506557))) (node (node (node (lf 113811198828687) (lf 12215148598) (lf 113811198828687) (lf 113811198828687)) (lf 34637904994343) (lf 12322848423588720623630) (lf 3285391)) (node (node (lf 100615985488019) (lf 16241279043) (lf 100615985488019) (lf 100615985488019)) (lf 7852236853) (lf 9003002018649834406036) (lf 3277113)) (node (lf 86441664369572614550798350) (lf 1548349) (lf 193520355475488) (lf 3309923)) (node (lf 127005875314855) (lf 126458200129735) (lf 7315742765) (lf 9664225296)))) (node (node (node (node (lf 2617319431) (lf 14630469656) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 43435877294091) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 1015843) (lf 1204243) (lf 1204243)) (lf 3288719377) (lf 114912858316945) (lf 3490073)) (node (node (lf 32437673615379) (lf 14630559834) (lf 32437673615379) (lf 32437673615379)) (lf 11437233557518980268054) (lf 12765570287955625001034) (lf 3260741)) (node (lf 2214830105) (lf 4228309023) (lf 1941733) (lf 3441009))) (node (node (node (lf 2885804043) (lf 117658213859356) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 128657491853515) (lf 68727329169461)) (node (node (lf 12013756563) (lf 12214362166) (lf 12013756563) (lf 12013756563)) (lf 32439284424723) (lf 120410953392339) (lf 3309861)) (node (node (lf 120407194820755) (lf 1876092) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 8389369947) (lf 3162451)) (node (lf 1859747) (lf 827469) (lf 1908841) (lf 3424633))) (node (node (node (lf 43432789811215) (lf 117658348077086) (lf 43432789811215) (lf 43432789811215)) (lf 12684992683) (lf 15906513101) (lf 1711436585663037532)) (node (node (lf 30238247673875) (lf 15369453626) (lf 30238247673875) (lf 30238247673875)) (lf 6863008549520194945170) (lf 6241820693) (lf 3211569)) (node (lf 103914654638229) (lf 11584834534455804051482) (lf 778327) (lf 3539291)) (node (lf 1368103) (lf 47834057990151) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 113261375897743) (lf 13825064995) (lf 113261375897743) (lf 113261375897743)) (lf 11142049619144025096206) (lf 113813078204559) (lf 3449251)) (node (node (lf 100066162565266) (lf 119860592590926) (lf 100066162565266) (lf 100066162565266)) (lf 12148170901) (lf 1540282755446358038) (lf 3391803)) (node (lf 88521357615247) (lf 68723570810909) (lf 1859683) (lf 3424615)) (node (lf 1035927981128999074) (lf 7047094345) (lf 8389500973) (lf 15369109520)))) (node (node (node (node (lf 4764917767) (lf 15704342552) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 50033081278475) (lf 134156727894226)) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (lf 11879702701) (lf 50033618231379) (lf 3522845)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957911) (lf 121510733439179) (lf 3211591)) (node (lf 88521357631633) (lf 12685025441) (lf 1612345848116297798) (lf 3539313))) (node (node (node (lf 5033517067) (lf 126454307012636) (lf 5033517067) (lf 5033517067)) (lf 1053944579064422562) (lf 6241755211) (lf 134706416615636)) (node (node (lf 15944596496403) (lf 12214640694) (lf 15944596496403) (lf 15944596496403)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 3309863)) (node (node (lf 981871590655615122) (lf 15436054630) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289616048152) (lf 6241820701) (lf 3424597)) (node (lf 827445) (lf 1876169) (lf 66527500755017) (lf 3539321))) (node (node (node (lf 25840603750407) (lf 126454441230366) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 15906480269) (lf 778303)) (node (node (lf 30238247673863) (lf 12483231802) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 14832804051) (lf 3309875)) (node (lf 8117414157133615939724) (lf 103916399648939) (lf 6376087631) (lf 3408225)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 129207851638955) (lf 9663873040))) (node (node (node (lf 18143082815497) (lf 14630469667) (lf 18143082815497) (lf 18143082815497)) (lf 97318524510375) (lf 114363102445710) (lf 3383707)) (node (node (lf 10330320810210796666888) (lf 128656685744206) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058197) (lf 119311441748119) (lf 3522875)) (node (lf 87971601793174) (lf 12685107381) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 3825541159) (lf 14027399367) (lf 7315726385) (lf 9664659472))))) (node (node (node (node (node (lf 155655) (lf 1335320) (lf 155655) (lf 155655)) (lf 12416524455) (lf 15638077641) (lf 202317387923504)) (node (node (lf 82209907429036952849072136) (lf 15436374118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768688294) (lf 663631) (lf 3244303)) (node (node (lf 17044376608787) (lf 14362124374) (lf 17044376608787) (lf 17044376608787)) (lf 34638441930803) (lf 118211594469526) (lf 3211583)) (node (lf 18144022470681) (lf 12685058205) (lf 1876069) (lf 3457387))) (node (node (node (lf 40133315338247) (lf 10469269532) (lf 40133315338247) (lf 40133315338247)) (lf 58827831861259) (lf 99740291233316286277107722) (lf 2007157)) (node (node (lf 10134659219) (lf 15369355310) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 63228026216531) (lf 3490079)) (node (node (lf 87421711769747) (lf 15704342629) (lf 87421711769747) (lf 87421711769747)) (lf 101167352037526) (lf 120960977617050) (lf 3244363)) (node (lf 319523) (lf 1450145) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 6241755149) (lf 1693419988130267192)) (node (node (lf 10182981059645284720658) (lf 12214796342) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816485367955) (lf 981902380739747986) (lf 3326251)) (node (node (lf 51131384569883) (lf 16241361010) (lf 51131384569883) (lf 51131384569883)) (lf 34638710399027) (lf 121510733455517) (lf 3490135)) (node (lf 1417385) (lf 1630279) (lf 1049465172316979368) (lf 3416479))) (node (node (node (lf 96217938927759) (lf 11677319203) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 43435743043599) (lf 3227907)) (node (node (lf 30238650327047) (lf 1876035) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 16443482325) (lf 3506487)) (node (lf 18144022421519) (lf 103366643826842) (lf 6241787937) (lf 3539297)) (node (lf 88859811120682653817520134) (lf 127008023109831) (lf 1941613) (lf 95667175669776)))) (node (node (node (node (lf 1335443) (lf 548888) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 15638012041) (lf 64329148555347)) (node (node (lf 7674638256168252850316) (lf 16241680498) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 663625) (lf 3277077)) (node (node (lf 50029725442067) (lf 133055269191766) (lf 50029725442067) (lf 50029725442067)) (lf 30239992635415) (lf 1794139) (lf 3178821)) (node (lf 2214846489) (lf 4228341807) (lf 958565) (lf 3285391))) (node (node (node (lf 13423149193) (lf 102265050841116) (lf 13423149193) (lf 13423149193)) (lf 102816082665643) (lf 129207314800843) (lf 68727329415221)) (node (node (lf 10403111059) (lf 11677925422) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 3195173)) (node (node (lf 120407060603027) (lf 983141) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 1810525) (lf 3440975)) (node (lf 1368227) (lf 680003) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 43431850270731) (lf 102265185058846) (lf 43431850270731) (lf 43431850270731)) (lf 7315234829) (lf 15906480331) (lf 68727329366077)) (node (node (lf 116560313417877) (lf 117660227125306) (lf 116560313417877) (lf 116560313417877)) (lf 133603213631667) (lf 6241820755) (lf 3440943)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 121510666272924) (lf 3440987)) (node (lf 1876141) (lf 56630687899719) (lf 59930565173291) (lf 3359103))) (node (node (node (lf 95668115996815) (lf 12482723875) (lf 95668115996815) (lf 95668115996815)) (lf 26941189316623) (lf 12322848423588720590862) (lf 3293443)) (node (node (lf 118208171532435) (lf 983107) (lf 118208171532435) (lf 118208171532435)) (lf 7852171285) (lf 1761367) (lf 3309881)) (node (lf 86441664369572614550765582) (lf 68723570860085) (lf 1585318752055590944) (lf 3342691)) (node (lf 127005875364007) (lf 1646665) (lf 68726792478797) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 827416) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 58829979623499) (lf 1666395641519685682)) (node (node (lf 1812111379) (lf 1335420) (lf 1812111379) (lf 1812111379)) (lf 3288702993) (lf 114912858284177) (lf 3522841)) (node (node (lf 50029859659795) (lf 15369715802) (lf 50029859659795) (lf 50029859659795)) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3293509)) (node (lf 2214830097) (lf 4228243487) (lf 2007269) (lf 3457393))) (node (node (node (lf 5033287691) (lf 119857237147676) (lf 5033287691) (lf 5033287691)) (lf 837765199746654370) (lf 128657491869899) (lf 112434528969722038816768052)) (node (node (lf 14161240211) (lf 113261912113206) (lf 14161240211) (lf 14161240211)) (lf 63225878470707) (lf 133605092925651) (lf 3326245)) (node (node (lf 120409073901723) (lf 128658296356966) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 6241869853) (lf 3277139)) (node (lf 335907) (lf 11953940565911115726914) (lf 8121032807) (lf 3449251))) (node (node (node (lf 43433863553039) (lf 119857371365406) (lf 43433863553039) (lf 43433863553039)) (lf 11611234445) (lf 14027432077) (lf 1711436585663037500)) (node (node (lf 17044108140551) (lf 126456320278586) (lf 17044108140551) (lf 17044108140551)) (lf 8929043885775664726162) (lf 7852433429) (lf 3326257)) (node (lf 6936696433977169445004) (lf 11584834534455803985946) (lf 778319) (lf 3244381)) (node (lf 30239724216359) (lf 56630151012359) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 1187857) (lf 13825761358) (lf 1187857) (lf 1187857)) (lf 11142112670088899674126) (lf 114363102478534) (lf 3482023)) (node (node (lf 117658348609682) (lf 13825253454) (lf 117658348609682) (lf 117658348609682)) (lf 16443154611) (lf 1540282755446259734) (lf 3440955)) (node (lf 88521357582479) (lf 68723570745373) (lf 63229100089443) (lf 3457383)) (node (lf 1035927981531652258) (lf 5436416009) (lf 110016824868412175078228012) (lf 126453501706256)))) (node (node (node (node (lf 4765048839) (lf 16241279000) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 58829174300683) (lf 134156727894194)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 97318524526737) (lf 63227757764691) (lf 3359007)) (node (node (lf 50031738707987) (lf 14630715482) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 121510733373595) (lf 3260743)) (node (lf 10805829789) (lf 1548465) (lf 1612345848116297766) (lf 3359091))) (node (node (node (lf 42333143965709) (lf 128653330300956) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 5167996941) (lf 134706416615604)) (node (node (lf 29139004497941) (lf 15369420854) (lf 29139004497941) (lf 29139004497941)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 3326247)) (node (node (lf 981886983818403986) (lf 133056611369066) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639157) (lf 8389369933) (lf 3359063)) (node (lf 10773348927599370633250) (lf 1745101) (lf 8121032777) (lf 3187075))) (node (node (node (lf 43432789794823) (lf 128653464518686) (lf 43432789794823) (lf 43432789794823)) (lf 12684992653) (lf 1695823) (lf 25636356158)) (node (node (lf 47832447000599) (lf 12483264570) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 16443416787) (lf 3359031)) (node (lf 8117414155484147122316) (lf 103916399583387) (lf 6376087583) (lf 3440993)) (node (lf 56628003266567) (lf 98531217821732469624815622) (lf 129758144512202) (lf 85771570872336))) (node (node (node (lf 26939175837705) (lf 14631067738) (lf 26939175837705) (lf 26939175837705)) (lf 97318524510351) (lf 113813011087502) (lf 3490055)) (node (node (lf 10330428900450345598996) (lf 133054732320846) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16443220149) (lf 118211661586583) (lf 3178813)) (node (lf 87971601793166) (lf 12685107373) (lf 133606435250403) (lf 3342697)) (node (lf 3825606697) (lf 14564270279) (lf 7315529777) (lf 9664692240))))) (node (node (node (node (node (lf 286727) (lf 11677319192) (lf 286727) (lf 286727)) (lf 11342766217) (lf 14027399305) (lf 202317119488048)) (node (node (lf 6493974569610265067656) (lf 15704342563) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768768688270) (lf 5436465169) (lf 3522833)) (node (node (lf 17044376608779) (lf 15369683030) (lf 17044376608779) (lf 17044376608779)) (lf 31339772796951) (lf 14564376788) (lf 3326271)) (node (lf 18144022470673) (lf 12684992669) (lf 827491) (lf 3506539))) (node (node (node (lf 22541666230281) (lf 10940022812) (lf 22541666230281) (lf 22541666230281)) (lf 90067113590792198824411146) (lf 120410416455883) (lf 68727597867123)) (node (node (lf 10403094675) (lf 126455514972206) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 50033618214931) (lf 3522847)) (node (node (lf 102815008792731) (lf 15705350250) (lf 102815008792731) (lf 102815008792731)) (lf 100617260679318) (lf 120960977551514) (lf 3342667)) (node (lf 352291) (lf 103366442483872) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 112161729937549) (lf 10940039198) (lf 112161729937549) (lf 112161729937549)) (lf 7315267629) (lf 100344827939109294114947084) (lf 206716307144760)) (node (node (lf 10182981059645553156114) (lf 12214829110) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213615283) (lf 1089988771796639890) (lf 3457325)) (node (node (lf 33537050976269) (lf 1015928) (lf 33537050976269) (lf 33537050976269)) (lf 34638710399019) (lf 121510733389981) (lf 3539287)) (node (lf 1482921) (lf 47834058006599) (lf 128108407095464) (lf 3441021))) (node (node (node (lf 113810124972175) (lf 11678277678) (lf 113810124972175) (lf 113810124972175)) (lf 26941189349415) (lf 12322848423588720623686) (lf 3252619)) (node (node (lf 47830836371463) (lf 15435874371) (lf 47830836371463) (lf 47830836371463)) (lf 7852204085) (lf 14832803989) (lf 3522871)) (node (lf 17044242358287) (lf 103366643761306) (lf 193520355475536) (lf 3162467)) (node (lf 100617059377319) (lf 117661570236615) (lf 8389501035) (lf 100065222246416)))) (node (node (node (node (lf 1327250) (lf 13825064984) (lf 1327250) (lf 1327250)) (lf 12416524425) (lf 1663051) (lf 64329148424243)) (node (node (lf 7674638256168252850312) (lf 983075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719405) (lf 5436416017) (lf 3375385)) (node (node (lf 50029725442059) (lf 14362280022) (lf 50029725442059) (lf 50029725442059)) (lf 11437260579666835947558) (lf 51133398278171) (lf 3195205)) (node (lf 2214846481) (lf 4228341791) (lf 1876195) (lf 3375473))) (node (node (node (lf 5033271307) (lf 10469531676) (lf 5033271307) (lf 5033271307)) (lf 129204361732267) (lf 119860593524939) (lf 68727597867093)) (node (node (lf 12013723795) (lf 11677958190) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 102158438002440724053245970) (lf 3227941)) (node (node (lf 120409073885339) (lf 1876088) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 6241869909) (lf 3457359)) (node (lf 1400995) (lf 811075) (lf 127558852591782) (lf 3375481))) (node (node (node (lf 43431850270727) (lf 10603749406) (lf 43431850270727) (lf 43431850270727)) (lf 90673421238059478307651596) (lf 13758980237) (lf 68727329235005)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 133602945163411) (lf 7852433491) (lf 3457327)) (node (lf 85837127663781805736230924) (lf 32439015923739) (lf 121510263619740) (lf 3473755)) (node (lf 1876149) (lf 56629748359175) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 113260302041231) (lf 12483584058) (lf 113260302041231) (lf 113260302041231)) (lf 25841409253391) (lf 12322848423038629232654) (lf 3326211)) (node (node (lf 118209782145171) (lf 1015875) (lf 118209782145171) (lf 118209782145171)) (lf 12416622771) (lf 47834326425623) (lf 3326265)) (node (lf 86441664369572064459407374) (lf 68723570860077) (lf 193520355377184) (lf 3359079)) (node (lf 819750800968704162) (lf 5436416071) (lf 68726792478765) (lf 117657408552976)))) (node (node (node (node (lf 2617368583) (lf 1875992) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 58829040082955) (lf 1666395090623021106)) (node (node (lf 3422724115) (lf 100067235512366) (lf 3422724115) (lf 3422724115)) (lf 3288670225) (lf 114912656949392) (lf 3244315)) (node (node (lf 32437673615371) (lf 126458467762266) (lf 32437673615371) (lf 32437673615371)) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3342661)) (node (lf 2214797329) (lf 11732412989545260630046) (lf 1892455) (lf 3482023))) (node (node (node (lf 2885902347) (lf 10469810204) (lf 2885902347) (lf 2885902347)) (lf 1053937981860438178) (lf 1679437) (lf 112434676543674628493180980)) (node (node (lf 14161436819) (lf 117659958689846) (lf 14161436819) (lf 14161436819)) (lf 63225610002451) (lf 133605361361107) (lf 3162407)) (node (node (lf 120409073868947) (lf 133056342933606) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 68725718605853) (lf 3342675)) (node (lf 434221) (lf 1679561) (lf 7047274569) (lf 3473785))) (node (node (node (lf 25840603750411) (lf 10604027934) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 15906611405) (lf 1711436585662906428)) (node (node (lf 30238650343447) (lf 128655343566906) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 12544308438262509879316) (lf 3162419)) (node (lf 8117288054694580748428) (lf 11584825526706189451290) (lf 778271) (lf 3318163)) (node (lf 56628003282983) (lf 56630687883271) (lf 130307900334283) (lf 3506559))) (node (node (node (lf 26940249612303) (lf 14362001443) (lf 26940249612303) (lf 26940249612303)) (lf 11142112670088899641358) (lf 936862535504150670) (lf 3514795)) (node (node (lf 117659959222418) (lf 15369617486) (lf 117659959222418) (lf 117659959222418)) (lf 12685090997) (lf 12617996332616565440534) (lf 3473723)) (node (lf 87421577519247) (lf 11658617006051033448476) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 1384489) (lf 7047028745) (lf 130307430383788) (lf 128652524994576)))) (node (node (node (node (lf 79187223900077411688054791) (lf 983064) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32438747488267) (lf 58829979607051) (lf 134156727763122)) (node (node (lf 3422773267) (lf 117659421818926) (lf 3422773267) (lf 3422773267)) (lf 11879702697) (lf 63228026200147) (lf 3408159)) (node (node (lf 50031738707979) (lf 14630748250) (lf 50031738707979) (lf 50031738707979)) (lf 100617327796375) (lf 120410684874907) (lf 3342663)) (node (lf 10805829777) (lf 1548449) (lf 1612345848116068390) (lf 3391859))) (node (node (node (lf 9887797112474236461066) (lf 133051376877596) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 3288703019) (lf 6241787981) (lf 134705476960436)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 120410953375891) (lf 3162411)) (node (node (lf 1286173) (lf 15704457322) (lf 1286173) (lf 1286173)) (lf 12416639145) (lf 6241755165) (lf 3408215)) (node (lf 1384611) (lf 1876173) (lf 8121032745) (lf 3219847))) (node (node (node (lf 43433863667727) (lf 133051511095326) (lf 43433863667727) (lf 43433863667727)) (lf 15906349229) (lf 44535523139655) (lf 3162371)) (node (node (lf 30238650327059) (lf 13825065027) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 14832836821) (lf 3408183)) (node (lf 1302559) (lf 102816351084699) (lf 6376054863) (lf 3473761)) (node (lf 56628540137479) (lf 118211393167559) (lf 129758144512170) (lf 86871082516496))) (node (node (node (lf 44531361882121) (lf 1876003) (lf 44531361882121) (lf 44531361882121)) (lf 97318524477583) (lf 1712209) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 13825409102) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16443154581) (lf 118761685926086) (lf 3244349)) (node (lf 87971601760398) (lf 12685107357) (lf 1053968771944571042) (lf 3359083)) (node (lf 7046832169) (lf 15638012103) (lf 7047094321) (lf 10469212184))))) (node (node (node (node (node (lf 548871) (lf 12214255640) (lf 548871) (lf 548871)) (lf 15637749927) (lf 15638143177) (lf 1657384043480219696)) (node (node (lf 7674566190327676371080) (lf 15704809578) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768655502) (lf 5436465169) (lf 3178773)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 34638441930791) (lf 14564376776) (lf 3350935)) (node (lf 2214846493) (lf 851282596235411612) (lf 860261) (lf 3539307))) (node (node (node (lf 40133852274697) (lf 95667980976156) (lf 40133852274697) (lf 40133852274697)) (lf 90068884478223274941366282) (lf 129206509478091) (lf 66528306159669)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 797232803100295312) (lf 63227757748243) (lf 3211553)) (node (node (lf 120407194837147) (lf 16241279077) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 990912328639266970) (lf 3457357)) (node (lf 417827) (lf 581699) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 112161730035853) (lf 95668115193886) (lf 112161730035853) (lf 112161730035853)) (lf 4094009357) (lf 14027432139) (lf 206716307046456)) (node (node (lf 99516339626131) (lf 12482797626) (lf 99516339626131) (lf 99516339626131)) (lf 133602810945683) (lf 1089990970819895442) (lf 3359023)) (node (lf 51129237020685) (lf 34638710399003) (lf 121510666338508) (lf 3359067)) (node (lf 1876137) (lf 56630151028807) (lf 1925227) (lf 3473789))) (node (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 26941189349391) (lf 100948774286038799349235726) (lf 3260675)) (node (node (lf 47832447049751) (lf 15704342595) (lf 47832447049751) (lf 47832447049751)) (lf 4094074901) (lf 16443416725) (lf 3211577)) (node (lf 86441664369572614550798358) (lf 102816283967642) (lf 1585318752055590944) (lf 3195235)) (node (lf 127005338443943) (lf 126457663258823) (lf 7315742797) (lf 102264245534736)))) (node (node (node (node (lf 1006706695) (lf 14362001432) (lf 1006706695) (lf 1006706695)) (lf 15637881001) (lf 50033081294923) (lf 1666395641519816786)) (node (node (lf 7674638256168252833928) (lf 1335416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719401) (lf 663569) (lf 3424537)) (node (node (lf 50031738724379) (lf 14362312790) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947542) (lf 50033349713947) (lf 3227973)) (node (lf 18143888220177) (lf 4228309039) (lf 1908965) (lf 3408241))) (node (node (node (lf 1812062219) (lf 113260167282716) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 128656686547147) (lf 68727597867061)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (lf 63225878454323) (lf 102158438020455122562727954) (lf 3260709)) (node (node (lf 102815008776339) (lf 1015909) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 6241869901) (lf 3490127)) (node (lf 1466531) (lf 696393) (lf 127008761233574) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 113260301500446) (lf 25840603766799) (lf 25840603766799)) (lf 11879686315) (lf 14832771277) (lf 68726792364093)) (node (node (lf 17044108140563) (lf 12483076154) (lf 17044108140563) (lf 17044108140563)) (lf 133603213598867) (lf 7852499029) (lf 3522863)) (node (lf 103914386186381) (lf 11584834534455804051498) (lf 778331) (lf 3490139)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 113261375783055) (lf 1335363) (lf 113261375783055) (lf 113261375783055)) (lf 11142112670088899674150) (lf 114912858300615) (lf 3350935)) (node (node (lf 118209782210711) (lf 117661569302606) (lf 118209782210711) (lf 118209782210711)) (lf 12685058227) (lf 1540282755446358086) (lf 3359035)) (node (lf 88521357615255) (lf 68723570860061) (lf 193520221159456) (lf 3408231)) (node (lf 1035923583082487970) (lf 7047028807) (lf 8389501005) (lf 119856431841296)))) (node (node (node (node (lf 4764852231) (lf 15435874328) (lf 4764852231) (lf 4764852231)) (lf 25841543503883) (lf 58829979639883) (lf 133605898215603)) (node (node (lf 1812127763) (lf 102266258800686) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 1728595) (lf 3490077)) (node (node (lf 50029859659787) (lf 128657491050586) (lf 50029859659787) (lf 50029859659787)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3162439)) (node (lf 10625473221738958618640) (lf 1548473) (lf 57731273252903) (lf 3506545))) (node (node (node (lf 5033385995) (lf 15369207836) (lf 5033385995) (lf 5033385995)) (lf 1053944578930204834) (lf 5436448843) (lf 134706483601589)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92484965266054652776169490) (lf 120410819158163) (lf 3211559)) (node (node (lf 837756402579759250) (lf 15436021862) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511025036863824265240) (lf 8389369941) (lf 3391829)) (node (lf 827437) (lf 1745097) (lf 7047274537) (lf 3506553))) (node (node (node (lf 43432789794827) (lf 15369224222) (lf 43432789794827) (lf 43432789794827)) (lf 12685025453) (lf 14832738445) (lf 1711436585126035516)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273685835922) (lf 14564368595) (lf 3277107)) (node (lf 8117414157133615939732) (lf 11584834533905444192282) (lf 6376087639) (lf 3375457)) (node (lf 30239724199943) (lf 98530627489893313900199942) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 44532435656719) (lf 14362632278) (lf 44532435656719) (lf 44532435656719)) (lf 11142112669538808283150) (lf 114363102478478) (lf 3547567)) (node (node (lf 31338296188951) (lf 126457662455886) (lf 31338296188951) (lf 31338296188951)) (lf 16443187381) (lf 119311441748167) (lf 3506491)) (node (lf 720663361889681550) (lf 11658900734476825231388) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 3288670247) (lf 12101532530700077023240) (lf 7315726417) (lf 133050571571216)))) (node (node (node (node (lf 13745036271623) (lf 1015832) (lf 13745036271623) (lf 13745036271623)) (lf 58827831894059) (lf 99739700883462732043010058) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 119858445107246) (lf 5570256915) (lf 5570256915)) (lf 97318524493969) (lf 50033483997203) (lf 3440927)) (node (node (lf 85231410240267290920763402) (lf 15435874405) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 101167352135846) (lf 120960977617098) (lf 3424585)) (node (lf 10805813393) (lf 1515697) (lf 1612345298024710182) (lf 3424627))) (node (node (node (lf 9887797121271134789642) (lf 10469965852) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 5436448781) (lf 66528306077753)) (node (node (lf 10182836931263069331474) (lf 128655075131446) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 100617462112403) (lf 133605092909203) (lf 3244331)) (node (node (lf 33537319477275) (lf 15704490090) (lf 33537319477275) (lf 33537319477275)) (lf 101717040857256) (lf 8389369885) (lf 3424599)) (node (lf 1417379) (lf 1876181) (lf 7047028777) (lf 3375485))) (node (node (node (lf 81605370651179753903570950) (lf 10604183582) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906218125) (lf 44535523139599) (lf 3187075)) (node (node (lf 47830836371475) (lf 14362001475) (lf 47830836371475) (lf 47830836371475)) (lf 3557187605) (lf 16443449557) (lf 3424567)) (node (lf 18144022454295) (lf 846779546229620890) (lf 6376054815) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 129758144315562) (lf 9663963152))) (node (node (node (lf 44533509529617) (lf 1876131) (lf 44533509529617) (lf 44533509529617)) (lf 96218744414351) (lf 5436465229) (lf 3326221)) (node (node (lf 10330428900450345582600) (lf 13825441870) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 9002857885867424759956) (lf 118761685926038) (lf 3277117)) (node (lf 87421510402190) (lf 103916399665309) (lf 1089997568963535010) (lf 3391851)) (node (lf 7046897705) (lf 13490512009) (lf 202317388120144) (lf 10603446296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca4a3c4bb09f9 0x154c23245f38b12 0x16624a5c4831293 0x166a4a6c3a7075a) (w 0xf024a7c1a30352 0x11f423b49518802 0x11ec1fc847692a7 0x255e027827292ab)) (q (w 0x1a6a4acc7cd0ed9 0x1ecc365469b8f9a 0x2576055836292b7 0x19c4afc49108ed) (w 0x258e080836292c3 0x1e424b2c7b30f61 0x14224b3c7b10f66 0x15ec2d349698802))) (q (q (w 0x1b1e3e686c692d7 0x1ec44b6c7b30eb5 0x19144b8c56d12df 0x25d62d9864092e7) (w 0x25de48a811911a5 0x5ac4bcc69b0ead 0x25f63ea865a92f7 0x2606351897f8cea)) (q (w 0x1f2c32d498382d6 0x261e3d689858cf2 0x1d5a4c4c7cd0f59 0x1f343e5498b8f9a) (w 0x15b44c6c65b0eae 0x26464ac87ac931f 0x264e2d989750b32 0x1fca377c7cd0ddd)))) (q (q (q (w 0x123c3ee4995891e 0x26663398772932f 0x80c190499b8b3e 0x267e166800c933b) (w 0x1b6a4d0c98712e9 0x10ac28f49a39312 0x269e4c38642934b 0x147a4d4c2070b89)) (q (w 0x111c4a849ab8976 0x1e324d7c479135b 0x26ce3e589b18f9a 0x26d62d9865b0c0a) (w 0x26de24884930781 0xfa24dcc6750f6d 0x1a924ddc47b12aa 0x8c414446a58cee))) (q (q (w 0x26fe0ec826e937b 0x1e324e0c2cb0641 0xb2c1b049c38d8e 0x261e4c38644938b) (w 0x271e36687950d41 0x11e24e4c5510cb5 0x2ac0bd49cb8786 0x27224e7c17d139b)) (q (w 0x19143d686790f96 0xb3c09783629393 0x274e249847893a3 0x15b24eac0cd0641) (w 0x24024ebc48f032a 0x148a4ecc54f0aa2 0x4640b449db8262 0x26be4d7847a93bb))))) (q (q (q (q (w 0x277e2a7855510a5 0x324f0c21f04e5 0x24524f1c1af059e 0x1b524f2c90107c6) (w 0xae435486d58f76 0x3bc0bf49e78376 0x13fc26f861893d3 0x168c2e149eb8966)) (q (w 0xbdc31e45a387fa 0x18bc1b586528b87 0xa3c2de860093db 0xfe4200850093df) (w 0x27ce4d8876c93e3 0x259c30049f58bfe 0x27de2f285b30c8e 0xe440c580d502d5))) (q (q (w 0x27ee17682d093f3 0x6ea4fec3a102f9 0x19f4357803f0762 0x1a2434586650cd2) (w 0x140018001017e 0x2fe26b89ac807f 0xfa1d8c1eb0b51 0x194432b82e9048e)) (q (w 0xb9c17586548ccb 0x1996332824b007e 0x91e12382e7007d 0xb9e345878b0e21) (w 0x1d62060c0c10766 0x5ea33ec7c10f86 0x21dc006468980d2 0x225403488b28d17)))) (q (q (q (w 0x21a6434800c935b 0x1efa4ffc8930019 0x1d843af4a018cf2 0x1cb63ca872c9407) (w 0x1b7a397c7610e5d 0x110c0604a058ce2 0x306003800309a2 0x212a221c55710a5)) (q (w 0x4ac0064a078712 0x282e3e687469413 0x6e401f4a0d8eae 0x19d437b403f836e) (w 0x6e63e186f0836f 0x6dc3a74a0f8d3a 0x21b450488cc836f 0x21ee43d800c9413))) (q (q (w 0x2826504812d0252 0x32508ca0b0f7d 0xb9c061486d90da 0xc26982eb0766) (w 0x1c52001c58b000e 0x1acc1d980c38cde 0x284e1f1847285cf 0x30250ac7d10cb5)) (q (w 0x1b3201fc147007e 0x51412340c18ce6 0x51e2a8868a828b 0x2272123c6c70f7d) (w 0x157c4774a178aa2 0x15744284a19909e 0x3250cca190ac2 0x4c4006487f90fe)))))) (q (q (q (q (q (w 0x28762a7891c9437 0xc4a50fc7cd0db5 0x26e43224a219346 0x288e15483509373) (w 0x1a8c18986750dc5 0xe01d8002944b 0x1a7c513c7b30e7d 0x1f3439d4a2989e6)) (q (w 0x1a7a516c7ad1457 0x19dc3cc4a2f940a 0x1e543e94a318c0a 0x1b3632d86cd1467) (w 0x19dc3674a3584ea 0x26e64dc8742946f 0x1d5a51cc1eb0649 0x1f0c3e04a3b9456))) (q (q (w 0x19d633a86a2947b 0x73a001c0030ca9 0x24c444988ad0532 0x28fe03482848d47) (w 0x1abc15d86690dad 0xfc00186648cd3 0xa744564003828a 0x21dc0e741458d46)) (q (w 0x1c2c1d94665920a 0x24c444981ce8d47 0x6ec33786b290ef 0x16342c9861a8cdf) (w 0x224e2a7887a8d67 0x290613a86c70ead 0xc92521c5511195 0x21ea522c1ab035e)))) (q (q (q (w 0x32523c133025e 0x8c42ef4a49825e 0x2936034817e9497 0x15ba527c0b10019) (w 0x207c0018a518cfa 0x1f40118021007e 0x205a001c01f00f2 0xe840bc40218ae6)) (q (w 0xfe15483628047 0x5e203cc57b0bb9 0x294e074807d8262 0x1ca252ac5510ad5) (w 0x29663ab8a578f9a 0x29762b58a5b88d6 0x1cf452fc7c30e91 0x298e2bd862094c3))) (q (q (w 0x1a82532c3dd08f1 0x26643a046a18e5a 0x1b7a533c4f30b3a 0x28a40b5495b92b6) (w 0x211c1c688969453 0xe4c1c5884a94d3 0x110c4284a6994d2 0x157c2ad89008887)) (q (w 0x7ac2d644438886 0x29b6251891494d7 0x16cc2ce4a6f926a 0x1812539c85914e3) (w 0x21642d98a7313e6 0x29ce432800c93e7 0x32522ca450019 0x1554428487390e6))))) (q (q (q (q (w 0x155442c4a758aa2 0x29e62b9885a94ef 0x29f62aa8a7b90ba 0x211253fc55510ad) (w 0x27cc42f4a818aaa 0x16342c9861893e7 0x9d44e3816a9507 0x6ac0f74a858726)) (q (w 0x2a1e3b087d483df 0x2a261bc82bd06c1 0x1e4a545c2c90641 0x11442fa4a8d8ce6) (w 0xeec24a4a8f8b22 0x1f343be4a91876e 0x191a54ac7ad1527 0x2a662ff8a9792ce))) (q (q (w 0x2a6e1b7821f06a5 0x2a760e181c9067d 0x2a7e20684970a51 0x10c2550c7b30f3d) (w 0x26c43be4aa3888e 0x2a9e3e6879a954b 0x148c2948449085d 0x2452555c0691553)) (q (w 0x1efa556c8b703b2 0x1e32557c5cd1526 0x28043cd4ab1954e 0x28064b7856e8f37) (w 0x1742559c7ad0c8d 0x1eb2552c603154a 0x19c43e24ab58dde 0x3255bc7b10caa)))) (q (q (q (w 0x11f423c4ab981d6 0x17942d98a989577 0xbb417a8362957b 0x2b0651e87ae957f) (w 0x19724adc95b04ed 0x243548ac38f76 0x8641108ac58376 0x212c03287e68443)) (q (w 0x189442f4ac79192 0x1e763e1879c9593 0x2b2e3088aa70f59 0x2182566c21f04ed) (w 0x19740044ac99592 0x3a4006465d8cbe 0x2b3e0cd817a8cbf 0x1df633c877d0b9d))) (q (q (w 0x191a568c6250c25 0x8da569c3131346 0x13642a64ad5849e 0x2b662a988fa95af) (w 0x23fa56dc5531165 0x154c4784add8aa6 0xcc43ff4adf8a9e 0x1964159835695c3)) (q (w 0x2b960ec827695c7 0x195233bc6770df1 0x176a37cc53f06de 0xcc43224ae78856) (w 0x5fa500ca0115d3 0x7642cf4aeb819a 0x6c42c6857e95db 0x2bbe37787be8aff))))))) (q (q (q (q (q (q (w 0x1b82578c53f0ca1 0x10ac23d4af38ce6 0x2bde2a888ee95eb 0x2be62a989d90856) (w 0x15bc57dc96f0c8d 0x123c148860495fb 0x2c062d9864695ff 0x213a4d8c9b10e51)) (q (w 0x10ac581c5530aaa 0x84c1444b0593be 0x8c41424b0783a2 0x2c2e198880c9613) (w 0x1812586c48f0c09 0xcc44074a97952e 0x2c462aa87fe961f 0x2122589c04904e5))) (q (q (w 0x286c2944b158aaa 0x2bde2a98af6962f 0x2c6609a84bd0a51 0x5e2572c65915c9) (w 0x2a040064b1b815e 0x1cc43dd86a89503 0x15544234b1d8376 0x2c8609a8522963f)) (q (w 0x1e0a591c55510b5 0x2c9637a87838f2a 0x95e12882570509 0x1dca593c2010509) (w 0x19642cf830d15e6 0x1dfe3e1877e95e7 0x173a594c55310e5 0x1e02592c353164a)))) (q (q (q (w 0xd3a3cfc79f0f66 0x270c1394b2b8cee 0x2cb60ec830c9387 0x4bc597c54f1199) (w 0x153c48a4b318262 0x2cd62a789169667 0x1cc638587bb0e61 0x2bf624785b315f9)) (q (w 0x1c2c390c7bb0e41 0x23fa59bc3b3083e 0x286c48d4b398c4a 0x2cf60348a729677) (w 0x180a59fc42b0a51 0x179432b4b418516 0x2d16515878c9687 0xf9a5a3c0af13b5))) (q (q (w 0x2d2628184ff07f6 0x180a5a5c4bb0a51 0x1ecc3b84b4d8bca 0x26764ce81ee969f) (w 0xf025a8c3e308f5 0x27c427f8b5389ba 0x1a423b49f1889e 0x2d5e1ee847296ab)) (q (w 0x148a4c4c9890e51 0x4c40bf4b598892 0x2fe05f850096b7 0x9bc2cd85cb0c01) (w 0x2d764c8859a8b97 0x172a592c6591649 0x19cc3c686cb0ee6 0x1b7c37086790ce2))))) (q (q (q (q (w 0xcc42d983130db6 0x172e14881d90cb2 0x1742338caaf0cad 0x7b42d446738f06) (w 0x9cc12386568cf3 0x91e32c821f0bca 0x1b3a36dc06908f5 0x267419246cf9462)) (q (w 0x32370c0b10dbf 0x2b0c38548039006 0x7c4cec3b30012 0x3f405e80b9004e) (w 0x2b12518c18f01f6 0x18f2557c2ab0562 0x6f40064ac385f6 0x2c9610f8b24837b))) (q (q (w 0xd925afc2cb0649 0xb9c0dd4b6186f6 0x2d8e317862d05cf 0x227255acab51601) (w 0x20c25b2c89b0aba 0x227a5b3c901021e 0x15f25b4c89d0aae 0x154c44d457d8b1a)) (q (w 0x2db605780f496d7 0x15262a483bb0a95 0x1e5a5b7c48f0ad9 0x12ec27f4b718ec2) (w 0x2dd6271861896e7 0x11ca5bbc4b50a46 0x19a40dd4b798856 0x2dee076800c8cd3)))) (q (q (q (w 0x187427f84df0c79 0x2dfe4bc856896fb 0x59a5accb590a51 0x18825c0c55f01ae) (w 0xafc1904b838596 0x1a763e1869c970b 0x15a25c3c625130d 0x297c3e74b89931a)) (q (w 0x14c432d85111717 0x10644ce4b8d8a9e 0x10bc28f4b8f881e 0xc3c517816a9723) (w 0x2e5609983629727 0x4cc29485d906cd 0x11a452c8564972f 0x17942e64b998906))) (q (q (w 0x2e761ff802a9737 0x28ec2b64b9f841a 0xe340b34ba189e6 0x1a743a44ba38232) (w 0x1a7608c85151746 0x2e9625284991339 0x59a5d3c9790ad9 0x191a5d4c38d020e)) (q (w 0x23a5d5c5b312e2 0xf8c2814bad8056 0x2ec62988514975f 0x15a2593cb270511) (w 0x1c925d9c513141a 0x24210866d0e0e 0x2dc65b8875e976b 0x17fa5dbc2cb0c35)))))) (q (q (q (q (q (w 0x5ea5dcc5b50916 0x2eee0328199024a 0x20125dec12702f5 0x29642324bbf8316) (w 0xbb430e4bc18ada 0x25b42b44bc385ee 0x2e9c0b3496d8e7e 0x2f1e24185fe978b)) (q (w 0x16625e4c4810ad9 0x1d0a5e5c7690af2 0x13cc543c65b150e 0x2f3e4c08ba2979b) (w 0x2e225e8c7cf0cb5 0x29a45e74bd38a7e 0x2e225eac847112e 0x2efc4234bd78a62))) (q (q (w 0x1f043e187ce97b3 0x19445eec65b17b7 0x1c5638a83b297bf 0x13cc07bc0f71009) (w 0x1cf43228be18ad2 0x1f043e187af0eb2 0x188c45685310ca2 0x2f8e1c888948e7b)) (q (w 0x2f965c185711325 0x211c2ad818b17a9 0x20144528be517ab 0x13fc1e180cd01de) (w 0x22ac31184df09fa 0x25fe4bf874e97cb 0x1dca5f3cbd51009 0x16cc2cc865b1466)))) (q (q (q (w 0x2f944cf861c9467 0x2ba44024be590ca 0x19443e087c30f5e 0x188c44a85e30a62) (w 0x26443234be9915a 0x2fae45285b30b32 0x2fb619885030786 0x2fb45f7c0ad0019)) (q (w 0x187444a8865100a 0x2fa65f486190ae2 0x22925f6c7d30cb5 0x2fa44554a339466) (w 0x16625f2c89f17ca 0x19f432849f593ea 0x188c45685310aca 0x2fc64328bee97d3))) (q (q (w 0x211c07389e317cd 0x2fce032849497cf 0x267c44e889517ce 0x2fa41dd88650c3a) (w 0x11cc23d85e308fa 0x227c5f28b6907d2 0x16cc2418a9897cb 0x20142f188950662)) (q (w 0xb2c0778bd49533 0x187440288ab1532 0x140c27e80cd09be 0x262c2b24a99914a) (w 0x120c4fa498b8f96 0x1d843a149f58b66 0x39c1c88bcc8e87 0x196c5ed8656979b))))) (q (q (q (q (w 0x18642b889f497ab 0x178c2ac83cf0e7a 0xf9c54c88ab113a 0x229444f8be51136) (w 0xd5c33b87d69533 0x219452743578cb6 0x14a428f84e30c3a 0x2fbc27f4a999532)) (q (w 0x165c276831497b7 0x144444a873d0712 0x1d1c16688970c82 0x344f187af0dba) (w 0x1f043df87c30f9a 0x178c43285310ca2 0x18841548623081a 0x175430c88ad1156))) (q (q (w 0x22745b4889f114a 0x165e527852289db 0x137c2718bdb09da 0x175443286190c42) (w 0x5e442344ed9532 0x1b7638486e48bab 0x1b9632d830f0fae 0x25d239ec47d08e5)) (q (w 0x19443e087c30f5e 0x22b445586230a62 0x1d843e48656949f 0x2da62b48a998ebe) (w 0x17fc5f2cb710ac9 0x2fa60ce817c97cf 0x17142d4899f03d9 0xc525f7c57b0386)))) (q (q (q (w 0x2fbc2fa4bf58dba 0x188443288a30776 0x13f2276c4ed0af6 0x22c3f143e787ce) (w 0x12403a81810516 0x1884179863c80eb 0x2fde4518bef8c32 0x1f8c5fcc065108d)) (q (w 0x17fc32d848f0722 0x1f343ca878d0fa6 0x16cc2cc876d0ee6 0x11cc23b83c31156) (w 0x2f9a5fdc8a5112a 0x226c24188ab0b66 0x11ca5fdc8a517f6 0xb345394bfd87d2))) (q (q (w 0x15c4298854f17f6 0x2ffe4328b7a97f7 0x188c45289751155 0x1f043e187af0c3a) (w 0x2fec30e86230ca2 0x114422585e317ee 0x13b41e088ad0a62 0x7bc18f4bf79146)) (q (w 0xe44165889497f7 0x147c44f4c0194d2 0xf0422a844b17ee 0x2fba5fbc8a309da) (w 0x13b45fb8c038af6 0x12fc53944ed9146 0x15aa602cbfd17ef 0x120c5f34c07941a)))))))) (q (q (q (q (q (q (q (w 0x22b42988c051136 0x153c27685e308a2 0x301645288ab0b66 0xf3c2ff8b4509dd) (w 0x3dc2b64b458906 0x1d043ae864709e2 0x17fc3c987950f6a 0x2d1444d8bfd08fa)) (q (w 0x30141e084b3113a 0x178c45188ab0b66 0x153c45284ed092e 0x4fc0ab882681ef) (w 0x4fe0c083690202 0x112c1e084b914e5 0x3de07b84ed1146 0x15b4301807508d5))) (q (q (w 0x1ecc3ab878d0e56 0x13bc39d873f0f9a 0x59a03ac4830aa2 0x125c03a472b81ce) (w 0x11645fe889b079e 0x12d41e0844b08a2 0x227c25d889d1146 0x178c45284ed01ee)) (q (w 0x3de4d9865a80eb 0xecc3b287bb0e15 0x61c0aa88268e17 0x16cc2cc473f8302) (w 0x1d6c51384f08f27 0x2d1619e831e9367 0x11da387c70f0765 0x226c3f1873f17f2)))) (q (q (q (w 0x144c241848f0202 0x1d643a385650ad2 0x1f043df87c30f9a 0x188c31e82fd0ca2) (w 0x22b4298854f1146 0x225c1a3865a8e7f 0x1d1c4f186570a26 0x1d843e687d50f92)) (q (w 0x120c2b2875f0eae 0x2d42618a131136 0x142c24b873f0c36 0x22b4298857b0a9e) (w 0x112c22a845108b2 0x13b42f188a30782 0xf942d3407580ea 0x3239fc5b1068f))) (q (q (w 0x13b443280750972 0x169c4d485ae80eb 0x227c260800c8e8f 0x1d6276886500ea) (w 0x13b637887c317a1 0x10345fe46f186a6 0x2ae45ec47c188fa 0x109c5fe49a990ca)) (q (w 0x16d43aa8bca97b3 0x4c0048ba50cd6 0x13bc2798419094a 0x1ca439d894b08d6) (w 0x1d5c3b087cd0eea 0xf3c2a885650ebe 0x28ec2b247298906 0x1244035473b89e6))))) (q (q (q (q (w 0xf0c27e89af08e6 0x1f443d987710b32 0x228c42383910cb6 0x2df417e80b680d7) (w 0x292455c800d0c3a 0x21941c4889713c6 0x142427e4a499146 0x1dc42cc83c316fb)) (q (w 0x292432d87d10f66 0x109c2ed857100d6 0x1ae03a88a30782 0x18745bd85c30641) (w 0x13fa3b8ca690596 0x196c3b880ef0a12 0x16643b987950fa6 0x1ac44a8b7d0786))) (q (q (w 0x22ac2d988650a9e 0xf0421385db0ae2 0x18f2035c0751146 0x2c4119861d0392) (w 0x227c5ac800d026a 0x219421385df00d6 0x1ae45183c100ea 0xf1c389c7130765)) (q (w 0x15c435885990eaa 0x18bc0fd86190376 0x191c30286230c5a 0x1edc3ba879712ea) (w 0x15942f8875f0ec2 0x1dc624185b317ce 0x14c444f84290a3d 0x226c5b587710a56)))) (q (q (q (w 0x2284431889900d6 0x228c1e08435114a 0x15c430c406b9156 0xecc06186ba8fa3) (w 0xf5418381f903be 0x16642cd862d0796 0x1dd44ba86470cb6 0x1d7c3b087b70faa)) (q (w 0x109c5fe847d0aca 0x226429887711136 0x16cc21a88a110c6 0x22742ab88a51156) (w 0x228c5f785710782 0x2d943b840c380d6 0x14ac2278bfd1136 0x30c44f84290a3e))) (q (q (w 0x2284431889900d6 0x228c1e08435114a 0x1902035c8ad1156 0x61c2b440c392de) (w 0x1d7e3248564860f 0x15aa3e9c98b0cb5 0xeca3eac46914b2 0x296c2b647318e62)) (q (w 0x1d3e3b0874e9317 0x225a524c4dd0a3d 0x84c080835d06ae 0x2d9615485df0a52) (w 0x1ca25bdc0e7061d 0x2292394c5310bde 0x26244ba4b7d9342 0x17bc5f349899296)))))) (q (q (q (q (q (w 0x211c08b8ba49797 0x10340328b8d1762 0x12245fe84790fc6 0x1d242b2847d091e) (w 0x1f3c3e687c30eae 0xf0c1e583d50f96 0x218c44c8a330cb6 0x14c444e88a51142)) (q (w 0x226439489f487ab 0xf3c45588a110c6 0x30044234749913a 0x1f3e1c488968f97) (w 0x1d2645286090e91 0x28ce0928bf102f1 0x1e543ab874117c1 0x16643b687730f9a))) (q (q (w 0x1db645285b317d6 0x1dce5fe8bf308f5 0xb3459e865f02f9 0x28cc44b8389112a) (w 0xeec432854b0336 0x322a5c7cb1136 0xf542a584e9014e 0x226c285806b10ca)) (q (w 0x18642b885c70e92 0xf5645688ab0c3a 0x226a274c42d0bb5 0x228443188990e52) (w 0x4fc32a454b8b8e 0x1d2c3e285691762 0x25d209fc5310eb6 0x159232fc7b30f62)))) (q (q (q (w 0x14c43ad813f0f82 0x22b4527854b0cbe 0xf5431184e709c6 0x2294455806b0c12) (w 0x13b41a8413f913a 0x4fe283813e87ab 0x2f2a276c7931149 0x152e2d987710906)) (q (w 0x2fac198899f1129 0x2ae4281472990ca 0x1ca643287290786 0x211c3e5818b17ad) (w 0x15c440288ab0e52 0x1ca609f86190c3a 0x22923a4cbe3108d 0x18841e185711326))) (q (q (w 0x188c26f8bdb09fa 0x22ac03588650e52 0x264a09fc8ad027e 0xf3c2a589f50c92) (w 0x1db41e187728a97 0x10ac2958b650f96 0x22642a5889b134a 0xeec03a88a110c6)) (q (w 0x18642b8861d114a 0x22ac09f889f113a 0x26222a5c8ad00d6 0x2694206889b079e) (w 0x152c31184e30a3e 0x227c45288ab00d6 0xf9a2a5c89d027e 0x13742cb4729934a))))) (q (q (q (q (w 0x227c2a5886507ce 0x165e30e806b027e 0xd7450d8a6916c9 0x165c21585df0a52) (w 0x4fc44f807510ca 0x138c39445978c3a 0x227c2a5859709be 0x2c5a035c06b027e)) (q (w 0x2c7c2a7889f0856 0x1ae0358b6b10ca 0x4fe32d8b8b0a25 0x4942a5c37d06c5) (w 0x1ca605681788b2f 0x19e23b6c3cf08c9 0x8cc16681c30b8a 0x228c43289e3001a))) (q (q (w 0x1dc61f184fc8cf3 0x15ec310867900f1 0x1952035c06b00ea 0x7442cd467995de) (w 0x816102802a8ee7 0xb522bec1b10af9 0x6ac0f642d5835e 0x7ce0d581f283db)) (q (w 0x160231cc5930c71 0x6bc16945818362 0x8ce0d6823285a7 0x8d211bc1ad046d) (w 0x6ac0f84235835a 0xb5e0d782d683e3 0x18ea2d1c58f0b45 0x6bc168463b8b26)))) (q (q (q (w 0x170e2c985c285a3 0x8e231ec5930c79 0x163c2e24239835a 0x17d62c885f48b8b) (w 0x2b523d8c1af13f5 0x138c56147c1835a 0x89e0d282268f97 0xf6a31ac58b0c69)) (q (w 0xea421143db874e 0x10861d484208847 0x8a220fc3a9083d 0x161c2e04229834a) (w 0x18ce2c586328b83 0xae215dc1a70575 0x69c15b42b9834e 0x77e0d181de856f))) (q (q (w 0x12aa257c3ab095d 0xeac25644ab8756 0x8960d28224895b 0x7820f1c1a303c5) (w 0xe9c1ec41e18346 0xf5e1d383d687b3 0x15d22bbc1a90aed 0x6a42bc45758352)) (q (w 0x1f362aa89f88af3 0x2ec2432c55b1745 0x2c3c48649898a9e 0x27d64478b3a933f) (w 0x279a395c3910e55 0xea45da49e7834e 0x8860d2822093f3 0x2e824fdc3911725))))))) (q (q (q (q (q (q (w 0xea45c74a1b8aa2 0x293e2a98bc09467 0x2e9255cc54f17ad 0x154439d4ac38756) (w 0x2b562aa8bc48e77 0x2192587c54f1765 0x19ac0044b178312 0x19b633680088cd7)) (q (w 0x22330c6610011 0x199c00446638cc6 0x7633d801c8013 0x6ea333c6a90375) (w 0x1ab40dd467b8d56 0x1aae35781ba8d53 0x9320ddc6b10375 0x1c141ca424d8d8a))) (q (q (w 0xe5638183948d5b 0xeca357c70d0765 0x1c7c1fb43b38e22 0x1116393844487ef) (w 0x1352358c73709a9 0x1f5c32d44d58e72 0x1ac63e186b08cb7 0xfda347c7b30d1d)) (q (w 0x1ecc26a43f78f66 0x9363ca824c89ab 0x1a42222c7950889 0x1d8434b46918ec2) (w 0x763b0801c8d2f 0x1a4a342c7090d09 0x1c2434c46938e12 0x1b163dd87648d33)))) (q (q (q (w 0x1ad2381c7bb0e2d 0x1eec35e46b58f76 0x1c163de87668d7b 0x19ea330c7bd0cc1) (w 0x1ef4357467b8f7a 0x198e3d586628d5f 0x1c3a354c7ab0d51 0x1e2c38d47098f56)) (q (w 0x263c580088e1b 0xeca355c78b0d55 0x1d5433543b38f16 0x1c3e3aa87128cd7) (w 0x1aea33fc7070cfd 0x1c1c36146bb8e0e 0x1b4e38386d28d87 0x19b2376c7070dd9))) (q (q (w 0x1c1c356466d8e0e 0x6ae0d5800c8d5b 0x320e0c1c10019 0x6b400641b18362) (w 0x6be0d7800c835b 0x320dfc1bf0019 0x2114006470790de 0x1c4e441800c8e23)) (q (w 0x3238bc88b0019 0x223c006471b904a 0x1c9e443800c8e3f 0x73a006c7e10019) (w 0xeb42bb400b8016 0x15d61d68574839f 0x73a2bbc3ad0af1 0x16142ba41cf8b0a))))) (q (q (q (q (w 0x15de2c285768aeb 0x168a2bcc58d0b01 0x164c3e54581840e 0x1cae2af872a8b47) (w 0x2e6239bc38b1535 0x156c34e47398aa6 0x1d562af8bcc8d3b 0x11ca3b0c6490bfd)) (q (w 0x105c3b647658786 0xe2407788948ecf 0x1e2e05786de8edb 0xd9c1b182510469) (w 0x180a3d5c0b30f2b 0x19ac36c47b381ee 0x191451684f08f77 0x1f0e26c8b748f7b))) (q (q (w 0x1f2e30d84db0c41 0x1a8623686a102d1 0x2fb23ebc43108e5 0x1f864538b9b0f06) (w 0x209607280df0cd9 0x284428a484582d6 0xdbc29a810f0cae 0x3de07b85fe90df)) (q (w 0x130a3e8c4970fa1 0x2c5394883816a 0x222e24b861c910f 0x59a0bbc0cd02ed) (w 0x17945ea488f9302 0x3a41904981914e 0x17943d94a11859a 0x28b624b84f08f67)))) (q (q (q (w 0x2a6e2e78039083d 0x40459dc4970a45 0x19525b5c4f116cb 0xf4c2354b75947a) (w 0x12a451943d3809a 0x2e3e51e876e9717 0x29a23dec0db0f79 0x1724328476d8eda)) (q (w 0x2e4e51e85110c1e 0x29ca3b6c76d112d 0x178c2ed4b9981d2 0x2e8e12a85f49743) (w 0x2ec62ed8ba58bc2 0xb9a5d9c0db09e1 0x27b42dd85bd0486 0x1efc2ff86030ca6))) (q (q (w 0xaa44ea4bb58f1a 0x1ef619887bc93ab 0x149255bcab70c89 0x2a545cd4bc18856) (w 0x2a56312857312ea 0x272e27980491395 0x2f162f885ef05cd 0x17fa5e5c13114e5)) (q (w 0x10ac5d84bcd8bca 0x42429a851297ab 0x1e2e05a878a97b7 0x12b201fc101007d) (w 0x228c44343af875e 0x12b639884ac910f 0x16a2398c01707b5 0x1f4a5f0c5b103a2)))))) (q (q (q (q (q (w 0xeec2844be38906 0x18140fd864297d7 0x17943284bf18b7a 0xf0c24b84fc97e7) (w 0x18425fcc94b0a22 0x1cc42324c018aea 0x18b4328473188d2 0x30262bd85da980b)) (q (w 0x190432382e50c69 0x2f8c29888ac8c6b 0x10f421c84649817 0x13cc04d84ae981b) (w 0x49c29244af89de 0x1ac1f583b2981f 0x13bc25784970e66 0x12be45488991142))) (q (q (w 0x29ca608c1270a45 0x304e2918179015e 0x305630182430ca5 0x184416d81bb0be2) (w 0x16ec38787690aea 0x18945c38bf10c82 0x28f450a89651542 0x305e5f68a8d17a2)) (q (w 0x17fc60cc6490c81 0x12bc1e1896a9837 0x22842e38c171152 0x285451388631132) (w 0x90c1ba4c1d914a 0x2e1c3298bb505c6 0x27b41124bb58c4a 0x173c20d823d0376)))) (q (q (q (w 0x180c5da81cf0fc2 0x228460e88a70bca 0x1dfc4c288631132 0x2fb45468bd1147a) (w 0x1afc37e85b30ed2 0x16f42dd87090e1e 0x14ec29b8c1b0b62 0x259444c88a10a7e)) (q (w 0x120c5f68a8d142a 0x306e0c888048837 0x150260ec12b14e5 0x22b22a0c7090ea6) (w 0x302c455889d0836 0x1d4e3b485748837 0x14ac25d8c1d0a45 0x180a60fc53f104e))) (q (q (w 0x1c242f286fd176a 0x120c4ba85bb182e 0x307c45486250c82 0x228429f853b0a6e) (w 0x227c45588631132 0x25944c2841b1816 0x2a345e88a3d142a 0x142220dc8ad17da)) (q (w 0x140c26f870987f6 0x1dea5dac0ed0c3a 0x106c5f1477b8cde 0x19f633e85688837) (w 0xedc0354c0b8caa 0x2fca60bc8a31806 0x306c4134bf38c4a 0x12420684689837))))) (q (q (q (q (w 0x9541da85f4983f 0x15ec60485e100ea 0x16bc1fe85a880eb 0x26ce4d985689843) (w 0xc1a611c2fb0c79 0x4cc41388470a7e 0x67c0234307825a 0x302422484e8984b)) (q (w 0xbbc1694c278af6 0x15aa614c36706ca 0xed45f54c2b830e 0x149405984c497d7) (w 0x30be0588320985b 0x148c30e81011445 0x30ce19389869863 0x1eaa61ac3cf09dd))) (q (q (w 0xda432a47ab816a 0xdec1178364986f 0x30ee2f785fe9873 0x30f615484970c25) (w 0x183a61fc40d0a49 0x10bc2924c418aea 0x3116165831e9887 0x3042623c127104d)) (q (w 0x14ec38a4c11892e 0x15142a183c09893 0x178422a8ba29897 0x26342b54ba38bb6) (w 0x211c4d48178989b 0x304a627c181113a 0x15aa609c1270332 0x2a6629f836f1532)))) (q (q (q (w 0xb52628c1ed0b51 0x314e192832305da 0x307e2928c1f02f5 0x254262ac0eb14e5) (w 0x147a4a8c4dd089e 0x4ac2914c2d985a 0xd9405882d298af 0x35c50d4c5986c2)) (q (w 0x1af41124c5b8316 0x2a8430746bd8cce 0x16c42d34c5d942a 0x2e862068ba098bf) (w 0x30d25c5c49d1715 0x2a1e5438c358946 0x2f9a630c4c10c41 0x2fe2631c4830bca))) (q (q (w 0x59a5fcca571416 0x112c28f4c6581aa 0x1c2c0e74c6788aa 0x31ae22783c098d3) (w 0x15da5e6c4831799 0x220c30d4c6d8e16 0xb2c5fd48838c32 0x31c60b2851298df)) (q (w 0x15dc639c6c50ccd 0x1d96206876498eb 0x31de032819902f5 0x282c27787650a21) (w 0xeec61647659456 0x175263ccbd51746 0x144c066815f0202 0x6043a1874f09e2))))))))) (q (q (q (q (q (q (q (q (w 0x211c6238c4e8bab 0x20145c4818b0322 0x11f43e94c4789d6 0x31ee1f185a6989f) (w 0x1f8c03289a902f9 0x6040c58195108e 0x31fe032817a98fb 0x211c41387e3024e)) (q (w 0x6040c58191032a 0xe459b4c81900a 0x25f42ea8b88966f 0x8ca641c4a30bab) (w 0x31544234c8584aa 0x321e33d86d098ab 0x322635187210841 0x2692645c04102a5))) (q (q (w 0x29ca26dc4e309b6 0x30b6616851f096e 0x323624781930ad5 0x180a63cc42b18f1) (w 0x32462b58c8f96e2 0x324e31582ad0c21 0x140c066816b18a9 0x1a945058511092e)) (q (w 0x31f42b487630eae 0x11e42068049100a 0x106c44d83e31426 0x29cc057850098ab) (w 0x315263ec77107c6 0x325644f8c55989e 0x22a4456862516f9 0x284a64ac8ab192a)))) (q (q (q (w 0x226c64a842b189e 0x2c645394c978836 0x176c2f082550466 0x325464b857f0856) (w 0x2e2264ac41b1136 0x312c4238827030e 0x123c3f18c2d00ca 0x226c23b88a30fa6)) (q (w 0x2cc53947d38836 0x30b621589a50a4a 0x10ac23983df0fa5 0x226c4548c83113e) (w 0x1f4e627889d0836 0x15fc6418c79113d 0x226c64a889d0fa6 0x2eba3e9c8a90836))) (q (q (w 0x29cc0f684b101da 0x284c20384250782 0x313e10388a318fa 0x147a63ec6250ca9) (w 0x101c3a34c8388de 0x325e2018746992b 0x26143df8bf31159 0x25bc2b44c99914e)) (q (w 0x1f4c64c88aa92df 0x125c28147d39152 0x11cc20685111352 0x326635787189353) (w 0x1d9264dc0e702d5 0x320444f47658946 0xf745fb806a9903 0x1f4428849a99352))))) (q (q (q (q (w 0x1e9c31947d19736 0x5c1ec4bf78e1e 0x11262248b52993b 0x227a64fc47d0ac9) (w 0x1752623cc55188e 0x305e44e8c17092e 0x19427980e5108d 0x11cc23b866d0786)) (q (w 0x1c543e8840d083a 0x122424586230fc6 0x1594328847d091e 0x1efc3a1874f0efe) (w 0x2f4424c84a50eae 0x17942ea898512fa 0x22644508c17114e 0x106c44d88ad10c6))) (q (q (w 0x10ac03a47d1913a 0x73c54d87e080eb 0x18b435186c50e42 0x159432884890916) (w 0x2f443ab87bf0efe 0x1d445385e5130a 0x165462387d1113e 0x106c44d88991142)) (q (w 0x1f4c45588ad0c12 0x90c0fd829680eb 0x229c4c085e50c02 0x122c38a89a90da6) (w 0x191c23e848f0912 0x1e343d6874f0aca 0x26144be862d0eae 0x22644508ab916fa)))) (q (q (q (w 0x22942d9841b1136 0xedc60e854c8da7 0x1ac4d28529076a 0x2df2035c4bb0856) (w 0x1ac2be86190c46 0x226c369889f0976 0x1f4c45588ad0836 0x90c300406b80ea)) (q (w 0x7e45e281bb0cae 0x1224245859b0e1e 0x18642b286470ae2 0x1e343d687bf169e) (w 0x1264311862f0eae 0x2df44c28a15092e 0x218c44c88a10baa 0x12ba24cc8a50b66))) (q (q (w 0x11f424484730786 0x18b43ab87430aca 0x10ac5be898512fa 0x182420d889b113e) (w 0x90c0fd866e895f 0x122c38a86010c8e 0x18b43c687ad0912 0x26144c08be70c5e)) (q (w 0x12bc45385e516fa 0x16cc035889d0932 0x22844568075114a 0x22ac3e988631132) (w 0x1d62d885ac80d7 0x187424cc0b10a45 0x12fc07684fe895f 0x130409a85288bab)))))) (q (q (q (q (q (w 0x1c86213895e8da7 0x11ca3e8c623186d 0x12fc27f47d3884e 0x26061da8bd892bf) (w 0xb424d4c4311425 0x66c4134a9b85de 0x2f66311861c96fb 0x29ca60bc2cf06cd)) (q (w 0x1f4430e4c1d939e 0x1c3c3d347d186c6 0x30de5b8856c8f4f 0x313c23e8c478bfe) (w 0xf8c63d85af0b62 0x173c5dc8b36989f 0x2fb43f0877f151a 0x2264450857317a2))) (q (q (w 0x1f8645385e50836 0x289c2798c9d1305 0xcc0b44b37942a 0x315611181150ba2) (w 0x1a8c3818825166d 0x14ec29b848b0e2a 0x190423e8970904b 0x227c2958c2c92e3)) (q (w 0x106c44d806b0a62 0x179462788a4966f 0x2cdc45385790fc2 0x14ec29b841b1136) (w 0x22a40358531113e 0xc1c59d4b37915a 0x1c0c1ec889709de 0x2094351800118aa)))) (q (q (q (w 0x2264450856d0916 0x14ec29b852b10c6 0x106c0358531113e 0x19d44c287570bca) (w 0x2f443bf897d0e86 0x227461688a70fc2 0x14ac20d889b166e 0x14c444f853b0a6e)) (q (w 0xc1e45688a900d6 0x1c0e4c2875716dd 0x1940cc817709e1 0x1c0c4be87e30e86) (w 0x227c093841b1136 0x148c24b8b37113a 0x211c44f852b024e 0x14c429f8827060e))) (q (q (w 0x315a0bbc8ad00d6 0x5dc53981998982 0x14c444f853f104e 0x5de035852b115a) (w 0xc1e2008a910a11 0xf8c28080af0ee1 0x2cc0558bae8fc3 0x2a4664a85a6904b)) (q (w 0x1e8a061c0c30ad9 0x7c07c4b378e86 0x313e5b886049677 0x320262ac48f16de) (w 0x106c44d88ad0a62 0x13c2035c06b02ee 0x128c27741778946 0x32062d986048837))))) (q (q (q (q (w 0x5e264ac9e306c5 0x128c3de4c9d81d2 0x6dc1a94ca18c4a 0x27ee06a89fa836f) (w 0xc4a651c72f0f09 0x14fc5b44ca58dba 0x329e5f2860496d3 0x323e2478c8f16dd)) (q (w 0x302a654c53f1815 0xada655c53f0326 0x183c30884a10606 0x199c3b586d50aea) (w 0x2ada15bcbc50cde 0x17ec2b244a18c4a 0x32b6032817c8dab 0x10562e784150449))) (q (q (w 0x4b42918c3d06c5 0x32be64e8a72987b 0x32c6317862d1789 0xada659c44d0089) (w 0xdc41b785bd0b76 0x1914320897506e6 0x189432a8bf30ca2 0x1d6451e8757154e)) (q (w 0x300215bc75b12ca 0x1a8c5e286c505b6 0x14dc29d85bb0bca 0x191432089750ca6) (w 0x1d5c55386250caa 0x1d6c4b28759147a 0x16f419a86469803 0x122c2dd8604996b)))) (q (q (q (w 0x32e60878512996f 0x17d265dc57b0e8d 0x6aa65ec63d0392 0x16b445e4cbf815e) (w 0x2a3430285b10b66 0x1544461856d0eba 0x2b0c2784cc1916a 0x14a445b840f0832)) (q (w 0x11a41e283d1081a 0x1d5c52b8a2b08d6 0x330e45c88670ada 0x21a25cbcb970c41) (w 0x177c45f4cc58246 0x22da663c5e30bca 0x18744604cc98a46 0x32c2666c6231997))) (q (q (w 0x1b4c45b4ccf878a 0x18b43128a331182 0x103404888b910ce 0x14dc2fc865099a3) (w 0x104401686af0102 0xf4466886610c82 0x25942358469078a 0x1d6c3428a57147a)) (q (w 0x2dbc3b187570eb2 0x154445c88671162 0x201a016c0910906 0xe5401686af832a) (w 0x574039806f04c6 0x116c46188c50092 0x644414402d8682 0x2b440385971986))))))) (q (q (q (q (q (q (w 0x6740bc80cd015e 0x124097802d0fca 0xb643484830aa2 0x2bc40381951985) (w 0xe562a88179019a 0x2c3c65584a31999 0x22dc29f836f0326 0x4c405880b31052)) (q (w 0x330e2a881010246 0x32ac2358cb5199d 0xdbc54c8a5712ca 0x20a440387570eb6) (w 0xe540c0819b16de 0x21a403187e51986 0xb4457838b112a 0x12445c88671162))) (q (q (w 0x120c2a888c3118a 0x1d5c4eb8806805b 0xe560168551130a 0x14ac2988c1f116d) (w 0x33145f68be30e5a 0xb42418551118a 0xe561ca87e5033a 0xe54414853f17c5)) (q (w 0xb60168551118a 0xe2c46089d1115d 0x1d5c29f8985056e 0x66c1ce8b6f1052) (w 0x22e443388b10302 0x26b42a888c3118a 0x22cc03287e510d2 0x7441384395805a)))) (q (q (q (w 0xf0c51b82131982 0x323c50d8763198e 0x334403819513ae 0x123c2a884eb118a) (w 0x330c4574a998522 0xd9c4574c1f825e 0x2614138838b0426 0x1d8c3ab81d1146e)) (q (w 0x11c40ca89d71982 0x5e40568a99100e 0x123c1488395183e 0x26b403288690fca) (w 0x2314024802d1166 0x1352016c55109d6 0x27e464480030c52 0x323c30285e507ea))) (q (q (w 0x11f404080830876 0x144420680371426 0x1d6c3428a0b151a 0x15a43b187570eba) (w 0x230445b8531161e 0x2ebc24b84bf097a 0x24445c88671162 0x16cc461400388b6)) (q (w 0x2dbc3ae8a8d0c0a 0x1bc00188bd091e 0x3ac148826300e6 0xe024802d116a) (w 0x64c0bc81231051 0x11c429440818302 0x4c4138c4bd0a06 0x204001854f116e))))) (q (q (q (q (w 0x3ac131807300de 0x2e22001c02d116a 0x20a4457853f0716 0x6740bc8123025e) (w 0x120c52d8564872b 0x20a4281853f0786 0x6040bc81230166 0x1944598adb072a)) (q (w 0x3ac02480030fca 0x6ea001c02d116a 0xc462439585c6 0xf0c52e400390d2) (w 0x20a445b85030a66 0x12409181310166 0x2044d684850aa6 0x1f9401688b501d6))) (q (q (w 0xc44a886900c6 0x140c1e1898a8877 0x8c41b344d58aa6 0x43c45f88af14b7) (w 0x282c2348513082e 0x14cc2b5875714ae 0x66c4144a5d8aa6 0x2d425e88b714ba)) (q (w 0x121404084d5092e 0x1244d680630fca 0x21a4075843b02f2 0xb445a8003112a) (w 0x20a409388b68007 0x2060d68284805b 0x21a221dc2a1050d 0xdbc32b44d58156)))) (q (q (q (w 0x297628e847a935b 0xc3f284d517d1 0x14fc298802c9533 0x16ec2de8bc4805b) (w 0x307e098886897d3 0x28416f860d13cd 0xdbc1aa81490caa 0x22bc097886885bf)) (q (w 0x2254142821305be 0xa2c1488293052a 0x19dc34c80031172 0x144c3ac8a3d0ec6) (w 0x282c0808c1f116e 0x2a64247856b0eae 0x2fa216fc8c5005a 0x30241b888c1093a))) (q (q (w 0x16cc65888bd0caa 0x180c30285e30b76 0x22fc45c88671162 0xb7c30285bd169a) (w 0x28f43ae8a8d1186 0x144c28a840d0eb2 0x282c0808c1f116e 0x2a64247856b0eae)) (q (w 0x20a2016c8c5005a 0x22da016c02d198a 0x1abc016854f183e 0x1894665402d9532) (w 0x22bc1b78cab0c46 0xe7405780ad06c6 0x6743f288c3118a 0x5fc0bd819b1052)))))) (q (q (q (q (q (w 0xb7e4348003005a 0x154445a80eb10d1 0xc016817f05be 0x44408a866c805b) (w 0x44c08b866a85bf 0x1abe213896086ab 0xd9a4f3c1330a51 0x21a254cc36505de)) (q (w 0xd9260fc8bb0016 0x135c2574cc1825a 0xeec3eb84dd09be 0x2c3a3ebc509095f) (w 0x62c4034cc38a66 0x317e2b88c5e998b 0x331e26f84d70c31 0xd92665c0d7100d))) (q (q (w 0x15ec6634ccd8462 0x2c9c0f88288999f 0x334e016884899a3 0xa2266ac03313f1) (w 0x147a3e0c2870f82 0x28a266bc5250166 0x79c2d44a2981ae 0x336e4b2864099b3)) (q (w 0x2aca66ec06908f1 0x12c5614cdf9456 0x15a4506851099c3 0x338e1628360941b) (w 0x17842ee844b0859 0x339e52c846899cb 0x141628283b70a0d 0x1d6a283c7a70c69)))) (q (q (q (w 0x9c0ca856d07ee 0xfde1678362804f 0x18d632389910b39 0x23c108840b1759) (w 0x30242bd8ba48f4f 0x21a44f18c609323 0x2eb60f38282974b 0x31861bd8379183d)) (q (w 0x33a61b280b106c1 0xd841b48bf11801 0x230431286110552 0x219c45885710af6) (w 0x25943ab8aa71172 0x2fc650187970eb6 0x5a2675cab91189 0xf02676c1090ab6))) (q (q (w 0x1f0458f4cef87be 0x11c457981d103b2 0x4dc05585030786 0x14745818a75027a) (w 0x2c14591857313be 0x2a02579c2b30682 0xcc457988210256 0x15544ef8b1110be)) (q (w 0x212c5908a8095e7 0x277c28e851b15e6 0x2c45404af38aaa 0x15f4579885d0c42) (w 0x277c28e8b050b2a 0x20945404af38aaa 0x29d4579885919e3 0x29d2579c5551606))))) (q (q (q (q (w 0x2082678cb0319e2 0x27c46414cf38326 0x2ac54049f18a06 0x27c467ac5291907) (w 0x2c0c4ef83c10962 0x148a67bca7f14ea 0x11bc27e89511906 0x12c458189f119ee)) (q (w 0x277c53a8a7f0782 0x124658184910926 0x29d427f8cf513bd 0x15cc56489928963) (w 0x2924258499390be 0x12c653f89df0782 0x2c924f8c51f13bd 0x212c3108a7d06de))) (q (q (w 0x4044ef81350162 0x2bbc5a14a498b8e 0x2a02592c36f0e6e 0x171c2f2857d1492) (w 0x188c33c4a4994ee 0x212c30e836f06a6 0x84c0d681350162 0x2c8c5d185df0afe)) (q (w 0x208429481011492 0x27c42958c4b08aa 0x21842588961163e 0x284c4ef8a7f0cb2) (w 0x2d5c53a8b030922 0x12c62488b0314ea 0x188c37787bf0df1 0x15fc109861d06a6)))) (q (q (q (w 0x12f425846798bbe 0x12c65408a7513be 0x148a37cc1d10b5d 0x18f24b0c3c109ba) (w 0x15e40f6861d038a 0x2ba2524c5a70b5a 0x28845804b1f8f5a 0x29d40768a809443)) (q (w 0x140c5798b1516af 0x264c42e4af394ea 0x12f405886211327 0x320c5bb89929907) (w 0x29dc2be8a810782 0x29fc1e183e307ba 0x2c0c4ef842514ea 0x264e2588b051646))) (q (q (w 0x217c54a862110b9 0x33d625e8503015a 0x2a0267bcb4f0b35 0x29d42ca857d19ea) (w 0x2c1459189df081a 0x33d64c988610962 0x12bc3eb84071491 0x2d5c0568a910af2)) (q (w 0x19c25e87e10a06 0x29d453f84791502 0x29da257c9df1606 0x2c144c984af19ea) (w 0x2af2248c4910962 0xd8c42544af891e 0x2c5419884ae8963 0x218424887dd16ae)))))))) (q (q (q (q (q (q (q (w 0x2c4442f85031646 0x29445a144af94ea 0x212c1b787d7891e 0x14ac5918861026a) (w 0xf7462588210326 0x277c53a8b03095e 0x14a424887dd14fe 0x264e54089df13e2)) (q (w 0x12c24f8c44f0929 0x1794338836906de 0x13fc53e80ad10c2 0x312c26e87c31042) (w 0x15f4591852b0a36 0x10941e0840d0b2a 0x264c5408a7f07ba 0x2c0c53a84af13be))) (q (q (w 0x12c464185228963 0xf0c2ca857d1646 0x29d425789df1502 0x12c61598610895f) (w 0x16cc3078ab10bfd 0x1f5a338c85f1592 0x179433849938a7e 0x12ec42e8a7d091e)) (q (w 0x29d459184af092e 0x218424887dd13be 0x12be25e8a808923 0x13f2338c9df14ea) (w 0x29264d28b7912a2 0xf0463386790bb5 0x13fc42584dd06de 0x2a0405581350162)))) (q (q (q (w 0x29241ee8c4b1042 0x19c44d285290202 0x19644308491160a 0x277c5818a7514fe) (w 0x1aa439144918b2a 0x2c142bc8a908ce3 0x124442c83e314fe 0x277c53a84bb1606)) (q (w 0x13f465f85008cf3 0x1ee41988ca489fb 0x3345ab8641162a 0x2ebc42f8ac91622) (w 0x16c40e884fd0cf2 0x21742bc85a70b5e 0x124442c83e30cb2 0x19e65818b0514ea))) (q (q (w 0x187450f8623163d 0x2a040e880ad0626 0xf0419884070b5a 0x217c58884dd162a) (w 0x2bcc29180cd16ae 0x19e425d8947175e 0x277c53f8659084a 0x2c0c248885907c6)) (q (w 0x12f4290467994ea 0x29fc27e89511502 0x29d41f18a1313be 0x216433c8cf11606) (w 0x12bc52447b98922 0x29fc3dc85af0af2 0x33c45a58b0307c6 0x277c33c849110b2))))) (q (q (q (q (w 0x744569449194ea 0x12be2d385af0b62 0x6ba248c5550921 0x28dc1394679815a) (w 0x9d24a3c2130f73 0x270a367c6590d9e 0x25824e1cb4d043e 0x13fc1fd89df96b2)) (q (w 0x3ac5ad4a1f8a06 0x29461d182869493 0x31aa53ac3a30509 0x29de294852509b2) (w 0x70c11b4a7d87f2 0x1f0466881f114ff 0x2af60cd854c9503 0x188430c82f305a1))) (q (q (w 0x2a8e551847895a7 0x2fc23c4af38db6 0x2c162f686529607 0x2b7c2488a491651) (w 0x2c56075807c9623 0x2bdc56f84911652 0x2c8e25d8620963f 0x12ec30c82f30c41)) (q (w 0x2d6e11f8ac496af 0x12ec5ab82d10c41 0x31ae5288b1e98cf 0x15ba641c3a3163d) (w 0x1bdc5018ca5891e 0x320c1418213069e 0x66c417836f0a7e 0x31ac03187eb15ba)))) (q (q (q (w 0x154c24886590566 0x2b6656c8b1f0302 0x287a4b0c3fb12c1 0x31ae0758add897a) (w 0x2b64464813310e6 0x154c47788f50922 0x10ba56ccadf0aa2 0x4cc5ac89e3172e)) (q (w 0x140c4b084fe972f 0x23d45ac8b2901d6 0x23bc56f8ad90976 0x258624885510aa6) (w 0x2b7c24881311651 0x124463581aa95b3 0x15442a988ef11ea 0x258656c896115be))) (q (q (w 0x2912635c5a50af9 0x2b7c47a8ad915ba 0x12444b08adb01de 0x25862a8855311de) (w 0x1a2a56cc1eb0645 0x154456dc0ef01d2 0x25840348add82fe 0x123c5004c838922)) (q (w 0x243c29f890d0c4a 0x66c0ce88310fda 0x22d40bd81811216 0x2584034880f1906) (w 0x2af2641c5510922 0x18742918b5909c6 0x1a2c05680af1906 0x1a40bd817f0aa2)))))) (q (q (q (q (q (w 0xa2255ec49112c2 0x29245acc1ad0356 0x12444b08069157a 0x2af40988b58957b) (w 0x2af6248896100d2 0x25840348a7502f9 0x27f41904a758922 0xcc455a8ae29907)) (q (w 0x188440889f51232 0x320c45b8a810bb2 0x23340808a750426 0x209459980b1148e) (w 0x1a40bf887b0166 0x2af4480849112c2 0x27d255ac5510a9e 0x178c54685ff0b66))) (q (q (w 0x15fc57185db0dea 0x291c46681011232 0x137c31e4ae388fa 0x7c40e28ae30c3a) (w 0x291c03488b71502 0x2c436d83e316aa 0x84c641887b0166 0x2cc27f8a5114ea)) (q (w 0x5fc0be887b0162 0x1b6c4f2890100d2 0x2af42a88491156a 0x21ea4b0c9610a9e) (w 0x24044b089e581d6 0x12442a8854f157a 0x5e4412889292c3 0x276456f849113ca)))) (q (q (q (w 0x16bc10381ec94a3 0x1b844494a758b4e 0x258424880ef02f2 0x246a370ca5113b2) (w 0x123c14886cf0b66 0x1943f7889f03b2 0x258456f84910092 0x1b8445b8a511666)) (q (w 0x246c1988a208d9f 0x3344088a218cb2 0x22dc0ec86cf02fa 0x227c5288b330dc2) (w 0x1b3e2a789610922 0x176a370c9cd01e9 0x5e24e6c5e1190a 0x101c2d64a5181d6))) (q (q (w 0x2ba44d1830e9503 0x27fc38f86250662 0x123c3f64ab58cb2 0x243429586251402) (w 0x3ac05789db121e 0x2ad4159886c957b 0x15443048abd1852 0x1c5a55ec02d019a)) (q (w 0x320e0d88ae398ce 0x188c5004c85828e 0x242c295848f0c3a 0x2bc4ed87ed121a) (w 0x15441b38c8501d6 0x1940ba8abd005a 0x2af624886cf163e 0x19400681ad032a))))) (q (q (q (q (w 0x33c62488b1f0cf2 0x10ac55e87950471 0x2bc3f68529032a 0x15444b08cf101d6) (w 0x1b3c0ba867900ca 0x200a11cc491163e 0x33c64078abd81d6 0x5d40778c9d028d)) (q (w 0xf8c2d74cf58922 0x33c467a823899f3 0x1b3a11cc4910aa2 0x1f611c849100fa) (w 0xa9c67ac33f0749 0x29140998127070e 0x6f40df81c102f2 0x2c7c032823900fa))) (q (q (w 0x1f636789610922 0x124211cc3c30b3d 0x11da1c3c07d02fa 0x2ad253ec47b14fa) (w 0x21b463387170566 0x6c4434817b0266 0x2c7e1b789fe956b 0x154467880cd1569)) (q (w 0x12441c3814701de 0x5ea1c3c07d0d9e 0x124403e83870262 0xf8c53a407d8d9e) (w 0x1c9c21585e0870f 0x26642cf85730d9f 0x196458f83510dea 0x2ad60ec82b30362)))) (q (q (q (w 0x1c4a52eca5d0a05 0x29741e183e3156a 0x29144348c670e2e 0x1c6c0d8886d035a) (w 0x4cc09381311796 0xb541904a5d8202 0x314c0f781c50406 0x2c7e1d08322956b)) (q (w 0x1f40b78a5d1125 0x19525e5c49112c2 0x15c4311859f171e 0xb9a629c6210c3a) (w 0x10fc12583f103fe 0x195432b82eb09a6 0x5240a5856f061a 0x280c50287bf0b3a))) (q (q (w 0x1bcc37789990d2e 0xacc1a886f50dee 0x14fc1b78c531232 0x4040c08659143a) (w 0x238443c891100fa 0x25842a7889f03b2 0xf0c2a78833116e 0x2cc59986df0a06)) (q (w 0x209459881230162 0x5bc4b08a5d1796 0x15ba0a5c07d0922 0x177a125cb4d16e2) (w 0xcc457e42e78bc6 0x20440ec8a20887f 0x3342a78961113e 0x1a5e248814b02fe))))))) (q (q (q (q (q (q (w 0x1bbe1d38c9907ad 0x11ec23b83dd13e1 0x1bce075871e87bb 0x1bd6248814b02fe) (w 0x321eec3dd0a49 0x29cc40187270b96 0x25840ce83dd0856 0x5fc07580cd00fa)) (q (w 0x1bd434b84910296 0x12440a589e9005a 0x172e3ce861287bb 0x1fba34bca3704dd) (w 0x153c40846f58a9e 0x28762a7889e93e3 0x2482510c2b30619 0x29762c6858f18f6))) (q (q (w 0xf8c598c1b114e9 0x29244b089e90e26 0x52e0a5849107ba 0x52c24880eb1125) (w 0x2dc62a788b693d3 0x2eba50ec9611439 0x2d4423c89e9017e 0x29740a58b3307c6)) (q (w 0x2c0c5d740bf87ba 0x26ba0a5c3e316a2 0x24621eec4d709ee 0x161456244f78a9e) (w 0x153c48d49af875a 0x2b161f185ac93d3 0x1402581c55311e9 0x15d25e5c40707fa)))) (q (q (q (w 0x2fc5884c5383b2 0x174c54f8614817f 0x1b243bf879d153f 0x1492572c57315ca) (w 0x12f45944b119746 0x12440b98b491653 0x319e56f80bf00fa 0x2b9264cc25d0be9)) (q (w 0x18943214ae5843e 0x13fc1f089de99e3 0xf8428049df8a06 0x2f2e5e5850899f7) (w 0x5c45818b2913bd 0x2fc0b98c6715be 0x15e256fc07d0922 0xacc5724b03897e))) (q (q (w 0x1c4c4368c850d9e 0x2cf4434838706ce 0x29140d781b1035a 0x5c4024896104e2) (w 0x2fc56f807d02e6 0xa4450e46cf8922 0x16cc198864695cb 0x1b2c4b289f113d2)) (q (w 0x19437a8ae504ea 0x28740ec849115be 0x1b3c05f80490cb2 0x140c23889cc8d97) (w 0xb2416680b50afe 0x2ccc36580030dbe 0x2b7c03e817312c2 0x2fc36788930922))))) (q (q (q (q (w 0x16b426b8bca93d3 0x27a41f18baf0fc2 0x2b7c03e849102e6 0x27a636780bf1126) (w 0xf8c5d78b030b5d 0x1b2c58f800293e3 0x224c4f489f11666 0x2b7c03e81730d9e)) (q (w 0x1bd2001c491017e 0x124405f806515ca 0xe741b146cb95be 0x18541598b2f0d9f) (w 0x25841808a750ae2 0x2d424b83e302e2 0x6ac5d784bf09ee 0x1f4248817315be))) (q (q (w 0x1b2c13a86c90f3a 0x196450e800303a2 0xc82364c0bf0092 0x1b245b886cb8742) (w 0xc0d58baf016a 0x2fc56f807d02e6 0x273459a46c98922 0x2ccc0e8859f0ae6)) (q (w 0xb3427b857f0592 0x2d428184710786 0x258436481f30dbe 0x12440b980030356) (w 0x7ce05f8adf00fa 0x1ddc51b8ae504e9 0x196450e86f503e6 0xc0e880650092)))) (q (q (q (w 0x9c424880bf15be 0x5cc56f80030356 0x1f424880bf02e2 0xc4b08a168007) (w 0x177c4a38762817f 0x255424a84510ade 0x91c4848af908ee 0x66c418836f0a7e)) (q (w 0x1f40c084910cb2 0x1cc2a8800315ee 0x7ce24780bf0522 0x91e09880af02fd) (w 0xc52181f3121d 0x19e41b341f38aa2 0x28dc139821308a3 0x10ac4848b4d0f32))) (q (q (w 0x14a4123868a89ef 0x2fc57b865909ee 0x2764248813302fe 0x15440f98003121e) (w 0x7ce24780bf0522 0x13de29480b50d95 0x87c19282c91195 0x15be13a827303a2)) (q (w 0x1b1c3c68b4d121d 0x10ac484856f0d8f 0x5c4148865909ee 0xa4436344f782e6) (w 0x15be2a88909091e 0x15e429484710b5d 0x241c1b38c17016a 0x9cc0e881d90426)))))) (q (q (q (q (q (w 0x154432c856f04ea 0x2d4367456f8522 0x5c42b78af90a52 0x7cc0a384f7116a) (w 0x2bdc4ec80bf091e 0xc2a8849100fa 0x180c10982e68adf 0x1e8451b8a8d04e6)) (q (w 0x242c15986150f4a 0x14a42b884970982 0x258432c8af9139a 0xc52180bf13b2) (w 0x87c363827285cf 0x15bc52182e71212 0x5c40a384f7116a 0x1964148848f03e6))) (q (q (w 0x276457b807d0922 0x51e2a880bf0006 0x1fb20f9caf914f9 0x12440a382e7833a) (w 0x51e2a8800300fa 0x2b72173c29105cd 0x13de24881470092 0x243a2b7c24701e9)) (q (w 0x1b1e2a8852b0496 0x13dc363856f0a45 0x123c17389d90302 0x154403e819d0fda) (w 0x1240bf80bf0006 0x242203ec491028e 0x276457b807d03e6 0x1240018551120a)))) (q (q (q (w 0x4c4345407d828e 0x12442a889d900fa 0x84c58940038006 0x2fe33c831e80fb) (w 0x2b0432941478646 0xb9e26c84c483e7 0x9ba248c0af0c39 0xdac1a744f783a2)) (q (w 0x2a022b7c3890556 0x179432946c787be 0x42c05c81488d93 0x1b3e2b986108d97) (w 0x112e2ee844b0bc1 0x1bd6029805d0fb9 0x1bd4427804f0fd5 0x1dde1e7846a8deb))) (q (q (w 0x311a3ccc4830fd5 0xe3c42447a18906 0x1744c147a58726 0x120c673856c9127) (w 0x258607384f0928f 0x1aa4ecc17b10a1 0x14fc2b449e9965a 0x285e241846893e3)) (q (w 0x112c2ee8c9906c9 0x290e595865a943b 0x19642998c070a29 0x89433586c09503) (w 0x2b0615087f6844b 0x21b256ec13306cd 0x22da56fc8690712 0x2122572c8cd0712))))) (q (q (w 0xe3c3e74a07940e 0x2bde0d582828f9f 0x128c5874af9835a 0xe441c688ae9607) (w 0x2c7e005886c9627 0x281a3a4c7a50e91 0x33a457b4b139626 0x2be60058af89653)) (w 0x2be4595c22b1651 0x26c42344b2d90ae 0x26c62438417169a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95),(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(14,129659876868988179732037639),(16,1035891143395270680),(17,101715497140374),(19,31435539658194322999943185),(22,12215115830),(31,103366642786331),(53,95663820357678),(58,127006881923177),(60,1094504467595583658),(62,11142603614676092059695),(64,96768768491662),(95,101167352037527),(96,3481903),(97,4464634540575400001568),(123,486445940669546558),(159,3468402267056396288026),(162,98967925784622),(163,12349530278),(165,8523422700980246069390),(187,12618090912057635037206),(204,1094495670428213395),(213,1368210),(214,1400978),(215,1466514),(216,1859730),(219,12802319643320634392602),(220,3416379),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(231,194621209362531),(239,10846928735012546469894),(240,10847144907794660253702),(241,10847144912192706764806),(246,100067236446375),(247,126455515512999),(248,126456052383911),(249,1697925786780926012),(258,13423141001),(272,2170465435547780508135207559380998),(274,1338782648789837784812605715595270),(275,10994736874783114616842),(276,10994736881380184383498),(281,102266259734699),(282,128654538801323),(283,128655344107691),(284,1612398074918617126),(291,986404327542382734),(293,4612167954170420527136),(294,128452353101016640017219596),(299,103915594293390),(312,66196621656182437750923407),(347,58654720914826119164822609251382083613),(348,11289920813158069854226),(349,11289920815357093109778),(360,837769598330101906),(361,1089971177462849682),(362,1089973376486105234),(363,1089973376620322962),(367,123615100291544634567647238),(371,1089992620221554834),(387,14564335760),(419,8560329705974331457736),(426,122407096840658888262115334),(427,3468267141473241481242),(451,8523413693780991590574),(458,122105197404643204859756578),(471,12470512451469747757074),(472,1044962122311065775),(473,14794739153262386675778),(489,100949106390483070995275783),(490,3468267142023601340442),(491,12027664488512367419398),(492,12027736546106405347334),(493,12027736550504451858438),(494,8412692696942356586638),(499,8486475169637500305608),(507,1094478076094660755),(522,60153611234756722313909093321161424940),(525,12618090912057635037254),(527,12175256455500821782538),(528,12175328513094859710474),(529,12175328519691929477130),(541,96218408689806),(543,36573806486983121138032657),(545,119861130018911),(546,128452353245149422426865676),(548,1026942225639629000),(549,129207784546474),(552,102815746965655),(584,1099011911687790739),(588,990912328639078547),(592,4612231017210392838200),(597,12470404365078758055954),(598,2312442308819152052944432278290450),(599,571996609764109536384279568406),(600,13651113095330338922551),(618,100065961238582),(621,1103511116020621519),(628,8707921672962785788108),(630,108207347141476079723135022),(635,11142585555746422120490),(638,118761685827751),(642,1777878),(643,62476231120297846563905718228315865154),(672,2515266406971510306941989988876316),(676,14832844956),(677,102816283861146),(695,11585118260682304167978),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,15705358563),(703,16242229475),(704,15637995687),(715,102816283877533),(721,16443482301),(736,13282196222757367775272),(737,16443408569),(738,15638003880),(741,1878064824006098994),(746,1094493471136735379),(761,13429788191944845393964),(762,15906472108),(793,13724918087124272185396),(794,4464580496828504932390),(796,16443654356),(797,16443654324),(798,16443408564),(813,28991799358),(814,14351864145614343323654),(815,231455318769767),(816,14499438098204019736582),(817,14647012050793696149510),(818,963869287847886934),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,12212194965348715659298),(825,1914089222441615402),(826,3514655),(827,3547451),(828,1466519),(829,14499591230488700059682),(830,209463274078240),(831,3350797),(834,3547409),(836,932341340871843994),(837,14362493014),(839,3449113),(840,3514649),(841,3547417),(843,15975159617400802197542),(844,3547421),(845,3383583),(846,27808651491856696322809878),(848,1906742119637174596216205915406350),(849,14315123807345938333762),(850,3547423),(852,14647165183078376472610),(853,14794739135668052885538),(854,15089720410960399024158),(855,1058459725644292241),(856,15385107025613780828180),(857,16309330098),(858,3186983),(861,3350823),(862,2028384577127457100133599765872650),(865,3350827),(866,3187043),(867,1040450824827379878),(868,1711436585663029308),(869,703177750965524787600633831443),(870,20334755902),(871,13651113095330943262770),(873,1094495119531794579),(874,1585326998527115313),(877,932356186829086879),(878,3547447),(879,1035928531555958934),(880,7896026206651471290510),(882,3468267139824309649430),(886,3350841),(887,247614002861602096447494873094),(888,3468267142023601274906),(889,118208171532408),(890,927828394320977935),(892,127008761233447),(897,51681207517201),(898,3219811),(899,1196099),(900,14564360391),(901,13097638698481107927106),(902,3285319),(903,14942313105852063088706),(904,10604396574),(905,15436234854),(906,15052993570294320398402),(907,16241541234),(909,10470178844),(911,1196152),(912,1058459725644046478),(915,15704670314),(916,806232304901111955),(917,10551929453568162258970),(918,3481935),(919,3514703),(920,6775131975356348764950071230414920),(923,94905289007684416478355482),(924,50582837084174),(925,414378999843176470),(926,113813011087441),(927,8523413693231168815209),(929,3514711),(931,1040456873416392902),(932,100067236364351),(935,3514715),(937,222108463186019),(938,47833453879327),(943,12987070842173691510864),(944,13577366652532061610064),(946,1022601344229814079939884572759),(947,826976288808761382545797021775),(950,7932937716893443678254),(952,1040450275608510671),(953,1612380482799722594),(955,100949106390486919353589774),(957,13318999609771288756258),(958,1860046026913366058),(959,3416427),(961,3481963),(965,1035943925054292115),(969,1612355193965133894),(970,1053945129088696474),(972,113259362000912),(973,3121523),(974,3416435),(975,3039595),(976,486445940669538336),(978,100066161844271),(979,8597119583838905966732),(981,1053958323832209555),(984,837771247731761298),(985,4612167955269932269616),(988,15975159617400802197518),(989,11326598117525976858630),(990,36574286111353832382849049),(992,1053944579131490446),(993,133605831188693),(997,133605831123122),(998,1288059732078305294),(999,102266258841655),(1000,940907879848905379600898433116),(1001,1058460275534569670),(1002,28413151322184754028347406),(1003,4612167954169078218769),(1008,1040450275608486035),(1025,1196056),(1042,1040449725315375251),(1058,556749474090266561228193417926154848944138),(1074,10551947470165694996502),(1076,12215009334),(1078,12483444794),(1079,37782916783065480691146781),(1081,13825622094),(1083,98967590600828),(1085,14630928474),(1087,1876114),(1089,9003105606939157643476),(1091,810743601982406702),(1093,134156727500883),(1095,3468267126628559306774),(1097,28412671625756449282711574),(1187,423381800648441870),(1188,1504246261309063238),(1189,183623744045126),(1190,196819561537603),(1191,196819561537571),(1192,125359158403281),(1193,113813010628689),(1194,113813011112078),(1195,91276186993368266130579473),(1196,3383655),(1197,11474154062865580212238),(1198,846779546229465235),(1199,1094493471136465043),(1200,12617996332616565317663),(1201,103366643826715),(1202,3449209),(1203,3088753),(1204,14564360401),(1205,1094503917638443206),(1206,188572553150496),(1207,207264250822688),(1208,7711284022144158908448),(1209,4464634535076902141984),(1210,206716307144807),(1211,8486484160886587252763),(1212,2892063),(1213,106691171848117653227094030),(1214,28723363902),(1215,23287545918),(1216,8671005660219488985293),(1217,3468267126628559273998),(1218,27716730942),(1219,544999332894982200),(1220,1558314196654440474),(1221,3468348217262992523278),(1222,23690199102),(1223,51682415722528),(1224,1094503917571113162),(1225,4612167936575013101585),(1226,126453501706321),(1227,86871082934302),(1228,3481959),(1229,1914086473058533414),(1230,2028448957264014187361744988487686),(1231,117653516001335),(1232,544999333499224126),(1233,3088695),(1234,1058466873409683663),(1235,4464634540575399854136),(1236,70730683825120790760251596),(1237,1094495670428688586),(1238,14020088505352482938909),(1239,245127845437653925773738852358),(1240,309517352055417516912621527054),(1241,3468402264857372786710),(1242,4464575988281746374704),(1243,1026937277300465809),(1244,188574365286456),(1245,1035945575932575886),(1246,1058448728514674830),(1247,91277699689437103546294314),(1248,1094477526137757846),(1249,309517351538778067464444305422),(1250,1094478076094898346),(1251,2482463),(1252,544999332425220152),(1253,103370832354882263361699855),(1254,1058470170803519662),(1255,87971601735822),(1256,1094478076094701715),(1257,932355637073027214),(1258,101167351095319),(1259,193520354926609),(1260,7895927124159992872990),(1261,990912328638914707),(1262,708130115585585138057680773134),(1263,69823878784448976383066262),(1264,91277847263391892245962766),(1265,16308986035),(1266,981902926938300506),(1267,986403780672577695),(1268,767575416430541658444316205106),(1269,1094498968695120022),(1270,14020088512500382261301),(1271,1657391190573965353),(1272,1585335794619645981),(1273,69519064159294926082064414),(1274,87421577265242),(1275,4612231012813084491824),(1276,262466865186225991416331452422),(1277,232749654376493142173167067150),(1278,101715497107598),(1279,1196156),(1280,36574286102342783025283097),(1281,3514721),(1282,3449143),(1283,837769596852756510),(1284,86322065391674),(1285,3383643),(1286,3468402267056396386336),(1287,2580767),(1288,1094475876803010707),(1289,1040449725382910154),(1290,28186492990),(1291,1504253957890457614),(1292,117661569892447),(1293,391857152744226838),(1294,1058470169796755610),(1295,8412701704141543784598),(1296,93695994050526330485137446),(1297,11585361456711785209882),(1298,10588710352276196474902),(1299,3449175),(1300,232759024105051520956086034446),(1301,3383639),(1302,1540347077346385942),(1303,2547999),(1304,381132867843024945416319464148066944294922),(1305,2028466290842674116885172300431366),(1306,3468267135425726169102),(1307,3547439),(1308,1040432131183337622),(1309,2892119),(1310,3416445),(1311,932341891634380959),(1312,13023680565607273906190),(1313,3468267142023601340458),(1314,12282151058),(1315,102815008776282),(1316,986406526565638286),(1317,1062978718233223343),(1318,932341340804694166),(1319,360331405865566240),(1320,968361891486449811),(1321,986388934446801043),(1322,1585317652208418848),(1323,3383631),(1324,2892111),(1325,1058448728716075162),(1326,125908511481958),(1327,3416411),(1328,2842967),(1329,1094503917571162290),(1330,968388282987126926),(1331,31435871762645741136560150),(1332,102266259619903),(1333,1044962120432017583),(1334,8486484121853924925523),(1335,8929260079443331440723),(1336,1612355193964904486),(1337,11678138414),(1338,1040455772025569454),(1339,8412701700842472407194),(1340,8633787858466026315806),(1341,8929278060856559296542),(1342,8412701699742960402574),(1343,128655344099497),(1344,27506014208585616442236954),(1345,16309330130),(1346,232747236229651964539936358414),(1347,34760417766588171531444286),(1348,102816619602090),(1349,842274297670189203),(1350,3481969),(1351,15906513068),(1352,1040456873416532166),(1353,3383659),(1354,4612231017211399823434),(1355,544992734885642288),(1356,102816485294234),(1357,851282596369686674),(1358,12416630957),(1359,7505387888133931411227947395596330),(1360,3449203),(1361,8634058125027915120782),(1362,3984978649066823352362),(1363,3383667),(1364,1053962723422486682),(1365,70730241067212231190724751),(1366,8486484158686758821927),(1367,16616688732438838669006218255830958086),(1368,3039601),(1369,226507516346424),(1370,73148498426729119146492050),(1371,4612231017760148652088),(1372,68725584150560),(1373,113812742193233),(1374,118208171532312),(1375,102816753819802),(1376,1089968428347703312),(1377,2028466291749516060052333485178886),(1378,1044962121573064870),(1379,6862832853051513225232),(1380,86869271273502),(1381,1697920838911410226),(1382,91277847263391892178780174),(1383,87421711761550),(1384,13651153631026661179442),(1385,8966135548799832473746),(1386,2951758292564691861526),(1387,121510196510876),(1388,1040432681274695830),(1389,100615985487958),(1390,986391134678106271),(1391,102266796392511),(1392,711635265403674654),(1393,68312389450507019835555954),(1394,981886985562701887),(1395,1062978719844098255),(1396,1693419988129865753),(1397,87421510336535),(1398,13208332681418425950255),(1399,3121467),(1400,1711436585663037469),(1401,70730204160225930347012238),(1402,1058466322848465038),(1403,96768768688274),(1404,8412526042313250930856),(1405,194071923327032),(1406,4464575987180623888401),(1407,202317119217681),(1408,206716307038264),(1409,4243165518152532754458),(1410,14020088509751536091181),(1411,96216797241383),(1412,1058448728581857422),(1413,927808048926761015),(1414,202317119225873),(1415,414381199000338458),(1416,1058470171944501402),(1417,102266796490815),(1418,986406526632845459),(1419,86441553675596823252877329),(1420,986406529451647123),(1421,950347492976967827),(1422,12507342870528068485154),(1423,8412553066109837049914),(1424,990912328639144083),(1425,1094498968963571890),(1426,37782879880552540019073050),(1427,96218677321870),(1428,846779546095444138),(1429,846779546095444141),(1430,465521978694990563564387024926),(1432,1040440377788973202),(1435,3039575),(1436,927808051544481870),(1437,84625988077246846295220231),(1438,932332543839166510),(1439,1058466323049865370),(1440,202322018664528),(1441,1711436585058926652),(1442,100617260703910),(1443,990912325216297107),(1444,1035946125889749142),(1445,1094495120404332698),(1446,1657393389530382384),(1447,3449191),(1448,1040449725315760270),(1449,1026942225639637192),(1450,936862535503962271),(1451,1094498968963571893),(1452,11745247374),(1453,16616688737389691836617105506075492358),(1454,1697914241036337190),(1455,1094477526070509718),(1456,102815948423322),(1457,20771641895409547508742027653908070434),(1458,120960976576539),(1459,8043744272225300602907),(1460,4612172458868217217053),(1461,103371275130783227919425558),(1462,117661905633431),(1463,193520354983953),(1465,1094495120471548054),(1466,1878069771875614780),(1467,1094498968963555482),(1468,1058466322915647686),(1469,93694961032856553415655455),(1470,783714856519188508),(1471,157786227572768),(1472,86441406115155582617075737),(1473,1094498968359362743),(1474,828762948898046099),(1475,4612231017210527072312),(1476,51683221028896),(1477,2332724719933924086383570313297926),(1478,562999986703908926),(1479,3121511),(1480,8634067138824709456076),(1481,567652471836953652352421959925243681923154),(1482,986391685037965471),(1483,73450324161362192217104543),(1484,824254399991963694),(1485,1630371791766306890),(1486,13356040329),(1487,13356179593),(1488,129207783759947),(1489,129207784677578),(1490,8966135553747701907510),(1491,157786227474464),(1492,86441664356061815668711446),(1493,4464575988281746325536),(1494,1040428282691272873),(1495,1040449725517127830),(1496,129207784538314),(1497,12617996332616565317657),(1498,73450250396906093196755091),(1499,1099011914909311159),(1500,202317388111945),(1501,932347937874485393),(1502,986376289995956366),(1503,95660598894623),(1504,1058466873409659034),(1505,133604757151925),(1506,2535571101611267883558907536539682),(1507,202317388120143),(1508,1585318751183118368),(1510,1657393389530579023),(1511,28413114347620815381717014),(1512,27918057534),(1513,563001634628829213),(1514,1058470171944542412),(1515,563001636575232032),(1516,133604757094517),(1517,104576695506072249255059485),(1518,25569247294),(1519,4612208495364099768382),(1520,127008760471591),(1521,51683221168190),(1522,202866204311632),(1523,486445940669644880),(1524,2535600814893068716180202670424098),(1525,1777869),(1526,28454928446),(1527,1094500068944937170),(1528,480517752850539992059420373110080144015414),(1529,14020088512500852416604),(1530,15975159621249294188566),(1531,2434178864865468816033824912195636),(1532,1022603762376506637685833195594),(1533,8486331036855090659496),(1534,8486466158589753508040),(1535,968374536876777518),(1536,7160000111673110249597840864378914),(1537,8966176092744169717970),(1538,14020088512500382531669),(1540,1094504467595583690),(1541,4612208487667383894048),(1542,12322848430735546228806),(1543,990912328102043805),(1544,990912325216346195),(1545,66499000536422646266601518),(1546,114861530230041754171211821),(1547,1094477525197996179),(1548,13872514559910773325917),(1549,95667980976161),(1550,783714306764161070),(1551,819754099772031030),(1552,127008761258150),(1553,16443408573),(1554,918828892789285005),(1555,73450951463264434129682638),(1556,8929066404872709161106),(1557,12986931216839401005085),(1558,8670960626971926970414),(1559,828762947153215635),(1560,6369280803736156874078513518837819),(1561,833232459302420542),(1562,103367400792110192407535695),(1563,202866204213280),(1564,129205167038618),(1565,1657393389329055821),(1566,916142128071780891859564265587),(1567,120960977158219),(1568,111838699131638170830815314),(1569,8634067138824441004186),(1570,1094477526137757862),(1572,123315045737121698873409602),(1573,1026942225773822109),(1574,423388947876921376),(1575,194070782279728),(1576,8560329705972183711912),(1577,13060772240176380764199),(1578,468426041514524689),(1579,990912328638898323),(1580,8929070911221921120426),(1581,391857152744218649),(1582,4280162592940142247998),(1583,127006881423459),(1584,851283146125410358),(1585,4612167960768430178383),(1586,708130114515642441741661061145),(1588,282281160255261593010564563010),(1589,128658095792295),(1590,282282369181081207639739269186),(1591,73450729886136926427529384),(1592,856682920336854876226505072655),(1593,13097638680886774136866),(1594,282282369181081190045405478946),(1595,932332544577454225),(1596,8929282601847367581903),(1597,1044962122311327951),(1598,14020088512500852293692),(1599,932333094467485841),(1600,1657391190238691376),(1601,8080642280471464657010),(1603,11252964273515818975266),(1604,2150183031385254387290908018622474),(1605,56825896815999337094086801),(1606,1585318752055173137),(1607,486440440024006673),(1608,3984920108869139955744),(1609,13651153627726985224245),(1610,133603280773274),(1611,8597223195222067519686),(1613,708130115438011183268981104654),(1614,824246703410593939),(1615,193528073011292),(1616,309521584070562936609103601689),(1617,2974031),(1618,193520220766225),(1619,468426044467707952),(1620,4612208487665236181021),(1621,4612208487665236156433),(1622,932333094467453073),(1623,6752292045284460150830),(1624,2535600817311067929355453626384418),(1625,111611974123661),(1626,206716306530329),(1627,202318260281392),(1628,104575551798932480008347677),(1629,8966176092744169619654),(1630,134706080940236),(1631,14161338519),(1632,986391685037899933),(1633,409872648215175194),(1634,100059182276639),(1635,133605831155925),(1636,8117513248419844145206),(1637,819702964561371159),(1638,1058449279075868826),(1639,1094503917571219669),(1640,1035927981598785678),(1641,12214255646),(1642,262466865186225991416331493382),(1643,120960977551507),(1644,1044962122311000233),(1645,231455318769768),(1646,936862535235526815),(1647,188574365188152),(1648,136128068501602596246709990553058151620614),(1649,1094478076094881962),(1650,1058470171877425322),(1652,103366643761299),(1653,819705164121686048),(1654,86441553689108172293513230),(1655,8523422699330979070151),(1656,13872514559911175979064),(1657,711654505246343185),(1658,6936795525814831874208),(1659,1896072624640639014),(1660,1040455773166624934),(1661,1040450275608436886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546919,get4 s2546919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cbe42b800b0e21 0x190a565cacb0c85 0x19644d84b3383e6 0x17942d98b329363) (w 0x186c3e585c29667 0x105c2428a80966b 0x25be4b7864496e3 0x5f45e5c06903dd)) (q (w 0x121420b87d4980f 0x30841f247d58cb2 0x319e2bd85ae988f 0xd82642c57b0b51) (w 0x2cc30e42f585ea 0x82410182829933 0x33f64ac859a99cf 0x1f5267fc0b10649))) (q (q (w 0x23fc49f8d018a66 0xd92681c91d1082 0x16aa682c22b04ae 0x15e460f88bd041e) (w 0x8c4115827f079e 0x2d425e8367116a 0xf0c20685290da6 0x12432c846b08d2)) (q (w 0xbb417a45ab957e 0x14c4299884085eb 0x20ac5b888cc9a0f 0x4c446a88c90fce) (w 0x291a684c101025e 0x21cc38d886d16e2 0x404684800d0e4e 0x27f607789fc9a13)))) (q (q (q (w 0x19645b787990ad9 0x2d240f5806e9a17 0x2f2e5d78bca80df 0x295c686c48308d5) (w 0x343e29985690eae 0x196441588cd158e 0x343c44d4d118092 0x34441c5889f104e)) (q (w 0x20aa687c0490cb2 0xe2c688c8090322 0x5740398d0f1836 0x1bc1e181310246) (w 0x80c5e58b4903d6 0x140c058832513fa 0x1be0778a450166 0x1be03780ef0045))) (q (q (w 0x262e32c84851315 0x6544fec48f1755 0x20143f188a51797 0x2f2c3f34d0f9156) (w 0x344e40488d911a6 0x34564368389183d 0x234268bc5331055 0x34660058c1f0712)) (q (w 0x346e03783890059 0x235268ec0d91461 0x11142068c09082a 0x17d432b83750076) (w 0x1c3c0e784350a76 0x6ec37f86bf0d8a 0xa4c35586a90cce 0x16ec46b8be9191e))))) (q (q (q (q (w 0x32d431786250c5a 0x28f44b28ae90c8e 0x1d743ac875b1526 0x123c4eb88d30eae) (w 0xc9c32c88db13fa 0x21ac46788c7153a 0x22bc1c788d91012 0x73a20ac06f1a36)) (q (w 0x347e33786bf8ed6 0x2942232c41708c9 0x65420a4d218246 0x2d2220acd1b1012) (w 0x3ac4364d23897e 0x1f9c0ce806302fa 0x346c45787cf082a 0xa84040406f80de))) (q (q (w 0x10560be80eb001a 0x32528c12f14a1 0x294420a8d1b80c6 0x120c540441580de) (w 0x10561d084149a4b 0x2a7e5498aa7153d 0x125c2e9879f0c29 0x14ac2928523081a)) (q (w 0x15cc54f87570ad6 0x2aac524479f8cb2 0x8c409981ad097a 0x2aae3128a00953f) (w 0x349e242853f1401 0x6b2694c0ef1489 0x34ae03783a114a2 0x34b60378a5116b1)))) (q (q (q (w 0x1c6c0c78ce51a11 0x1cc1a08133024a 0x200c0d88d2b082a 0x1bc5288d2d00d2) (w 0x10542288178882b 0x10561d0806f1a56 0xd92228c17106c9 0xe3c45b4d2b8266)) (q (w 0xe3c4344d2d913e 0x14fc48e4d2f94e6 0x23ea683cd071066 0x189449d4d319672) (w 0x1fec31287f69a67 0x34de32c896e9a6b 0x34a46974d398c4a 0x1bc1d08a51082a))) (q (q (w 0x328632c8ca080df 0x34ee45a838f1139 0xd8a69ec38f0059 0xf3c4594d3f8cf2) (w 0x25b64b681769a83 0x22f26a1c6591152 0x114c0234d458ae6 0x34ba229c085011a)) (q (w 0xcc42504d47825e 0x201429588ab1a93 0x22a469780af1642 0xda444a874902f2) (w 0x1e542158b969a97 0x5e405782cf0da6 0x353632c89b2972f 0x5e46a58b9701e9)))))) (q (q (q (q (q (w 0x2e5e27588ad0e92 0x352e3a48a511a5d 0x352c69d8d3d172d 0x2e5e3a481791a7e) (w 0x306c6a18bd9156d 0x201429a88ab0662 0xb41c78827115a 0x34b469f859706d2)) (q (w 0x3345288d3b172e 0x1d2469780af0cf2 0x1f925cbc74902f2 0x2e5a6a1c7e3071e) (w 0x2b0a5cbc7491a8e 0x22f26a3c419081e 0x178c11885dd17e2 0x181430188bf0b66))) (q (q (w 0x15ac3ae8a8d169a 0xe443ff4bf1891e 0x16c42d44d4b900e 0xa845f887e49a9f) (w 0x2e5a5f8c6590516 0x6bc1b34d5196b2 0x20626aac27b1aa7 0x14fc0c98a5b0fae)) (q (w 0xda40bc881f015a 0xd7a6abc12f074a 0xa7400583790586 0x34026acc27b0532) (w 0xe5c1b14d018326 0x20540978d591aae 0x5e26abc0630fb2 0x200c0978d570cf2)))) (q (q (q (w 0x355e6a587fd172e 0x352c6ab89cf1005 0x355e39483629a97 0x1ffc092837d1006) (w 0x352e6a588070722 0x1c426adc3cf1315 0x307a6aec8690722 0x11260fcb2f0722)) (q (w 0x1160a9815708ae 0x5e26afcd550749 0x357c0378d6181ea 0x2e5c092837d02f6) (w 0x35961188ce49ac7 0xdec1bc81bd15f1 0x3d420a8d551abe 0x5ec5cb887f02f2))) (q (q (w 0x355611885e0882b 0x6c46728b3d16b1 0x222a672c2630462 0x3394393488b8c46) (w 0x339620a8133172e 0x2a925b8c19116e1 0x286a552c417090e 0x2dc44394d5f81b6)) (q (w 0x21ec08080691a36 0x339438d8d510266 0x352c5cb8d63082a 0xee42c78346882b) (w 0x1054097817a868f 0x339658d8aa896e3 0x355a68dc5e31495 0x1f4449d4d51825e))))) (q (q (q (q (w 0x24f43ac8d49147a 0x340c24787d50ad6 0x1ce23e8c659032a 0x1f463e887f5082e) (w 0x23fc3eac18f0fad 0x1f4447c882f0fd6 0x1fba3e8cd070092 0x20cc48b891d0faa)) (q (w 0x5e40578d070fa2 0xda40318d4b005a 0x33946a8835906fa 0x2e5c5b880690462) (w 0xd9a3e8c415025e 0x105409787d10e52 0x285c65185d0882b 0x2d41b147298cb2))) (q (q (w 0x214c3e8c1350a52 0x1794394840d082e 0x33a4109886110b6 0x295c09a85aa8fab) (w 0x15b420b8757116e 0x22fc46285e50e52 0x120c3ea83910316 0x84c1d28d4b0cb2)) (q (w 0x10545cb8ce90462 0x15c46a745ab8092 0x2a4c54685cf0bfe 0x1d5c3ae88bd0e53) (w 0x1f944eb848f13fa 0x231446185e500ce 0xe440c588bf1166 0x1ca43ae47d58cb2)))) (q (q (q (w 0x27f44eb88590eae 0x19c3ee8195091e 0x218442d884f0bca 0x9fc2d587d510be) (w 0xe941938d4b0cb2 0x2e5c67482310426 0x2b2469b45ab882a 0x217c410885d0322)) (q (w 0x230c69c88c08e53 0x1ca41c8818b118a 0x2cc09a861d1a0e 0x2afc17682f70252) (w 0x16ac1438203183e 0x2e5c1d28327153a 0x22da2d5c4151a96 0x196424b84c117b6))) (q (q (w 0x188c4f1861d0722 0x28f463e86551182 0x15a43ab87591416 0x352c0c183690cb2) (w 0xe4441488c50a7e 0xe4446185ab06fa 0x195c5f486468fab 0x18b43178a3d12ca)) (q (w 0x15a469b87590eb6 0x2084198853f0322 0x213442a885f10c2 0xdf43ea88491086) (w 0x352c32c85ab06d2 0x32641fb45ab882a 0x24ee68d885a8fab 0x323c4fec5e510b5))))))) (q (q (q (q (q (q (w 0x21846748231032a 0xde41458d4b0cb2 0x1f7414c829d183e 0x10545cb85ab0542) (w 0x4d46838bf096e3 0x6241b188c30252 0x2dc41c888c50fca 0xa7460f83790586)) (q (w 0x2e5c2d582a10532 0x35720c4c4151a96 0x323a0c4c189082a 0x3c427f4415832a) (w 0x2d3449d86028b57 0x70c0e48b2c9277 0x2162596c25d04b2 0x120c2b54b718b36))) (q (q (w 0x70c11b8ce6972f 0x2fc62d98600846f 0x105c4be872f08d1 0x2a8430a4c998ab2) (w 0x2f443bf85ce9947 0x340e20b885299cf 0x148a68dc4170a29 0x179407b4d39825a)) (q (w 0x352620385c481ef 0x214a6a5c21f0b9d 0x6443ff4d4f8a62 0xfec4b54d519042) (w 0x28ac2774407880e 0x208429a86510f7e 0x2cc429844302b6 0xbec24b88510982)))) (q (q (q (w 0x2a444186230c7a 0x21845f787110982 0x30242f1845508b2 0x15ec42b83bb084e) (w 0x358e25c87109aaf 0x97c12e815b1041 0x21842f185f510de 0x8b42e28c5090df)) (q (w 0x82c1434d678386 0x2cbc11981e70b52 0x212c43780791ace 0x1c444f182cd0162) (w 0x110c4c8840d08e2 0x269431b84e710a6 0x1f0c3e58d630c32 0xf8c1ef8d570782))) (q (q (w 0x139e1e1857b10ae 0x26143d68ae10c85 0x188c273884f0ab2 0x21be42f857b0c32) (w 0xf9443789df10a5 0x79c2d48c210b62 0x15ec42b8b2f0466 0xff46b3486f89ce)) (q (w 0x21bc0e1822d18a2 0x2c40568849140e 0x15ec05a82c7059a 0x1c421fec9e30e22) (w 0x1304388486f897e 0xf941da84e9140f 0x175c1fe862110de 0x10b21fec4e70af6))))) (q (q (q (q (w 0x215c1db8bef140e 0x15ec1fe844b09ce 0x2b44ef83e49aaf 0x139c25a87110162) (w 0x112c6ab83c10f96 0x10b42bd885707fa 0x139c2bd83fd0896 0x277e1dd899087fb)) (q (w 0x2fba6abcb350641 0x15ec42b886f13be 0x139c1f243fd87fa 0x13045f743fd87fa) (w 0x277e3de87fe90df 0x1ffc3de83211091 0x170c24b80b5197e 0x21bc441862317de))) (q (q (w 0x30844288a190e22 0x217c1fe83b707c2 0xff6273857b10ae 0x186c273c0b50e21) (w 0x110c4ef486f8c32 0x1c4450384bf10a2 0x125c65f83211092 0x18dc17982f717de)) (q (w 0x215c437885f0c46 0x110e1fe857b0b5e 0x18de30d87cb0c79 0x139e2bd844309ce) (w 0x21be38882cd14e9 0x8b443784e70c41 0x16bc1038443165e 0x110e1fe896b0af6)))) (q (q (q (w 0x7240f58b2d05a1 0x15ec1fe886e89cf 0xedc31e861b09ce 0x25ac2d782070b8a) (w 0x112c2fa81c907fa 0x139e2bd84430bba 0x2d45f783b71975 0x139c2bd83fd10ae)) (q (w 0x186c3e58cbc87fb 0x110c2ee844b07fa 0x10ac23b43fd8af6 0x139e03384768887) (w 0x21be0468c250111 0x95a1ffc3b507fe 0x266c5f649df80ce 0x100c2e2499b8ae6))) (q (q (w 0xd040168b128807 0x6ac0a34a078712 0x3a467f8c9c9433 0x309605a82d4965b) (w 0x17fa65ec417127d 0x1e6c3294cff8f1a 0x2e3e5c7859a8f37 0xb52338c6710841)) (q (w 0x358e191831f015a 0x359e1c28383165d 0x1ffa6b4c3fd10b9 0x81c1434d6b81b6) (w 0x3ac5ac4d6d8416 0xed421889549adf 0x31960c18c649ae3 0x5fa545c0e91515)))))) (q (q (q (q (q (w 0x35d60d58d73825e 0x2be26bbc3cf1435 0x35e62c6857d03ce 0x35ee29585231a0d) (w 0x17dc658832f0c8d 0x159432a86570916 0x35fe24188b29afb 0x22d26c0c05d1165)) (q (w 0x19c5394ccb9996 0x361603287109b07 0x25826c3c00b035d 0x155c0bb49618abe) (w 0x345668c8d1482ef 0x2f6a3b3c5590ecd 0x156c4ee4bdb8ab6 0x27762ac8c348ab7))) (q (q (w 0x1e8261ac55f1935 0x6a44d747a18aa6 0x2fbe5418bee935f 0x2fda256c3ab0959) (w 0xea46444bf78b16 0x2a1e2ac8a869913 0x89221fc195087d 0x4c46724225834a)) (q (w 0x318e2a98c629937 0x2fa25e2c5891789 0x16246584be98b0e 0x9e24680269963) (w 0x343a514c55f1451 0x63c6934ce58006 0x157e2af8844831f 0x156a422c5511765)))) (q (q (q (w 0x155c20d455b871a 0x2ece1c88c348837 0x2e5a50bc553142d 0xb3c3ea4b978aa6) (w 0x251e2a989468fab 0x2bca5f1c55317c5 0x155c3b24af380d2 0x198c34180608aaf)) (q (w 0x2c7e4688b1e8ecb 0x22bc61ac0d51011 0x106c31289b89a1f 0x31c09180449373) (w 0xf4423540458706 0x2baa68cc659009a 0x2bae4c58a1b0092 0x166a693c52b0a45))) (q (q (w 0x10ac53e4d898ae6 0x2da632c8b6894fb 0x362e47f84850ff5 0x36363ed8485105d) (w 0x2be26c7c36f16d1 0x8126c8c33d0676 0x3a45c24205876a 0xef42c884e8970b)) (q (w 0x2d45a44d938b1a 0x36560378321148a 0x365e19e833b110d 0x366647f83cf1271) (w 0x3272654c6591951 0x35c41f44d9b8246 0xc840588a449b3b 0x19645334d9f80de))))) (q (q (q (q (w 0x16a461085c494cf 0x368e50189d69b43 0x8b42bc82cd0359 0xcf46d0858d1b22) (w 0xa0c5038323064a 0x173c2f288609b4b 0x19146d3c7ad1526 0xe3442f861d0c46)) (q (w 0x8b42b8857910b6 0xcf419d8b2f1b42 0xc7c07480af064e 0x84c6d28679035a) (w 0x3696503838d0506 0x15f41168d91028d 0x18826d4c2830b1a 0x36ae1668325015e))) (q (q (w 0x36946d48283035a 0x369c3234da9940e 0x216453d885b0b66 0x29ee193838d10be) (w 0x2c40bc81811a15 0xcec1a0831905aa 0xf3c43942d5940e 0x3340748adb09e6)) (q (w 0x28ac50182d5064a 0x16cc32387ad0f6e 0xb561938a070cb2 0x3a419280b10045) (w 0x8e50382d50e26 0x11ac52b875713ad 0x24343fc8487079e 0x8c40e88fd126e)))) (q (q (q (w 0x1a403780490cb2 0x36941168a7b00c6 0x36a41418213050e 0x18c5e587f08047) (w 0x2cbc40a8921125a 0xcf419d80231b22 0x281c1c68659064e 0xe92011c2871b4a)) (q (w 0x2b4177871102e6 0x8c191831f1ac6 0x281c1c683411b52 0x356c3fc4023850e) (w 0x13ca0b9c8fd121a 0x19641e785b319be 0x216c116826085ab 0x20842f28d670082))) (q (q (w 0x15b43ee819110c2 0x120c2ff85e313ae 0x280c3da8a8d0cb2 0x216442f85b30f6e) (w 0xcec59787ff03d6 0xe34503802303ca 0x1794116885a84c3 0x1f740338861050a)) (q (w 0x17fc1c6865913ae 0x1edc50187b5151a 0x79419d8b2f0ffe 0x16cc3238261109e) (w 0x281c01181eb10b2 0x22a53dc38d10be 0x1f74033828504a6 0x213c53d847d13ae)))))))) (q (q (q (q (q (q (q (w 0xcec3ff8b2f04c2 0x1edc50181e50cb2 0x216442f85b30c8e 0xe34503802303d6) (w 0x15dc1f6870a84c3 0x12842b28b430c5a 0x14fc32b85ef156e 0xda46b388611042)) (q (w 0x166c2ce8261074a 0x1edc4ac8a3d1406 0x196432387ad0f5e 0x215442681e503a2) (w 0x7ac42c885f0b66 0x9861c68a070046 0x11dc045844d008d 0x213c3ee806704ae))) (q (q (w 0x128623e8483091e 0x15dc0fd82e518e5 0x28f42cd86050caa 0x17942f88959151a) (w 0x1d5c3ae8759056e 0x14fc250856517ce 0xda46b388611042 0x16cc1308327074a)) (q (w 0x210c42a885f10b2 0x7441c68659109a 0x281c01181eb03ca 0x30041728c7484c3) (w 0x12863ad896512ea 0x2512385cb850015 0x327253dc9390b66 0x8a55bc0e9185e)))) (q (q (q (w 0x281c1308ab70356 0x195c2dd8cb09803 0x191c3228cb506de 0x24dc40b88391272) (w 0x5ca617c8e51102 0x5ce32c81911756 0x1f6440e819315f9 0x2c0441f417382e6)) (q (w 0x28f44b28c2f02e6 0x341c2b287590eb6 0x4c4091804900c6 0x301c0d5817902fa) (w 0x3004193831b00de 0x8c0f581e50cb2 0x273a0b9c261140e 0x2adc0d54afd80c6))) (q (q (w 0x123c57e87ea9803 0x79460381ab0906 0x8c600831b03d6 0x5ce1308173140e) (w 0x15a409885330fdd 0x1dd40748a03149a 0x33741e1859d0356 0x1fe43f587db0b66)) (q (w 0x19644ca8483091e 0x281c01181eb03a2 0x5cc0ce819b0302 0x36445c2426188fa) (w 0x35c4116831b8016 0x4c40f283e90772 0x6ac074817f1b3e 0x8c0f58069050a))))) (q (q (q (q (w 0xee418d4775940e 0x2bcc2238495045a 0x4c44dd877519ba 0x6ac074817f1b3e) (w 0x7ac0f28069050a 0x5cc0ce8a070046 0xee60748d948637 0x29bc0988aeb11ed)) (q (w 0x28ac2778a710fe6 0x19642b6875712b2 0xdbc3128caa8eeb 0x24d449c8af38cb2) (w 0x2bcc47f4afd8fe6 0x2bf41e787eb11f6 0x27d457547758eea 0x1fe44a083cf13ba))) (q (q (w 0x6743ba893711fa 0xc6c2b687571456 0x8c0e88a0703d6 0x98432c81730302) (w 0x1dd41d08a108eeb 0x17ca3bac173140e 0x1e242b984690822 0x26bc337890b0096)) (q (w 0xccc1228cb11422 0x166c30285ff064e 0x29c45d583c707a6 0x1fb465a89750b66) (w 0x203c48388ef121a 0x1dd443a88df1206 0x295c4ac8a8d12ca 0x15b43ab875d0eb6)))) (q (q (q (w 0x74432c80910772 0x604503802303d6 0xc6c1308173033a 0x7ec65888fe8773) (w 0x17fc32383cb079e 0x25d44a6894f0c0a 0x363a208c5b314e2 0x24e41b78cab1962)) (q (w 0x17ce44088e50cb2 0x17cc2dd83c5004d 0x205c47b87f3196a 0x256454689650822) (w 0x15b43ab875d0eb6 0x9840c081d10cb2 0xc6c0f58173033a 0xee438f8a070046))) (q (q (w 0x1a2c56d8d948823 0x8c0f583b90822 0x21021dcc31b140e 0x256453883c71962) (w 0x30c3d083350eae 0x20bc2d98bab0ada 0x20b441187fd1072 0x98418d83b9107e)) (q (w 0x7ac0e886590336 0x5cc0c08a070046 0xf1c658886084c3 0x1d5c19a895914e2) (w 0x15b406187a11756 0x6040e886590ffe 0x217c2d98843109a 0x281c01181eb10b2)))))) (q (q (q (q (q (w 0xe3413081730906 0xc6e1c68261109e 0x11f43ee806708f1 0x280c2b68b6f0773) (w 0x191c31a87b70786 0x16cc0c0838d0cb2 0x2dbc1e183b88823 0x25645018a710ada)) (q (w 0xe3432c87ad0f6e 0x1d5c2508cfc8773 0x363c2b485e50be2 0x16cc32c836f0a7e) (w 0x17cc65a87fe8be7 0x210c42681810772 0xee6208838d10aa 0x1dd62ff83cb1961))) (q (q (w 0xa4c2f2864b0941 0x2a342cd86050bfe 0x30c3ab875d12b2 0x1ffc24789d7066a) (w 0xee4410819f0fba 0x210c42681810cb2 0x21842d9838d10aa 0x216442f817303a2)) (q (w 0x984503802303d6 0xc6c208831b071a 0x5cc130885f10b2 0xe3401181d103d6) (w 0x2e640be4023940e 0x226c3f1806502e7 0x15940c08483091e 0x29a450386590ad2)))) (q (q (q (w 0x9861c580230682 0x14c44138c13113d 0x339418dc52b0a7e 0x191c3db8a0304c2) (w 0xd0453485950b66 0xee61c580231156 0x227c0cd8127195d 0x104629f8531104e)) (q (w 0x209c18b819b0749 0xda41b785a90c36 0x32c445486570af6 0x16f42dd86230c4a) (w 0x259432386450b62 0x9843ac875b147a 0x2294455889910c6 0xd0453484110772))) (q (q (w 0x1e261c58a070046 0x25942e78cb51a3d 0x27d63ab875b1526 0x10444d80650115) (w 0x15943f1847d0906 0x365c40289f513ae 0xda41a2836d074a 0x19645f98b4313da)) (q (w 0x22ac4508863140e 0x29a40cd838b0bca 0x30721a2c3410046 0x123c44d87e300ca) (w 0x1f2450185650906 0x104432c819b068a 0x281c011834114d2 0x306c6c743458716))))) (q (q (q (q (w 0x229c2f28345104e 0x8c1c583b90f12 0x3fc03d814c868b 0x8c1a288ac80f7) (w 0x8cc2ee414d8716 0xf3435b81de868b 0x17cc33d802703bf 0xccc65485f11962)) (q (w 0x1f8c1b78d8f066a 0x66c0ce8827100a 0x218c1c486590302 0x53445688991142) (w 0x22ac2d9834114d2 0x166a1dcc38b0046 0x128433d84ed03be 0x228443183891962))) (q (q (w 0x17c445585b31132 0x1954172875712b2 0x17941308759147a 0x22941dc83a506d2) (w 0x29a445683270822 0xe2c50380230682 0x32dc63641df829a 0x77c0fc81fb0b36)) (q (w 0x28f463e86550c5a 0x1d743ac8959151a 0x17bc2f282610eae 0x22b420888991142) (w 0x16cc503834114d2 0xee41d283691156 0xc9c011838b114a 0x96c02341df829a)))) (q (q (q (w 0x5ec045844d029e 0x226c3f1806508ee 0x2f9c23e8483091e 0x16cc1dc83a503be) (w 0x10444558659114a 0x29a4456814d064e 0xe2c50380230682 0x1940ce8c1c829f)) (q (w 0x120c247889b0fc6 0xcdc1e1802683bf 0x1b443738cbb052e 0x32c433d88a907d6) (w 0x19040fd82e50c4a 0x17942f888a70c0a 0x218c451838917ce 0x2a3445588991142))) (q (q (w 0x15943ad89650eba 0x22b4208814f03be 0x29a40a68659140e 0x9e011838b0682) (w 0xda41b78b7d0749 0x28f4013863f0caa 0x10440ef85650eb2 0x22ac0a68327115a)) (q (w 0xd0432c802314d2 0x8ca011ca070716 0x18444548079049e 0xb8c33386c50aea) (w 0x17c432a88a70686 0x22844318341169a 0x180c2f185950716 0x20a013c0230516))))))) (q (q (q (q (q (q (w 0x9c456414d809a 0x1d5c553838b0c7e 0x1d745468759147a 0x9e2de86590aca) (w 0x9c3228cb11159 0x226443185bd0b76 0x180c3ad89650716 0x19642b2875d151a)) (q (w 0x1702013c0230516 0x9c455414f8ef6 0xc6c45640278716 0x9861e185ac84b7) (w 0x227440281951436 0x80419180cd0eda 0x29a40ef8d97054e 0x1f8c50380230682))) (q (q (w 0x10440a2431b8716 0x9c12d831b0392 0x29a40118a0703be 0x9e2d8838b0682) (w 0x8c14581df0c09 0x9c1c5834114d2 0x22b420881df17ca 0xd045348a070cb2)) (q (w 0x196465340278716 0x22b420880230516 0x16cc503834114d2 0xe2c01388a51156) (w 0x226c59e8172804f 0xe8c55b80270906 0xe2c1a08a69073e 0x2862013c023140e)))) (q (q (q (w 0xe8c3ee8173956e 0x281c1c682a1073e 0x2d6212dc0270046 0x123c12d431b81d2) (w 0xd0e3858a1884b7 0xafe38882bf063d 0x217a1c4c1950ffd 0x16c453588590b66)) (q (w 0x275c3ae8a8d0c0a 0x96c14586590ffe 0x8c01382a10fba 0x27cc1e18a07071a) (w 0xa2c50381d103d6 0xe3412d80270046 0xa64597833b057e 0x9c011829d140e))) (q (q (w 0x336c3c842bf871a 0x177422585f48717 0x24d42d98940871b 0x11360058b588773) (w 0x1812250c299053a 0x96c011828b0716 0x17ce005871289db 0x2a5a35bc29d0532)) (q (w 0x1c2e12d80230516 0x1db6496800b0e3d 0x82610482990676 0x281a3bdcc470b5d) (w 0x82601380230412 0xafc503892d0685 0x9c14e82990412 0xc1c27f42098046))))) (q (q (q (q (w 0xc8c13e817c860f 0x8c503839f0746 0x1fda1a1c2bf004e 0x182c30f881b13ae) (w 0x744150859b0ae2 0x281c18e80270046 0x125c3cb8a0312b2 0x3343c68a2b09e2)) (q (w 0x13b431186590686 0x275c40b44ed8412 0xa84276860b8fe6 0x281c013802303d6) (w 0x13b632c87971406 0x280c27685b30c15 0xa8410486590f2e 0x281c013802303d6))) (q (q (w 0x18142d9871289db 0x82412d828b09da 0x8c0f582bf01d2 0x13b61a18a07004e) (w 0x16cc3028da30f2d 0x13b43f6880f120e 0x96c145865903d6 0x281c1a180ef0412)) (q (w 0x8c01382a1057e 0x13b6312890e84b7 0x3a450c460b9216 0x1c2c19382bf0686) (w 0x1c4a30fca070412 0x281c15f834301d2 0x826104861f0b66 0x96c10481b11b41)))) (q (q (q (w 0xafc1a180e9053a 0x8e0138023140e 0x2be2013c2311651 0x2a22104c37b06f2) (w 0x2cd212dc1c9046a 0x7a42be42bf8596 0xb2c62283438c6e 0x1c2e251860e8c3f)) (q (w 0x34da3c4cbd91a6d 0x2e3c32947978a7e 0x31124f9c5e50ae6 0x3642503cc6f0402) (w 0x18944984a698b1a 0x1c5a535c92d1252 0x2c38f89ff0c4a 0x2c0d84a9794d6))) (q (q (w 0xaf46c34aeb8b1a 0x1844558860095e7 0x1af2558c5730b66 0x1bf41ba4afd847e) (w 0xe4441446a98d52 0x323c3ee46fd9042 0x6240cf81810cb2 0x10544034b3d9626)) (q (w 0x67c59e83910fca 0x90c2f883730dfa 0x2cf658981890cb2 0x53a5bec65913ad) (w 0x184c5f983eb0c56 0x125c2958c4b0f3e 0x2d2c29485251182 0x2d342ff840d052a)))))) (q (q (q (q (q (w 0xaa445f85e50ba2 0xd941b182130462 0x219c0c48181025a 0x53e24788bb1172) (w 0x194414a82e90d51 0x18ae01185e5169a 0x8c43cfcce91ab9 0x14c45c2c62b117e)) (q (w 0xda43a4814f116e 0x2a4c24788b910ce 0x1d745468757154e 0x201c5be8759147a) (w 0x1bf40c4819f0fca 0x22fa5c7cb13167a 0x84c118840d0ba2 0x22dc09683650a4e))) (q (q (w 0xda429585310c9e 0x35c2788497170a 0x2a3451e8b8f116a 0x1d743ac8a2b1526) (w 0x201c2478b7d0eae 0x212443388b90fca 0x2cf41b487490cb2 0x2c4c0c486fd033e)) (q (w 0x214c20685148c9f 0xa2c080812d1276 0x216c118802706ca 0x282c5468a3d0c56) (w 0x15ac3ab875d0eb2 0xda40c087490cb2 0x123c42a8843167a 0x67c32783910fba)))) (q (q (q (w 0x18ae58981890dfa 0x32cc0ad80a70359 0xd941b1822b0a4a 0x14ac2988853025a) (w 0x67c32783910c56 0x2c4c0c487490dfa 0xe4445b462b86d2 0x14fc315464f90a6)) (q (w 0x2df631288c29277 0x2b2442e4b859182 0x2e165c28391171f 0x4e6674813906c9) (w 0x2e664598391109d 0x2f6642c83911179 0x6825f2c5b30c85 0x2c4c0c4862b027a))) (q (q (w 0x7f4643829697cf 0x120c5e386031803 0x179401388be980f 0x2f9c03982a1180e) (w 0x1d241c888671172 0xdc459e83690f4a 0x2e5c3ae8a8d0c56 0x24ec58981890302)) (q (w 0x1794013885a9827 0x1d243ee8c070542 0xdc459e83690f4a 0x2e5c3ae8a8d0c56) (w 0x24ec58981890302 0x301e60988551086 0x62460380730341 0x686315813d1626))))) (q (q (q (q (w 0x2e1458987d51ab9 0x1ffa3eac3690c46 0x19443e2896515d2 0x212449d885f0faa) (w 0x1f942478c908fab 0x2e1632c828b0542 0x254c3018c010bfd 0x8c445f85d1081a)) (q (w 0x1cc03382850426 0x1d745498a8d17ce 0xdc459e87a50eae 0x2e1445c88670c56) (w 0x60449d87d50722 0x2e6458987490312 0x60432c85690342 0x1e9649d8b130312))) (q (q (w 0x1f5642d8391117d 0x8c4525842b0271 0x1e942f185e50faa 0x18ac09e81a11732) (w 0x6863a48b1306d2 0x2fda315c79f1625 0x134c1d383ef0b66 0x167c2cd865505d6)) (q (w 0x1a644cc87bf0292 0x14543a8874d1416 0x35743048c170202 0x14d40e88bd90afe) (w 0x307c37e8283175a 0xdec1bc837d0732 0x1964215864f0c56 0x17bc0d081890302)))) (q (q (q (w 0x17742b88a4b081a 0x1f5458985e30462 0x193a0a4c7490bca 0x305c08081351a4a) (w 0x1bf45d6857f1aba 0xde41be8399183e 0x17740c4818106f6 0x2c4c525840d0462)) (q (w 0x2ca2175cb990e92 0x52417584d38746 0x178c2f287d50462 0x52658981890e92) (w 0xbae58983a30311 0x2ca4315c39d0311 0xbae1758b130e92 0x19b23a6c4bb0c31))) (q (q (w 0x1f92081c1050206 0x2e6423e848f09ce 0x17445cb856b081a 0x1efc3e48a931406) (w 0x6240c086591686 0x1f5410981490342 0x1d2458982eb0462 0x2a4c61f85d0820b)) (q (w 0x35c51647518f7e 0x53c20688b50a4e 0x2a4c5538a8d0ba2 0x1d5c3ae82931456) (w 0x123c3a8856d191e 0x67c09687e5100e 0x14c437e864f06fa 0x1964082852b0a7e))))))))) (q (q (q (q (q (q (q (q (w 0x84c0a481890302 0x2c4c17582310faa 0x19b2082c8490e92 0x4b4292414f81a6) (w 0x11f42738b988ea3 0x1d2432c856b172e 0x139e58981890302 0x139c3ee848f0ad5)) (q (w 0x1efc54985d1081a 0x6240c086591686 0x1f5410981490342 0x1d2458982eb0462) (w 0x1f72273c1050722 0x19640cf879f96de 0xe4458981890302 0x14fc2734105820a))) (q (q (w 0x1bf2082c1050dfa 0x14c429f864f0ea2 0x17445a1840d0a56 0x1d5c3ac8a93147a) (w 0x84c0a481a1020a 0x2c4c17582310faa 0x196464641058e92 0xd941c08af28293)) (q (w 0xa9457941a186ce 0xadc2b442eb8546 0x9a42b88b7089cf 0x32dc165861b07fa) (w 0x2564546885d0b76 0x1d7415b86231962 0x19642b48ca90eae 0x2154421884d020a)))) (q (q (q (w 0x7d40c88369108e 0x216c1bd8379165e 0x9a6011884b0bca 0xd7e1be812906bd) (w 0x193e0118ce91095 0xcf419080ab06cd 0x193c1bc837b165e 0x9a442f464f8592)) (q (w 0xdf4410819116d2 0x9a6011884b06d2 0xc9c42f87890e51 0x20840c881050642) (w 0xd8c09480b30156 0x212c08282c90ffe 0x1c443ff82690046 0x12a6254865c84d3))) (q (q (w 0x2cbc1bd8ce90e21 0x1ca6011884b0676 0x18bc134866f1891 0x32d42dd88610c5a) (w 0x210c42686450c8e 0x8ec3ff832710aa 0x217c011884b0456 0x214c3a888208f13)) (q (w 0x14ac298853f081a 0x21842f282690ba2 0x1eb454980231096 0x8ac117885b0f12) (w 0xcec59787290426 0x15a2134c0231096 0xfec5a947298cb2 0x9a23c4c4ff0a06))))) (q (q (q (q (w 0x123c4b94269867a 0x9a41d081888f4b 0x1e92134c0231096 0x41443047a58cb2) (w 0x8c425864f0fab 0x1794558464f8e22 0x254e2d989f29277 0xde459781e910b2)) (q (w 0x1f54011884b06f6 0x27ce31281d106d2 0x17724a9c62512a5 0x1e4212cc38d04b2) (w 0xa443ee465f8cbe 0xc840558710945b 0x8c425835d1497 0x2cf632787d504d2))) (q (q (w 0xc825a9c40d0a51 0x2d744ba4b7181da 0x7a442c885f0b66 0xde42b88623165e) (w 0xd8c310861d04a2 0x2cf419081d1197e 0x9a4011884b188a 0xd8a5aec64f0faa)) (q (w 0x2cf6011884b167a 0x14d44278c7910a5 0x28f45388c7d079e 0x25d43d687af12b2) (w 0x15fc3888b7110a2 0x27cc0f4885b10b2 0x20844308ac9165e 0xda4128837d06f2)))) (q (q (q (w 0x212c0e8885f167a 0x193c3ea82690046 0x349a327cb5d10ba 0x193c18f49f3892e) (w 0x1c42134c7d504d2 0x212c3ea82690592 0x7a457942698046 0x31f2327c3210646)) (q (w 0x1b4c4294b3d97ba 0x64431b8ab90bb2 0x14fc59e87ff10ba 0x217c0018711046a) (w 0xdf4410836904d2 0xde459781e510c2 0x222c32a4b5d86f6 0x1d3c3df888b8a26))) (q (q (w 0x2cf25c2c97d130a 0xcf45254b998006 0xd9c1bd8379165e 0x2cbc19e831f16ba) (w 0x217a525c37b06f2 0x2174001853f167a 0xda41348a4b0596 0x292e430837d1042)) (q (w 0x2bda5aec29d1759 0xf3c4274bd9826a 0x2f9e31781ba97bb 0x1d5c3d687bf1af9) (w 0x2154421884d130a 0x14fc42f884904d2 0xda4430837d1042 0x216a525c0031496)))))) (q (q (q (q (q (w 0x2d725fbc85d07fa 0xacc1874c018462 0x1e6e3cd8610980f 0x83c609c0bf0c9d) (w 0x202260dc1e90b52 0x200a60ec0230312 0x2c4014c2f81d2 0x2c3934c47902a)) (q (w 0x2c0d64c49924a 0x31ce575863698db 0x2c4394c87867a 0x7644594c8d91ea) (w 0x8c44b4c9191ee 0x41c4194ca780d6 0x2452655c1690ab6 0xe3c4574caf8ae6))) (q (q (w 0x28ec2b34cb78046 0x203a2b3c0db02ee 0x22fa65dc0e701aa 0x2e2266dc8af043e) (w 0x14cc43d4cdf8006 0x6443ec4ce58e36 0x8c5104cfd8326 0x43c08c88209443)) (q (w 0x212c06b88ca9a17 0x32ec6654d259012 0x332e06a88169977 0x24842f94d2783b2) (w 0x24f419888188be7 0x357600587169ab7 0x196a6b8c40d0ba1 0x12ec50f46978d2e)))) (q (q (q (w 0x1a862b086a0943f 0x2d6a6bec02317d9 0x2d6e13a826f0062 0xf526c7c3270749) (w 0x19e427f43d58046 0x367e11789c49b2b 0x368e1cb833b190e 0x8c41b0839b15ed)) (q (w 0x3696158831495ef 0x19bc6d3c5f10ca5 0x15dc30d876b0c46 0xd41134da98ae2) (w 0x36b6011834f06a2 0x36be16684910641 0x17d2248c6790921 0xb940dd445988b2))) (q (q (w 0x6aa6d8c58b03f2 0x1745424db392ba 0x36d626f8638950b 0x55c0a980430a8d) (w 0x36e61c982689b6f 0xa0a6ddc5e51a95 0x23226dec361062e 0x13fa6dfc0230312)) (q (w 0x370e05a8dc1815a 0x1452545ca8b1431 0x32c45ba41b7836e 0x96c30f8c6e96eb) (w 0x8c69d88cb057e 0xc4c2461f84c6 0x1e2c0ec88b49b8b 0xf0c3458bef0b3a))))) (q (q (q (q (w 0x23bc5fe8473076e 0x16cc2ff8bc708fa 0x2fb44cc859504c6 0x187c6e2878d0006) (w 0x16542b8840d0b8e 0x24225fec5731216 0x15c42f185c90bb6 0x26045ea45c9881a)) (q (w 0x260623e848311de 0x371e0938adb02f1 0x31d6312862f18e9 0x91632a8657048a) (w 0x24026e4c5370e1d 0x34fc0bc4dcb8856 0x195431684ac9b9b 0x192c4d044ad967a))) (q (q (w 0x2e344c4809f095a 0x26042e489010a62 0x1814300848b0912 0x16cc48485711206) (w 0x2fb4546890f121a 0x2f4451e897d0e9e 0x30ea256c0030b2a 0x19244d045c98912)) (q (w 0x14c448089810bfe 0x24242b88875048a 0x191c0fd8bd1147a 0x28544b28bed151a) (w 0x24342d9890f0006 0x91625689030b2a 0x9141218c751341 0x2594256864703f6)))) (q (q (q (w 0x16cc43a8903142a 0x9164878003121a 0xe3412c825d1651 0x5f2256c2310bba) (w 0x1944c0c19d15b6 0x120c24788ef0fda 0x2edc3054c3b8c0a 0x25d44864bb78c46)) (q (w 0x24046e3883098eb 0x19426e3c5310a7e 0x1fb40ce8dc70daa 0x2a345018c3b0522) (w 0x1ebc3da87b7147a 0x34ec6dc8bb718ea 0x16cc48784ad113a 0x8c4658659121a))) (q (q (w 0x9162b88909048a 0x35c236ac6471219 0xa1423b8c758426 0x1eac3104d7180ce) (w 0x87c465868b13c6 0x35c444e8bfd0ba2 0x23bc3f686010516 0x120c2478a8d0f06)) (q (w 0xc07b8bed08fa 0x171c2b8890f0bca 0x16cc12285731216 0x27dc4864bfd921a) (w 0x32fc4e049f7921e 0x22d25c1cb83188a 0x232c1938b83133e 0x35c43f64dcf8046))))))) (q (q (q (q (q (q (w 0x11f42478dd191de 0x2a4c54685ff178e 0xa2c36a87ad0f6a 0x22742d98dcf13ee) (w 0x2ff4487861f0bca 0x9142e385731216 0x9162ca8571121a 0x372a30fc0310451)) (q (w 0x14dc38a49f79312 0x84c1c64bfd8a76 0x36b41a78dcb8476 0x9bc30f82749b5b) (w 0x2e0e15f8b828c3f 0x37226e7c5311201 0x36ac3454dc98a76 0x914483857103d6))) (q (q (w 0x374e3b481ce9b57 0x10f4267862518d1 0x2d0c329860107e2 0x347a6eac5e5169a) (w 0xa0a6ebc6250c5e 0x306a53fcda114fe 0x37660f58da10386 0x9bc139801503c5)) (q (w 0x4a4161836283c7 0x31a62458c689bb7 0x4b42928c7506c9 0x37766e48dd298eb) (w 0x182a5f0cbe104dd 0xec42d886431b56 0x243412289070ae2 0x1fb40c688509b57)))) (q (q (q (w 0x36826efc06700d2 0x21426b6c5a91ada 0x37242b24de19976 0x36a41b6866e9bc7) (w 0x288415482ab1216 0x16f42d481d1061a 0x15d4323876b0b62 0x1b74483857110ea)) (q (w 0x37143d687bf0cb6 0x243c4818245121a 0xa846b84de58006 0x123c47787ed1ae3) (w 0x2d3423e84831bcf 0x36ac45a8de50bca 0x1e343d68d7d0f06 0x37a648780031b8a))) (q (q (w 0x17746eb85e317bd 0x1aec0f18213042a 0x1dac2dd85bd1b92 0x15d43238de50ed2) (w 0x3042b888751212 0x24346e287ad1afa 0xc46f8903048a 0x37966f4889d121e)) (q (w 0x179410f8be10c01 0x3046f4889d1bca 0x91448385711afa 0x37143c6890f0006) (w 0x18fc245860697c3 0x17c432b86531b92 0xcac337460786da 0x2fc56c4de5865e))))) (q (q (q (q (w 0x19ba56cc1eb017f 0x17742f189ed13de 0x51c0e8826f0426 0x35f40608ad9113a) (w 0x1dac3038de5116a 0x237c48485750ed2 0x241c2b888751206 0x24344878003048a)) (q (w 0xc9c6e287bf0f1a 0x37245ef460797c2 0x16f431f81bb1bd3 0x27b4300848b06da) (w 0x181c2f28b4d1baa 0x37143c687bf17c2 0x91443a890311be 0x181e486890f0006))) (q (q (w 0x2f864868bb70c89 0x70c1c682130d2d 0x16a40e88be118a2 0x37143d686470b62) (w 0x15c448484ad113a 0x24340018245120e 0x1a2a5f0c6071196 0x9bc1098deb99d2)) (q (w 0x16a40e88d71113a 0xda42d888ef0fda 0x180423e8483091e 0x28dc3c18b4d1baa) (w 0x196c5f6878d0f7e 0x240c46f85e5130a 0xc12289070ae2 0x181c465890d121e)))) (q (q (q (w 0x18042f88de49bab 0x16a40a385b1116a 0x241c2b888751206 0xc9c486890f048a) (w 0x9bc6e5861e9bdb 0x1e346f681d10d9a 0x1dac44e86c31b8a 0x24242ba8be1095a)) (q (w 0x15c430388cb1baa 0x378a303c003048a 0x191c30fc5bb0bfa 0x240c46f85750ed2) (w 0x24344878003048a 0x37143d687570c0e 0x16ec3118de897c3 0xaa436a87690c36))) (q (q (w 0x2884186890b039e 0x237c4658a7f03a2 0x91448385711206 0x171c303828b121a) (w 0x2f8432d86dd0bca 0x36ac45a8003121e 0x214253fcdc50f5a 0x4d44188d071856)) (q (w 0x1a2c3328ddb1ae6 0x2ca41b1822b04fe 0xc4c10482a9019a 0x22d453f81e7061a) (w 0x1d5c14589051b56 0x16c42d481d10bfa 0xc32d86dd0daa 0x15c43038dc50f5a)))))) (q (q (q (q (q (w 0x261a53fc245120e 0x29fc44e828d1bae 0x21d448186d50b7a 0x24344878003048a) (w 0x29fe6e287ad0c0e 0xaa41598da90c15 0x90c2f88dad0ca6 0x22d433b832b1bca)) (q (w 0x12b456c88cb0cb6 0x15c443a890304c6 0x24344878003120e 0x7ec1938dc50f7e) (w 0x1b0c484860714fe 0x1b0e12285750ed6 0xa343378333101d 0x1dac361889d17c3))) (q (q (w 0x91443a89030aea 0x181c53f81fb121a 0x2f3423e8de68d87 0x2fb43c185e501ee) (w 0xe52615c003121e 0x2f7c3298dc90486 0xe560fd85bb0c7e 0x22741468dd70c81)) (q (w 0x1b0c2f283951856 0x91443a890311be 0x1e34486890f0006 0x7ec6e287bf0f5a) (w 0x193a303c60714fe 0x306c56d86650676 0x15c448285dd045e 0x8c4658245120e)))) (q (q (q (w 0x181c44e8db91a76 0x1b544b38c3a8d87 0x181c44e8db91a76 0x1f144b286448dab) (w 0x16ec6e489678ca2 0x2edc36185e30daa 0x237c2568d3b121a 0x8c46585711206)) (q (w 0x15d43b489090c0e 0x371c4b346d5848a 0x1b5414887ed033a 0x1b0c2f18db9121e) (w 0x34ec44e890d176e 0x8c4658909095a 0x30ea36ac5710c0e 0x24345db8db90716))) (q (q (w 0x24242568d3b113a 0x15c430380231196 0x60455b868a8717 0x19443e48a030ad2) (w 0x237c1c585bb1b92 0x1da448786591206 0x178c6dc82450aea 0x22744868bb70d86)) (q (w 0x232c48484ad1a76 0xc9c2b886070046 0xa3c5f0438b8daa 0x227448686d50716) (w 0x24242ba84ad0ed6 0x9142b888751206 0xe2e30380231196 0x67440784150fd9))))) (q (q (q (q (w 0x232c32c81050312 0x2eec41846c38046 0x15a4241819111de 0x1f245468a030c06) (w 0x6746e386510f8e 0x36e440784150fda 0x1b0c6ec8bb7113a 0x9144838571120a)) (q (w 0x181c01188cb0cb2 0x243c1c585e5121a 0xa541498dd68d87 0x267c0ce87ed0f4a) (w 0x22d408281890302 0x8c46588751206 0x17f432046d5921a 0x1f1450189650aca))) (q (q (w 0x6746e386510f92 0x22746dc82910fda 0x1b0c36a8dd9176e 0x15c4482838b0bca) (w 0x232c32c8245120e 0x243448786070046 0x368410780be848b 0x2f0205fc3b103d6)) (q (w 0x192c300438b825a 0x199c35a81e28763 0x214465d816a8c0f 0x24041c588308c97) (w 0xe2e29585310a7e 0x123c23c80670fd9 0x182c25846b588fa 0x4b441844b19216)))) (q (q (q (w 0x177c03e84768d87 0xd9408089f680fb 0x11e22efc40d0bb2 0x7442d282750092) (w 0x1f262608b208dab 0xf924b3c06302f5 0xa1c61085af00ce 0x24040cc883093ef)) (q (w 0x29fe29585310a7e 0x14cc6264bb78d16 0x1df63be87ac9783 0x203a5f0c3690749) (w 0x12c455387ad15d2 0x30ee48682450c16 0x2d9c08c8c7710a1 0x103448081b70202))) (q (q (w 0xa144c88bd50426 0x2edc00180670d5e 0x2f8c47741b7921e 0x30ec4878bb7036e) (w 0x19920dbc0bf116a 0xbb405880a71916 0x20c40cf83a5166a 0x6dc487836906de)) (q (w 0x22d461d81e70d16 0x23ba0dbc9f7017e 0x2d3423e84831ae2 0x17946be8a8d0f06) (w 0x243c00181b71212 0x2d9e3c185ce8d5f 0x2ede2f2821319cd 0x12b410489091652)))))))) (q (q (q (q (q (w 0x27dc0f386af1196 0x243c0018245120a 0xf0c35a88ee8d5f 0x266430287930906) (w 0x2fb42d98245151a 0x214235ac90d0006 0x6046ef818d139e 0x30ee298856a93ef)) (q (w 0x29fc47789f70ad5 0xf0c206868b1296 0x16c42f185a70bb6 0x280c30286030962) (w 0x25f4546872d0f3a 0xc1228bed17a2 0x2fc45a890d121e 0x241c35787ed091e))) (q (q (w 0x242425688cb0d6a 0x1abc3f6848f0f66 0x1ad4483890f0006 0x9643d989088d5f) (w 0x36843f68279091e 0x241c357829d0542 0x1abe48780030d6a 0x8c460082091651)) (q (w 0x7ac619831e9917 0x12c430888b50552 0x322c4658bd10f3a 0x24142bd890b0c16) (w 0x1abc4868003048a 0x123c3c18dd08d5f 0x1ecc5f6847d0906 0xc35789090bca)))) (q (q (q (w 0x10ac66b46af921e 0x2fa429b85649867 0x280c673c6050c06 0x237c5f6897d151a) (w 0x2434487800310ea 0xb6415087ed091e 0x1abc14e82990cca 0x1abc35a89068d5f)) (q (w 0x27dc53f8c4c8d5f 0x1ad648780030d16 0x23bc3458a7f17c5 0x2f443ce84b10d6a) (w 0x6dc45a87ed091e 0x24340018245017e 0x1abc1458c8b1196 0x36420dbc90f120a))) (q (q (w 0x7ac18f8283045a 0x12c430888b50552 0x242c3058bd10f3a 0x322c46581b70af6) (w 0x24340018245120a 0x2ff20dbc6af0516 0x313407186b58cda 0x237c0348ddf10a2)) (q (w 0xf6a4fbc8751206 0x641edc66d0e3a 0x2644fb88ef08d6 0x12445a830d0626) (w 0xa0c14281d103d6 0xe542dd80390426 0x30ac5cd85cf0bfa 0x2a343968783147a))))) (q (q (q (q (w 0x196c5f68bd10dba 0x237c0db89090bca 0xc12288751206 0x1abc145890d121e) (w 0x2dbc3f641b78b2a 0x280c0018ddf00ce 0x166c0e8828712fa 0x16cc0018bed1332)) (q (w 0x6dc4838245121a 0x26821cac6af0516 0x27de5e383c71962 0x166c0fb839511de) (w 0x2fb454689990f26 0xc122887511be 0x241c2d986af121e 0x19020dbc90d036e))) (q (q (w 0x1814300848b1962 0x16a46d085b103ea 0xe56486887511be 0x1fb42d38b9d0111) (w 0x180423e848f0b62 0x178c0e1825f0c06 0x84c02485dd071a 0xe540e8826f04ea)) (q (w 0x2a3432d8a37121e 0x227450a896517da 0x1912044c003036e 0x1f2137c31f064e) (w 0xda423e85e30bbe 0xe2c32a85650ca2 0x297c32d8a37121e 0x182c4be8a03147a)))) (q (q (q (w 0x2f443ce84b11196 0x24340db889d0006 0x120c673407d848a 0x237c156807d11de) (w 0x2fb4546890f10ea 0x242c308897d1406 0x182c0018bd10f3a 0x159203ec245121a)) (q (w 0x2bd423e89010a62 0x25f4501890f0daa 0x74413a80490b4a 0xaa403e88b504de) (w 0x2f443ce890b0c22 0x25942bd860b048a 0x196c51b890d142a 0x12c60db889d0006))) (q (w 0x1743f6898110a1 0x12425888ef00a6 0x22d413781d104ea 0x182c30882a900fa) (w 0x914044857b1216 0x1e7432d8a37121a 0x227450a896517a2 0x44c003036e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95),(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(14,129659876868988179732037639),(16,1035891143395270680),(17,516155),(19,1058449279075877039),(22,12215115830),(31,103366642786331),(34,54710239738186688332193936),(53,95663820357678),(55,118209916428351),(58,127006881923177),(60,1094504467595583658),(61,386607293668168819817382511580898167783441),(62,599234011781812039582745026608),(64,96768768491662),(68,71032915261988600879235120),(95,127008761110703),(96,3481903),(97,4464634540575400001568),(123,4612167960768430080062),(129,123615100178952994481725446),(130,100066162352191),(156,8043627195683057156252),(159,3468402267056396288026),(162,98967925784622),(163,12349530278),(164,1585317650597388305),(165,8523422700980246069390),(166,673463562802440916150167601159),(167,1012654900665982928595003260938),(185,101167351988383),(187,1540294300586926102),(196,102816552321087),(199,309521584107388850967010287633),(204,1094495670428213395),(208,68915671624569631903293594),(213,1368210),(214,1400978),(215,1466514),(216,1859730),(219,117659488927806),(220,3416379),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(231,194621209362531),(239,95668182589486),(240,10847144907794660253702),(241,6126015639875800311292665824362536),(246,100067236446375),(247,126455515512999),(248,126456052383911),(249,1697925786780926012),(258,13758685321),(260,8412566580757278351528),(272,2170465435547780508135207559380998),(274,163425616307353245215308726278),(275,10994736874783114616842),(276,10994736881380184383498),(281,102266259734699),(282,128654538801323),(283,1053944579802652841),(284,1612398074918617126),(290,14362107990),(291,986404327542382734),(293,4612167954170420527136),(294,128452353101016640017219596),(299,103915594293390),(300,129207784317098),(301,1053945129424298158),(304,127558852329543),(308,10603716638),(311,13872775800029067550836),(312,66196621656182437750923407),(347,58654720914826119164822609251382083613),(348,11289920813158069854226),(349,11289920815357093109778),(351,1094498966815842487),(360,837769598330101906),(361,1089971177462849682),(362,36573806464478319221342230),(363,1089973376620322962),(367,123615100291544634567647238),(371,1089992620221554834),(373,8412557571359201697937),(378,102816753819818),(387,968389382632554640),(397,824254949747777678),(417,73450877442072918235619495),(418,8707921672960638042284),(419,1040457423172321486),(426,122407096840658888262115334),(427,3468267141473241481242),(431,842270998262947987),(451,8523413693780991590574),(452,86863633432593),(453,71032288041170947294339158),(454,129207784276138),(458,7627097204665747094214231907287088),(471,12470512451469747757074),(472,13577366652532061347888),(473,14794739153262386675778),(476,133056342933609),(489,100949106390483070995275783),(490,423371354281492506),(491,12027664488512367419398),(492,12027736546106405347334),(493,2069018727022511956627962493747206),(494,8412692696942356586638),(499,8486475169637500305608),(507,1094478076094660755),(510,1094503917570736158),(511,62871559107391442738356366),(513,15638077608),(515,1094503917571219657),(520,6752292044732422135854),(522,486440440023949329),(525,1540294300586926150),(527,12175256455500821782538),(528,12175328513094859710474),(529,12175328519691929477130),(541,96218408689806),(543,4464575987180556722193),(545,1058466322915647630),(546,128452353245149422426865676),(548,1026942225639629000),(549,129207784546474),(550,8412526041763293757582),(552,6936818038314403881103),(553,53199082463666751791022216),(556,15906209933),(562,100949253964441708053258310),(584,134156727279763),(588,990912328639078547),(592,1026919682966675598),(596,963152110539021030930667094022),(597,12470404365078758055954),(598,129207784399023),(599,571996609764109536384279568406),(600,581901642305997167627046731824),(617,846779546028294305),(618,100065961238582),(621,1103511116020621519),(627,170161290366630199425215407732145036460061),(628,8707921672962785788108),(630,963836848563445846),(635,11142585555746422120490),(638,118761685827751),(642,1777878),(643,62476231120297846563905718228315865154),(672,2515266406971510306941989988876316),(676,14832844956),(677,102816283861146),(683,124829265653053476420935767),(685,10551947470165694996494),(687,67962582269071984779177599206112215050),(691,2332709864955979300660652827475993),(695,11585118260682304167978),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,15705358563),(703,16242229475),(704,15637995687),(715,102816283877533),(721,16443482301),(725,7969961829223346978962),(736,13282196222757367775272),(737,16443408569),(738,15638003880),(740,202318528970829),(741,1878064824006098994),(746,1094493471136735379),(761,1035926881885814886),(762,15906472108),(771,3367551376800435427685103380448792050972033058),(773,1089988765688963158),(783,8215247437049979877368107939414065),(789,103916399673407),(793,13724918087124272185396),(794,4464580496828504932390),(795,133605830852786),(796,16443654356),(797,16443654324),(798,16443408564),(805,5801299039993146270985138494242830),(807,69823878640316744065187990),(813,28991799358),(814,14351864145614343323654),(815,202868016447591),(816,14499438098204019736582),(817,14647012050793696149510),(818,963869287847886934),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,17614299378252118969355661541422415882),(825,1914089222441615402),(826,3514655),(827,3547451),(828,1466519),(829,14499591230488700059682),(830,209463274078240),(831,3350797),(834,3547409),(836,932341340871843994),(837,14362493014),(839,3449113),(840,3514649),(841,3547417),(843,3468267135425726201894),(844,3547421),(845,3383583),(846,27808651491856696322809878),(848,195616893917576365164294520846),(849,14315123807345938333762),(850,3547423),(852,247606446115881701997610811420),(853,14794739135668052885538),(854,15089720410960399024158),(856,15385107025613780828180),(857,16309330098),(858,2535548816574497813491397035114502),(859,8486529193589360418918),(861,3350823),(862,2028384577127457100133599765872650),(863,224308023312483),(865,8080637777419780669468),(866,3187043),(867,1040450824827379878),(868,1711436585663029308),(869,703177750965524787600633831443),(870,20334755902),(871,13651113095330943262770),(873,1094495119531794579),(877,932356186829086879),(878,3547447),(879,1035928531555958934),(880,7896026206651471290510),(882,3468267139824309649430),(886,3350841),(887,247614002861602096447494873094),(888,3468267142023601274906),(889,118208171532408),(890,927828394320977935),(892,127008761233447),(894,819742004069523484),(897,51681207517201),(898,3219811),(899,1196099),(900,14564360391),(901,13651113095330339184727),(902,3285319),(903,14942313105852063088706),(904,10604396574),(905,15436234854),(906,15052993570294320398402),(907,16241541234),(909,10470178844),(911,1196152),(912,1058459725644046478),(915,15704670314),(916,193520221020192),(917,10551929453568162258970),(918,3481935),(919,3514703),(920,6775131975356348764950071230414920),(923,94905289007684416478355482),(924,50582837084174),(925,414378999843176470),(926,113813011087441),(927,8523413693231168815209),(929,3514711),(931,1040456873416392902),(932,100067236364351),(934,1099011914909573335),(935,3514715),(936,990912328102273181),(937,222108463186019),(938,47833453879327),(943,12987070842173691510864),(944,13577366652532061610064),(946,1582191371073917348503010435743750),(947,100949254004974105169363023),(950,98967590600824),(952,1040450275608510671),(953,1612380482799722594),(954,4103507277820041862967444893888667729357242402),(955,100949106390486919353589774),(957,1040455773099507878),(958,1697916440328028202),(959,3416427),(961,3481963),(964,8412710711340798935190),(965,1035943925054292115),(969,1612355193965133894),(970,1053945129088696474),(971,37783396497475194570670109),(972,113259362000912),(973,37783212025555599678210098),(974,3416435),(975,12987219475803794571294),(976,59380607868960),(978,4464634518032861102097),(979,8597119583838905966732),(981,1053958323832209555),(984,837771247731761298),(985,4612167955269932269616),(988,15975159617400802197518),(989,11326598117525976858630),(990,36574286111353832382849049),(992,1053944579131490446),(993,133605831188693),(996,1094495670428459155),(997,133605831123122),(998,1288059732078305294),(999,102266258841655),(1000,986399381686542483),(1001,1058460275534569670),(1002,100066161844254),(1003,4612167954169078218769),(1008,1040450275608486035),(1025,1196056),(1042,1040449725315375251),(1058,1540278906819895321),(1074,10551947470165694996502),(1076,12215009334),(1078,12483444794),(1079,62871669684270892730925192),(1081,13825622094),(1083,98967590600828),(1085,14630928474),(1087,1876114),(1089,9003105606939157643476),(1091,810743601982406702),(1093,63145348115199028344674593087513133082),(1095,3468267126628559306774),(1097,28412671625756449282711574),(1181,309521584107551009145864208432),(1187,43435675615246),(1188,1504246261309063238),(1189,183623744045126),(1190,196819561537603),(1191,196819561537571),(1192,125359158403281),(1193,37783396492995787353456678),(1194,113813011112078),(1195,91276186993368266130579473),(1196,3383655),(1197,11474154062865580212238),(1198,846779546229465235),(1199,1094493471136465043),(1200,1540278906819895327),(1201,103366643826715),(1202,3449209),(1203,788217906391629969),(1204,14564360401),(1205,1094503917638443206),(1206,34760085716187645504389142),(1207,4464634535077707448352),(1208,7711284022144158908448),(1209,4464634535076902141984),(1210,206716307144807),(1211,8486484160886587252763),(1212,2892063),(1213,106691171848117653227094030),(1214,28723363902),(1215,23287545918),(1217,3468267126628559273998),(1218,27716730942),(1219,544999332894982200),(1220,1558314196654440474),(1221,2914900850256788987918),(1222,23690199102),(1223,51682415722528),(1224,1094503917571113162),(1225,4612167936575013101585),(1226,126453501706321),(1227,86871082934302),(1228,3481959),(1229,34760565381074805980643366),(1230,2028448957264014187361744988487686),(1231,117653516001335),(1232,544999333499224126),(1233,3088695),(1234,1058466873409683663),(1235,4464634540575399854136),(1236,70730683825120790760251596),(1237,1094495670428688586),(1238,14020088505352482938909),(1239,29922832695026112912244742),(1240,309517351944683000478742749198),(1241,3468402264857372786710),(1242,4464575988281746374704),(1243,1026937277300465809),(1244,37783396492986990186774584),(1245,1035945575932575886),(1246,1058448728514674830),(1247,91277699689437103546294314),(1248,1094477526137757846),(1249,309517351538778067464444305422),(1250,1094478076094898346),(1251,2482463),(1252,544999332425220152),(1253,103370832354882263361699855),(1254,1058470170803519662),(1255,87971601735822),(1256,1094478076094701715),(1257,932355637073027214),(1258,101167351095319),(1259,193520354926609),(1260,7895927124159992872990),(1261,990912328638914707),(1262,12618090917005437362255),(1263,932349038459986065),(1264,91277847263391892245962766),(1265,16308986035),(1266,981902926938300506),(1267,986403780672577695),(1268,767575416430541658444316205106),(1269,1094498968695120022),(1270,14020088512500382261301),(1271,1657391190573965353),(1272,1585335794619645981),(1273,120406858768467),(1274,3936246243149934423819615822772047680729530393),(1275,4103507277819778189163996965319822624602521634),(1276,262466865186225991416331452422),(1277,232749654376493142173167067150),(1278,1053929182612791326),(1279,1196156),(1280,36574286102342783025283097),(1281,3514721),(1282,3449143),(1283,73450729886136926427553966),(1284,86322065391674),(1285,3383643),(1286,3468402267056396386336),(1287,2580767),(1288,1094475876803010707),(1289,1040449725382910154),(1290,28186492990),(1291,183623744045070),(1292,12349530258),(1293,391857152744226838),(1294,1058470169796755610),(1295,8966144560948835467414),(1296,11437499272096421175334),(1297,11585361456711785209882),(1298,10588710352276196474902),(1299,3449175),(1300,26296719400029275050680334),(1301,3383639),(1302,711647909250457630),(1303,2547999),(1304,381132867843024945416319464148066944294922),(1305,2028466290842674116885172300431366),(1306,3468267135425726169102),(1307,3547439),(1308,1040432131183337622),(1309,2892119),(1310,3416445),(1311,932341891634380959),(1312,13023680565607273906190),(1313,3468267142023601340458),(1314,12282151058),(1315,102815008776282),(1316,986406526565638286),(1317,103916399476766),(1318,932341340804694166),(1319,360331405865566240),(1320,968376734960574611),(1321,986388934446801043),(1322,1585317652208418848),(1323,3383631),(1324,2892111),(1325,1058448728716075162),(1326,125908511481958),(1327,3416411),(1328,2842967),(1329,1094503917571162290),(1330,968388282987126926),(1331,31435871731111197426368534),(1332,8375655076012326510764),(1333,16242221173),(1334,8486484121853924925523),(1335,8929260079443331440723),(1336,1612355193964904486),(1337,11678138414),(1338,1040455772025569454),(1339,8412701700842472407194),(1340,8633787858466026315806),(1341,15436054633),(1342,8670996655768945770638),(1343,8966081470965593382998),(1344,27506014208585616442236954),(1345,16309330130),(1346,232756605441688001758707834902),(1347,4243215057748434214974),(1348,102816619602090),(1349,102816686727327),(1350,3481969),(1351,15906513068),(1352,1040456873416532166),(1353,3383659),(1354,4612231017211399823434),(1355,1089970077414260853),(1356,102816485294234),(1357,851282596369686674),(1358,12416630957),(1359,8080642281020750913695),(1360,3449203),(1361,8634058125027915120782),(1362,32644945142697761582694417),(1363,3383667),(1364,1053962723422486682),(1365,309521584070553923360387235865),(1366,8486484158686758821927),(1367,16616688732438838669006218255830958086),(1368,299616552599068435315392135216),(1369,226507516346424),(1370,73148498426729119146492050),(1371,828762947488833683),(1372,68725584150560),(1373,113812742193233),(1374,118208171532312),(1375,102816753819802),(1376,1089968428347703312),(1377,2028466291749516060052333485178886),(1378,1044962121573064870),(1379,6862832853051513225232),(1380,86869271273502),(1381,36574286205938771480215602),(1382,91277847263391892178780174),(1383,87421711761550),(1384,13651153631026661179442),(1385,8966135548799832473746),(1386,2951758292564691861526),(1387,121510196510876),(1388,127005942538415),(1389,100615985487958),(1390,986391134678106271),(1391,102266796392511),(1392,711635265403674654),(1393,68312389450507019835555954),(1394,981886985562701887),(1395,1062978719844098255),(1396,1693419988129865753),(1397,124806650757288),(1398,13208332681418425950255),(1399,3121467),(1400,1711436585663037469),(1401,8412557571359201657000),(1402,1058466322848465038),(1403,1058448728716075154),(1404,8412526042313250930856),(1405,194071923327032),(1406,2028392006581302911773276692037642),(1407,202317119217681),(1408,206716307038264),(1409,4243165518152532754458),(1410,14020088509751536091181),(1411,96216797241383),(1412,1058448728581857422),(1413,927808048926761015),(1414,202317119225873),(1415,414381199000338458),(1416,1058470171944501402),(1417,102266796490815),(1418,986406526632845459),(1419,86441553675596823252877329),(1420,986406529451647123),(1421,950347492976967827),(1422,12507342870528068485154),(1423,837768498281513018),(1424,990912328639144083),(1425,1094498968963571890),(1426,37782879880552540019073050),(1427,96218677321870),(1428,846779546095444138),(1429,846779546095444141),(1430,824250002012627091),(1431,810742502202261534),(1432,1040440377788973202),(1433,37783396497499386980827192),(1434,133605830893746),(1435,3039575),(1436,927808051544481870),(1437,84625988077246846295220231),(1438,37783396492988639789695036),(1439,1058466323049865370),(1440,202322018664528),(1441,1711436585058926652),(1442,100617260703910),(1443,990912325216297107),(1444,1035946125889749142),(1445,1094495120404332698),(1446,1657393389530382384),(1447,3449191),(1448,1040449725315760270),(1449,120410617364555),(1450,936862535503962271),(1451,1094498968963571893),(1452,11745247374),(1453,27586958531725566733702461551460960173513735553030),(1454,127005338452137),(1455,1094477526070509718),(1456,102815948423322),(1457,20771641895409547508742027653908070434),(1458,120960976576539),(1459,1914089222441812010),(1460,4612172441825786986525),(1461,103371275130783227919425558),(1462,117661905633431),(1463,193520354983953),(1464,968375087236792467),(1465,1094495120471548054),(1466,69288544881103632464085666617761267746),(1467,1094498968963555482),(1468,1058466322915647686),(1469,93694961032856553415655455),(1470,819723859510845494),(1471,157786227572768),(1472,86441406115155582617075737),(1473,133605830910135),(1474,4929066278123741773621262914387994),(1475,4612231017210527072312),(1476,51683221028896),(1477,2332724719933924086383570313297926),(1478,562999986703908926),(1479,133051511119902),(1480,8634067138824709456076),(1481,567652471836953652352421959925243681923154),(1482,986391685037965471),(1483,193520221151264),(1484,4612231017210392854588),(1485,1630371791766306890),(1486,13356040329),(1487,13356179593),(1488,129207783759947),(1489,129207784677578),(1490,8966135553747701907510),(1491,157786227474464),(1492,86441664356061815668711446),(1493,4464575988281746325536),(1494,1040428282691272873),(1495,1040449725517127830),(1496,129207784538314),(1497,10551929453568162258958),(1498,73450250396906093196755091),(1499,6309349481992537489470),(1500,202317388111945),(1501,932347937874485393),(1502,986376289995956366),(1503,95660598894623),(1504,3468397757408112541725),(1505,133604757151925),(1506,309517956149306867213540851746),(1507,202317388120143),(1508,1585318751183118368),(1509,4464575988280135458833),(1510,1657393389530579023),(1511,28413114347620815381717014),(1512,27918057534),(1513,563001634628829213),(1514,1058470171944542412),(1515,563001636575232032),(1516,8080516174183870578843),(1517,12765709898993713274909),(1518,7600770183740147687454),(1519,4612208495364099768382),(1520,101166882226237),(1521,6174662718),(1522,1693419988130259000),(1523,1000293335139089261252850286626),(1524,309521583849251543470790049826),(1525,1777869),(1526,28454928446),(1527,133605831114962),(1528,1657391190574424112),(1529,14020088512500852416604),(1530,15975159621249294188566),(1531,1040418382992457758),(1532,1022603762376506637685833195594),(1533,8486331036855090659496),(1534,15053106169082238533698),(1535,968374536876777518),(1536,1058472918575866025),(1537,8966176092744169717970),(1538,14020088512500382531669),(1539,93695994050526330485137430),(1540,1094504467595583690),(1541,4612208487667383894048),(1542,12322848430735546228806),(1543,990912328102043805),(1544,990912325216346195),(1545,69823878640316744065188006),(1546,114861530230041754171211821),(1547,1094477525197996179),(1548,13872514559910773325917),(1549,69823878815958778800079017),(1550,100066296061976),(1551,6715425585332479049791),(1552,127008761258150),(1553,16443408573),(1554,1089987120784113843),(1555,73450951463264434129682638),(1556,8929066404872709161106),(1558,8670960626971926970414),(1559,100615985487896),(1560,6369280803736156874078513518837819),(1561,1058466873409659027),(1562,837701420219359255),(1563,202866204213280),(1564,129205167038618),(1565,12987070829528099717152),(1566,916142128071780891859564265587),(1567,120960977158219),(1568,111838699131638170830815314),(1569,8634067138824441004186),(1570,1094477526137757862),(1571,98967590600728),(1572,1053941280395296874),(1573,1026942225773822109),(1574,423388947876921376),(1575,194070782279728),(1576,8560329705972183711912),(1577,13060772240176380764199),(1578,468426041514524689),(1579,990912328638898323),(1580,8929070911221921120426),(1581,391857152744218649),(1582,4280162592940142247998),(1583,127006881423459),(1584,851283146125410358),(1585,563008784273473615),(1586,708130114515642441191771029529),(1587,1094503917571063974),(1588,282281160255261593010900140098),(1589,128658095792295),(1590,1026919682631098536),(1591,73450729886136926427529384),(1592,856682920336854876226505072655),(1593,1094473677444317352),(1594,896335087443214807461178212459),(1595,932332544577454225),(1596,8929282601847367581903),(1597,1044962122311327951),(1598,14020088512500852293692),(1599,932333094467485841),(1600,1657391190238691376),(1601,8080642280471464657010),(1602,1094503917638443174),(1603,8965950886371300622508),(1604,262473514573395310948597170186),(1605,8671010171514288210095),(1606,927840490828922958),(1607,486440440024006673),(1608,8486430115490425069607),(1609,13651153627726985224245),(1610,133603280773274),(1611,8597223195222067519686),(1612,3948013103325701980174),(1613,8634062628074900676755),(1614,824246703410593939),(1615,193528073011292),(1616,309521584070549423609587621913),(1617,1896078671618916402),(1618,193520220766225),(1619,102266259095598),(1620,4612208470622805950493),(1621,5801308935653081399160779732934670),(1622,932333094467453073),(1623,8486484121854260568154),(1624,309521584144417456451582492706),(1625,111611974123661),(1626,206716306530329),(1627,102266795712559),(1628,104575551798932480008347677),(1629,117659958239255),(1630,1053910488633172043),(1631,14161338519),(1632,986391685037899933),(1633,409872648215175194),(1634,100059182276639),(1635,133605831155925),(1636,8117513248419844145206),(1637,1035883993079472151),(1638,1058449279075868826),(1639,1094503917571219669),(1640,1035927981598785678),(1641,12214255646),(1642,262466865186225991416331493382),(1643,120960977551507),(1644,1044962122311000233),(1645,8633913996085943459883),(1646,936862535235526815),(1647,6174523424),(1648,136128068501602596246709990553058151620614),(1649,1094478076094881962),(1650,119857237606493),(1652,103366643761299),(1653,819705164121686048),(1654,86441553689108172293513230),(1655,8523422699330979070151),(1656,13872514559911175979064),(1657,711654505246343185),(1658,6936795525814831874208),(1659,1896072624640639014),(1660,1040455773166624934),(1661,1040450275608436886),(1662,9663946781),(1663,226506643931216),(1664,32342123337931752686624782),(1665,8043492043707663343646),(1666,842269349196808334),(1667,14631010397),(1668,4746593926611233867846533622743072),(1669,711654509138894875),(1670,1504253957890424846),(1671,837769590141607959),(1672,102265050841121),(1673,8486340022608230563896),(1674,6863008549519725232191),(1675,837755298839748666),(1676,100948516031621766676881415),(1677,104576031423286146071388186),(1678,3122240453370060352856836095339397995703648263),(1679,282281160255261575416230772770),(1680,968361891486474387),(1681,8966153565948462940307),(1682,963872585442344983),(1683,8485749997727039873047),(1684,118209782210706),(1685,986391685037899935),(1686,981884786002575423),(1687,100067236266047),(1688,1089984367642452046),(1689,8929278042715825545322),(1690,1089950282781990928),(1691,4464634533976249663520),(1692,990912328639144093),(1693,963870387493060671),(1694,100066228953135),(1695,103366643630231),(1696,7600878270131204579382),(1697,819750799357239312),(1698,8486321992267675230262),(1699,2028466291749516073564784185065478),(1700,15638143144),(1701,13355929156955920621615),(1702,3394592767814343589910),(1703,981871588574732318),(1704,86871887847454),(1705,102815746965650),(1706,1058470170803527855),(1707,1094498966547349654),(1708,68915671597550781978534031),(1709,128649974456375),(1710,8929251051358054056050),(1711,3210093795282249842713),(1712,7896026206651471315090),(1713,8929061902373466046630),(1714,8670987648019868377263),(1715,851272699154243614),(1716,1058472916629209118),(1717,711616573571579927),(1718,1040455770481934478),(1719,968370137823633550),(1720,109415461452999943349174379),(1722,842264950210740366),(1723,3800421136337515839510),(1724,70730536080009972552138919),(1725,115459191160925),(1726,28454928443),(1727,113261912137782),(1728,7600878243190485016591),(1729,932325396946477102),(1730,932325396946477086),(1731,1026919683100868776),(1732,13208386729564038815782),(1733,113259362353233),(1734,927827294809628700),(1735,103365905481785),(1736,8412548564159745613996),(1737,129207985979598),(1738,118761685926067),(1739,833266548055834670),(1740,1035941172315086919),(1741,824246703410618515),(1742,70730646931632093518160014),(1743,8966176069101918019757),(1744,127008760987814),(1745,8966176068552027988146),(1746,93694038682141518159069203),(1747,1711436585662644269),(1751,1099011912090706067),(1752,14905496164052754554914),(1753,846779546229596311),(1754,16443654361),(1755,539805937133561809179447034001),(1756,10603716655),(1757,13356005718149585920047),(1758,56826413437437686773571754),(1759,927841589534507071),(1760,972895731106341011),(1761,118761685672083),(1762,3383358),(1764,14942425704639981224002),(1766,846779545021571226),(1767,981902374900310102),(1769,222109000056931),(1771,2535600817310809674953263623241762),(1773,846779546430840979),(1774,309519467970790291087813050434),(1776,963870386419318807),(1778,123617129618052973334986786),(1781,963873686901047382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c238846f10dd 0x60432544278bb6 0x8cc60d804900ca 0x2a3c22c8477011e) (w 0xc48284270bae 0x16a410885af036e 0x8466d081c3071a 0x23bc5e38ba11295)) (q (w 0x16bc2d883c30422 0x5844ec42118b52 0x12462681010302 0x240413b85311312) (w 0x1774206842b0426 0x196c51b890f0bb6 0x22740018bd114be 0x373c5ef4427836e))) (q (q (w 0x11be487860b18f2 0x2ff446589ed0cdd 0x17fc2dd85650716 0x240c46f84270bc6) (w 0x2a34486890f10ea 0x280c5e88a3d17da 0x19421c5c00312fa 0x11bc3458a7f16c6)) (q (w 0xe2c2fd84890916 0x243c43a890311be 0xc5e88a3d121a 0x6dc44e828d051e) (w 0x325c205808c8717 0x21442d38747033a 0x252c024805d0786 0x1cfa205c905142e)))) (q (q (q (w 0x178c2fa85ff076a 0x10342f085db04aa 0xe2c47784830816 0x196c352821103a2) (w 0xc5f6872d151a 0x227404482910fda 0x17e43204211836e 0xb7458e84aa84ab)) (q (w 0x2f7c32985310a6e 0x317430880a104aa 0x8442bd890b0c16 0x2594044828f051a) (w 0x2f4450a879d147a 0xc12288751206 0x6dc44e890d121e 0x2866f287148113))) (q (q (w 0x1bbc245875f1771 0x7544fb89a10c5a 0x17243c9859b03b6 0x25f454689991406) (w 0x21d448188df17da 0x22744878003048a 0x241c48685b3036e 0x20c2044c08903ab)) (q (w 0xda41be8b430a7e 0x14fc361890083b7 0x76c6f542118a62 0x36ec2e788cb0426) (w 0x2fb45e88783147a 0x243c00182450bca 0xc8212ac1b7113a 0x1a2c0f682eb12ba))))) (q (q (q (q (w 0xa9412c83950466 0x23bc3f684b10546 0x243c4828483091e 0x2241cf839b0516) (w 0x2fb454682551212 0xc0db8a1512ca 0xe5410984f683db 0x224145890f04b2)) (q (w 0x196c51b82551212 0x28544b28bed151a 0xe2e00181b7113a 0x9d402e8adb10a1) (w 0xaa4137832103a2 0x1f44778611116a 0xe2c2bd84b11216 0x180c2de85bb1962))) (q (q (w 0x21d446f81ed0c0a 0xa2c486890f048a 0x9544848089073e 0x2fb4546865b146e) (w 0x28544b28bd10f3a 0x75400181b7113a 0x1c3c6e48c0480fb 0x1e342ff85c90916)) (q (w 0x6ea044c61f0f7e 0x280c3df808913da 0x17946dd87851526 0xe742694089851a) (w 0x296c05589c0836f 0x7561658da315ee 0x322c600829915d5 0x62454481d50afe)))) (q (q (q (w 0x75611884ad036e 0xb2c6d18adb1381 0x9560c88ca883db 0xdf4092819b1b99) (w 0x9541cac8310717 0x36e440781ed0c16 0x24140ea889d1a76 0x243403e80231196)) (q (w 0x1fb44c9883083db 0x6240c0819d0336 0x95601188cb020a 0xe6c1bd8d790505) (w 0xb2c54489c50c6e 0x195c10883628817 0x173c54987bf03b6 0x914165840b0426))) (q (q (w 0x9542f280231196 0x76e03e81ed1212 0x254c4b281d104dd 0x1e6c48387c50552) (w 0x15e430580bf0ca6 0x179412281db1216 0x24340f6890904aa 0x6445b441db80fa)) (q (w 0x22746dc880f072a 0x7b448485e503b6 0x76e03e80231196 0xdc45e5862513e9) (w 0x17944eb87a506e6 0x1fb4418880f0426 0x267c0db8909121a 0x7540c0819d0336)))))) (q (q (q (q (q (w 0x22d469d81050312 0x196443a89051206 0x76c03e80231196 0xe7c6c841d5921e) (w 0xc84055868a83db 0xd841b1822b03da 0x1f401188cb120a 0x75448781db06d2)) (q (w 0x7b416481ae83db 0x75403e80231196 0xd8c097868a83db 0x76c1b480231196) (w 0x7b444e8db9121e 0x6741d2421180fa 0x19143f6832705d6 0x2a9c50187ad13ae))) (q (q (w 0x242c30586110f46 0x243410882a90596 0x7b444e8db9101e 0x243c0ed836903aa) (w 0x1f401186591196 0x19720eac905048a 0x2d9c6be41db822a 0x1f2c26141ed8bca)) (q (w 0x297c44542118c42 0x2a346be4245947a 0x9be2478c3a84ab 0x15a21cac0e30cb9) (w 0x14fc1a886f71406 0x1554011836f020e 0x109e2998cb88817 0x2f02237c48f0c05)))) (q (q (q (w 0x74c18644718046 0x59418a44b1865e 0x4440ed44c384ee 0x75c0e9866703b7) (w 0xd3c2b784c306da 0x19dc36e8a3706ae 0xe52269c0230cb6 0x74c557439581ba)) (q (w 0x13de10a821d03ae 0x1556011821f1485 0x15d22b7c28f1961 0x15522ebc6670d8a) (w 0x189c30845df8552 0x17ee3b481bb0aea 0x187e02c80550cd5 0x9ca168c0b505a1))) (q (q (w 0x4641224627938e 0x15ec3bd42458a62 0x46451182448c97 0x87c1a742458046) (w 0x2f443bf85d28cb3 0x1742ad46af8ae6 0x1b5601189848d87 0xc8a37bc1e51ac5)) (q (w 0x9dc0b581d1019a 0x20f431288408e7f 0x1e6e3dd82ba8ebf 0x4823d1c97b0ad9) (w 0x13d2090c6630d2a 0x1aa3d2c3a70756 0x1240e8826b050e 0x2743cd426b8516))))) (q (q (q (q (w 0xf0c23a409d834e 0x1eee29886548f37 0x203e1e284811435 0x1e62437c0491765) (w 0xe444624799891e 0x2f6a3eac1050faa 0xadc0a448758946 0x1214478488b8a7e)) (q (w 0x22762b4856d0a62 0x212245ac29b0509 0x74413049059b02 0x13ac65d8d6a84c3) (w 0x260602e816a92a7 0x76451a499381ae 0x271e2998b88933f 0x35724ecca831251))) (q (q (w 0x6ac18f49f79252 0x22a44ee88a49447 0x2e5a4eec89f1136 0x1fba51ac483189e) (w 0x2182521c7fb0a62 0x14e438a4a7f9a9e 0xaa41ea45398a7a 0x2a260f48d628a7b)) (q (w 0x2a3e2c585870c81 0x2bde48080e7116d 0x145258ec67519d9 0x2f446268a5f086e) (w 0x2c0064b638a5e 0x2f0608c88ae9743 0x2f1e48d8bd71289 0xf524adc95b0629)))) (q (q (q (w 0x1a5408f4bd78566 0x74434b411f8cc6 0x2f6e24085648d2b 0x301628a8b8b0a25) (w 0x2cba60dc2c506c5 0x23e21c0c38106fe 0x2c38d4c2b8bca 0xacc25186149877)) (q (w 0x24fc2988916989f 0x325e2bd84e89917 0x149a65cc98906ed 0x126c4ce45278a56) (w 0x34ee0c3882a99cf 0x32aa6a7c1d91b11 0x214c419805d030e 0x23626aec8cd11e2))) (q (q (w 0x1f6a6b1c8d317ca 0x35726b5c187031a 0x156c4304d7399da 0x33cc3ee4d7991b6) (w 0x1744254cf39ad6 0x16446364d6b9192 0x61c5d44d81871a 0x35ce6b9882a9b23)) (q (w 0x2ae445b4cab9956 0x36ae005887a9b53 0x62c3ec82a3188d 0x61c3fe4dad831a) (w 0x35466a88dc78316 0x2e9a6e5c0ad01e5 0x32aa5d3c9930906 0x1b0c3f74cab9b72))))))) (q (q (q (q (q (q (w 0x46446c4dcf8fce 0x244c6d54dd19236 0x2e863f88ba09b57 0x33f43fe81950fb5) (w 0x212c6b58d7299fb 0x375629f883e9ae7 0x3766417853f11fd 0x15b42b485311b15)) (q (w 0x37566ea89449bbf 0x404096816910a5 0x23641aa8be69bc7 0x156c069886b118e) (w 0xd562c5816b02d2 0x1f621c4c18d0711 0x2f9e1c487dd0316 0x379e47880530fdd))) (q (q (w 0x1fbc6f3829104e9 0x37a661588fe9bcf 0x36826f5cd071711 0x6444174ded862e) (w 0x14c440f4def901a 0x290c0ca88111be3 0x37d65c389f69be7 0x24626fbcbe31bdd)) (q (w 0x20cc48e8879056e 0x23da6fcc8e11236 0x203447e87eb1796 0x23fc61586569bf7) (w 0x56427280c89bfb 0x2dfc432415982a6 0x3cc19044e58a62 0x16408886b496ff)))) (q (q (q (w 0x260c447848b00aa 0x37fe46e887111e6 0x38063ab8db91309 0x67c701c2a30749) (w 0x223c5138b6a9c0b 0x272a5b5c0d7142a 0x272e50a8983144e 0x272a703c42b1399)) (q (w 0x14ac5b54e0981ae 0x18145f4860296d7 0x38362fb86409c17 0x383e50a896517be) (w 0x2e9e0c58ba711fd 0x272e4c7847d1395 0x139646484e511e1 0x36e437a87990f45))) (q (q (w 0x62c5b58b888f47 0x2594267850696d7 0x16cc4d0848b087a 0x141e4c78b89142a) (w 0x367a708c57b1705 0x36e45b54e1386f6 0x2ae444988f09c2b 0x272c06b818b174e)) (q (w 0x35c0c58db91c2a 0x38561758bfa974f 0x7a41918dcb063d 0x714544857e9b97) (w 0x27ac18e8b229c2f 0x2a0c2bd8da11806 0x2dc45114e198976 0x387616681ae9c37))))) (q (q (q (q (w 0x137c1f34e1f9c36 0x331c2844e21876e 0x388671085c29c47 0x388430e83191691) (w 0x2e42712c4bb1c43 0x138e2e183bb09c6 0x2e9c6dc8e1f00f9 0x38a6241898e9c4f)) (q (w 0x38647124e2b91de 0xb3418c8a449c4b 0x12ec71284e30c3a 0x62c6dc8e271c56) (w 0x2e9c0ea44e3974e 0x389e33c83229c4b 0x38ae19e81e9168a 0x2d24716c0ed0379))) (q (q (w 0x138c71284bb1c56 0x123c14889c289c7 0x389c5fd49c3809e 0x136c2e14e2583de) (w 0x187416681be9c4f 0x389419d8aeb1c4e 0x10ac4d28e191746 0x6c45484e198976)) (q (w 0x2ebc1f1877101da 0x27ac33c8b229c4b 0x38944f5c57d17de 0x386625d8a831c32) (w 0x6c226dc4db0c79 0x26945d184db1b5e 0x38944f584bb0856 0x2a0c70c81c5067a)))) (q (q (q (w 0x98c27181d50976 0x1d5c5cb44db974e 0x23bc29886c30d36 0x138e480890f1196) (w 0x1a946b988651ab9 0x14c434e46c38ec6 0x1a766d58877163e 0x36e468386c30ad1)) (q (w 0x9d41488dce8d87 0x15b43b18a370d4a 0x36e437a87991bf6 0x32ac6388d5c91df) (w 0x1d8c3ab86a51416 0x36e468386c30ad2 0x312420b869c9203 0x2472487cdab191a))) (q (q (w 0x15a46ef8a43113a 0x14c408c8b0e913b 0x62c6d58877163e 0x2c3e6bc891c93d7) (w 0x31c619d8d87190d 0x15ec655c1ab1b41 0x25ec44e4d5d897e 0x23fa4bdcdb90dea)) (q (w 0xe0c48744e589ca 0x2a1414583a5070a 0x7444bd819f09ca 0x1396190831f019a) (w 0x357427286171955 0x24045d384e3097e 0x243e0c584db092e 0x16b402084030f4d)))))) (q (q (q (q (q (w 0xc9406684fb12f6 0x37b2201c4bf0356 0xe7c4f584030c2e 0x2404487833b0742) (w 0x2e9c26d84e3092e 0x139436144038316 0xc8431080cd0af6 0x1e9e1c28e0489cb)) (q (w 0xc8c487c5a50a05 0x1b0c3d3897a950b 0x2a141f08e228d87 0x1b0c066850309fe) (w 0x2a0c27282c11b0e 0x137c2ea81be87c3 0x31c470e861d0b86 0x138c2018a8307c2))) (q (q (w 0xf860c58ba709b6 0x234c46c83551341 0x9d4477811903f6 0x7440b48b0f1bce) (w 0x1d8c1918a370d4a 0x1b0c37a889d019a 0x24044f587a70476 0x1b0a1aac18b1b72)) (q (w 0x2a0c5a48d87019a 0x2fec1608355092e 0x2e9c26d84e304c6 0x27aa1aac3e10316) (w 0x138c24b84bf037e 0xcec0c58ba709b6 0xf841aa8e2106aa 0x62c5d384db09c6)))) (q (q (q (w 0x185c27d85ae86ab 0x100e1668a4487c3 0xcf471684e58642 0x62c27183550d87) (w 0x290a1aac4db174e 0x15b42b484db891e 0x236c08c891c89c7 0x16b46a4877091df)) (q (w 0xf8c511831d07c2 0x6bc5fd43e181da 0x75413180ed07c2 0x14021f0cba706aa) (w 0x297430b89019522 0x7bc2ca8baf07c6 0x7541f083210646 0xf861aa8ba704c6))) (q (q (w 0xac5cf84090a01 0x3b40df8c868813 0x1b7a4bdc33b0632 0x29124f5cd570af6) (w 0x15f45d78a23897e 0x25ec2018d5713d6 0x36e413183e100fa 0x23321aac355174e)) (q (w 0x322c32c88db0a62 0x1f4716835487c3 0xcf42728ba71b72 0xd0c5a2435586aa) (w 0xcec6434343838a 0x2e0c5b881b08807 0xb2c709840300fa 0x25ee07681b089cb))))) (q (q (q (q (w 0x2d7c2d28a230a05 0x18dc2be89eb92f6 0xb2c272825b00fa 0x2e9c6dc826306aa) (w 0x14fc0838b2486ab 0x21dc6fa876c89cb 0x2514205883e9447 0x26342714a8391b2)) (q (w 0x15b42418dd8964b 0x1744a34b458ad2 0x23ec5c388fe928f 0xf8c52e890096bf) (w 0x1d7c4ba88389203 0x23246ff88fe973f 0x6fc34e4c878906 0x284c5bc840d0382))) (q (q (w 0x15b423e8c8707c6 0x62c6dc8e010ad2 0x15a4643856c8d3b 0x1dc2509cdb91c02) (w 0xf8c52e8a91197e 0x284c643cda10b2a 0x3340c5869d0af2 0x352655c887a8d3b)) (q (w 0x36e45098e0713fe 0x3576131857f0316 0x67c04380430861 0x2e746bd852309c6) (w 0x280c23c847709f6 0x11f429580490202 0x2e244c1888f12fa 0x1a746ae8a13131e)))) (q (q (q (w 0xd540c580cd01da 0x10c65d38db900fa 0x21c446e86b511fd 0x15b4241848b11e6) (w 0x23234ec98d0ad2 0x1ad61d0839f0812 0x1e9c04384590689 0x140c6bd8b9d033e)) (q (w 0xc8405a80b1150a 0x15b423e87990d6a 0x2914038898d0ad2 0x1f4218818b04c6) (w 0x37aa043cdb9174e 0xc841d0839702ae 0x151c41280b50152 0x25a45bc87d3098e))) (q (q (w 0x2ebc1f1850109ae 0x1f41aa818b010e 0x21e2188ba71b72 0x67c0ab839b0119) (w 0x29c2818d7b173a 0x1ad419080b50162 0x15b4295847d0f32 0xd40b446b58ad2)) (q (w 0x1d8c51b86a504ee 0x15452280710d6a 0x284c06780d30d3a 0x36e403e84310316) (w 0x36840e88263174e 0x34e1aa80870af2 0x34c34ec5951201 0x1f41aa80870af2)))))))) (q (q (q (q (q (q (q (w 0x21e2188ba71b72 0x2e1a069ce2911f9 0xe5c0ab46b5864e 0x7bc05880a70646) (w 0x341c0cf8ab50dbe 0x98c5c4852b164a 0x1e2c24c86de8fa7 0x2e2429587d3156a)) (q (w 0x10c46dc83550316 0x2a22043c263010e 0x38b40434431838a 0x67c1b481568933) (w 0x35ec1c684e307c2 0x29c3c582330a46 0xc8455a82a90162 0x280c33b852b0932))) (q (q (w 0x1f44be865b1712 0x70c5d3818b1b72 0x21c19e84311c2e 0xe32043c26306aa) (w 0xb2452242338466 0x23f224cc36307c3 0x25ec65544e396be 0x6ac191478b81da)) (q (w 0x169a3e9c3210592 0x38a464649018b1e 0x5a408084989427 0x120c2b687630d4a) (w 0xc9c1cb84e300ba 0x36e403e878b0fa6 0x62c5d38355010e 0x1f44bd8c868933)))) (q (q (q (w 0x4e41af84c689c7 0x11cc5bc83170bb2 0x14244b483970d8e 0x14042bc84d70fa6) (w 0x1f41f1869d175e 0x2e9c6dc849909c6 0xc8a1afc08706aa 0x34d44ba41ef83de)) (q (w 0x248224cc7f9132a 0x1db45798a971342 0x6b41b242bd857a 0x3344478101098f) (w 0xaf40f784e386f6 0x138a0f7cbfb0592 0xf8436f42bd81da 0xc9c19d8a23057a))) (q (q (w 0x98c1af807d03de 0xd545d3818b1b72 0x67c1d241ef810e 0x26345a242bd86fa) (w 0x1e8c15282bd06bf 0x38b432743e19b72 0x138e19e81c70386 0xcf41f080cd0fa5)) (q (w 0xf860c5808703de 0x13ec15282bd1af5 0x12402784790932 0x260c23e87ad0202) (w 0x263c5c48985111e 0xf843e9833d019a 0x7bc19e807d09c6 0xd545d3818b1b72))))) (q (q (q (q (w 0xf8c280407d810e 0x7be4c28ab2810f 0xd5627f87090a05 0x23321f0c5b303dd) (w 0x67c0ab44e39a2e 0x1b7e1528e148d8f 0x1f44278db91c51 0x7b42dd8ddc8e13)) (q (w 0x87c24180f717c6 0x36e42ca83fd10b6 0x217c4308855109a 0x192467f478b8c12) (w 0x16cc4d08be3130a 0x1e2c42c47a38906 0x2184425885f0f46 0x2cd23c5c07d1b72))) (q (q (w 0x2d041d2498d9bda 0x10c43208d6717d2 0xccc29b878d0f5a 0x2e1c5f18985064e) (w 0x21643c5885d1592 0x3544241885f0f46 0x21346dc87090302 0x1f442788611086)) (q (w 0x19441b68dd68e13 0x28f46dd89ef1686 0x1d743ac8a93151a 0x1e2e2f285690eae) (w 0x14dc4c78c6903d9 0x216c10f878b0a76 0x21346dc860907fa 0x217c43088551086)))) (q (q (q (w 0xdb40dd4a238b2a 0x1efc6e48bc50ca6 0xcd4199848b0a6e 0x2e1c4c78b89130a) (w 0x2154421884d1592 0x6ea542c85f10c2 0xcd45f88dc9051a 0x18bc324848b0f1a)) (q (w 0x263c5c4898503de 0x288c42c85b31342 0x21346dc8a8510ba 0x217c43088551086) (w 0x19bc14681e29447 0x27bc4f6876b0d76 0x28dc3c687bf039e 0x87c32d898503da))) (q (q (w 0x18241fe885b0bca 0x21544218db90602 0xff62ca885f10c2 0x25f45018e0f0ac9) (w 0x158c5e286028d77 0xe9414586bb0a6e 0x10c43208d670b76 0xcd4199878d0f5a)) (q (w 0x2b245c38985064e 0x21346dc83fd10ba 0x354442f88611086 0x1f44258a230302) (w 0x2fec1608b2e87fb 0x11e453f8c9e8863 0x15c43c983c315ea 0x2a1639085f5068a)))))) (q (q (q (q (q (w 0x2a1442d85df0685 0x10c415283a506d2 0x21743d38daf1b0a 0x2b245018b4f064e) (w 0x25f450a81ef0c46 0xff442c85b31342 0x6046a883890fba 0x98c384885f1446)) (q (w 0xff603e884b1b72 0xc84218c0ab0359 0xb2c525836306c2 0xa3411f81e28bbf) (w 0x2f140dd86530d72 0x1efc24585371b92 0x2e2419a8333146e 0x2e1c32d8985131e))) (q (q (w 0x36e4180885f1592 0x217442a8843109a 0x1f443083fd0bbe 0x376c0d641e38b2a) (w 0xa941758b2f06c2 0xdf43ee83a50546 0x78c0c08d510712 0x78e1fe807d10ae)) (q (w 0x216442f8ac91341 0x36e42ef885d03c6 0x216a0f1c07d07fa 0x38444e28571176e) (w 0x36e45c3885d057e 0xcec597837b064e 0x78c42f83fd067a 0xafa151c07d10c2)))) (q (q (q (w 0x217415fcd9f0afa 0x217c1bd82a3170e 0xc9c19d833d165e 0x1f46dc886103c6) (w 0xe0c6a8407d87fa 0xa4452041e3988e 0x8ca151c04f16de 0xaa420543358af6)) (q (w 0x7243d386370ffa 0x74415187d9066a 0x36e4131857b1b42 0x2dfa151c81f1012) (w 0x311c0cc82c11c3e 0x14ac29887a71022 0x13943c587d90ffa 0x36e415188191386))) (q (q (w 0x202440088130b2a 0xa8e03e881d103e 0xa8e15186c31b95 0xa2c18f821f0d29) (w 0xcd41d282c11032 0x36e413181e3188e 0x1e9c0c0807d1012 0x155440c43fd9aa2)) (q (w 0xe941548369066a 0xff40f482a5063e 0x6346a887d90f4e 0x98c40482a30302) (w 0x17942fd42a380fa 0xcdc0da89ed055e 0x16f46e486eb055f 0x1efc3ce86410b76))))) (q (q (q (q (w 0x26145e886bb0f5a 0x206c40e8625170e 0x20044058809103e 0x36041a243359026) (w 0xd161c1838515d6 0x36e418082a30669 0x1cfa151c59500fa 0xe9219ac18d009e)) (q (w 0x16cc57f43fd8516 0x205c4c2878d09cb 0x1f46dc881d0fb2 0xa9c12782588bf7) (w 0x17ea153c345074a 0xb0462343458546 0x17c45dc45fb97f6 0xcdc37486ab0766))) (q (q (w 0x25d40f7862d0c5e 0x1e342d985c90f5a 0x1e9c2fd81f5130a 0x202c40088130602) (w 0x36421d9c81d102e 0x371c3fe840b13aa 0x206c31289a08bf7 0x25f433a85fb0766)) (q (w 0x202440f881d102e 0xa8c03e8db904c6 0x61c54142a3868a 0x17945f84345907e) (w 0x17ee3fd87f50767 0x234c49c840b1071 0x1a562f28d328817 0x24d449986250d91)))) (q (q (q (w 0xa8c3ff46c39272 0x22430342a380fa 0x1e343df89ef13da 0x36ec3c38a93146e) (w 0x15ec40c821f0bca 0xc042ca898d0ae2 0x202c40088131b72 0xcec623823b103a)) (q (w 0xa8c404881f067a 0xf8440b408980fa 0x20741938db90112 0x206a044c07d0546) (w 0x36e40448607970e 0xa8c40f881d064e 0xa4462a408980fa 0x1b2603e881c8547))) (q (q (w 0x200a374c5e517bd 0x1c2616583630252 0xcd46f182130341 0x6866dc804f04de) (w 0x193c623895d0381 0x1f6415e87a705d6 0x6861be88150342 0x6840e181e91825)) (q (w 0x19d44c28757102a 0x22432d8a3712fa 0x2e220d0c07d1b72 0x2f4c3fe41e99b72) (w 0x207c6dc81a1066b 0x1b7c15e41a180fa 0x26143c684e50fb2 0x20540448db904c6))))))) (q (q (q (q (q (q (w 0xcd436fc07d102e 0x207c3648db90342 0x4b43fe41a180fa 0xd8c298853f1022) (w 0xdec40f82cb03d2 0x68419d833d188e 0xd8a0f4c08900fa 0x7a430343359412)) (q (w 0xc9c40f86c91b72 0x269a0d0c07d0342 0x7a615f881b0c4a 0x181e6e3837d0e11) (w 0x193c384cdb3063d 0xdf41d287a705d6 0x181c40d86b505d7 0x6343ec881f102a))) (q (q (w 0x311a303cdc70302 0xc9c19d833d03d2 0x181c40b85b30dbe 0x207c0d08dc706fa) (w 0x1b24044807d1b72 0x6862fd87f28113 0x30ea0f4c1ad0bc1 0x123c24c4607906e)) (q (w 0x12664c287ad131e 0x380a35ac9951699 0x11bc3fc46c986f6 0x1f404487fe88df) (w 0x362c29f8d8c80fb 0x10562f284148113 0x1e6236fc48f0fb5 0x1b7a39fc47d08f2)))) (q (q (q (w 0x1fea3c3c98f17a6 0x33f43c5c7870e06 0x235414884148fb7 0x236c20ac8090fce) (w 0x21ac44588d8934f 0x270e01188c7119e 0x8ca4eac2a30ff5 0x8ce0cd82a70386)) (q (w 0x1f4153ca111431 0x1e1c53d89d49423 0x6c4119478799fa 0x27566cd8a188467) (w 0x1f6e3ed807d0336 0x20ac0cd8d9b0465 0x1f9c46b84151386 0x28443ed802311b6))) (q (q (w 0x2f8a119c07d04c6 0x341c5c48def1a0e 0x8cc0ce89d4882b 0x14fc59e47db80fa) (w 0x27fc38d871f0046 0x1c6c1b7871710da 0x2e224e1c86d13fe 0x2adc4e149d59bee)) (q (w 0x1f40ce87db1422 0xc6459a42338466 0x49c6a447db8362 0x65401187db02f2) (w 0x200c006886d13fe 0x1f40cd8d9b0466 0x26362bd898c8fb7 0x269e4d380230f15))))) (q (q (q (q (w 0x269a508c3a10465 0x1f6c67e833d131a 0x8c3c3498d8466 0xc9c3ed898d1a26) (w 0x6fc63847878466 0x366c3edc87f067a 0x294c3ed498d833a 0x64469b49a7833a)) (q (w 0x8c40488d91056 0x18740328623082a 0xb3464e80b302fa 0x67419387db01d2) (w 0x1e1c4c689a71a0e 0xaa20ac23300fa 0xae042808b080a 0x21b44ff8023170d))) (q (q (w 0x1e5a042c7170e3e 0x235c46c882b0c4a 0x212045c02311b6 0x22c3c544059b36) (w 0xc9c03e840519fa 0x1e1e50884150466 0x22e0118d110115 0x2752202c19d0809)) (q (w 0x4c40be8d0700ca 0x22c0ce80e9193a 0xc9c03e8787080a 0x10144e184150466) (w 0xc9c20a807d0f0e 0x25b443d42338466 0x3a4066871715b6 0x97e12f8458880b)))) (q (q (q (w 0x36c220ac0690e21 0xdfc6ed44598346 0x1e1e180895286ff 0xd4a1a8c02306a1) (w 0x8c1a743538046 0x1ab601186ac869f 0x1ada4a9c02313c1 0x15743bb46b79242)) (q (w 0x11962ac84648eef 0x2572213c54f084d 0xe44632495d815a 0x1160e4804492db) (w 0x9ba4c6c5531791 0xfe41ff426f8a9e 0xffe0d286bc87f3 0x1e5a35ec1a515f9))) (q (q (w 0x6a46eb47978322 0x270e1658da2934f 0x264a27bc1a709ed 0xe3c4cf455d8aba) (w 0xd5e01183569327 0x2aba2a8c5510acd 0x15844494567834e 0x1bc601186f08ac3)) (q (w 0x3422449c38f12b5 0x8c618495b8046 0x130e1c984c2933f 0x9124f0c9111bf1) (w 0x153c4e342458a9e 0x271e2bd86188a9f 0x112508c19b1779 0x8c60340458336)))))) (q (q (q (q (q (w 0x12c61c784b09447 0x2dea2a9c55317b5 0x156468d4a418722 0x1966011865894a7) (w 0x15724d3c58b134d 0xe4c2b0455d8726 0x15662ac8c048ac3 0x11a22a7c1870a9d)) (q (w 0x29445224a83890a 0x2a261648a18950b 0x310a557c0e90359 0x2aa426284d90776) (w 0xe745448362898b 0x4bc50c4a898466 0xe8403e82331512 0x101620281789513))) (q (q (w 0x2c0c38b4ab39a0e 0x4040978a470d16 0x1c6a202c405156b 0x5e464e8c2f0322) (w 0x2acc6838ab495b7 0x2ace119807d1512 0x2ad6092837d1b99 0x5e464e8aaf1aa5)) (q (w 0x33f45594aaf8266 0x8cc5448aaf156a 0x25d43894ab380fa 0x30bc3a5864f12ca) (w 0x189425181910a26 0x27fc38b871b10fe 0x4bc523871f0d16 0x341c2028adb0202)))) (q (q (q (w 0x2ad45578ab30d92 0xa9c544823300fa 0xc641b1464f80fa 0xc66092837d02f2) (w 0x1a2e38d81911005 0x341c2028adb025e 0x1f418cc319155e 0x10163278a890466)) (q (w 0x37344e2812f0359 0x1014165840306f6 0x8cc03e8a890c9e 0x8cc5448a84880b) (w 0x1f603e840501de 0x2c7a119c5b318a9 0x2022202ca130046 0x246a327c7e7032a))) (q (q (w 0x139648a87ef09ca 0x1b261908c251691 0x1d2e0778ab71489 0x1e7652f879d1725) (w 0x216243fc12d0a95 0xf3c4644a1397ba 0x2a1606b8ba8948b 0x29ea2abc47d0aad)) (q (w 0x33b253dc1ef170e 0x2474420804f030a 0x6166dc88610ff6 0x2a261bd83790ed9) (w 0x2ace1bd837913ed 0x245255ac37d1981 0x2ade2798177079e 0x27bc4f685851a3d))))) (q (q (q (q (w 0x237a56dc5e51b76 0x9741c647a58f4a 0x28ac0bb889e95fb 0x197e32f8bf095ff) (w 0x24820f9c1f312e9 0x29ac49889291276 0x197a498c2a915e6 0x249232fc5e50c4a)) (q (w 0x3682498caf31262 0x8cc3f3493b83d6 0x263a581c02311a6 0x1df2592c1810f32) (w 0xee23bec5e50ae6 0x234a1dcc1ef14f6 0x235446d88d70cbe 0x207c0838b808cbf))) (q (q (w 0x26842f2860b10c2 0x1b0a53dc02317e2 0x24fa59ec93906de 0x2fc44d08a7b0d2a) (w 0x19d40118b9f167a 0x25f43c687ad0f7e 0x197e32f8023130a 0x41e0118107111d)) (q (w 0x23341e78c791191 0x1eb4515817709e6 0x234c692862512ea 0x236446588db11ae) (w 0x32a435d46958afe 0x181c54b88770a7e 0xda41be837906f6 0x20ac3128ca88c0f)))) (q (q (q (w 0x8c30388db11ae 0x8c41c6460786d2 0x2a1440f46bb86f6 0x19d45cf8bd310c2) (w 0x232e4c2897d0f5a 0x1f144b289750be5 0x2a5c43b85e50ca6 0xda41bc837b1892)) (q (w 0x179431281f28f8b 0x235446d88d711a6 0xcdc5428b8e83e7 0xb94149867b0dce) (w 0x2e7c0fd860b1a6a 0x1eb41dc89a1151e 0x253c4be8675130a 0x8c50a8b4f0b66))) (q (q (w 0x8c4c287bf0d86 0xda43e2865f03e6 0x2a2408388d883e7 0x20fc40e885f01ae) (w 0x221a083c1f3121a 0x7ce653837906f6 0x2c32305c7c51511 0x216232fc5fb0b66)) (q (w 0x234c40b8839150a 0x2a1442f46c3920e 0x243440e88d9107e 0x236c5e9882a8dcf) (w 0x241e5b787e68f8b 0xaa44ac8773063d 0xb8c35e47738f1a 0x194c32181f90072))))))))) (q (q (q (q (q (q (q (q (w 0x25942cd85cd0b9e 0x1e444ac8a93147a 0x1894300878d0f1e 0x229c2d985e50ae6) (w 0x22ac45688a51152 0x96c31b478f9142 0x1fca3c8c2cb0afa 0xecc6244a7b8522)) (q (w 0xa6414e828b0d6e 0x190c2d985f28767 0x9541d94a85952e 0xa741318b1f028a) (w 0x1dcc5f843b38532 0x15cc2d985e51562 0x235c46a88d30c4a 0x1c9a3b9c02311b6))) (q (q (w 0xffa558cbf10bca 0x173c5f881f70072 0x2a4c546859b0b9a 0x1eb43da82dd12b2) (w 0x2ccc11d8d631596 0x18942d985e50ae6 0x233c46a88d3163e 0x1ed601188db11ae)) (q (w 0x3340778b1710c1 0x1fec190891d103e 0xecc15082c116ae 0x323a077c8db0afa) (w 0x1fe44a285e50516 0x18142b785fe9597 0x16cc4a6894f0c86 0x16cc24780c28adf)))) (q (q (q (w 0x235c46987e70c4a 0x1bde0e286f68c87 0x33e434e8207190d 0x60c40e469d98f6) (w 0x253603e88ac8307 0x1bda58bc1e5063d 0x9a44d046f7867a 0x2362599c85f10b2)) (q (w 0x234a581c0231606 0xd3a119c8d90466 0x1f6259ec3690426 0x1e643f687dd1c12) (w 0x280c4c78b6f08fa 0xf8436147ed92fa 0x7443e04b418dce 0x2d7e0c080c2968b))) (q (q (w 0x209c29f82b70e51 0x2d7c24787e3033e 0x229445485b30c4a 0x1ac45088631132) (w 0x6044a6807d1156 0x209c15b8a5496bf 0x6040cd841103be 0x295644c88631142)) (q (w 0x169c40283c318b5 0x60424780c30b62 0x14fc2734b7b8c4a 0x5dc154833489cf) (w 0x15c45158aa70c22 0x2dbc5bd80d70eae 0x209c0cf87e3100a 0x189452a884709ce))))) (q (q (q (q (w 0x228443188991152 0x75403e88ab00d6 0xe740c08341129a 0x3b450c4a5596be) (w 0x29541d08b5f8fa6 0x2714218836294ab 0xe8452a82cb1382 0x155c44f4431873a)) (q (w 0x1044557856513ba 0x2dba2abca2b1152 0x61c27349dd831a 0xb740fb86bc89cf) (w 0x18442cd85cf0072 0x17942b98a950ca6 0x16cc450878f114e 0x1eb45538a9312b2))) (q (q (w 0x22944ba87af147a 0x7de45588a90c4a 0x14c444d8c2d113d 0x30c2b484830a56) (w 0x155c42381f7177e 0x25d43d687b71406 0x10c41a088a50b66 0x22ac454862503aa)) (q (w 0x31020fbc94d00fa 0x1d642518aa70f3a 0x159444f876b0eae 0x10440ef8aaf0d5a) (w 0x7544a6830102ba 0x77e2ca806b1152 0x25cc647832707f9 0xcd21fec18d091e)))) (q (q (q (w 0x35c18b8a2b02ee 0x19144028da10f5a 0x1f8c1758327067a 0x15e445385e507fa) (w 0xdf431288a30682 0x226445484e7104e 0x22ac03588a110c6 0x13c424d8be8862f)) (q (w 0x28ac40280d70666 0xff44b980c30eae 0x218c0c6848f13ba 0x2bfa19ac6251132) (w 0x30e43d680d7025a 0xc9c6cb8645100a 0xc5c19a87e305d6 0x211c273882706fa))) (q (q (w 0x22a431281f703be 0x228445188631132 0x75403e88ab00d6 0x1d2a06bc431129a) (w 0x2ffc3e941df80de 0x14c461e889e83ef 0x62c69b8aa70a56 0xc9c32288050f5a)) (q (w 0x139c413837d03ee 0x189444c88631142 0x77c423894d1152 0x35c03e88ab00d6) (w 0x2dd45b440d78862 0xf2c3b7853f030e 0xdf4533859b104e 0x177c0e881f506d2)))))) (q (q (q (q (q (w 0x31bc2b883a5019a 0x281c4e082a7188a 0x22944e18b830b66 0x226443188ab0f22) (w 0x1c3c244856483ef 0x18bc2dd81bb1b92 0x32d432286470c5a 0xc9c4b28a03100a)) (q (w 0x173c1d287810f0a 0x15c411d8213049e 0x18dc44385e5138a 0xd0c12d88a703e6) (w 0x218c44c81f71c22 0x1f4455806b1142 0xb2c218894d03aa 0x25ec4e041f381ae))) (q (q (w 0x35c3c889c31706 0x27ac31b41f783e6 0x7cc0fb8e1104b6 0x1e4a06bc0d70596) (w 0x1f465341f38786 0x2b2459940d781ae 0xe8450c41f790ba 0x93e4ae80f28477)) (q (w 0x93c19082c90475 0x8ee1d0839d1516 0x96e11d831902e5 0xa9e57989311259) (w 0x3cc08382c9162d 0xe92083c301049e 0x93e35d823104b2 0x93c12d8cf3020d)))) (q (q (q (w 0x41e06b857f0476 0xe940a381e50c15 0x8ec12781070542 0x41e3e980d70afe) (w 0xa9c18f827906c1 0xe941458299053a 0x15fc127810706fa 0x2a12083c0d70476)) (q (w 0x31242f988770efa 0x84c11589f70eda 0xcf41cb80271b7a 0x8ee193833b073e) (w 0x31ca083c0d7020e 0x794384837906f6 0x93e16589c1188a 0x93c1cb82bf0805))) (q (q (w 0x2d7c083424f8596 0x8ea083c0d7049e 0x41e06b8107049e 0xe5c534822b1b79) (w 0x41c05f8ad9073e 0x1dcc46c40bf81ae 0x27740d041078046 0x24f42f2846e8343)) (q (w 0x2b450c423b928a 0x2a340d0823a849f 0x41c4be8bed1406 0x9e40be838d03ee) (w 0xe8c145832304fa 0x2fc06b82a10532 0x682127c24f0afe 0x2fb4546897d1406))))) (q (q (q (q (w 0x68418d81f68343 0x41c5f68a8d0476 0xc7c13e8279071a 0xa64145824f0642) (w 0x15fc05f80d70542 0x24e435a8932820f 0xecc3b641a18cbe 0x234a127c29d0532)) (q (w 0x25f401188db1562 0x13c43a08743151a 0x236412a823a84b7 0x33424b80af04b6) (w 0x93c1608d570c42 0xa8414580bf03aa 0x8ee2be810701ae 0x8ce3f3864f0465))) (q (q (w 0x3bc5a6865f1265 0x25f45f68675151a 0x2b2a077c2a10516 0x3bc49e87f90712) (w 0x9f439f82330046 0xc84310831f09f6 0x8ec3a5824f0582 0xe8c14580bf0afa)) (q (w 0x3be08380d70542 0x35f43f88a8d1619 0x1adc3b68d870b66 0xa6414582c1163e) (w 0x8ca11dc29d0542 0x2ac00642338046 0x33cc5998157031a 0x263c2b2852b0636)))) (q (q (q (w 0x187439f862305fa 0x13c427984970786 0x35c4be87431406 0xe8c1458233019a) (w 0x2bac13e83210542 0x8ec18f8279071a 0xa6407780bf020e 0x3be0ea80d7053a)) (q (w 0x41c077823b1c35 0x236a077c0bf01ae 0x8c083c8d90c86 0x60424c42338302) (w 0x8c24c42338466 0xe92083c1070477 0x8ce05f80ef0466 0x21ac46b84e71055))) (q (q (w 0x8c46d88cf118e 0x93c46587c4849f 0x360c23c425583aa 0x135c05a835f12d2) (w 0x16741e185010a06 0xc741278a15169e 0x16cc12a814703a2 0x6740fb83450816)) (q (w 0x98c1548233033e 0x3bc1d2818101ae 0x954373424f817e 0x35ec2b487630d4a) (w 0x386c07980af0156 0x8cc0cf819d03ee 0x60405f824f0642 0x1c0a119c0ef074a))))))) (q (q (q (q (q (q (w 0x93e46c87f90046 0x1dd212ace1d0465 0x1d7453380c3151a 0x241c14a85b3091e) (w 0x231c43588d30fce 0x96e0118b0311b6 0x272c501819b0f3d 0x604592897d0f16)) (q (w 0xe940c080bf04b6 0x74419080cd01de 0x93c0ea8255063e 0x3bc1d28181017e) (w 0x1b9a127c2551c36 0x1a944b286c312ea 0x35ec2b487630eb6 0x36bc05780ab0c46))) (q (q (w 0x67470e832101e6 0x604119824f033e 0x386c05f80ef074a 0x2be2077c2331c3a) (w 0x181c46883850706 0xe6c24c80f38046 0x8ec46c42338dee 0x1fc457c42338466)) (q (w 0x33cc0c683850706 0x1bdc119817303ee 0x3bc1cd839d017e 0x36bc50c423381ae) (w 0x16cc24780c30c46 0x1fb401188d30fce 0x8cc1ce8173017e 0x8c3f640c381de)))) (q (q (q (w 0x5cc05f80c311b2 0x5cc5f380ef073a 0x41a061c0ef073a 0xe1457c4107817e) (w 0x30c70f81068467 0xe74061874b17ce 0xfe41f440c381de 0x41e033825708f2)) (q (w 0xd7c1c283830809 0x3cc4c7847d020e 0x2f1c5b5881c81e7 0x23640b9802303ee) (w 0xe7405f86f701e6 0x30c06b80ef0736 0xe1441540f383aa 0x188c17d8ca9163e))) (q (q (w 0x8c46d8a191b5e 0x8ee0a381e506d2 0x164c17d823306bd 0x286423e8daf020e) (w 0xe6c0a381e5131e 0x3bc06180f30476 0x1b22079c0d7017e 0x2dc41778af913be)) (q (w 0x41e4688a1901da 0x95c54b89a10be5 0x2dc417786c900ce 0x41c0118a1901da) (w 0x30c079814703ca 0x2fc06b80ef0736 0x1db41c283448187 0x28645b882a905de))))) (q (q (q (q (w 0x1d2c05f80c310be 0x3cc0a381e5073a 0x3cc70f80d701de 0x1d7c4d088388187) (w 0x202401181e3070a 0x5cc0fb818b030e 0x1bdc06180ef073a 0x2072079c0d7017e)) (q (w 0x5cc0fb81078316 0x30c077839d01e6 0xbec1198d5081e7 0x28641cd8daf0b26) (w 0x3cc0b9814703ca 0x30c06b80ef073a 0x30c56c80d68187 0x22c6cd86948187))) (q (q (w 0x35c13180230f6a 0xe8419d8327017e 0x2141dc80c3067a 0x2160618327017e) (w 0x16cc0338a450c69 0x3be01188d31a26 0x2cc64e8be70fd9 0xc9c4c386230c3a)) (q (w 0x3bc16680c30742 0x8b4142828303a2 0xb342018b350afa 0x30c19381d5073e) (w 0x2d02079c0d7017e 0x2cc0548db71aa2 0x19d430e84b90982 0x18c4c3897d0c46)))) (q (q (q (w 0xa140e880ef01e6 0x100c2be822d0506 0x2143ed82cd166a 0xc9c05f80d703aa) (w 0x30c1cb83a1073e 0x3be011886c810b 0xe32079c5b319e1 0x3bc1dc4147835a)) (q (w 0x62c4b8808e82e7 0x212c02085b30c4a 0x235c4048b1f1a26 0x77c04588db11a6) (w 0x3b420483b90046 0xcec19380bf02e6 0x30c19e83a1073e 0x1f6c0614041810a))) (q (q (w 0xb345da408f8082 0x23c076c4bf0baa 0x1fe2020c0850082 0x26143ab881d13ae) (w 0x21605f88d90046 0x18c069818b03ed 0x2364011881d00ce 0xa14129802a811f)) (q (w 0x35c042808f01a7 0xcec3b683a1073e 0x10405f80c3067a 0x23e2418776810b) (w 0x34c024806711fa 0x1d5c39789d70ff2 0x20740ea898512fa 0x3b43ed4173926e)))))) (q (q (q (q (q (w 0x1db4011808502e6 0x2fc06b804111b2 0xcf41d0839f0676 0x35ec4b740418186) (w 0x12440a986231aa2 0xc9405780ab0146 0xe8419382cd165a 0x8b42bc8253072e)) (q (w 0xe7c0f5828314d2 0xcf406b80411276 0x8b42bc87db0186 0xe7c0f5828314d2) (w 0xcf406b80411276 0x7b449e40858186 0x8b4042894511b2 0xa0c2b88a690426))) (q (q (w 0x35c02081eb1276 0x30c19e839f017e 0x21623e879a8083 0x2fe298867d0f75) (w 0x30e2158ba319ad 0x1c6a06bc48308c9 0x26ca076c12f024a 0x14a429284970a56)) (q (w 0x77e61b860482e7 0x18520f1c12f0e3d 0xa120f5c1a70352 0x103439e41f784b2) (w 0x8ee1f6859c8467 0x93e05880b30c41 0x339a12ac7c30a8d 0x29dc5bc4257894e)))) (q (q (q (w 0x1a45ac425b8856 0xa9e4808a9084f3 0x1f8427e81b119f1 0x12f459042bf87c6) (w 0xb2e24b8ad08583 0x288a166c7871bc1 0x468e42eb9346 0xbbe0998dcc8003)) (q (w 0xc5e1dd84b51721 0x51a18cc0eb12bd 0x6f46d04147837e 0xc760d8831b8356) (w 0x51a18fc4c113b5 0x74451041478362 0x23fc529891c8643 0x2d0c48b4323927e))) (q (q (w 0xc08c8512864b 0xcee0c5880c866b 0xcf63fa81951031 0xd0e429818b1021) (w 0xd16430818b103d 0x294c1afc00312fd 0xe2619884ae870b 0xc011853d1709)) (q (w 0xed41db8546872f 0x7643668276873f 0x115412a43a18006 0x2ae212acc270af6) (w 0x43c1cb43b38046 0xc64439439786de 0xe946e187b08777 0x6040c687eb0542))))) (q (q (q (q (w 0x329c70e83410766 0x186430e85711a96 0xeec4278335092e 0x37f45ef83690c46) (w 0x297c1a08c2b11f2 0x8c5e88a3d0efe 0x14ac0118be30006 0xecc5f188f08767)) (q (w 0x19c21d9c0230a56 0x154c65843bb90e2 0xf2a1f4c8810797 0xeec1f485b3129e) (w 0xf9c24b85110752 0x17c43178589023a 0x721ddc0030bde 0x203401483cd03ba))) (q (q (w 0x23dc64489f91166 0xeec3168be30366 0x297c32b86550b12 0x25f45018bd1147a) (w 0x4740118a15169e 0x7600180cd0236 0x741b481c102b1 0x66c0bd81790092)) (q (w 0x144c08080410b8e 0x297c1f384970a22 0x76001802317a2 0x7442c87a3109d) (w 0xcd42a3843508ae 0xf9c24b84bf09b2 0x297c1cf85490a56 0x8c1d9825517a2)))) (q (q (q (w 0x41c42f401d8006 0x745f188fc8053 0x1e8a00ec0230a56 0x95448a88f10046) (w 0xc00e891b0766 0x2f341e18c5e803b 0x2a4c54684650b9a 0x120c3df87c714ae)) (q (w 0x41e20b8b430bca 0x2fe208dc1b90489 0x65440f411d8006 0xc644ff41598ff6) (w 0x4743ab8b97068a 0x14ac12a893f082e 0x47600e88ff123a 0xe7c1f384bf13fd))) (q (q (w 0x313200ec01d023a 0xe7c284411d8006 0x2d6200ec01d09ba 0x23c20d9c063139e) (w 0x105c5cd41b98906 0x71c2c78c50848b 0xc2b443198b1a 0xc5128166868b)) (q (w 0xeee241884e8767 0x25b21e5cae91021 0x20fc42f88c30212 0x1f921e6c003103a) (w 0x361a1f3c7f303b2 0x16aa1f4c2c50456 0x3542b043f99b82 0xd941f4836287fb)))))))) (q (q (q (q (q (q (q (w 0x100e4f1879487d3 0x120c3c28a030ac9 0x30ac2e744058006 0xd82204c8ff11f2) (w 0x32544f18129035a 0x10460018d0c8817 0x1f0c5f784bf10d9 0x105c2028b9b0ae2)) (q (w 0x14ac46488d511b6 0x11561be840a8863 0x10c62a4801d0862 0x7421884551199) (w 0x10fc40444318a92 0x115e0cd81b30fce 0x22bc22b810517c5 0x954469804111b6))) (q (q (w 0x232421885490a56 0x416001801d11b2 0x2f8a050c28d0141 0x414653807d196e) (w 0xc00e852b1192 0x202200ec54908aa 0xc6fd407d8316 0x4fe001813e820b)) (q (w 0x23f212acd0310b5 0x2bbc63e44319a62 0xc4b7445586a2 0x59e001816688af) (w 0x13ba0b5c00302d5 0xc2b6446f8006 0x5a600181688933 0x275a0b6c00302d9)))) (q (q (q (w 0xc28a449b8006 0x12e60018512895f 0x15aa26cc0030a21 0xc2b244e78006) (w 0x13ce00184f289df 0x13c227ac00309e9 0xc28b44f18006 0x11a6001846889fb)) (q (w 0x119a235c00308d5 0xc23644678006 0x1426001898288db 0x2e1a288c00316dd) (w 0xc5d545138006 0x145e00186e48a2b 0x196a29ec003130d 0xc50a45478006))) (q (q (w 0x155e0018bd08a93 0x2fb22b2c00312f9 0xc39845698006 0x15b600187bc8ad7) (w 0x223a1abc00306ad 0xc1e945d58006 0x177e0018c0c87a7 0x1aa303c0030da9)) (q (w 0xc647406b8006 0x18d6001898e8c17 0x3da321c00313d1 0xc4cd40f78006) (w 0x19c60018c5c8cb7 0x2f2a33ec00312e5 0xc4d046958006 0x1aee001896c8d5b))))) (q (q (q (q (w 0x329a361c00317bd 0xc1ea46c98006 0x1b360018d7c87ab 0x15520f6c00303d9) (w 0xc3d945558006 0x134e00184d28dab 0x1aba238c00308e1 0xc34b46af8006)) (q (w 0x1b9600189928d2f 0x2d8a135c00304d5 0xc37846e78006 0x1bde00189fa8de3) (w 0x141a381c00317ad 0xc15145078006 0xee600183b88547 0x1ba21f0c00307c1))) (q (q (w 0xc3d146e98006 0x1cc60018ab68e13 0x27c239ec0031505 0xc44e47418006) (w 0x7be00181ee8e97 0x27523b7c00317a5 0xc3d247738006 0x10600180408eeb)) (q (w 0x2fa0efc00303bd 0xc60540bf8006 0x1e060018e288efb 0x2f3a3c2c0031369) (w 0xc4c047878006 0x5ce00181728f17 0x28323c7c00313b9 0x2c742b240038006)))) (q (q (q (w 0x1e6e3a184f28f23 0xb3665d82cd1091 0x180a3cec2310271 0x1d5c3c684e70882) (w 0x14bc27344418912 0x189c0b5479f88fe 0x1d5c24c4627809e 0x27c4ce47a38d36)) (q (w 0x24c4ce47a58996 0x12f45d744d189a2 0x3ec04981668f5f 0x280c2774093819e) (w 0x23ea3dac5650f67 0x22a41c78c7717c6 0x148c48c47bb80c6 0x1eec29589430a62))) (q (q (w 0x3a405588c102f6 0x6543fb8717015e 0x206a074c1811036 0x3a6074883d0322) (w 0x3a442e818b1035 0x5e4091871681d3 0x62c0c8885d107a 0x3a60c080e91036)) (q (w 0x5b43ddc6a50a8d 0x1f0e51e85568f7b 0xd5a3e2c231164d 0x296423547c7843e) (w 0x2de23e9c4830932 0x255a200c40107f6 0x1f6e0ae8db90522 0x13c23f0c1330a49)))))) (q (q (q (q (q (w 0x1fb63d684971456 0x2aa23f8caa308f5 0x2d0a423c135015e 0x296439e488786d2) (w 0x4fa39ec48509ce 0x128c27e488f8946 0xbd617a8c58913b 0x12e2465c04f02d1)) (q (w 0x283c1a949018946 0x24c66e2878c920f 0x22d21cbc535072d 0x1d0c2b248b5845a) (w 0x25363e186529277 0x155a4abc0e70ba9 0x6a42e945cb8b96 0x1740b64959834a))) (q (q (w 0x1aee08486ba92bf 0x15a23e1c7c31685 0x14c41a246738ce6 0x25b61be836492d3) (w 0x8ac1bd82991651 0x25be3c1856886f7 0xa0a4a6c5e51299 0x1094677497183e2)) (q (w 0x25ce4db847708f2 0x12624bdc0b505a5 0x14cc257497d8906 0x2606397856492ff) (w 0x40a339c4170ce5 0x40e0b4816b01c6 0x1d024c1c23506c1 0x624457498595f6)))) (q (q (q (w 0x5ac42449878046 0x107e21b841e931f 0x296a3b3c9810ecd 0x28ec0bb49938cf2) (w 0x14fc08e499b8932 0x43e087897e9343 0xf3c4bfc79b0ac9 0x26ce31286c29347)) (q (w 0x11dc23c83fb0891 0xdc41b98666936b 0x25be4b785d29383 0x106c2798af710a5) (w 0x18ae020862a8837 0x2fd42a349c386c6 0x272e3128610938b 0x1fe21abc2b306ad))) (q (q (w 0x266a3ecc7d90662 0x233440488d701b6 0xeb42e688e693ab 0xe4413449d78752) (w 0x4d43d58aa893b7 0x277e02e8a1693bb 0x14524aac42b12a9 0x25740bf45158906)) (q (w 0x27ae295845693d3 0x207a4f8ca1711fd 0x14a24fbc8410322 0x15224fdc52515ae) (w 0x62c40b4a0799ee 0x2182507c859141b 0x285642d884f179a 0x289c66f89f309e1))))) (q (q (q (q (w 0x29fc08e4a198a92 0x291611885dc944b 0x1e1a2adc7bb0ab5 0x2a340d047878046) (w 0x10345cd41a18ad2 0xfb41f785fe94ab 0x5744ed87bc94b3 0x291c4f28a4c8f7b)) (q (w 0x297c6af81d494bf 0x23340c481811022 0x1b6c1e183010046 0x21b252fcb5508fa) (w 0x14a44f38a678262 0x113c4fd49e78046 0x91c07787e10266 0x1a45088b5513ce))) (q (q (w 0x5f40558b58848f 0x13ca227c0690d12 0xc1c0ea49e781b6 0x125c4048a2b13ce) (w 0x139c3ab8a0b0972 0x4040b7802308fa 0x91c271819d14be 0x113c0c08b550336)) (q (w 0xc1e01186db0786 0xc1c52fcd6f1499 0x1d5c51589e703aa 0x66c271880909ce) (w 0x1a4011844f0302 0x2d5423e86db0786 0x752123c269048e 0x3345ac80eb1436)))) (q (q (q (w 0x6240c083c300d2 0x2d62183c2690602 0xc1c271c17f025e 0x2d5423e86db00d2) (w 0x34fa123c24704d2 0x1a4040430782de 0x2041cc83068103 0x2041ce895c8103)) (q (w 0x6da040c3010312 0x20427141b78462 0x2ac0be408180d2 0x2332183c0690d12) (w 0x8c08081311502 0x3bc1d1830689c7 0x1b5c38683d892bb 0x183417082bb003e))) (q (q (w 0x2ba4188869501fa 0xfac46c80230662 0x25942238845092a 0x337434986dd1456) (w 0xf0c3b187570eb6 0x3ac0ea8a1b0932 0x123c2718a4d019a 0x66c3f3882b1012)) (q (w 0x2441838181033a 0x257414381d101de 0x1a4123840d0102 0x92a040c2690046) (w 0x26f2048c8ff1bb2 0x5be0b8816f1aea 0xdec6468379199a 0x91e01188c91802))))))) (q (q (q (w 0xa4c594821313e9 0x1794445862f0516 0x232447988ff0122 0x20bc43888dd0046) (w 0xcc433e86950932 0x36fc0c088fd101a 0x221a048c8f90602 0x23e404888ff1bb2)) (q (w 0x4143ac8a3d048e 0x1e6447e83310932 0x6743f5819b0302 0x2041808dbf101a) (w 0x10ac3f0408184d2 0x24629585331a5a 0xadc45489d114e5 0x3294456862b1156))) (w 0x228444c88630122 0x209c0ce87e30302 0x8c44b81890336 0x48c38f0602)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,381132867843024945417094249919360106897415),(1,414381199000682528),(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(14,1094496220117393614),(16,1035891143395270680),(17,516155),(19,1058449279075877039),(20,10604183585),(21,6494010606653822582924),(22,12215115830),(31,103366642786331),(32,183),(34,815238954265763984),(53,11677450286),(55,118209916428351),(58,127006881923177),(60,1094504467595583658),(61,386607293668168819817382511580898167783441),(62,102258473967647),(64,788172819971629086),(66,932356183070220359),(67,1040450275608486038),(68,927827294809727057),(69,1089973374874542136),(71,1504258906229694478),(72,8670902055434537394231),(73,708186329566259025597912260627),(78,282270278373146871828672757766),(80,164713282643592123120496281015056517685282),(95,563013731203121184),(96,3481903),(97,1058470171944542355),(105,53199193202684587280572558),(107,1504261105521385542),(116,16241279009),(118,102815008776220),(119,12483444799),(121,13872514559911175970872),(123,563008784273375294),(129,67962582217077293945117595999240691726),(131,69820078250699005998260284),(135,1558295503815794717),(141,126039482375444899532595231),(142,50582904094752),(143,1338782645162543749576811622776838),(144,1825580289944514897476308764278790),(156,8043627195683057156252),(159,414381199000584218),(162,98967925784622),(163,1925266),(164,1585317650597388305),(165,8523422700980246069390),(166,673463562802440916150167601159),(167,1012654900665982928595003260938),(172,9664692257),(179,10551816850933027127318),(180,10551816850933027127310),(181,10551816850933027094542),(182,10551816850382935736334),(183,8670811983991880802459),(185,8080583716077746520086),(187,1540294300586926102),(193,65972912513053),(194,86446239594516636052193327),(196,102816552321087),(199,309521584107388850967010287633),(204,1094495670428213395),(208,8634112133583323250736),(213,1368210),(214,1400978),(215,1466514),(216,1859730),(217,96218006151313),(219,129205167055009),(220,119860592590929),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(231,194621209362531),(234,1753174),(237,117570471193471488694116358),(239,57179973746720),(240,10847144907794660253702),(241,102815008776312),(244,129207784521874),(245,203417369329699),(246,563008783870550058),(247,66527433310264),(248,126456052383911),(249,1612398076126617698),(251,1058470168991449230),(258,13758685321),(260,8412566580757278351528),(264,8966135553199758000274),(272,2170465435547780508135207559380998),(274,163425616307353245215308726278),(275,10994736874783114616842),(276,10994736881380184383498),(281,113812741693515),(282,128654538801323),(283,1053944579802652841),(284,1612398074918617126),(285,13208337187767570735142),(290,13356005718149586182223),(294,128452353101016640017219596),(295,133605830647955),(298,8634058098081557733406),(299,19109680895795185690677187267669344262),(300,129207784317098),(301,71032804604059206840533146),(303,1941645),(304,127558851551271),(308,10603716638),(309,34088149114895),(311,1585335794418319377),(312,66196621656182437750923407),(316,113811198828690),(337,57177759023121),(339,127008761389254),(343,2476797177598539945268245632101397246910517682602154147864),(347,58654720914826119164822609251382083613),(348,11289920813158069854226),(350,842274297200484497),(351,127008090284239),(352,990912328974688403),(357,13651540942794041221170),(358,117659959279639),(360,950361788171845811),(361,1089971177462849682),(362,36573806464478319221342230),(363,1089973376620322962),(367,123615100291544634567647238),(371,1089992620221554834),(373,13909362977973501091862),(375,986391685037818015),(378,8929070911222122463402),(387,932341340871843987),(395,8966171583096624423118),(396,127008962429102),(397,15503999122),(398,1892498),(399,1094495670428229779),(400,11437733490063571353655),(401,104580717454789896468922394),(402,114856586921469712085499964),(410,12765561280206010277919),(413,113254932422687),(414,128652524994593),(417,119857371365409),(418,23623073824),(419,1040457423172321486),(423,1414163272303001642),(424,1414163272303001626),(425,1414163272302936090),(426,118211728785558),(427,517946396431958042),(431,2842686),(445,12550791341),(447,102816485187731),(448,6973711525362110013470),(450,3948017612972643303450),(451,8523413693780991590574),(452,571996609764109536384212213782),(453,12550660253),(454,129207784276138),(458,117570471175457090184601610),(459,1094443435035156509),(463,14832845001),(464,3800308532600788828174),(471,12470512451469747757074),(472,13577366652532061347888),(473,153521491862174761384094679062),(476,1089997561781534776),(477,113260301525022),(485,13872933394676588429367),(486,10552357352165933514843),(489,12322888955985366491143),(490,32989308665882),(491,12027664488512367419398),(493,2069018727022511956627962493747206),(494,8412692696942356586638),(496,66527366201400),(499,8486322008206566809616),(500,73450656103665879947215002),(507,1094478076094660755),(508,7969961829223347151006),(510,2914833287466285522969),(511,247605539200129040543652315146),(512,1058466323519627465),(513,1094503364862263450),(514,24361271375),(515,1094503917571219657),(516,13356496664934795034666),(517,133603280773277),(520,183623744012302),(522,932341339932188702),(525,846816881224395310870028804166),(527,12175256457150223441930),(528,12175328513094859710474),(529,12175328519691929477130),(531,1558295504352665629),(536,133054732345422),(541,96218408689806),(543,4464575987180556722193),(544,226504563097632),(545,1058466322915647630),(546,128452353245149422426865676),(548,1026942225639629000),(549,129207784546474),(550,8412526041763293757582),(551,113811198836895),(552,6936818038314403881103),(553,53199082463666751791022216),(554,309521584070553912365539541018),(555,544999332760715296),(556,1819518574713471015),(562,12322906976431257542726),(563,12322785372643846045710),(564,1504246261309063182),(565,1504246261309030414),(566,1504245711217672206),(567,188022327492678),(568,409871550515511325),(584,134156727279763),(588,23622975520),(589,23622524945),(592,1026919682966675598),(596,963152110539021030930667094022),(597,12470404365078758055954),(598,129207784399023),(599,1558296054712582170),(600,11437526291494759424041),(604,1558296054712647706),(609,6288294709540321106910483858055195),(610,73148646149317541103878290),(611,103366643630226),(616,16617236399593237087901235419493253126),(617,20771215838525594552040946039781605407),(618,100065961238582),(620,1558296054712647754),(621,119856431865937),(626,13577839586020957044783),(627,193520221159456),(628,8707921672962785788108),(630,963836848563445846),(631,23623073872),(632,188022327492630),(633,188022327394326),(634,1540278906820018198),(635,247607957310063223079140941863),(638,1558295504352788506),(642,1777878),(643,307045703955139225254925680672),(644,279240771163570190),(648,23622582289),(649,563016481592819768),(650,544992185062719520),(651,279253966913945622),(659,986403780672307293),(668,15052993575241854238749),(670,66528238616632),(672,2515266406971510306941989988876316),(675,3539006),(676,3440702),(677,102816283861146),(679,50031940067357),(680,284754017687187878264692801561),(681,193520221151305),(682,481918149437308975),(683,3407934),(684,57491443542417847953778846112267059206),(685,3357586677029776121870),(686,86441406191725022686732313),(687,67962582269071984779177599206112215050),(688,355810211233259542),(690,3506238),(691,2028404386284037923462673126735878),(692,3473470),(693,827042477460455760500823244872),(694,4464634531228745654297),(695,62481180615028041365966158995760021551),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,15705358563),(703,16242229475),(704,15637995687),(715,102816283877533),(721,16443482301),(725,7969961829223346978962),(736,13282196222757367775272),(737,16443408569),(738,15638003880),(740,202318528970829),(741,522480784197009458),(746,279240771163602966),(747,262474119626695491017844785186),(751,1504253408134668358),(761,1035926881885814886),(762,15906472108),(765,111229809129357253850562576),(771,3383355),(773,59376849387537),(783,122406174417886809864421391),(787,153519073715405641344901890065),(789,12685107263),(793,13724918087124272185396),(794,5369217056),(795,133605830852786),(796,16443654356),(797,16443654324),(798,16443408564),(801,93698170950976262201860146),(805,8966176092743230144678),(807,102264245534753),(812,11585037196439035723823),(813,4243233078742872473638),(814,14351864145614343323654),(815,13577857559735992901680),(816,14499438098204019736582),(817,14647012050793696149510),(818,963869287847886934),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,522480785270915134),(825,3984978655114472964138),(826,3514655),(827,3547451),(828,1466519),(829,14499591230488700059682),(830,544999331955408928),(831,3350797),(834,3547409),(836,932341340871843994),(837,10470178849),(839,3449113),(840,3514649),(841,3547417),(842,544992183518961681),(843,279249568330498086),(844,3547421),(845,3383583),(846,127008761372879),(848,195616893917576365164294520846),(849,14315123807345938333762),(850,3547423),(852,247606446115881701997610811420),(853,14794739135668052885538),(854,66528238952510),(855,4243233078743140909098),(856,15385107025613780828180),(857,16309330098),(858,111229661555406863466283056),(859,1035926882221416550),(861,10551947467966604615705),(862,247606446115881703097323814922),(863,224308023312483),(865,563013732344234046),(866,3187043),(867,8117414155484147122321),(868,12483674158),(869,703177750965524787600633831443),(870,3473467),(871,13651113095330943262770),(873,1094495119531794579),(874,563008782662615088),(877,932356186829086879),(878,3547447),(879,85771571306524),(880,7896026206651471290510),(882,463901001410535438),(883,409869901449396250),(884,563013732277125182),(886,3350841),(887,247614002861602096447494873094),(888,32989308600346),(889,118208171532408),(890,927828394320977935),(891,16926990841650492131713038),(892,127008761233447),(894,819742004069523484),(897,517946946456313882),(898,3219811),(899,1196099),(900,563016480787652670),(901,13651113095330339184727),(903,14942313105852063088706),(904,10604396574),(905,15436234854),(906,15052993570294320398402),(907,16241541234),(909,10470178844),(911,1196152),(912,1058459725644046478),(915,15704670314),(916,193520221020192),(917,10551929453568162258970),(918,3481935),(919,3514703),(920,103371644061172647355605014),(923,94905289007684416478355482),(924,50582837084174),(925,414378999843176470),(926,3394556734617197617166),(927,108861315989585),(928,193522435358749),(929,3514711),(931,1040456873416392902),(932,100067236364351),(933,1585386929427447840),(934,1099011914909573335),(935,3514715),(936,990912328102273181),(937,222108463186019),(938,47833453879327),(943,1089956879851757596),(944,13577366652532061610064),(946,1582191371073917348503010435743750),(947,32342566113845914806902846),(950,98967590600824),(951,68723637747741),(952,1040450275608510671),(953,113260167397438),(954,188030850195478),(955,12322888959833724805134),(957,1040455773099507878),(958,563013731270230048),(959,3416427),(960,5302108192),(961,3481963),(962,544992185129877552),(963,409860003831472150),(964,8412710711340798935190),(965,86441110967258649668608022),(967,23622574097),(968,3357586662186302021646),(969,1612355193965133894),(970,1053945129088696474),(971,37783396497475194570645529),(972,13825605713),(973,235851083202582),(974,71032435529555147406688412),(975,1585317101915709472),(976,59380607868960),(977,19260899360),(978,16617236416925606785221221818539524102),(979,101166680875153),(981,1053958323832209555),(983,8523382168583599734931),(984,837771247731761298),(985,28790456400),(986,6174670910),(988,15975159617400802197518),(989,2351166),(990,247715023680618510),(992,1053944579131490446),(993,563008783467921468),(994,1058448728514699406),(995,481917599077490714),(996,1094495670428459155),(997,133605831123122),(998,1288059732078305294),(999,102266258841655),(1000,986399381686542483),(1001,43435407179790),(1002,12215107647),(1003,4612167954169078218769),(1004,79168662855696),(1005,1360112928807968785),(1014,207272102518806),(1016,1053962173465280654),(1025,1196056),(1031,391856603189739542),(1042,1040449725315375251),(1058,1540278906819895321),(1059,8634062628076712550547),(1074,10551947470165694996502),(1076,12215009334),(1078,12483444794),(1079,10552181672741024563231),(1081,13825622094),(1082,104576695600647841765384221),(1083,98967590600828),(1085,14630928474),(1087,120409074057373),(1089,9003105606939157643476),(1095,4243165518152533000218),(1097,16624574905800796888285198),(1102,12765664862997775466522),(1114,1058442131310518414),(1125,86440483710397902728937489),(1143,981886981669904411),(1152,12765664863547799822362),(1154,7600878300365559554063),(1155,1292566082363932698),(1159,8523418197380820164758),(1176,3022910),(1181,2809918),(1187,355825055646875679),(1188,1504246261309063238),(1189,183623744045126),(1190,563013732276879420),(1191,196819561537571),(1192,125359158403281),(1193,11142315338119512449038),(1194,1058466322848489614),(1195,3210012722241076453402),(1196,199018785882147),(1197,579418203932035384258610061344),(1199,86441110967258649601458198),(1200,1540278906819895327),(1201,103366643826715),(1202,3449209),(1203,788217906391629969),(1204,193522435842080),(1205,1094503917638443206),(1206,102815746990234),(1207,481939041164967978),(1208,8486322025807343861928),(1209,69823878784447326914224270),(1210,206716307144807),(1211,8486484160886587252763),(1212,2892063),(1213,1089987120515678387),(1214,23622967328),(1215,47833453936662),(1216,2744382),(1217,8633923006042299809964),(1218,4612231011160662736925),(1219,100066296062006),(1220,1558314196654440474),(1221,2914900850256788987918),(1222,193519348686880),(1223,708156714425480363027825082382),(1224,1094503917571113162),(1225,1058448728514576535),(1226,126453501706321),(1227,86871082934302),(1228,3481959),(1229,4243161012353412366358),(1230,2028448957264014187361744988487686),(1231,777500098112323837167787278395),(1232,562993938047434781),(1233,463918595677077526),(1234,1058466873409683663),(1235,37783396502000237560561704),(1236,70730683825120790760251596),(1237,1094495670428688586),(1238,14020088505352482938909),(1239,29922832695026112912244742),(1240,309517351944683000478742749198),(1241,4612231017211466842174),(1242,8412710712440176369806),(1243,1026937277300465809),(1244,37783396492986990186774584),(1245,1035945575932575886),(1246,1058448728514674830),(1247,91277699689437103546294314),(1248,117270416639030957860732957),(1249,102816283836479),(1250,279253416822489110),(1251,1099011915513651410),(1252,544999332425220152),(1253,13651153631026661310514),(1254,1058470170803519662),(1255,87971601735822),(1256,1094478076094701715),(1257,932355637073027214),(1258,599228872333873702913089921056),(1259,199027308986435),(1260,15369650290),(1261,10603716663),(1262,8634062628076712738963),(1263,1504245711217483807),(1264,106696632786993186939289663),(1265,16308986035),(1266,981902926938300506),(1267,1540278906014588953),(1268,6936818032266620067982),(1269,995362045887447072),(1270,14020088512500382261301),(1271,1657391190573965353),(1272,1504315533561511950),(1273,120406858768467),(1274,3936246243149934423819615822772047680729530393),(1275,10469998625),(1276,262466865186225991416331452422),(1277,986400482137440410),(1278,1053929182612791326),(1279,1196156),(1280,36574286102342783025283097),(1281,3514721),(1282,3449143),(1283,468430992672538662),(1284,86322065391674),(1285,3383643),(1286,126450682568735),(1287,126454441230369),(1288,120407194837134),(1289,8486430102296889712670),(1290,13577857593823336398878),(1291,183623744045070),(1292,8080367506460315484182),(1293,391857152744226838),(1294,1058470169796755610),(1295,8966144560948835467414),(1296,11437499272096421175334),(1297,11437499272096421175318),(1298,8043492028863115165726),(1299,3449175),(1300,26296719400029275050680334),(1301,3383639),(1302,711647909250457630),(1303,2547999),(1304,381132867843024945416319464148066944294922),(1305,2028466290842674116885172300431366),(1306,468424944083402784),(1307,3547439),(1308,1040432131183337622),(1309,2892119),(1310,3416445),(1311,932341891634380959),(1312,11437373169657520209951),(1313,119856431865872),(1314,1062978719843836079),(1315,102815008776282),(1316,986406526565638286),(1317,103916399476766),(1318,932341340804694166),(1319,360331405865566240),(1320,968376734960574611),(1321,12765628834750780792858),(1322,1630414673927823458),(1323,3383631),(1324,202317387866183),(1325,1058448728716075162),(1326,125908511481958),(1327,7933032293035911889038),(1328,2842967),(1329,1094503917571162290),(1330,968388282987126926),(1331,986390583647100986),(1333,16242221173),(1334,8486484121853924925523),(1335,8929260079443331440723),(1336,1612355193964904486),(1338,1040455772025569454),(1340,8633787858466026315806),(1341,1035907085977919535),(1342,8670996655768945770638),(1343,119857371389982),(1344,27506014208585616442236954),(1347,4243215057748434214974),(1348,103916399558776),(1350,3481969),(1351,25233924197),(1353,3383659),(1355,1089970077414260853),(1356,102816485294234),(1357,851282596369686674),(1358,12416630957),(1359,8080642281020750913695),(1360,3449203),(1362,32644945142697761582694417),(1363,3383667),(1364,1053962723422486682),(1365,309521584070553923360387235865),(1366,8486484158686758821927),(1369,1089975026223218802),(1370,120409073991837),(1372,68725584150560),(1373,113812742193233),(1374,118208171532312),(1375,102816753819802),(1376,1089968428347703312),(1377,2028466291749516060052333485178886),(1378,1044962121573064870),(1379,6862832853051513225232),(1380,86869271273502),(1382,91277847263391892178780174),(1383,87421711761550),(1384,13651153631026661179442),(1385,8966135548799832473746),(1386,2951758292564691861526),(1389,4237642543515028428393852107909265964690407458),(1390,986391134678106271),(1391,102266796392511),(1392,711635265403674654),(1393,68312389450507019835555954),(1394,981886985562701887),(1395,1062978719844098255),(1396,1693419988129865753),(1397,124806650757288),(1398,13208332681418425950255),(1400,1711436585663037469),(1402,1058466322848465038),(1403,8043744286519219970071),(1404,8412526042313250930856),(1406,1067482319471222954),(1408,206716307038264),(1410,14020088509751536091181),(1411,96216797241383),(1412,1058448728581857422),(1413,927808048926761015),(1415,86446239720618523787264014),(1416,1058470171944501402),(1417,102266796490815),(1418,986406526632845459),(1420,986406529451647123),(1421,950347492976967827),(1423,837768498281513018),(1424,990912328639144083),(1425,1094498968963571890),(1427,96218677321870),(1428,846779546095444138),(1429,846779546095444141),(1431,810742502202261534),(1432,1040440377788973202),(1434,133605830893746),(1435,3039575),(1436,927808051544481870),(1437,84625988077246846295220231),(1438,1414234198319259698),(1439,1058466323049865370),(1441,1711436585058926652),(1442,1053944579131293735),(1443,990912325216297107),(1444,1035946125889749142),(1445,1094495120404332698),(1446,1657393389530382384),(1447,3449191),(1448,1040449725315760270),(1449,120410617364555),(1451,1094498968963571893),(1452,11745247374),(1453,27586958531725566733702461551460960173513735553030),(1454,127005338452137),(1456,102815948423322),(1458,120960976576539),(1459,1914089222441812010),(1460,4612172441825786986525),(1462,117661905633431),(1465,1094495120471548054),(1467,1094498968963555482),(1468,1058466322915647686),(1470,819723859510845494),(1472,86441406115155582617075737),(1477,2332724719933924086383570313297926),(1478,562999986703908926),(1482,986391685037965471),(1483,193520221151264),(1484,4612231017210392854588),(1485,1630371791766306890),(1488,810742502202146832),(1489,129207784677578),(1490,8966135553747701907510),(1494,1040428282691272873),(1495,1040449725517127830),(1496,129207784538314),(1497,10551929453568162258958),(1500,202317388111945),(1501,932347937874485393),(1502,986376289995956366),(1504,6863008500583537827867),(1505,133604757151925),(1506,309517956149306867213540851746),(1510,1657393389530579023),(1514,1058470171944542412),(1516,8080516174183870578843),(1520,101166882226237),(1521,6174662718),(1522,1693419988130259000),(1523,10604380193),(1524,309521583849251543470790049826),(1525,1777869),(1527,133605831114962),(1528,1657391190574424112),(1529,14020088512500852416604),(1531,1040418382992457758),(1534,15053106169082238533698),(1536,1058472918575866025),(1537,8966176092744169717970),(1540,1094504467595583690),(1543,990912328102043805),(1544,990912325216346195),(1546,114861530230041754171211821),(1547,1094477525197996179),(1548,13872514559910773325917),(1549,1094478076094881946),(1550,100066296061976),(1551,6715425585332479049791),(1552,127008761258150),(1553,16443408573),(1556,8929066404872709161106),(1561,1058466873409659027),(1562,837701420219359255),(1564,129205167038618),(1567,120960977158219),(1571,98967590600728),(1572,1053941280395296874),(1573,1026942225773822109),(1575,111829881506892948957519927),(1576,8560329705972183711912),(1577,13060772240176380764199),(1579,990912328638898323),(1580,8929070911221921120426),(1584,851283146125410358),(1585,563008784273473615),(1587,1094503917571063974),(1589,128658095792295),(1590,1026919682631098536),(1594,896335087443214807461178212459),(1595,932332544577454225),(1596,8929282601847367581903),(1598,14020088512500852293692),(1599,932333094467485841),(1600,1657391190238691376),(1601,8080642280471464657010),(1602,1094503917638443174),(1604,262473514573395310948597170186),(1605,128657491050589),(1606,927840490828922958),(1608,8486430115490425069607),(1609,13651153627726985224245),(1611,73450951463264433928257740),(1612,3948013103325701980174),(1613,8634062628074900676755),(1616,309521584070549423609587621913),(1617,1896078671618916402),(1618,193520220766225),(1622,932333094467453073),(1623,8486484121854260568154),(1624,309521584144417456451582492706),(1625,111611974123661),(1626,206716306530329),(1627,102266795712559),(1628,7018496128474099116123375454617626),(1629,117659958239255),(1630,1053910488633172043),(1631,14161338519),(1632,986391685037899933),(1633,409872648215175194),(1634,100059182276639),(1635,133605831155925),(1636,8117513248419844145206),(1637,1035883993079472151),(1638,1058449279075868826),(1639,1094503917571219669),(1640,1035927981598785678),(1641,12214255646),(1642,262466865186225991416331493382),(1643,120960977551507),(1644,1044962122311000233),(1645,8633913996085943459883),(1647,6174523424),(1648,136128068501602596246709990553058151620614),(1649,1094478076094881962),(1650,119857237606493),(1652,103366643761299),(1653,819705164121686048),(1657,86871888756769),(1658,6936795525814831874208),(1660,1040455773166624934),(1661,1040450275608436886),(1662,10470162465),(1664,32342123337931752686624782),(1666,842269349196808334),(1667,14631010397),(1669,711654509138894875),(1671,837769590141607959),(1672,102265050841121),(1674,6863008549519725232191),(1676,100948516031621766676881415),(1680,968361891486474387),(1681,8966153565948462940307),(1683,8485749997727039873047),(1684,118209782210706),(1685,986391685037899935),(1687,100067236266047),(1690,1089950282781990928),(1692,990912328639144093),(1693,837755296490463263),(1694,100066228953135),(1696,7600878270131204579382),(1697,819750799357239312),(1698,8486321992267675230262),(1699,2028466291749516073564784185065478),(1702,3394592767814343589910),(1703,108203104088588605979025455),(1704,10604478497),(1706,1058470170803527855),(1708,68915671597550781978534031),(1709,128649974456375),(1712,7896026206651471315090),(1714,8670987648019868377263),(1716,1058472916629209118),(1717,7600896314764337471503),(1718,1040455770481934478),(1720,109415461452999943349174379),(1722,842264950210740366),(1723,3800421136337515839510),(1725,115459191160925),(1727,113261912137782),(1730,932325396946477086),(1731,1026919683100868776),(1732,13208386729564038815782),(1734,927827294809628700),(1735,103365905481785),(1737,129207985979598),(1738,118761685926067),(1740,1035941172315086919),(1742,70730646931632093518160014),(1744,127008760987814),(1746,93694038682141518159069203),(1747,1711436585662644269),(1748,8043600139993183862816),(1749,981883686357368922),(1750,810745250980306975),(1754,16443654361),(1755,539805937133561809179447034001),(1757,13356005718149585920047),(1761,118761685672083),(1762,3383358),(1763,10469253151),(1764,14942425704639981224002),(1766,846779545021571226),(1768,981886981401468955),(1769,222109000056931),(1770,10469965917),(1778,123617129618052973334986786),(1780,128656685768782),(1784,6241869848),(1785,119856431865889),(1795,8670987648569691291822),(1797,7464236255726741517752486557253666),(1798,1693419988130308177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546919 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269c35e80391735 0x1f5c2de837313ea 0xe3c01185e5087e 0x1e5c3178625130a) (w 0x1ca43ab8a930662 0x201445088630a7e 0x209c0ce87e30302 0x8c44b81890336)) (q (w 0x22b404888a70602 0xe3c44d88ab071e 0xb2040c2690102 0x20604082690082) (w 0x574048c0410fa9 0x67465640818102 0x91e0ca8634820b 0x188c31087ed0c89))) (q (q (w 0x243c2be424b8c36 0x206215dcb230976 0x346404043118322 0xfae1c9878a87b3) (w 0x20221fc38f137d 0x262c04044479a02 0x138e39e8080892b 0x20236bcaa50101)) (q (w 0x35dc040470d9362 0xb5616a80808e53 0x189a1d9c3910765 0xeac3d246278726) (w 0x40e1c881028f17 0x95a1c8c4eb0835 0x70c06942578756 0x6002800081a7)))) (q (q (q (w 0x337a002c3930a9d 0xe3c1d043938046 0x34e14d80d28743 0x220dc2311439) (w 0x14c40834001800e 0x41e02e806a800f 0x2c122a7c5a30c39 0x188c29e47a586da)) (q (w 0x1f862518ad08faf 0x1f8e4ff87410e35 0x22631a808919bd 0x2032274c5f509d1) (w 0x2ae443045f581aa 0x35445b47eb90a6 0x62c66f47ed9022 0x14f2443c8531022))) (q (q (w 0x464464488b8662 0x25c244bc84f11e2 0xb3c310489b845a 0x1eec0b4490f897e) (w 0x25763ea8a248f77 0x23fc4f88cbd1239 0x261600b865c92e3 0x217a4c5cae91019)) (q (w 0xe4a4d8c85917ca 0x10458943938a66 0x27c63d18168937f 0x14524fac53111fd) (w 0x27d447845158662 0x28961e7846e93eb 0x181430084831bd1 0x1494173852894d3))))) (q (q (q (q (w 0xdc22e89f885cf 0x2b4404c8019086e 0x2a9c27884d90972 0x14c42518a2b1416) (w 0x117606d8816886f 0x29ce45e80e710b1 0x22f239dc0db0e75 0x117651284f108ba)) (q (w 0x11bc4b08d4114e5 0x2fc44614a7789e2 0x29dc5094a83917a 0x12045fe4a7788de) (w 0x2cba542c3450932 0x217214dc29b053e 0xe9419385130816 0x9a40c08d5110be))) (q (q (w 0x354214dc8610536 0xb344d14a8b86fa 0x71414d4a9190a2 0xe941bf833e8537) (w 0xa6c0c087110082 0xa6e6a882a11516 0xb5a1bfc2691521 0x105c2344a8b815a)) (q (w 0x2a5610f86f09523 0x172a551cbc1116d 0xfe251888f007e 0x2a9619880411051) (w 0x72553c78111f9 0x6746c6401d9696 0x2a943fe4aaf8336 0x3860708da4954b)))) (q (q (q (w 0x2ac60ff81f90b35 0x365255bc57b049d 0x2b2e25987cb198e 0x2b5e46a857311a5) (w 0x10fa56ccd45117d 0xfcc2684aef843e 0x1346397846c87e7 0x13d2114c6c10451)) (q (w 0x278c52d44f59276 0x2bee1bc8c1a95e7 0xf0257fc37919c5 0x1ed2203cccf080e) (w 0x312c62b4b038a62 0x48c58d44b7896e 0x91e2428246960b 0x2c36251811909f9))) (q (q (w 0x2444493870b1205 0x1fea385c58b0b0a 0x1f863f787f90fc2 0x176a481cac91361) (w 0x13c212fccb304be 0x2ac59f45db8e86 0x11e441749b1815e 0x14ac2928d06962f)) (q (w 0x1cd41d7856a9637 0x136404f866d0e3a 0x14dc5f143af9312 0x16ec60c8a588ad7) (w 0x2ddc5f745538aa6 0x1ff238ec24f0982 0x20fc02088290ada 0x188c25f8831092e)))))) (q (q (q (q (q (w 0x1b0a52cc0b50c36 0x20fc6838b031c1a 0x15244b288411066 0xb3c41580230c46) (w 0x296431086190e3a 0x16a41078da08c33 0x11f42418b1694b3 0x186630c871a962f)) (q (w 0x2c762958cd71a0d 0x13bc23e8d710dbd 0x33a4415821f104e 0x179458e8b4306d2) (w 0x37143df85651406 0x1c6c10985690f06 0x1e0c5cd85cf081a 0x2c962b885e50ad2))) (q (q (w 0x176458e8cf30239 0xa0c38d806900ce 0x1e34302828b050e 0x19c58b46059b8a) (w 0x76441386050dbe 0x1e4c2cd83c303a2 0x20a42b88549169e 0x20e441f85b30082)) (q (w 0x20bc592883b0af6 0x1c2441c46058c32 0x181430c883f0af6 0x20c431789c8962f) (w 0x8f44d58de50cde 0x2ff45cd85cf081a 0x16ec3c1852b1a0e 0x3dc2b48be303fa)))) (q (q (q (w 0x2c5c41d85e50daa 0x10441486050906 0x20fc4168823106a 0x181642086190ae2) (w 0x18ac37e89d10e35 0x1814011882b0082 0x186624b85ca8c0b 0x20ac0c080410311)) (q (w 0x2abc33e48238046 0x1040c486fd0ebe 0x20ac41f8605154a 0x208c040845b0046) (w 0x2fa460a8de48dfb 0x120c5f1856b17fa 0x16ec3df878d0656 0x1d7e6e287ad0c82))) (q (q (w 0x1d5c27785f71365 0x2a9428948239b8a 0x181441e86fd1082 0x2bf42ee4605907e) (w 0x20c653084b88dfb 0x254c21f861f1ba5 0xe840e74835843e 0x199c0dd86c50c3e)) (q (w 0x36ec41a828d051e 0x3dc43046c5843e 0x153e54d854e906b 0x21924e4c0d51039) (w 0x18c40dd486581aa 0x18c62da85b70e2a 0x261a116c22d163d 0x1b223e7c1890f9e))))) (q (q (q (q (w 0x18a435846c9996e 0x2e2c0858a33017a 0x12141e983c70ab2 0x10469e8090878f) (w 0x225428a88aa87a7 0x2041e988050082 0x156602087cf0302 0xebc304857914e9)) (q (w 0x1194086804d0786 0x229c20b8a531522 0x22643ab8a0b14ae 0x1214273882710c6) (w 0x341c040819d1a86 0x1f3c0c0850b0336 0x1042ac88a50122 0x243c69743af87a6))) (q (q (w 0x22ac15b88a90af6 0x7542ac88a5075e 0x6746a1848509ce 0x6042858d070102) (w 0x218c44c88a10d92 0x1f3c0cd83d3104e 0x229a15bc0910082 0x11142f185eb192e)) (q (w 0x43456184350076 0x22a44528d471502 0x21142a883cf078a 0x209c15b83d913ce) (w 0x22544508863100a 0x1d7452b8a2b07a6 0x350c24284e70eae 0x6040cd819d1a0e)))) (q (q (q (w 0x116c048850b0f9e 0x1e201dc0410102 0x178c0f38a45045a 0xbcc1e1865118ce) (w 0x271c31089e70c46 0x1d6424b8a2b147a 0x36c1a28d4d0eae 0x1e62bd80230322)) (q (w 0x202209dcab70275 0x116c6b2422d8046 0x8b215bc57b0102 0x142c15b88af00f2) (w 0x14c401d80410046 0x64406d8d4c80f3 0x235c2518809045b 0x14c40208023115e))) (q (q (w 0xebe1cc820885e7 0x364c1d7816f06c9 0xbcc0c482311802 0x116c048850b00f2) (w 0x1e601d80410102 0x1adc27180491611 0x29bc1e88aff1a8e 0x36c116880f1436)) (q (w 0x6743f98817090a 0x247c0c482310302 0x142c03c88bd11a6 0x10404880810046) (w 0x62203cc5310076 0x5be01d8041036e 0x22bc0c08a011011 0xcc404541b78082))))))) (q (q (q (q (q (q (w 0x8c46c88af183a 0x23643128483036e 0x235c09e80410102 0x300a045c5310046) (w 0x15ec5658adf097e 0x5bc46888d30116 0x104011807903aa 0x1e40b7886a80f3)) (q (w 0x154441e40798046 0x20e441487fd056e 0x6240c0819b155e 0x20422d80910a16) (w 0x2cdc568408b8082 0x128c184830302ee 0x1edc21b87b2856f 0xadc32289b90f5a))) (q (q (w 0x75429888d90c4a 0x8c02088af10d6 0x298a15bc02311ae 0x48c58281790cf2) (w 0x234c0cd82b715be 0x8c0ea808b1056 0xec2e380410122 0x2b7a045c0790a62)) (q (w 0x5bc415819b1a42 0x24401180790116 0x2cc5a440798082 0x3ac040845b02fe) (w 0xf1c404408b8122 0x1d6452b8a0b08d6 0x64c39e84e70eae 0x8c467886b0a62)))) (q (q (q (w 0x34820b7c081090a 0x5bc41582b78336 0x18c3f38d2311ae 0x3bc075808b0092) (w 0x20422d80910046 0x22e03c85950076 0x3be031819d139d 0x1214011873b1011)) (q (w 0xec04880ef0fce 0xf3c01188af0a62 0x1e4020808b03aa 0x22e0208adf0102) (w 0x12840fb8aff0afd 0x2bca0b7c2311612 0x5bc6b2857f02e2 0x165404581891b26))) (q (q (w 0x116c048850b00f2 0x1e601d80410102 0x22e040853118c5 0x5c6011807911aa) (w 0x269c0db41f78b62 0x1c1b4823f074a 0x120c4698b9b0ba2 0x16cc2de8531080a)) (q (w 0x2364040841702e2 0x8c03c88d50bca 0xa242d381f0800f 0xf0c2b8829d0082) (w 0x295c54989491736 0x2d3402482130f1a 0x1f9c243870d0dae 0x7dc003828b0542))))) (q (q (q (q (w 0x235420b803b0bca 0x1e040802300f2 0x15c429884050489 0x328446b88d50496) (w 0x20411b833f05da 0x22bc40480db064e 0x2364048806f03aa 0x10401d80790046)) (q (w 0x2f44ce4007800e 0x3f407f804b01a2 0x401285bf0106 0xdc435e40258b0e) (w 0xc404f811f03fa 0x17443018657002e 0x294c26c895913ae 0x2a3451e84651522))) (q (q (w 0x1d6452b8a0b1526 0x57401187570eba 0x341c03c803b04c6 0x6743cc850b0336) (w 0x104003818908b6 0x20420b85870122 0x12e5cb803b8bca 0x2064273803b0115)) (q (w 0x66c683818100f2 0x116c0ce87990a16 0x10400381890102 0x36459d403b8122) (w 0x12c040406f8cba 0x6240cd8d070302 0x142c0488041000e 0x27c08689848097)))) (q (q (q (w 0x2a0452787390006 0x13425440038102 0xfbc2dd84110c66 0x1ea42c384cd0e2a) (w 0x42c0a0806e809b 0x103c20c804d1986 0x7f4333866f0006 0x182c328837306e2)) (q (w 0x116c3cc818116d2 0x22fc2c3803b0102 0x1d8c34988e7110a 0x1d6451e875714ae) (w 0x6743fa883b0292 0x66c68380790096 0x24402080070312 0x7c0a640038a16))) (q (q (w 0x18bc1fa85c0803f 0x2ec05f80ff0c62 0x1de433389c10652 0x198432e866b0cda) (w 0xfd45e2404d8b0e 0x12e41b880f9093e 0x42c36580b901a2 0x221445f803b0302)) (q (w 0x1d8c34c869311ce 0x20ec0a487571416 0x1e4025819d0fea 0x1c0c4819b1a0e) (w 0xc28580910082 0x10640868a8080df 0x1bc02640838102 0x1a4c4738885117e)))))) (q (q (q (q (q (w 0x17e400f85ef0be2 0x5243b186850006 0xec3fa850b1a0e 0x66c025883b0106) (w 0x116c0ce879900f2 0x6240c080910102 0x9200fc041000e 0x17bc2fc801f065a)) (q (w 0x1d8c34286930006 0x239c41d87f50292 0x1e402588bf110a 0x142c0cd8d070302) (w 0x20422d819d0f32 0x24402080070312 0x2ec03d40038076 0x34432e86671382))) (q (q (w 0x24f2000c0011462 0x1a4c34c80010662 0x1d8c2f885ef052a 0x5243d08083146a) (w 0x239c491883b0fea 0xc04588bf110a 0x20422d87990076 0x341c0ce818100f2)) (q (w 0x10400381890336 0x18d4000c50b0122 0x6940d485ce8007 0x18d42458bfc803f) (w 0x24c4705402599be 0x2acc67481b08077 0x12b42bf82311802 0x8c4e188d68097)))) (q (q (q (w 0x30a454f84c4809b 0x22a40258aa9016a 0x246402088c1071e 0x1344a180910002) (w 0x8c46b808108b6 0x246400089428097 0x10446089db0266 0x12e01188d70096)) (q (w 0x136032819d02f5 0x4bc037c19d02f1 0x32940cd8d7a80f3 0x1e43fb80e902f2) (w 0x2b405a85651406 0x1e60258717025e 0x145a03dc3311281 0x12c28b4083864e))) (q (q (w 0x230440d807b01aa 0x1e442e82a90082 0x12c06a850880f3 0x1ee40d80411182) (w 0x440dd82170cb9 0x1c3c3518273012a 0x16f407d80fd0626 0x122c24485fd05c2)) (q (w 0x28dc34986dd099e 0x18d428b888b03de 0x2504198854719be 0x12c49388e91112) (w 0x22a440d80411182 0x2560258cde8117 0x18d204fca510e2d 0x27c0ce87f7091e))))) (q (q (q (q (w 0x217404580db1216 0x104460804b00f6 0xa44313407b9036 0x1ee074807a8117) (w 0x2b3a04fc53f1285 0x25404f883d024a 0x25603d804901d2 0x20f41be89630ba9)) (q (w 0x12c2a386a50d76 0x10446080d500f2 0x206c04a885d01d2 0x4042ea409f9232) (w 0x29f43ca40b98096 0x1e4494809f0172 0x10446080d50092 0x217402e80e911f6))) (q (q (w 0x206c454807b012a 0x279c130831280f3 0xf203dc0db0662 0x9cc378824d005e) (w 0x19fc2fe866f042a 0x18d401281ef13de 0x18bc324864d0936 0x2ba4198853f0a76)) (q (w 0x280c4b2881b19be 0x15942a48a8d0182 0x3a44a089430d9a 0x104460807911ae) (w 0x12c49388e91112 0x120438a403d9152 0x1e7c66f86350a5a 0x285a03cc5651406)))) (q (q (q (w 0x27e2958095987e 0x44c2ea809b09f9 0x13ca04dc5650e9e 0xcc418940b9879e) (w 0x2f624189a08177 0x2fe01e848f1581 0x346074804b0c69 0x366068848311f5)) (q (w 0xf8c485807b1035 0xf0c2c08a71126a 0x19c143847903a2 0x2d3c5138a05007a) (w 0x2fc23e804b0a92 0x3444a080411182 0x123c3fb403d81b2 0x16b201ec0d1007a))) (q (q (w 0x1dea025c20b0402 0x17e434b407b80d2 0x2fe2b489991b12 0x34640f80011021) (w 0xf406cc4bb133d 0x3e6312894c81d3 0x91207fc98108c9 0x14342e5410b8ae6)) (q (w 0x18941598b990e06 0x47e09181ac821b 0x506296852f0d45 0x134a0a4cd211005) (w 0x277c406414d843e 0x2d2c59f8171881a 0x159439788030256 0xac436241b78976)))))))) (q (q (q (q (q (q (q (w 0x28dc3c182b30556 0x7de2a38569029a 0x172a0fecb230079 0x806159835716ca) (w 0x15c44e68e0702e1 0x15243978aa10c22 0x33d20b8c8050aca 0x82e02081811b5a)) (q (w 0xbf4363812b1005 0x66426f85aa842f 0x18ec31e82458976 0x6040a48041042e) (w 0x308c122863a842f 0x52402082170706 0x6dc40c42178302 0xe9415088050dd2))) (q (q (w 0x150c2d185c30c72 0x307431182170a56 0x5243ff881f0082 0x2b407841b78302) (w 0x12ec10bc7890c3a 0xd52122c041102a 0x92e54582d7097a 0x1e2417f80cd0105)) (q (w 0x151440a84bd018e 0x10045f1880c8107 0x20c30c85aa818f 0x150c40482b30496) (w 0x205462580c7007a 0xfe2041c8070a56 0x4b41b182a90c32 0x1ba440c80c70106)))) (q (q (q (w 0x3074122803d0c4a 0x10440e881f0292 0x151440a8c4b0a56 0xd0415981708107) (w 0x92435586ff06ea 0x1ba45cc86c31032 0x201c09e88131002 0xea063c6250082)) (q (w 0xa8406385630a6e 0xc9c19783a50516 0x307440588010a26 0x1044038181103e) (w 0x664401403b807a 0x1ffc40e80830076 0xb640c081b70292 0x66469c87b08077))) (q (q (w 0x20c2a282168107 0x20e40a84bb0c3a 0xc9c04185130079 0x207410582a5074a) (w 0x207c0208c1d0076 0x6dc0c081490ffe 0x151405687888077 0x12ec06c861d0a9e)) (q (w 0x4044f9408386d2 0xacc3818b990c26 0x2a84041803d0c4a 0x20742a385490cee) (w 0xec1b4837d1012 0x30744038815036e 0xee0c0881f0082 0x2f9c041cb151005))))) (q (q (q (q (w 0x354201dc1810076 0xee0c0803b0106 0x3ac0be80650ee5 0x1ff46a885331006) (w 0x20440c08041183a 0xb8c33340838076 0x159c1ca83d5061a 0xe84147823d043a)) (q (w 0x2ebc40b8d270dca 0x20043de80cd01c6 0x151c36e88131016 0x366538881c818f) (w 0x205c0ec847b0786 0x1034063804916a2 0x2d3c24b874f095e 0x201c2a4813f0aca))) (q (q (w 0x4640c08041183a 0x2f8c406803b1022 0x1ffc0c08041183a 0x31e0c080830292) (w 0x1c0c08dc11b0079 0x16cc1d841718232 0x1b4440b853d052e 0x80c11b867b190a)) (q (w 0x204c40081f5041e 0xc9c4028dc50f1a 0x6dc5e18c46836f 0xc9c54e8513007a) (w 0xda41b6836b074a 0x14c409f849702e2 0x1cc40282a1103e 0x5243ff81190682)))) (q (q (q (w 0x207401d88110aae 0x10460e88070106 0x37c406341718302 0x31e01d881102e2) (w 0x1463fc805111f9 0x1fba0b8c2690c69 0x1fe2045c8530116 0x22f20dbc85f031a)) (q (w 0x752105c8a5071e 0x188401e42178946 0x1040248cd0846f 0x4042b2867502d2) (w 0x4bc42f845b0102 0x60c41f42458b2a 0x4bc42f82450493 0x255c46142458252))) (q (q (w 0x24dc4128a39121a 0x4a442f8249048a 0x40405580b1025e 0x217a122c45b0102) (w 0x204024806902d6 0x2a241b2424988b6 0x92c122871e8497 0x9146ac8282849b)) (q (w 0x986593871f125a 0x1b8c33a818d0491 0xd9c15489c9062a 0x1a442f845b0102) (w 0x9140e880670ff2 0x7944618b270e3e 0x246a0f2c24d04c2 0xd9a122c93d1932)))))) (q (q (q (q (q (w 0x33a438f424993c6 0x15a43c1810a849b 0xf449b88fd128a 0x246a085c1e50492) (w 0x2d449e810b1552 0x2512085c1e50e3e 0x2434160852b0cae 0x1f14024846d079e)) (q (w 0x10342f1825d0eda 0x42c6aa8d65148a 0x15946e2872f0f7e 0x15fc0f2893711fa) (w 0xda438f82c30492 0x178c522410b849a 0x246c51e86571552 0x25141a280010eb2))) (q (q (w 0x6240c0837d1baa 0x2d412683690216 0x15fc0f2871f0592 0x92a085c3670492) (w 0x300408542498462 0x5a2124c2310492 0x20fc2b286750306 0x404024871f0252)) (q (w 0x24412481e310be 0x230a0c1c24903c6 0x8b2124c9db0082 0x125c25e890d1baa) (w 0x2074223891b1552 0x230c0c4819b107e 0x116c49e80490082 0x1c7c3fc82490102)))) (q (q (q (w 0x60c124806303c6 0x2aa405a8adc83c7 0x326c0c086348493 0x1c7c3fc8487048a) (w 0x124034806311fa 0xf20c1c1e30306 0x308c1fb41e3982e 0xb3c127861b0f96)) (q (w 0x92e02e87ba848b 0x8c572800711b5 0x69c0d18892800f 0x1894338424d834a) (w 0xacc13689c484bb 0x3242130c38f06ae 0x27aa14ac3e700a6 0x12ec01e42978c46))) (q (q (w 0xb16162803c8583 0xf2163c2c70079 0x187401e42c98c36 0xbce2bd803c85af) (w 0x15e217ec9e30079 0x185c01e43038c12 0xb4e30482d28613 0xf2194c4b30079)) (q (w 0x130401e432d896a 0xec625f803c86e3 0xf2167c2cf0079 0x2d2c01e43c793a2) (w 0xf56304857e87a7 0xf21eccb770079 0x300c01e43f597de 0x10164b5803c8803))))) (q (q (q (q (w 0xf2207cc090079 0x1b4c01e44119106 0x10de667803c8833 0xf2222c60918f1) (w 0x2d5c01e41998332 0x11964c8803c888f 0xf2235c6091851 0xfdc01e449b974a)) (q (w 0x127e59a803c87ef 0xf2254c6091a69 0x1d3401e44b38c6e 0x12e63048a6a896b) (w 0xf225dc609152d 0x2dcc01e44bf95a6 0x143650f803c8983 0xf2248c4910079))) (q (q (w 0x1f2401e42118422 0x151630489e08a5f 0xf21dcc6090771 0x102c01e424f849e) (w 0xc5e18b803c8817 0xf22a7c9ab0079 0xe5c01e43e987d2 0x100e201803c872f)) (q (w 0xf2218c6090861 0x1824262431f863e 0xbd630482f4898b 0xf22acc60918b1) (w 0x18244ea457994c6 0x15fe642803c8af7 0xf22c0c6091b69 0x1acc01e42bb8576)))) (q (q (q (w 0xb9e30482e68b57 0xf200ec01d0079 0x2bec01e45bf921e 0x170e57f803c8b83) (w 0xf22f5cab70079 0x4ec01e4407880e 0x17be304870a8277 0xf22fccaf30079)) (q (w 0x18244bd460b9596 0x184e38e803c8c13 0xf230bc64b0079 0x6c4256403d848a) (w 0xf542fc4245825e 0x2a641bd8aeb1802 0x12b430cc231048a 0x131e1fb84c68c37))) (q (q (w 0x187645b80011189 0x297a310c39d098d 0x924235462780d2 0x92630d8041153e) (w 0x1240c18aab12e1 0x279400089fe8307 0x295c0c1817f01d6 0x1874068874b0eae)) (q (w 0x1e641248d0719be 0x60430d80410c4e 0x60e310819d0336 0x3443982471579) (w 0x1a24528817912ce 0x60e02081830312 0x91e48b8001127d 0x92600085350709))))))) (q (q (q (q (q (q (w 0x291c076810113fe 0x9e4439861b0e4e 0x2aa20c1c183025e 0xbe406543858582) (w 0x13fc05b84e102a2 0x294416783f70762 0x34a443440b781d6 0x54625e8aa88197)) (q (w 0x145a09dc7030275 0x15cc5b342f98566 0x23dc47c83f78ad2 0x32bc2e744e18102) (w 0x18862b487830ce6 0x22b40358001113d 0x235432d88d28c4f 0x18c64cb86028c53))) (q (q (w 0x3622319c0410599 0x12455d46378b66 0x234c6a788ae8c73 0x14ac66f463b91aa) (w 0x19163c088c88c7b 0xb5a324c2b30f8d 0x6443b7464b8fae 0xb601687d48ca3)) (q (w 0x20a401686511189 0x24ec0bb4671900e 0x32417883628cf7 0x19c409681570152) (w 0x19c469c837d09ae 0x261c403818b0c7a 0x32641186408153 0x22dc403818b19d5)))) (q (q (q (w 0x2a642489870152 0x135e4c38cc519bd 0x1c54337836d1b4d 0x62c199863507e2) (w 0x1efc45888671172 0x37143d6864103fe 0x1c3c37682ae8667 0xccc35685bb0e2a)) (q (w 0x14ec29b864103fe 0x135c4628b7d0a26 0x230c45888671172 0x2a846e287bf0f5a) (w 0x22bc42489870a92 0x62c66940a98152 0xa7c031828683ff 0x1e8c2ae42af83ce))) (q (q (w 0x135e15482d68667 0x15820ffc1ff100d 0x21c1664537859a 0xbcc2564087819a) (w 0x26417086688a77 0x2122170c30d0626 0x157645788b70ab6 0x1ef231ec18d0019)) (q (w 0x1dc4a9426184c2 0x19be06d867a8cd3 0x19fe251883102ed 0x9d2342c1871065) (w 0xe5433381d3051e 0x90c139469382c6 0xdde1a582e306ee 0x1a662ba84590c21))))) (q (q (q (q (w 0xddc1a78555042a 0x75c33587690e02 0x4540b0811103b2 0xacc1308517062a) (w 0x151c33b86dd146e 0x18421bbc5491542 0xb8c1748a2118a6 0x87433586930ed2)) (q (w 0x1f1c3818357042a 0xddc07180dd02be 0x152451b86dd1542 0x14320afc2b30a8e) (w 0x2b8c0fe824f015a 0x93e45d849b03fb 0x12448287c11129 0x10a445982bb0d42))) (q (q (w 0xfec26f83c1084a 0x140c26082d70786 0x2ac0588849137e 0x404434852f0262) (w 0x7fc2a78523081a 0x135a058c2c11176 0x1df41a882bb8c46 0x23140ff88af06de)) (q (w 0xba420c81b085d3 0x1124414801d0202 0x14ac12782c11896 0x2c44be87630cee) (w 0x760ff88b31176 0xed426e813d0a99 0x25b200ec0b1003a 0x10345cd88bf0bb2)))) (q (q (q (w 0x20a409688c507a6 0x2a4c1278571003a 0x7fc459897d0eae 0x8c0ff8cde803b) (w 0xba6058852b115e 0x3ac4c7401d803a 0x146c28681b1019a 0xd143b186a5049e)) (q (w 0x2c429581ff1176 0x12400e845b0102 0x6c4098884886ef 0xddc1e9810102d2) (w 0x254412789b50092 0x22ec1a287630d4a 0x204058852b03fe 0x21a200ec01d08b6))) (q (q (w 0xb043b8857d1362 0xdde00e84c1049e 0xfee00e84d50981 0x109634d87570689) (w 0x22542fc89bf19bd 0x14ac0ff842507d6 0xddc45980cd0162 0x93c0d880eb1092)) (q (w 0x2c600e84c107f6 0x2c4174884710d1 0x761bb801d0982 0x187467540b19976) (w 0x123c3f2424f916e 0x18d433880a9033e 0xadc06540a983fe 0xb433880a90a0a)))))) (q (q (q (q (q (w 0xbc405382d2805b 0x63a054c36302ae 0x23243f388090c4a 0x32e46c88db1056) (w 0x15b20abc38f0c39 0x1e04459418f8c4a 0xcc428942e983fe 0x36c33d891d1236)) (q (w 0x144c18285ca85e3 0x2074251867b0c4a 0xdde4038811103e 0xac2298205008d) (w 0x2112015c28701a6 0x1ec6b640478946 0x33a413f89e880f7 0x105c43940d3825e))) (q (q (w 0x4bc523889d0e4e 0x27a2102c35f0202 0x9e4183812f073a 0x8140ea430780d2) (w 0x9140bd80410312 0x81618383a302f6 0xa1c6ba80d301e9 0x154462340d38082)) (q (w 0x6743cc8d071b56 0xdf41bc8c610302 0x4bc42380d302f6 0xa1c6ba81e701ea) (w 0x2c24183804103aa 0xc0c03d40d3840a 0xd1a03dcc0103ce 0xc1c03d8af915d6)))) (q (q (q (w 0x1b54624407b86f2 0x2e840c484ad090e 0xe640a28c8d15d6 0xde403d828b053a) (w 0x34c0318041060e 0x81630c8302828b 0x114402082f50749 0x8143bd827f04fa)) (q (w 0x34e18380d3028a 0x1f9a0a2c4a30b95 0x259c024864f09c6 0x1e5c415819b1422) (w 0x148c294852b081a 0x2024198818f092e 0x63e01188d90c4a 0x116c0cd819d0195))) (q (q (w 0x15ea065c0230102 0x1f9c327848514ce 0x81601188af0102 0xabc142811f0055) (w 0x75410282a100c6 0xae01188af0196 0x2b9a065c5e507ed 0x276208fc5910b1a)) (q (w 0x8160e685ab05a2 0x169c47a83c301ad 0x163c2c6892114ba 0x1c546f2856e81af) (w 0x1c3c3808374848b 0x2ee420981090486 0x2e3409f8b2f17e2 0x104424b818301ae))))) (q (q (q (q (w 0x2fcc317862d13b2 0x244c29886e90f86 0x160c1df85930b1a 0x1e34496834111c6) (w 0x15a43968dc50f7e 0x72c0e388770bca 0xbbc42b40d7839a 0x19941a289610302)) (q (w 0xda44ec84b5092e 0x164c2c687c317e6 0x71c43b80411176 0x1d5c49681cd0396) (w 0x15245138dc50f7e 0x20dc1be8c7484fb 0x1dfc13e852b0a7e 0x71c43b85e50aae))) (q (q (w 0xc3213ec1cd0396 0x2ee415485c90142 0x16ac2d981d917e2 0x1ba45f985f30c5a) (w 0x35c298806b18a2 0x16342f2827d1226 0x238c43e858f0b06 0x71c43b80411176)) (q (w 0x1e3449681cd0396 0x151c36e8dc50f7e 0x11e423e84ee8143 0x163448984e90a62) (w 0x72c0e38877077a 0x91206bc049039a 0x23d4241856b0aa6 0x29c41e180d7023e)))) (q (q (q (w 0x16cc0ec828d0b92 0x84c2f983a1087e 0x29142ee806b0632 0x28dc5a780a1124a) (w 0x15243ab878d0f5a 0x160c2c68dc50a8e 0x22ec471887d0b22 0x72c0e388770082)) (q (w 0x27ea050c92d039a 0x66c5228133085e 0x62422d88a31226 0x20460f838f0002) (w 0x22ec2c883bd0b1a 0x72c0e388770082 0x2ff2050c0a1039a 0x1e943208de50b76))) (q (q (w 0x24b425c851317e6 0x22ec471887d0b06 0x7340e58d1510ee 0x181c3df87ad038e) (w 0x104050820511a2 0x34543568a5c81af 0x28410284b9125a 0x7340e581c70082)) (q (w 0x47c0a28664823f 0xef42c68bd51226 0x71c0e681cb1a2a 0x249446888bb0566) (w 0x28410284b901ae 0x1d7c28940d78082 0x22ec471887d0b06 0x7340e58d1510ee))))))))) (q (q (q (q (q (q (q (q (w 0x81425c892d038e 0x35c47a80410142 0x35e49d84f08143 0x216c3ee848f1069) (w 0x5160c687ee823f 0x71e057804101e1 0x212a0e5c63d0e21 0x6c42f0407d80fa)) (q (w 0x21820e6c42b035a 0xafa102ca7f0dd2 0xacc651424589f2 0x1c4c43685730a92) (w 0xcd43f7427d8e4e 0x1243f8427f8fce 0x116c04080d685a3 0x35e0ea8497019a))) (q (q (w 0x9e4434879504f9 0xb0428e82450cf2 0x2bc24b845b0102 0x27fa122c1c70082) (w 0x20413cc9e5171a 0x1034057849708b6 0x3292122c1c7048a 0x1f9445b88290a66)) (q (w 0x91612280d684fb 0x35c122842b04f1 0x2bc24b845b0102 0x29d206bc40d038e) (w 0xacc56842458082 0x10427d8b6c84f3 0x2bc0d8824485df 0x71c06b82ef0db6)))) (q (q (q (w 0x21b410f83a0848b 0x5d42f083670e4e 0x6c433c847b0092 0x1c4c0208869035a) (w 0x1b6c03580af048a 0x2040e380d705de 0x76432d40d788b6 0x5d643487130e4e)) (q (w 0x1a5c2a382950f71 0x7fc6d488c4838f 0x9160ab837705e2 0x1d1a14ac0a10781) (w 0x28420042ef8142 0x2e050800a85eb 0x52a183c0a11895 0x2846c3414b8142))) (q (q (w 0xc6605083dc861b 0x128219ac0a115f1 0x28410443478142 0xd7e05087888413) (w 0x31b21bac0a10a19 0x28412d43778142 0xe8e05083e884b7 0x26da1dec0a10899)) (q (w 0x2844b943bf8142 0xf760508a7c8783 0xeba1f4c0a1080d 0x2840b743af8142) (w 0xfae05084b682df 0x127a050c0a103f9 0x36c05d41fd85da 0xfee1b88aa88177))))) (q (q (q (q (w 0x10062e785710591 0x10f407d83f301f9 0x15c466c885887e7 0x28542e785b10b66) (w 0x1e3442d886113fa 0x9a42ab877f1b8a 0x2cac5978b290426 0xe8a013ca4b004e)) (q (w 0xe04096824301f2 0x29fc6e488210376 0x2f8c2dd85bd0a7e 0x9a442180f70daa) (w 0x216c430884d10aa 0x213c01382d9038a 0x39c3ba40278776 0x168c16b40f791be))) (q (q (w 0xe0649d846e84d3 0x202c416853f0459 0x60c0cd88df11da 0x2bb2203c3ab13b6) (w 0x972208c3ad074e 0x23ac17983ab075a 0x239c15f83e3054e 0x1e0c2088b9b11ca)) (q (w 0xea42a48569169e 0x976476838f075a 0xe3c1d583a70701 0x97644c825d11be) (w 0xea41d389811295 0x226412e88dd071e 0xa9e1798e0684bb 0x23aa1c0c2f3070d)))) (q (q (q (w 0xe9c2a48b4f0f26 0x2044728411875a 0x8c208441788b6 0x275a208c8c711ca) (w 0x74402485f7137a 0x16642cf846d1292 0x15a45a7872d0f06 0xeb41d483a70a92)) (q (w 0x105c46e88e504ba 0x101c0c444178822 0x105c180c25d0602 0xc0446344078822) (w 0x10462b283018046 0x15a43c18b9b11d9 0x13f4470441791ce 0x33452681010262))) (q (q (w 0xea407b8775109a 0x1d3c3a1825d0756 0x62c43240f78822 0x202c47088c7109a) (w 0x52c57a899301d6 0xf8c208867504ba 0x3de20380f7104a 0x19c426878f0fd1)) (q (w 0x280c12e80f700d2 0x252c46e40f78822 0x97407b870684bb 0x104439783a9074e) (w 0xc041d683a9082e 0x3dc02088b081ef 0x15c08b816881ef 0x3dc067814e84bb)))))) (q (q (q (q (q (w 0xfbc01b83da819f 0x1f4c4f880970032 0x120c02e89470ac2 0x3ac4ff401981ee) (w 0x149466b8136829f 0xc0628c835e826f 0x21cc3888b59020d 0x10ac1e941078092)) (q (w 0x2ce40d58ac486bf 0xee45f185b1056e 0xbc419884ed03de 0x1040ff43a79116) (w 0x189406443a7874e 0x37143d683a7103e 0x754690871e8193 0x207402081ff0cde))) (q (q (w 0x3260c080c91236 0xd521d3c2b70e3d 0x226a1d4c4ff09ba 0x241c0b341c38386) (w 0x126426d8cde8757 0x7521d6cdc50eae 0xf4e1e183e30eaa 0x21821edc2f30965)) (q (w 0xfa467d44078316 0x14cc0dc4411852a 0xbd20dcccdf0c6a 0xbd617983b10c16) (w 0xfa4208832909fd 0x112c17a81ac8653 0x52a17ac2f30652 0xc3a194c1d5019a)))) (q (q (q (w 0x8941ff80e31562 0x143c4b785cd0482 0x155c3bf85730c1a 0x45c2a48b4f140a) (w 0x189a120c0f70226 0xe3c403415782ae 0xe3c46143e9900a 0x14fc55588aa87ff)) (q (w 0x34f444a8827115a 0x1e640cd818107d2 0x1f3c0ce808108b6 0x242208c0410e92) (w 0x193a20bc4110306 0xcc433e81810366 0x202446c84830c4a 0x105c4578b1311b6))) (q (q (w 0x10404080230822 0x1b24015818e8367 0x234c048800711b6 0x36c46c833105aa) (w 0x22bc0d981d51012 0x299a015c0230082 0xe745ca418f8046 0x116c55484c5016a)) (q (w 0xac09981890102 0xb560d980910082 0x30e41ea839900f5 0x62416a84ad199a) (w 0x6cc04881330082 0x126203dc4110056 0x341c06d899b0a8a 0x1e6403d861d01a2))))) (q (q (q (q (w 0x6240c0819d0336 0x6cc04881d50056 0xae020808108b6 0x1ee1d7895b0745) (w 0x116c2d385af040e 0x66c0ce81810102 0x1040c4802b0a76 0x1fec2f38ce08123)) (q (w 0x22444978971123a 0x6ce22d8bcd0f42 0x20422d81e700f5 0x14ec0cd819d0302) (w 0x1ee02081890056 0x18740688d070e75 0x18ac1848b94840f 0x81c16ac1331552))) (q (q (w 0x66c2d485ad0786 0x674040845b0f32 0xac29d818303aa 0xc2603d80410312) (w 0x20422d85a10ef5 0xe6416a80908733 0x116c29d807b0612 0x1ee01581830102)) (q (w 0x353452b8a8d0365 0x1d5c3ae83c507a2 0x91c24c820701b6 0x1ec30e80d11a0e) (w 0xac29d83090b62 0x116c3cc819b0302 0x7540c4819d0102 0x2aa203dc0410306)))) (q (q (q (w 0x8b448a84970266 0x20e440b80010a7e 0x116c1e78d99117a 0x7540c4819b0102) (w 0x603d80410306 0x20424c8a3b08b9 0x81c0998aa9092e 0x1e640cd81810002)) (q (w 0x6240ce808108b6 0x1ec020818303aa 0x602087d50c36 0x225203dc3ff1155) (w 0x1ec2d985150546 0x350c1f481810416 0x6243a4819d0102 0x2312048c0010082))) (q (q (w 0xf0c20288bf169a 0xa440ef84950b62 0x350c015838f00a6 0x12643ae8a8d0122) (w 0x20422d87990302 0x6240008749033a 0x51c45340538082 0x84c1b989a70b9e)) (q (w 0x14fc6588d2b0cae 0x55c456862b078e 0x2ba419886470b76 0x14c44a882710c6) (w 0x2a4c51e8965196a 0x12643ab87590eb6 0x1e64048859500f6 0x1d241f4819d0336))))))) (q (q (q (q (q (q (w 0x116c0c481810002 0x3dc01580410102 0xbcc309886c8003 0x14e000802b0046) (w 0x8c554837110d9 0x63c015808108b6 0x1040008b1300a6 0x8c64d886c80a7)) (q (w 0x4589808108b6 0x1e64394407b8082 0x36c03d8181033a 0x15f405081d51012) (w 0x22bc015808108b6 0x1c02988d31626 0xae01180010082 0x20243f383310d29))) (q (q (w 0x234c457814701de 0x1b2401588d900a6 0x402080071626 0x1e50380018046) (w 0x1592011c0010c69 0x42a3402b8002 0x9741ca814080a7 0x18d466f86750902)) (q (w 0x1ee00080f70aca 0x41878a2f02cd 0x25fc23086348103 0x77433540918002) (w 0x39c520831508b2 0x2582068c00101ee 0xda41a74157892e 0xa0c59e83a48313)))) (q (q (q (w 0x6ce07582f4831f 0x2ea0dcc0010371 0x14f20efc00103b2 0x413a42078002) (w 0x8b600082728417 0x59a123c00104ed 0x40b541678002 0x5a6000816882d7)) (q (w 0xc3a0b6c00102d9 0x418942738002 0x9de000831484eb 0x882151c0010a11) (w 0x45c0422181ee 0xc260008cde85ab 0x2ae2187c0010a25 0x428b43138002))) (q (q (w 0xdce0008ad4862b 0x2f8a1c7c0011b89 0x42a443998002 0xebe00085568747) (w 0x198a1e3c0010ad1 0x3dc00443e981ee 0xffe07b866a8013 0x157a208c0f70cd9)) (q (w 0x150220bc00101ee 0x3dc387442581ee 0x112e07b86a28893 0x1972226c0f70e29) (w 0x3dc330445181ee 0x118600085d488a7 0x1aa236c001150d 0x3dc5f4406b8002))))) (q (q (q (q (w 0x11e607b8cb088df 0x190a16fc0f705bd 0x3dc11244858002 0x12560008a28844b) (w 0x47224dc0010cb5 0x4356411d8002 0x12d607b8dc88943 0x2d6a25bc0010d85)) (q (w 0x2e6225cc00101ee 0x3dc5fe44c18002 0x135e00086d489ab 0x187a269c0f709a5) (w 0x3dc1ca44df81ee 0x138e07b8566872b 0x1aba0edc0f703b5 0x3dc27b44e98002))) (q (q (w 0x13de000869689db 0x48227cc0f70a71 0x4135412181ee 0x13ee00086e684d7) (w 0x141a04ec0f70139 0xee227ec0f70002 0x41f043b98002 0x141600086e887c3)) (q (w 0x7ba283c0010e11 0x43b741ef8002 0x143600087728a13 0x1e12289c0010f01) (w 0x41c445178002 0x4fe000813e8713 0x1ed228dc001111d 0x4049451d8002)))) (q (q (q (w 0x40e07b81028127 0x268a299c0011365 0x43c845398002 0x14f6000896e8a77) (w 0x26822a0c0010ce5 0x43b345458002 0x15260008a188a8f 0x1d922a6c00112fd)) (q (w 0x4044454f81ee 0x68600081a08113 0x222a2a8c001154d 0x407045538002) (w 0x155e000855a81c3 0x221a2adc0010fd5 0x3dc542455f8002 0xfe000803e8acb))) (q (q (w 0x15aa2b3c0011195 0x403c45698002 0x4581407981ee 0x3dc00080248ad7) (w 0x26e000809a804b 0x7da05ec0010179 0x4320fbc0f70002 0x405f410d8002)) (q (w 0x92e000824a817f 0x8020a0c0f70281 0x407f42018002 0x3e600080f881ff) (w 0x5d20a6c0f70299 0x408f41758002 0x71e00081c6823f 0x812065c0010195)))))) (q (q (q (q (q (w 0x42ae42058002 0x15b600086508abb 0xbe227ac00109e9 0x432242f98002) (w 0x15ee000895e8adf 0xfda2c1c0010f85 0x431043f78002 0x163e000864a8b1b)) (q (w 0x18a22c8c0011599 0x417045938002 0x3dc000869285c3 0xba600082e88b33) (w 0x57a178c00105e1 0x2ea0afc0f70002 0x3dc1f940bb8002 0x976000825c81ef))) (q (q (w 0x41a00cc0010031 0x406441078002 0xeae00083aa8193 0x33aa1d6c0010759) (w 0x433d43f38002 0x600082408b43 0xb5c36e82a904e5 0xc52120c6230ec6)) (q (w 0xcca103c2070576 0x61c1c942bb8316 0x34e0c180d28667 0x135a1c9c34b0459) (w 0x32943f244d788fa 0x16ae07382a28b47 0x21822e5c9970239 0x11822e6c8210a8a)))) (q (q (q (w 0x39c23045d5859a 0x6c461981e88bcf 0xb0429141e999ae 0x112e228844a8be7) (w 0x28211dc5b90475 0x18342ed45b98b7e 0x36c2a983150056 0x10f43c545db8662)) (q (w 0xd41a843ed87da 0x3c09045f7869e 0x182e01780fd0126 0x1264007811701ed) (w 0x3f40b387cd068a 0x62c34886751406 0x2c2c47e400f81aa 0x186629883988c1b))) (q (q (w 0x7a230dc811103e 0x1140e0461d8856 0xa645f38cfd188e 0x127a30fc2a1053a) (w 0xc9c176830f05e6 0x35440f88383074a 0x71402089cf050e 0x20744018181103e)) (q (w 0x1a40338be6838b 0x12fa0e2c80d038a 0x2fc1fb41f185e6 0x12561e78494817f) (w 0x1c6a0b1c16302ed 0x40409386f106de 0x18860808168893f 0x13461e784d10055))))) (q (q (q (q (w 0x7442d485b103dd 0x14a313c30304ea 0xcc431386298dba 0x16a419088da8c4f) (w 0x7bc43085b10306 0x189c06a8629061e 0x176c0ea83310606 0xcc406a80808643)) (q (w 0x26341ca81408c4f 0x24bc33a8a0304ba 0x4fa0a0c5311122 0x44c20843958202) (w 0x33c151846100b6 0x97443388b900f2 0x47203cc02b0cea 0x1cbc23f84690872))) (q (q (w 0x14c429940cf8056 0x11a669d884a84bb 0x7fc198830f080d 0x10dc18b44078082) (w 0x12141aa83a9141e 0x81c15483f9019a 0x1b740ff82c105ae 0x9c425431780a6)) (q (w 0x35a407483170516 0x14ac3268a7f0c06 0x188c317846f141e 0xe642b4878d0cee) (w 0x14c2a981ef0a0e 0xcc4421884f071e 0x21841dd81ff0052 0x10401484070316)))) (q (q (q (w 0x1fe43ec81ee804f 0xc5e683850c81d3 0xd56690839910e5 0x34844ff853110f5) (w 0x9c0c0831706aa 0x1041c58c8286ab 0x60458a871b162a 0xd56013819106aa)) (q (w 0x27fc1fcc6250aa5 0x7fc0c08d21074e 0x9e1aa80270082 0x20fc198830f1081) (w 0x7fc0c88355004e 0x3ac38d40278082 0x6446a88cfd020a 0xbe41034355804e))) (q (q (w 0x21b406680d70662 0x34845dd8105074e 0x6540c08d21001a 0x2182006c04103fe) (w 0x283c5d783b1061e 0xa4198818b07c2 0x7fc0138355001a 0xf8442c41958082)) (q (w 0x2f9c0ca8d850296 0x3401483310316 0x1040ff802706aa 0x9d40e88ac4832b) (w 0xf8436e85b1141e 0x654066805303de 0xd5400680290662 0x3602081ff004e)))))))) (q (q (q (q (q (q (q (w 0x28dc1b5821d0b31 0x984029870306ae 0x9e02081ff02be 0x57c013836d0e05) (w 0x464013c04103fe 0x10454e87a6832b 0x207c08d83ae85f3 0xaf41d2880906d2)) (q (w 0x4fa08dc811054a 0x1bbc0b08975099a 0x158c2418489002e 0x145c2ce86e50476) (w 0xe3c3d681d90b66 0x26a211dc3a3169e 0x20645f5881f09ae 0xd560208381057e))) (q (q (w 0x10342f1840f1031 0x120c50b86031522 0x205c1aa880d00ba 0xac3c6872f0476) (w 0x204440984eb071e 0xe94150806b0516 0x207408d8c470706 0xec3ff804103fe)) (q (w 0x35445f382f90302 0xbb416b411b801a 0x31c40442d785ee 0xb82063c00d17ce) (w 0x76411d8be5051a 0x83c1018ac5102e 0x200440984eb03ea 0x7d6193803b1022)))) (q (q (q (w 0xb5c55f84970729 0x31c1a081f5067e 0xe3c02987ad0dba 0x7fc40e87ff00d6) (w 0x207c298811b0082 0x31e006803b1022 0x7141648c6b0fe1 0x80c19f82f705da)) (q (w 0x31c1508067050e 0x3401d804108b6 0x2032063c11b17ce 0xec063811b8c36) (w 0x14c422a40c7801a 0x202440f81190566 0x207a0e2c36906fa 0x31c0fac327061e))) (q (q (w 0xa941d2800d103a 0x2f9c17c8181188e 0x1ffc40e80c7038a 0x3401d88111aa2) (w 0x1aa2101c04103fe 0x130412e832f0be2 0x204c40f8531061e 0x7fc6a8813d1002)) (q (w 0xa8403581950082 0x20044098181074a 0x1ffc0e2813d17ce 0x7d402081ff1aa2) (w 0x204440e80c705b2 0xee00682030076 0xec0a4808319f9 0x199a006c181001a))))) (q (q (q (q (w 0x87430884510b16 0xee0d282b3042a 0x8742714083935e 0x19dc1a886f1042a) (w 0x85433340c780a6 0xacc01384d303b6 0x9e02081ff02be 0x1ef20a4c4530e31)) (q (w 0xbfa0afc2611ad6 0x14fc29941958b02 0x12c42eb8610838b 0x33cc09581ca83eb) (w 0x1fec0c688608257 0x634521827e8397 0x83e25a81ba8407 0x8760d881af0965))) (q (q (w 0x216a11dc3bf08ed 0x1aa13fc84b152a 0x19c03542818502 0xb66080835685af) (w 0x872170c67915b9 0xc6428142ed8382 0x90c32b42f78a02 0x17fc30081bb0ac6)) (q (w 0x18b42e484790892 0x122c3b0851c85ff 0xcbc195864105fe 0x7bc51e878d0f5a) (w 0x20ea17fc3af071e 0x28c0bc43118622 0x6041cc852b02aa 0x216c0918c7711f2)))) (q (q (q (w 0x28e39388190316 0xe6429585211915 0x48c63b88f9085e 0x125c05180430e4e) (w 0x216c0158743108a 0x22fc0ea88190316 0xc4419e800d0082 0x10c28988f88087)) (q (w 0x55602d82de8147 0x1b740248b4504ed 0x1242188c0530546 0x20943d785f3052e) (w 0x23e449983210e4e 0xcc4021851307c2 0x10445f8819127a 0xd141208456852f))) (q (q (w 0x14fc0cc883a8483 0x1c9c1b882410a56 0xcc402185db127e 0xa5c48480db127a) (w 0x90602088bf1032 0xa5e0218313127d 0x1092120c241122e 0x133c1f8843d0c9a)) (q (w 0x1d5c5748647068a 0x1a7c34d83ab12ca 0x2041d9816709da 0x20606a833106e6) (w 0x10445f85531279 0xe3c34643199032 0x76c34380c501f6 0x1ac021888500b2)))))) (q (q (q (q (q (w 0x35449e83310482 0x44440c8041117e 0xd1400880f6818b 0x1d5c07e82750932) (w 0x1a7c34d868f140a 0x18b406240118662 0x5ac49f83190c5e 0xa5c04081150022)) (q (w 0x248c49e824100d6 0x22fc42d80d5110a 0x4602188190082 0x1a4433a80930241) (w 0x1bdc371802f00b2 0x21fc154862704e6 0x216c06a801111aa 0x9040358043110a))) (q (q (w 0x24f402088bf0662 0xa5c48b883b1032 0x17cc0cc80f48023 0xd14574852b0c4a) (w 0x24fc1c787570f5a 0x440cd812702f2 0x22fc0218297122e 0x20ec40c893d0082)) (q (w 0x10c284893e8023 0x44c23040118022 0x5400b849a8103 0xd401b853c8127) (w 0x3d61598276818b 0x1aa07bc37b00d5 0x341403540fb8456 0x44e3e2806a81fb)))) (q (q (q (w 0xfb2048c0910545 0xc2401188f310e2 0xa8c01780170122 0xac3a184f108c2) (w 0x76e015874309e6 0x2164427846d10a5 0x14ac184422b90a2 0x76c509854c8483)) (q (w 0x168439888f084e7 0xc662318b9a852f 0x70e02082990385 0x15c0b4803709a1) (w 0x177c2408a2504ae 0x3943528a270e5a 0xe8c1e383090046 0x3961e7853900a6))) (q (q (w 0x1ae212bcd5500d5 0x3d20f0c1e107fe 0xc4c46d40f581ce 0x3944594299919a) (w 0x39c45c80e710ce 0x122c01140e584e6 0x6940d1824684e7 0x22e427e88c28643)) (q (w 0x16cc17f432f917a 0xcfe1da83e4867b 0x24dc49e84830a8d 0x17321a8c8fd1236) (w 0x39c05843558776 0xaa424b823686d7 0x10443b5437389ea 0xa14035437b8aee))))) (q (q (q (q (w 0xe56547892a8707 0x12ba1d3c1f7122d 0x22ba1d5c11d08be 0x23121d9c8cf00f6) (w 0x11841d585310282 0xeae015867502d2 0x1b621dac96911dd 0x33e215cc2b909be)) (q (w 0x26415c43e58356 0x274c177409985ba 0xae63de83d30092 0x89e11383ff0d81) (w 0x16c24083c908cd 0x15d43b483ff096a 0x149424b840d0c2a 0x16e2e3852b0a46))) (q (q (w 0xf6419685eb03e1 0x124c23942dd85e6 0x1be407a42ef87be 0x14ac08085f28793) (w 0x3341f6c30908c2 0x7521f8c2c1175e 0x188c200440786ea 0x100610d87a50bda)) (q (w 0x103e23081010a91 0x554230442581ce 0x37420841558546 0x9da217c15501c6) (w 0x10940ea4437869a 0x251222bc3f108ab 0xf0222fc93d1b76 0x1634270446780ce)))) (q (q (q (w 0x37c21c8cd488db 0x37e009851b161a 0xeaa02bc05702d1 0xeae015874f0232) (w 0x11be10d85ed0b9d 0x14ac1a482cb0a45 0x40431285330ca6 0x33407384068597)) (q (w 0xefc53282948693 0x11ce66588bc880f 0x187223bc36b03a9 0x118223cc3450a56) (w 0x179c0ea447f986a 0x59c08081728903 0x22140f6889082e7 0x782242c1a50352))) (q (q (w 0x10120f0c1f90346 0x159448e41f98b62 0x21e41c781550eae 0x1e1c47887871222) (w 0x11843ab83b4880b 0xed620288cd071e 0x159421782df00ad 0xeac43c8911123a)) (q (w 0xac33a838f0eae 0x23fa02bc0e30082 0xed402b88f10626 0x23341d988c880af) (w 0x1041da805710d6 0x22cc03c880680af 0x15e0208057116e 0xc521d5c5130be9))))))) (q (q (w 0x232415983ab0c1a 0xfb40ea43b38a26 0x15c1d983ab081e 0x4440f082768767) (w 0x21a20f0c2b31446 0x10401684ff097a 0xed60ae82cd019a 0xfb61d9804100ae)) (q (w 0xfb40aa85651189 0x22e4459838f0eae 0x1041d98867115e 0x15c1d980b102ab) (w 0x75445980910082 0x15c1d98155003a 0x578082 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10688513161489111981268767336894274006150851846171),(1,68725584298016),(2,50030933434397),(3,57181517660198),(4,1805962143481282566),(5,98967590600851),(6,1761313),(7,1062182780209906294825939099673),(8,1917034),(12,259998239031525821662181457951),(14,986406528108871734),(15,199018853261347),(16,1035891143395270680),(17,655392),(18,224308761493536),(19,156546505330369931227452124706665136357382),(20,10604183585),(21,428),(22,119309226369078),(29,503637012683250568798615480422418822086662),(30,124257364500594),(31,56826413126651923451830359),(32,183),(33,15704342561),(34,815238954265763984),(35,12618090910408098897945),(37,127006882013353),(38,113810125045905),(40,927820696128839695),(41,432),(43,113262180171807),(45,18582268726655054913111449876323181347141698665880384218218506),(53,1425454),(55,87421510402193),(58,127006881923177),(60,55009482455701102111481881),(61,247615513834305568113009352727),(62,102265185058849),(64,409845160357314579),(65,4125794401421121043079227024865435404541706246),(66,932356183070220359),(67,8523368653384993456151),(68,113260167823392),(69,539789615011368220744575352854),(71,1504258906229694478),(73,517972787932028935),(74,12323415953562860642318),(76,2312345739823463589104412837208079),(77,409868250168680467),(78,34456525915544701768908806),(79,12323411414225011728398),(80,8338914727845095194738),(81,15705161834),(84,544750443698991235197847158899),(88,8080493622092751953943),(91,7932942212246935855218),(92,1540287703248658454),(93,11437526309087280939033),(94,68724778598429),(95,4243233078741328805926),(96,3481903),(97,1058470171944542355),(98,58830448975883),(99,247606143921333798935885725702),(100,8043496574797497466913),(101,563013182521401386),(103,43435876941838),(104,421969577030705656456758333513648002187274),(105,69822365953252905672663086),(107,14161666199),(108,1612345296145399832),(111,3858185466848698294028083097479201133080797199),(112,11437373171306787553299),(114,4665464295148024255744633737576479),(116,79171816972304),(118,102815008776220),(119,96217938944145),(121,13872514559911175970872),(122,93695994163116321102151711),(123,12550774830),(124,563016481593188412),(125,102815948431406),(126,842268248410013742),(127,481935193277063238),(129,1012721392360838498943123038222),(130,113810125013137),(131,113260302057487),(133,8486344543255389225080),(134,37783396492986988374745143),(135,1558295503815794717),(137,1058448728111824942),(141,14631419928),(142,6174670880),(143,1053929183887818782),(144,222846737750257574251306500102),(149,986375190215786529),(155,8117553791813754798236),(156,8043627195683057156252),(157,39050758152598425237537386252355428378),(159,50583642456090),(160,1062180664589825552016178667543),(162,981863889644036127),(163,1925266),(164,1472695771055865862),(165,1040449725315334286),(166,2535566149850188328264132368547871),(167,118208171532412),(168,8634062633025789968531),(171,1540347076876361759),(172,9664692257),(175,4178636939803671142434021946114070),(177,103367400738063144695619599),(179,1288047087694594070),(180,1288047087694594062),(181,1288047087694561294),(182,1288046537603203086),(183,1058472368820052110),(184,86866787565598),(185,86446276686125226407485462),(186,70730646769465117362405423),(187,1540294300586926102),(193,118210050777247),(194,86446239594516636052193327),(196,1414234190802993194),(199,777481961752963220729441509426),(202,65591162518627196704292979),(204,990912325082046578),(208,1053968766306558000),(213,1368210),(214,1400978),(215,1466514),(216,1859730),(217,8671010164365583343730),(219,86871083253793),(220,119860592115741),(221,14905419600110310195234),(222,1384594),(223,1417362),(224,1482898),(225,129208052736173),(226,563016481593196573),(227,69520835506133846121111594),(229,86871083286561),(230,129207314800786),(231,194621209362531),(234,1753174),(237,927789354141868054),(239,93696215596118192817561625),(240,421969244703354975981790823339307602886662),(241,842266599142613106),(242,932347938948333688),(244,1058466873409659082),(245,203417369329699),(246,563008783870550058),(247,8121024568),(248,71032915243979706371031154),(249,1612398076126617698),(250,276895188119542529707702894009510433681369394770706466),(251,309517352276634317414853787679),(252,1058472919313563753),(254,124257230561394),(255,12214255649),(256,66499000275189672045895722),(257,104580127014830262007898143),(258,981871587970867230),(259,7748177509188844838934),(260,851283145722814632),(261,1360113478899384334),(263,309515236398254119927551426594),(264,8338910223695174844530),(267,117655462436947),(270,12080791666),(272,264949393471234821048244518918),(274,17531121683048928624328710),(275,262457192598933338477446643718),(276,14905446625006609326090),(277,69521278372140895469199390),(278,1360113478899417102),(281,113812741693515),(282,128654538801323),(283,124258908258418),(284,1612398074918617126),(285,954876934013198478),(288,1810464),(290,981884782043127855),(291,1360112928808026126),(292,4612167953620597448730),(293,355810211233259546),(294,247723820377620494),(295,119858981683232),(298,8634058098081557733406),(299,1058470170803527726),(300,129207784317098),(301,8670956116774760267930),(302,563016481593196635),(303,1058470168789909645),(304,34758794277445106609111062),(308,995410979054829682),(309,3288653839),(311,1585335794418319377),(312,66196621656182437750923407),(313,598048),(314,1396146674501730326),(315,1396146124410372118),(316,111830250545370408382062647),(318,106393515726244408491163680),(319,70729023347852956301246490),(320,792727004046802990),(330,14228750536),(331,103371644061222677013782550),(332,119859250151456),(333,6899870500373311791134),(337,17594266599438),(339,71032915284523648158122098),(343,1040427732532715665),(347,118208171581587),(348,571996610096259012252139733014),(349,3210093800229515288601),(350,842274297200484497),(351,127008090284239),(352,120410953375858),(354,102816485367922),(355,99517816004722),(356,134155586650226),(357,7708231791210006797421539622346779),(358,117659959279639),(359,102816350888050),(360,1053962173465280527),(361,819754100241612915),(362,10551929440923711389721),(363,113809185431598),(364,698121168120897578),(366,71032915284526946693070962),(367,15089702383366206349318),(368,986391134141145239),(371,8080637785666051260531),(372,13825916982),(373,13909362977973501091862),(374,1196146),(375,1040445326933696657),(376,981847946524287001),(377,129208120270962),(378,1058472920454709362),(379,968387732626915470),(380,11611119761),(382,12550824050),(383,37783396443452339940245537),(384,8154447287109207810198),(385,15705333875),(387,121510733349021),(388,753696),(390,98968060395688),(391,68727597850680),(392,579412159892778200177200848918),(393,8389353504),(394,30790016974870),(395,14631420060),(396,109412398843081409199398927),(397,15503999122),(398,1892498),(399,990912325216264306),(400,166029410197518),(401,104580717454789896468922394),(402,114856586921469712085499964),(404,1040445322906222615),(406,120410819158130),(407,8486321997215946948640),(409,50031738740765),(410,810744701695393960),(413,113254932422687),(414,37783396438948740312875041),(415,117661570277575),(417,119857371365409),(418,23623073824),(419,98967926202510),(420,8080367521303252688919),(423,1414163272303001642),(424,8634112174270958207063),(425,1414163272302936090),(426,927828395126161438),(427,517946396431958042),(431,8670956121173276180594),(437,8080493622094966546455),(440,120410684416114),(441,8338441779507691413526),(442,986406526230118514),(443,98967590625448),(445,34458297014635613919461382),(447,7896026205548200976414),(448,71032915266509249380204658),(449,96768432914478),(450,8634062633025789968498),(451,8523413693780991590574),(452,69823804902845401920643094),(453,12550660253),(454,129207784276138),(455,413),(456,103371201177208933120139334),(457,91276150149420264703877134),(458,3080293),(459,563012631691485213),(460,753743),(463,14832845001),(464,463901001343385614),(465,420),(467,38884340751517621634103887353587449887),(468,121510464995478),(469,927771761955823639),(470,14630912032),(471,416),(472,118211661160562),(474,8080493622642507767831),(476,126451958308920),(477,113260301525022),(478,810744151738220686),(479,116562259992721),(480,8523382166934332252302),(483,424),(484,6288118973741781913952178510684191),(485,13872933394676588429367),(486,10552357352165933514843),(489,1040445326731173919),(490,15436898419),(491,12027664488512367419398),(492,1017933926604423282),(493,1058472918106128498),(494,1058466322848104590),(496,8121016376),(498,1040455773166624914),(499,8486322008206566809616),(500,1787947744971800582),(501,986405429805555859),(504,69823546725036846611693599),(505,100061665476640),(506,124259042738290),(507,517973337956999210),(508,563016481592762393),(509,8634062628074497925234),(510,2914833287466285522969),(511,1823976541990764550),(512,940943844211168035737010921517),(513,1053945128820097138),(515,7933054828629254611086),(516,13356496664934795034666),(517,103366643654770),(519,986336149297684502),(520,1841990940500246534),(522,932341339932188702),(523,1012721393541430119660534218762),(524,986399381619105906),(525,1058470169796796570),(527,12175256457150223441930),(528,12175328513094859710474),(529,12175328519691929477130),(530,986336150841196575),(531,1558295504352665629),(536,113257550340174),(539,93693927983656080322551830),(541,96218408689806),(543,11142297321521979711530),(544,226504563097632),(545,1058466322915647630),(546,8670987648570161225843),(547,1017933926738862194),(548,1824012830304206920),(549,247613398103517339262421909510),(550,1837523629186318408),(551,113811198836895),(552,1751918947952836614),(553,1769933346462318598),(554,986405969829560351),(555,69823546688956918342615071),(556,1819518574713471015),(558,12618608874393025790031),(559,13356496617655794884655),(560,17594266632214),(562,1058472919716937842),(563,8523382166934332498065),(564,837756402578964513),(565,6899902032168378056819),(566,579425459663894030720105799722),(567,13356005718149585920045),(568,409871550515511325),(569,1035927976698699799),(571,8080637774668249686039),(572,1585396276149215264),(575,6862450034437058191386),(576,963800558974787610),(578,15703957539),(586,31133049944347491539558414),(589,517972787932479526),(591,66194555386654601932922922),(592,8121122919),(596,648584874647511056),(597,12470404365078758055954),(598,129207784399023),(599,1558296054712582170),(600,11437526291494759424041),(601,124256894992498),(602,1824026575273435208),(603,68727262249052),(604,411077715827796721407849408258558233034758),(605,810742502201925747),(607,8338874179505261527154),(608,563016481593065532),(609,6288294709540321106910483858055195),(610,70730241085243671794827379),(611,103366643630194),(618,1837537374155546696),(619,114907354587184),(620,1558296054712647754),(621,119856431865937),(623,14942074387581001416719),(624,70730646877534465519370282),(625,247605841542286926641138581510),(626,13577839586020957044783),(627,193520221159456),(628,517972787932512298),(631,23623073872),(632,188022327492630),(633,188022327394326),(634,47834259308566),(635,26391433527334),(636,1837523629790265373),(637,50032946708506),(638,4575337528513956446240),(642,68727262240860),(644,8388870173),(646,13825704028),(648,23622582289),(649,647200),(650,4464575980033731199001),(653,517964540790104090),(654,753744),(659,986403780672307293),(663,990912327095312498),(665,563016481593196636),(667,64684246675837666111782943),(668,56630687948822),(669,409845160357371918),(670,58830449360938),(672,486447589735653418),(674,68724845707293),(676,986372986628210710),(677,102816283861146),(678,5839044630),(679,193132550029904561722414415878),(680,13825409056),(682,481918149437308975),(683,409860003831472142),(684,6936818044912748806259),(685,119857370890270),(686,65893320177534707198853134),(687,119857371381850),(688,355810211233259542),(691,10551749296938616569873),(693,8389353552),(694,8388845593),(695,113262180384800),(698,194620672491619),(700,1058472920119394418),(701,10551893420373029634070),(702,15705358563),(703,1058473471284396146),(705,68726658138172),(711,945853786403782712),(712,11142315338119445266446),(713,70730646787462470421659686),(715,102816283877533),(720,63228026216470),(721,12987327562194717425696),(725,391843406298734606),(732,8338914727844826472562),(735,1017931725836279922),(736,102816485163122),(737,102816485294194),(738,15638003880),(741,711647912136015902),(742,711654508400476190),(746,7896026205543435853850),(755,391843406298734618),(757,1058472916428152946),(759,1666451723256750181),(761,990912328974418034),(762,927784407883046935),(763,1414163272303001611),(764,1058448728514576498),(765,111229809129357253850562576),(770,1277980),(771,3383355),(772,950359589014364275),(773,26127463994128974080537096271970471788561473650703),(774,113254932619319),(777,124259511984242),(779,8671010163818981802098),(780,8389353551),(782,129207382008015),(783,97318523379736),(784,1288114707726852110),(788,311),(792,13577515286163439878174),(793,14362591255),(795,13208413755560050876454),(796,113812741693455),(797,7261682063565781206096727329161263),(798,80274012774431),(804,4243233054552609906714),(807,102264245534753),(812,11585037196439035723823),(815,13577857559735992901680),(820,747748125482682656079890096145),(826,3514655),(827,3547451),(828,1466519),(831,4243165518152532705302),(834,981870486713802783),(836,932341340871843994),(837,10470178849),(844,67133519155187911042231414372339908647),(846,127008761372879),(850,3547423),(858,111229661555406863466283056),(863,224308023312483),(867,8117414155484147122321),(870,3473467),(871,13651113095330943262770),(878,3547447),(879,85771571306524),(880,7896026206651471290510),(882,463901001410535438),(886,3350841),(888,32989308600346),(889,118208171532408),(890,927828394320977935),(894,129207784415402),(897,517946946456313882),(898,3219811),(904,10604396574),(905,15436234854),(911,1196152),(912,1058459725644046478),(917,10551929453568162258970),(919,3514703),(923,94905289007684416478355482),(927,108861315989585),(928,193522435358749),(929,3514711),(933,1585386929427447840),(935,3514715),(936,990912328102273181),(937,222108463186019),(938,47833453879327),(955,12322888959833724805134),(959,3416427),(961,3481963),(963,409860003831472150),(965,2028471242300489109506482273075206),(967,23622574097),(969,1612355193965133894),(970,1053945129088696474),(972,13825605713),(973,235851083202582),(974,71032435529555147406688412),(976,59380607868960),(978,14020088509751536082989),(981,1053958323832209555),(983,8523382168583599734931),(990,247715023680618510),(992,1053944579131490446),(995,481917599077490714),(1000,986399381686542483),(1005,1360112928807968785),(1008,111833681743350910123655184),(1009,193524516667424),(1014,981884780364947479),(1016,1053962173465280654),(1058,1540278906819895321),(1076,12215009334),(1078,12483444794),(1079,10552181672741024563231),(1081,13825622094),(1082,104576695600647841765384221),(1083,98967590600828),(1085,14630928474),(1087,120409074057373),(1099,8043708259925788049435),(1114,1058442131310518414),(1143,981886981669904411),(1152,12765664863547799822362),(1153,13872987458213014601758),(1154,7600878300365559554063),(1191,196819561537571),(1193,11142315338119512449038),(1194,1058466322848489614),(1196,199018785882147),(1198,8043600158136333500446),(1200,1540278906819895327),(1202,3449209),(1203,788217906391629969),(1204,193522435842080),(1206,102815746990234),(1208,12323479003411378044942),(1210,206716307144807),(1211,8486484160886587252763),(1212,2892063),(1214,23622967328),(1217,8633923006042299809964),(1220,1558314196654440474),(1221,13872879351481059885111),(1222,193519348686880),(1226,126453501706321),(1227,86871082934302),(1228,3481959),(1234,1058466873409683663),(1238,14020088505352482938909),(1240,1058466322848080019),(1245,1035945575932575886),(1253,13651153631026661310514),(1254,1058470170803519662),(1255,87971601735822),(1262,8634062628076712738963),(1267,1540278906014588953),(1270,14020088512500382261301),(1273,120406858768467),(1274,119860592615502),(1275,10469998625),(1276,262466865186225991416331452422),(1278,1053929182612791326),(1279,1196156),(1281,3514721),(1282,3449143),(1284,86322065391674),(1285,3383643),(1286,126450682568735),(1287,126454441230369),(1288,120407194837134),(1289,8486430102296889712670),(1290,13577857593823336398878),(1291,183623744045070),(1294,1058470169796755610),(1296,11437499272096421175334),(1297,11437499272096421175318),(1299,3449175),(1301,3383639),(1302,711647909250457630),(1307,3547439),(1311,932341891634380959),(1313,119856431865872),(1315,102815008776282),(1316,986406526565638286),(1317,103916399476766),(1318,932341340804694166),(1320,968376734960574611),(1322,1630414673927823458),(1324,127008761127078),(1325,1058448728716075162),(1331,986390583647100986),(1332,1657453319558070320),(1334,8486484121853924925523),(1336,1612355193964904486),(1337,8486322015906839584791),(1338,1040455772025569454),(1339,103371644007166290231484498),(1340,8633787858466026315806),(1341,1035907085977919535),(1343,119857371389982),(1345,13577839566227331530800),(1350,3481969),(1354,481918149437284378),(1356,102816485294234),(1360,3449203),(1361,8043618185727237677083),(1364,1053962723422486682),(1366,8486484158686758821927),(1368,1612345298024603689),(1370,120409073991837),(1374,118208171532312),(1377,2028466291749516060052333485178886),(1379,6862832853051513225232),(1380,86869271273502),(1384,13651153631026661179442),(1387,8634112156672665083962),(1388,8634112154473641828406),(1389,4237642543515028428393852107909265964690407458),(1390,986391134678106271),(1392,711635265403674654),(1396,1693419988129865753),(1397,124806650757288),(1398,13208332681418425950255),(1399,91277847448039477437923375),(1400,1711436585663037469),(1402,1058466322848465038),(1403,8043744286519219970071),(1408,206716307038264),(1410,950347492976992403),(1411,96216797241383),(1415,86446239720618523787264014),(1416,1058470171944501402),(1418,986406526632845459),(1420,986406529451647123),(1421,111061144649821),(1422,111061144592477),(1424,990912328639144083),(1427,96218677321870),(1432,1040440377788973202),(1436,927808051544481870),(1439,1058466323049865370),(1441,1711436585058926652),(1443,990912325216297107),(1444,1035946125889749142),(1446,1657393389530382384),(1447,3449191),(1449,120410617364555),(1452,11745247374),(1454,127005338452137),(1456,102815948423322),(1468,1058466322915647686),(1470,819723859510845494),(1482,986391685037965471),(1483,193520221151264),(1485,1630371791766306890),(1489,129207784677578),(1494,1040428282691272873),(1495,1040449725517127830),(1496,129207784538314),(1497,10551929453568162258958),(1500,202317388111945),(1502,986376289995956366),(1516,8080516174183870578843),(1520,101166882226237),(1523,10604380193),(1529,14020088512500852416604),(1531,1040418382992457758),(1543,990912328102043805),(1544,990912325216346195),(1552,127008761258150),(1561,1058466873409659027),(1562,837701420219359255),(1575,111829881506892948957519927),(1598,14020088512500852293692),(1599,932333094467485841),(1600,1657391190238691376),(1604,262473514573395310948597170186),(1608,8486430115490425069607),(1609,13651153627726985224245),(1613,8634062628074900676755),(1618,193520220766225),(1628,7018496128474099116123375454617626),(1629,117659958239255),(1631,14161338519),(1632,986391685037899933),(1636,8117513248419844145206),(1637,1035883993079472151),(1640,1035927981598785678),(1641,12214255646),(1644,1044962122311000233),(1645,8633913996085943459883),(1650,119857237606493),(1657,86871888756769),(1662,10470162465),(1667,14631010397),(1669,711654509138894875),(1671,837769590141607959),(1672,102265050841121),(1703,108203104088588605979025455),(1704,10604478497),(1709,128649974456375),(1712,7896026206651471315090),(1714,8670987648019868377263),(1716,1058472916629209118),(1718,1040455770481934478),(1720,109415461452999943349174379),(1725,115459191160925),(1727,113261912137782),(1730,932325396946477086),(1732,13208386729564038815782),(1735,103365905481785),(1740,1035941172315086919),(1742,70730646931632093518160014),(1744,127008760987814),(1755,539805937133561809179447034001),(1757,13356005718149585920047),(1761,118761685672083),(1763,10469253151),(1766,846779545021571226),(1768,981886981401468955),(1770,10469965917),(1778,123617129618052973334986786),(1780,128656685768782),(1785,119856431865889),(1795,8670987648569691291822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546919 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12402085570fd9 0x112a048c0cd0296 0x1f9c08b852d091a 0x3740338091119a) (w 0xe8c55081eb01c6 0xc2421e8baf092e 0xac33a81690046 0x754066814b0092)) (q (w 0x2c3a048c05701ce 0xe1c2b8860f0c4a 0xe540b48dd10122 0xe8c3d686751542) (w 0x574020838f0056 0x52c0248baf092e 0x15c06680e703aa 0x45e0d883e48123))) (q (q (w 0x39c0ea80910f5e 0x8a048c057019a 0xf4c0aac2a30c72 0x5ce4bc817283d7) (w 0x2441d9c1eb00ad 0xb40ae80868123 0xf96048804100ae 0xf942a683c302a9)) (q (w 0x24401682bf03aa 0x18ca048c0570082 0xec408b415582ba 0x15c0668155175e) (w 0x103c55141178122 0x22da0aac1d508c2 0x45c0aa801d0f0e 0x45e02088af0122)))) (q (q (q (w 0x24408b845700ad 0x75407383b287cb 0x1d40f743b3822e 0x155c43d407583a2) (w 0x52c5d780490762 0x45c04881eb019a 0x24602b83b307ca 0x24604883e50531)) (q (w 0x256429e84110d7d 0x45e1d7877f043e 0x52e215817308f1 0x184448e86251235) (w 0x7be33c823682e7 0x2ba211bc3c30711 0xbae312833105d6 0x1fb448d8811123a))) (q (q (w 0x7fc1e985ae8763 0x10a1d9c0410122 0x7441d943e592a6 0xe8c502830301ea) (w 0x2440ff800d03aa 0x2440ae807d0082 0x10162d088cc87db 0xb9459f803b05b1)) (q (w 0x75c0e98497094e 0x2a8407a86150c22 0xacc1d18315140a 0x282412d42d981ce) (w 0x6343f383d305de 0x142c0ff815d08d2 0x340ea82d90856 0x104703857103fe))))) (q (q (q (q (w 0x96e1f6806b0122 0x7541d18a050791 0x10404881ff001a 0xb940c3802685b3) (w 0x74c16c85710c22 0x3d451181a303ae 0x17bc50280e70566 0x340ea83a31542)) (q (w 0x1014020809103fe 0x1040ff80e707a6 0x96c048800d03aa 0xa845f3402780d6) (w 0x4ac033843a84b7 0xc0c30a8497167e 0x3d40e883b30ae2 0xacc1d18a051542))) (q (q (w 0x75402081ff02ba 0x1f40138091001a 0x2f9a013c09102ba 0xece215830705de) (w 0xc0c21581e91aa2 0x5ce62781728793 0x101415982d90ae2 0x39c1d183d31542)) (q (w 0x340ea804103fe 0xea013c0270122 0x2a8411689530aea 0xee0298a370746) (w 0xa2c13281890749 0x15d417286108313 0x1dac0c489530076 0x3d40eb81d305be)))) (q (q (q (w 0x28dc33b8327049a 0x5840888a051542 0x57c1d18053062a 0x6042ca815d0566) (w 0x75402081ff01ce 0x9e0138091001a 0xf444b084390f15 0x1d0c3aa8399078a)) (q (w 0x1f201bc0370056 0x9e048815d004e 0x6dc0e585711395 0x63c14e82a11b42) (w 0x19dc19380f503a2 0x14c18a8a051542 0x6040ae82b30746 0x75402081ff01ce))) (q (q (w 0x2440ae807d001a 0x1a62013c02700d6 0xb7c10a83ff0ed6 0x19642fb834f0222) (w 0xe8c55082b30e06 0x75c0d180530cee 0x9840b083928077 0x28dc0c081890076)) (q (w 0xc5419380530cee 0x281407a82b301ce 0x7fc00681d50746 0xf0c598403b8082) (w 0x664291849709ea 0x356c5cd881e82bf 0x15c422f82070662 0x103428c83f5036f)))))) (q (q (q (q (q (w 0x57c183854305de 0xebc3bf80e70202 0x2440ff800d03aa 0x9c153806b0082) (w 0x12fc20681b682bf 0xcb42a183eb0a3e 0x1ef402483c1076e 0x39c03582a702be)) (q (w 0x7541d7877f004e 0x10404881ff001a 0x2d642a1819882bf 0x9c0af806708ce) (w 0x6de6e3809082bf 0x14a42b88a550fe9 0xdc430981990766 0x72c095863d031a))) (q (q (w 0xebc3bf81b702be 0x4ae013809102ba 0x23bc1268911074d 0x75407381610232) (w 0xf4c23d415f801a 0x1f1c1588117081a 0x15402c80490b2a 0x7fa0dbc0e70f7a)) (q (w 0x5120e9c04102be 0x10d423241458232 0x2624252840d13f2 0x7540ae81cb0406) (w 0x6da101c5c7001a 0x340ea804302be 0xf4c0fc415f83fe 0x3744126891105fe)))) (q (q (q (w 0x39c0b0811911de 0x57c00681d503fe 0x39c17982b8836f 0x1fbc3ef820283f3) (w 0x16402a81f9009e 0x1d3c0af81b70f7a 0x7fc073806b0056 0x24400681d50082)) (q (w 0x57e095845b004e 0x9dc1e185a506e5 0xa8414381d10fe2 0x6de1d18a0500ce) (w 0x15ac02483d30e7d 0x5140e587ef0f7a 0x39c0ae818d036e 0x340ea804103fe))) (q (q (w 0x4ac013815f0122 0xe9417d82c88257 0x79c19a81fd058e 0x19c1508287116a) (w 0x4ac0a38be705e6 0x2440c0815d02be 0x55c294412b804e 0x75c08b815f881a)) (q (w 0x58408a81110b22 0xac3a180430202 0x340ea8053146e 0x23cc0fb88fe822f) (w 0x39c08b857b090a 0x75401586750086 0x15ec19d4117801a 0x9c2ca8116836f))))) (q (q (q (q (w 0x2440ff806b0256 0x74c0db41178082 0x39c0158675022e 0x340ea804103fe) (w 0x45e035812b0122 0x74413b834d048d 0x2c4421482951842 0x2814073810102c2)) (q (w 0x7540298a370746 0x1ac07381b7001a 0x754015867505e6 0x24416e81ff001a) (w 0x10401381170256 0x285c20689cc83a7 0x6dc0ae8161112e 0x39c01586750e5e))) (q (q (w 0x340ea804103fe 0xbcc035812b0122 0x45e0e98027022e 0x7fc3098157097d) (w 0x63a0dbc00d03aa 0xc5413b832703a2 0x14c33b83a3140a 0xd340af85d2831f)) (q (w 0xebc3bf802b0e86 0x2d340e5415f8202 0x72e14582a10f32 0x10c0db857102bd) (w 0x340ea802b0e86 0xc9c5f0415f83fe 0x84c13a835303a7 0x124143828503a2)))) (q (q (q (w 0x281407381810f7a 0x75402986770746 0x75e02081ff001a 0x604073815f031d) (w 0xe3c3c681cb03ae 0x1040ff800d03aa 0x10c0ae812b004e 0x285a0afc091022e)) (q (w 0x225c4888037806e 0x75c0b0811902be 0x1cbc0e5818f034e 0x10c1c7802b0f1a) (w 0x7fc073818102ba 0x24400681d50082 0x15e208bc1170256 0x281413b82a902ae))) (q (q (w 0x74401583a30e86 0x7fc07381170c2e 0x24400681d50082 0x57403e812b004e) (w 0x7b446240278122 0x24656c88bf19b6 0x76448f814d1271 0xacc32484c30346)) (q (w 0xe8c502821f0122 0x1040138053146e 0x76407a40918022 0x340ea81ff0076) (w 0xdc4434403b8082 0x4042ea41178a52 0x10340ae8041022e 0x28446285e50ba2))))))) (q (q (q (q (q (q (w 0x87c1d7877f0122 0x9c2be806b0022 0x7dc49c412b8082 0x39c2a4414d923e) (w 0xa3c14684e282af 0x754212812a82bf 0x15f403580910142 0x532095c0270082)) (q (w 0x72e10f83a1049a 0x7641458d8f04e9 0xda40a681f995de 0x5843e38a95034e) (w 0x28dc1d18a050396 0x1040ff818100a6 0x4ac0e5c1ff01ce 0x15f402080a103aa))) (q (q (w 0x1ac0488011004e 0x1f1c04c8a948257 0x219c0ae855d0f0e 0x440208aa3116e) (w 0x246095806b0122 0x23bc43c891103ed 0x16142cd40998232 0x2d3c0a6815f0b0e)) (q (w 0x87c27b81a70746 0x5a4071830b00aa 0x19d404c84610f8e 0x4401380910056) (w 0x752048c12b00d6 0x1ac048800d0396 0x24600880270082 0x18545a184970a4d)))) (q (q (q (w 0x2e6c1a6834b081a 0x40445e8ad90196 0x59420b80248133 0x26405081d502aa) (w 0x219c45c8011022a 0xac33a838f0f7e 0xebc3bf83a31542 0x10446280270afa)) (q (w 0x32c1098cd08133 0x10445e80910022 0xcda095c049004e 0x27b401281fb0dda) (w 0xb544618a8307c2 0x5a409580a103aa 0x4446285e50132 0x1efc3c688b9117a))) (q (q (w 0x15f40158675071e 0x10412780270082 0x4ae01388168133 0x185430884cd0955) (w 0x1cd40958573029b 0x39c07180d505be 0x44408c83a31542 0xfda095c4850566)) (q (w 0x184422c85e90436 0x541ff81e10ae6 0x4ac1518a2304ee 0x2a845028263090a) (w 0xacc08881150746 0x2840ab81d4802b 0x442be8041002a 0x40401380990122))))) (q (q (q (q (w 0xd2c20f85d0802b 0x1354192811d172e 0xe3c3df87570e4a 0x179448883af0efe) (w 0x5c5388dd08257 0xb7c07181dd0546 0x21e42f28bb90256 0x45400a897711de)) (q (w 0xe3c3c680110232 0x9c04c83a3169e 0x1ccc010814c802b 0xd5c0d282230012) (w 0x10428580a10566 0x860ea83a31542 0x4ae48a83131271 0x13545cb8ca500c1))) (q (q (w 0x1861f484110d06 0x18401980310ba1 0x17941898bb91222 0x1dfc1c7878d0eae) (w 0xac33a8169075e 0x44242881f00c3 0x35407180dd04c6 0x354010812b08c2)) (q (w 0x1cac23080dd01c6 0x244008857d002a 0x9c04c802b0cea 0x860138a0d002b) (w 0x14a410d840d09d1 0x18440d1849701a2 0xacc2b980f50c2a 0x1040ff800d03aa)))) (q (q (q (w 0x26608881150202 0xac3a18041036d 0xe8c5028aa10132 0x9c00a80110afa) (w 0x540ae83430042 0x2c1c07a40218232 0x1241d18a0506ae 0x1fe204cc0e70f7a)) (q (w 0x75c14582a10bf6 0x634506838f0f1a 0x9c04880150042 0x23dc02d8b96802b) (w 0xf541598b110856 0x247c08881150202 0x1cbc1c787571102 0x24e41d18aa10056))) (q (q (w 0xd7c4be88f68043 0x22f41c7875708aa 0x40401080270082 0x9c4bb8041117a) (w 0x10c41004021802a 0x3340b28301142e 0x16e206802b0e5e 0x10ec3cc8c8100a1)) (q (w 0x9dc02481d104d6 0x181c3c6805b0546 0x84c15983a3140a 0x14407281d480a3) (w 0xe34020802102ba 0x2c44214842b0386 0x5401383d50202 0x14402083b080a3)))))) (q (q (q (q (q (w 0x10ac17440518232 0xf540288aa31622 0x40400a80270082 0x115412085f280a3) (w 0x21e416f802480b7 0x29c2012c1191222 0x38c0ee82a3002e 0x374401283a3169e)) (q (w 0x84080805b11de 0x11e4174401780a2 0xe3c3ab80171546 0x89a00bc0150082) (w 0x3740d28031047e 0x86009870306ae 0x1044618b7d12e9 0x22f430387ad118a))) (q (q (w 0xac33a81690042 0x98c00b802708c2 0x8602080150b8e 0xc2429589a51691) (w 0x118406684770582 0x5c01380410042 0x13f44a24025802a 0x11843f68313125e)) (q (w 0x10401080250256 0x285a00bc017004e 0x33c16f87250846 0x59407185f50642) (w 0x14c51b802b0e5e 0x324413b4021822a 0x171c01040258ac2 0xf5470380250a16)))) (q (q (q (w 0xe8c50282b3002a 0x104013801700d6 0xc6125880c8043 0x381c01280d50042) (w 0x281403580150082 0x9c1ea80170746 0x1fb413b40218566 0x1ac0208119155a)) (q (w 0xacc01383a3140a 0xccc2108cb880a3 0x20a02dc91b0882 0x1c8c171805b0962) (w 0x11441f48a210df6 0x69410a826d04ce 0xd5c06e80e300aa 0x92c23081690e06))) (q (q (w 0x171c159802100a2 0x19d41c7806b002a 0x2a84502802b0e9e 0x10fa010c0170746) (w 0x23cc028c34d02be 0x1641ee802511ee 0xd2415185610092 0xe8c5028101022a)) (q (w 0x2032012c053146e 0xb04184852b134a 0x118439580d503aa 0xac33a80250496) (w 0x46402087ec804b 0x9dc02c805080b7 0x2ab4488805b0546 0x10408c811512ee))))) (q (q (q (q (w 0x14c51b83a3140a 0x6a41bd4051804e 0xbdc0ec823880b7 0x75402d803108e6) (w 0x38c06a804900aa 0x5a439580cd01ba 0x84012805108c2 0x1ac00a85c70082)) (q (w 0xe8c5a7802b0cea 0x2e5a010c027002e 0x381c4598905013e 0x1ac0ae81011546) (w 0x322404d8410804b 0x101c2648273089a 0x22dc27d80df03aa 0x16402a87211c0e))) (q (q (w 0x5a445987e50092 0x94125856708c2 0x1d5c33a872f0e9e 0x171c1ea86070056) (w 0x219c45c802700d6 0x10ac08b40258082 0x22cc1b585608063 0x2a8c00e81d50062)) (q (w 0x10405840318202 0x144020824e80a3 0x8400a8017004a 0x84012803108c2) (w 0x5c03580150082 0x60430f818e802f 0x754073804103fe 0x7fc159818b001a)))) (q (q (q (w 0x18a401d40218082 0x23da010c02100d6 0x9648f8881006e 0x340ea808f1019) (w 0x754012802b0e5e 0xac397818b03fe 0x960b08041001a 0x2cfc03383710c79)) (q (w 0x96080802507ba 0x39c47e83cf0f35 0x1040ff800d03aa 0xbfc6cc40318056) (w 0x340ff81d50b66 0x1d541ca88710082 0x1eb450680310172 0x39c0158743071e))) (q (q (w 0x1040ff800d03aa 0xde21589ba8063 0x943de80490062 0x7fc00681d501ce) (w 0x9c00b80210082 0x9c5064025802a 0x76421b83a08063 0x75407381610062)) (q (w 0xe8c502806b03fe 0x10400b800d004a 0x2ac42d983388063 0x137c02d86eb0b36) (w 0x9dc13a80e10556 0x10447b88711922 0x15ec1d18b4f140a 0x15402c802b0cea)))))))) (q (q (q (q (q (q (q (w 0x12401b80e70f7a 0x9403580310f7a 0x542e3818b0042 0x340ea80e7004e) (w 0x86020801703fe 0x2640c782a10289 0x604159803b00d6 0x840ff81d501ce)) (q (w 0x5c00683a3140a 0x4641a140258082 0x8600b802102ba 0x74437881d304e9) (w 0x281414282870426 0x57412d80318746 0x39c3de80490302 0x1040ff800d03aa))) (q (q (w 0x138c12184b8806f 0x1c5588587018e 0x3840d382ab00b6 0x28340ec827704ea) (w 0xdc035805900aa 0x28dc01280210f7a 0xe8c0298a05169e 0x39c01380150b8e)) (q (w 0x1040ff800d03aa 0xfbc1eb4007802e 0x235446985931b12 0x6d4112853c802b) (w 0x18540a680010a1e 0x116c00a830b0c22 0x114c39987190ade 0x39c07180dd0012)))) (q (q (q (w 0x22bc469886b119e 0x3141d18aa1169e 0x13e2000c8d515ae 0x164c6c48ca507de) (w 0x7442a784110242 0x142c18887c1056a 0xe3c3ab886b119e 0x31413183a3169e)) (q (w 0xa8c049804915ae 0x2622d88d311aa 0x20400ac78f0a9d 0x15c22d8009119a) (w 0x31400082a30126 0x22bc469886b15ae 0x1041c7875711aa 0x61318007004e))) (q (q (w 0x2600380411a1d 0x104050840f03a9 0x2414c80270afa 0x22bc23f80070002) (w 0xf5a000c0070082 0x39c07180dd0292 0xad41568220802f 0x2814151827700b2)) (q (w 0x16dc05f8c350746 0x2d3c46a88cf0c76 0x10445781d90746 0x272010c02711a6) (w 0x16402a802585b6 0x1184151827704ea 0x1ac0ec80210012 0x281445788d30002))))) (q (q (q (q (w 0x1c01380410746 0x104c561813e8003 0x17944c485311772 0xac3a7838f0f1a) (w 0x57403e80008043 0x9413a4001800e 0xbc0ec805904ee 0xde19e88da804b)) (q (w 0xd411e83ff0451 0x38c0b283a10dca 0x77400a403581ba 0x22bc01388d310d6) (w 0x98c3ab80070082 0x202419888d8802b 0x22bc00a803b84ea 0xbc1d18a05071e))) (q (q (w 0xf74466808108b6 0x12423081010002 0x2402080070546 0x1ac0ec803a8003) (w 0x281445788d30002 0x10400380090746 0x1f4003856f004e 0x5aa000c00702ba)) (q (w 0x1a9436e8167004a 0x23f43068b00800f 0x114c340400991ee 0x5ea00ac01300be) (w 0x96000884b158e 0x19dc18a83270311 0x11e42ad402780a6 0x20840cc8710805f)))) (q (q (q (w 0xb2c1a287410a56 0xe3c3df802b1406 0xee42f83a31542 0x27f401d896910a5) (w 0x9463f8861005e 0x280c22d80010202 0x472012c0730056 0x361423e8c330a56)) (q (w 0x1ffa017caf516f2 0x21641f181d513ce 0x1ac703857115da 0xe8c5a7802b0e86) (w 0x173201dc3c30002 0x8ec0d5847d07d6 0xa84143844312aa 0x4017803b00ce))) (q (q (w 0x26c40a3402f8856 0x156a017c02f020a 0xc2017c02f0002 0x2ac0a340318542) (w 0xbc01dcc7f020a 0x7e405082cc805f 0x28dc02088590afa 0x442580530dba)) (q (w 0xcb42b884be80a3 0xd5c0f685cd07d6 0x84c23e8493077e 0x19c15082851ae2) (w 0x212c1d7877f0082 0x14202bc00110c2 0xda41b68adb0b2a 0x15c035827f0c92)))))) (q (q (q (q (q (w 0x212c42f886113fa 0x1efc3c680011086 0x941d7877f071e 0x236a028c02f0022) (w 0xcc42c740578a12 0x1cdc154881f128a 0xc403586490f8e 0x35c508860500ae)) (q (w 0x1440828065019a 0x4401280530cee 0x6c425f4051805e 0xa64018806b0c92) (w 0x19406680d7139e 0x44028855b020a 0x40208025005e 0x269429585ca804b))) (q (q (w 0x17842b88615092e 0x2a8415983570426 0xbe215884b0746 0x14609889b102f1) (w 0x21b458a854903a9 0x15e5338179019a 0x299c0bc80d703dd 0x5e4066854880b3)) (q (w 0x247431283ca80b7 0x9bc49c405f9236 0x5c2033c1d907ce 0x1440a3407d932e) (w 0x2af417586f280a3 0x5e40ea80cd029e 0x15c324810100b6 0x27fa040c01100af)))) (q (q (q (w 0x75410f805b093e 0x204050861300b2 0x1ac00880410afa 0x9403e8051089e) (w 0x15c03540598002 0x14443fd4057889e 0x14ac18f831c80b7 0x4402c80570612)) (q (w 0x94000807d00a2 0x1f74137886080af 0x941d6405990a6 0x40208cd300ae) (w 0x15e289884e804b 0x144c004407d8002 0x206012838f0f5a 0x20e02083bb12b9))) (q (q (w 0x2b2425a87530c21 0x9cc08e8aa110c2 0x212c1dd82b30746 0x23e2ca800110aa) (w 0x2460bc8131028d 0x244049cb47028d 0xac50183450a56 0x9404085c7011e)) (q (w 0x1f8c6088ad0811f 0x27d2048c71f13fe 0x1d5a04cc3450a26 0x23c14c80990c0e) (w 0x3794187408f804a 0x18441b685750ed6 0xacc2ca8625021a 0x5ca04dc3a31542))))) (q (q (q (q (w 0x12d4184409d8566 0x2b2430885750ed2 0xe8c5508855131a 0x27e0158a0310c2) (w 0x23dc47e8b390d9d 0x14ac04840a18a26 0x15c04c8c9b068a 0x280c000856f0566)) (q (w 0x941d18aa10056 0x14543ff408f811e 0x171c5fb8859109e 0x23c012885f0002) (w 0x1b740ef40918002 0x32fc2bc40b18e8a 0x17ac30b81790cf2 0x204179831b0366))) (q (q (w 0x206048808f004a 0x144c0128c9b10e5 0x204012800100ae 0xac50180988103) (w 0x960128081011f 0x334a001c003116d 0x10401280818002 0x2060208080804b)) (q (w 0x4dc080819f005d 0x90421580010a4a 0x1274644402f804a 0xd5c27d848b0072) (w 0x342c238810f084e 0xac3a788551042 0x67c28887dc8073 0xac50180390123)))) (q (q (q (w 0x212c2e3845b004a 0xbe017800110a6 0xac501850900b5 0xe60cd819d0c0a) (w 0x26b2017c025005e 0x244410405b8a7e 0x1efc43089fd00b6 0x212c015838f1406)) (q (w 0xbc01280918002 0x16e2f2805a8133 0x1f9c415848f0a89 0x16c3fd40bf91b6) (w 0x2fc01186df091e 0x4405fc38f0f7e 0x2640cd819d005e 0x1f603e802f804a))) (q (q (w 0x1f40ce819b0111 0xf82017c02f004a 0x217c3ff88590662 0x40178d6900fb) (w 0x1fe42d980e88133 0x6740118995091e 0x35a204cc0250132 0xbc01280990072)) (q (w 0x66c05f402f8002 0x440128091033a 0xfe442f4025805e 0x1874683402f8ffe) (w 0xac50183450a56 0x207c023891c8073 0x125c5a9853c808f 0x2461d18aa10c2a))))))) (q (q (q (q (q (q (w 0x266422845d1019 0x24dc53682791271 0xa8403540bf91a6 0x247424380fe818f) (w 0x33e3fd88ff1b32 0x1aa068c23100d5 0xa1c03540df8506 0x3a6131823481cb)) (q (w 0x1aa07ac28900d5 0x18c03540ff853a 0x1c6131807080c7 0x1aa034c06900d5) (w 0x79c035410d84f6 0x44614f806a821f 0x1eaa08acb2700d5 0x98c4e6411784c6))) (q (q (w 0x4861318a748233 0x1aa098c263070d 0x35940354137975a 0x5161a3806a827f) (w 0x1aa0a4c41500d5 0x824035414d949a 0x5566b8806a829f 0x1e520abcbd900d5)) (q (w 0x98c201415d84c6 0x5864b3806a82bf 0x1aa0b3c3bd00d5 0x296c03541718f3a) (w 0x62620d806a82e7 0x1aa0c5ca3f00d5 0x98c4c1418f8d12 0x66e13189dc8333)))) (q (q (q (w 0x1aa0d1ccd900d5 0x3bc03541a58536 0x69e2fc806a81df 0x1aa0d4c4ad00d5) (w 0x42c035416f82de 0x6ae0f2806a8217 0x1aa0d9cd6d00d5 0x60c03541b5855e)) (q (w 0x34e069806a8307 0x1aa0dbc2630701 0x113c03541c396ba 0x74e233806a8397) (w 0x752018c03100d5 0xcf4430406b801a 0x216442a884303af 0x776012800110be))) (q (q (w 0x1de03f80770415 0x77401281810395 0x21ac01b88d883c3 0x60401d4037919e) (w 0xcf201dc1dd004a 0x1dc3fd87f90fbe 0xec6f9839509de 0xe3c3d6875703b2)) (q (w 0x7740288053146e 0xee01281e10302 0x265403286e10209 0xec48a89390ad6) (w 0x340c0804100a2 0x14e201dc1dd004a 0x1ddc024817d019a 0x51a03bc06b0302))))) (q (q (q (q (w 0x1dc00441e181de 0xe3c01587ad0e5e 0x2bc38940778f32 0x20e409381790a46) (w 0x23dc1cc852b0a7e 0xcf447f41e59272 0x79e47988fd10e2 0x245449c861911ed)) (q (w 0xf3c4f380d883db 0xe8c0f38a27169e 0x78406cc1d900d6 0x1dc01d81dd004a) (w 0x1de01d81dd004a 0x774012818103ca 0x1dc0f641e18076 0x202201dc03b03c2))) (q (q (w 0x234c46483cf13ce 0x5f4066803080ef 0xc60b080630202 0x33f409384c505d9) (w 0xac3a180770062 0x72c035800d1936 0x940c081dd0076 0x21e419e891480ef)) (q (w 0x33e06787990ad6 0x18c07781ad0705 0xd441ca80cf018e 0x72c03b838f0f5a) (w 0x774012806b0302 0x1ad2031c03b0022 0xdc469407794f6 0x2a541b481f8806f)))) (q (q (q (w 0x5ec0be8101019a 0x1b7451b83a10092 0x12fa067c21f00a6 0x35c4e78bbd017e) (w 0x2fe0208065020a 0xe6448a852b181d 0x1da077c5e50a82 0x103407788f7017e)) (q (w 0x179402d85d10c0a 0xdc10f80cf1272 0x1e343df8aa10efe 0x18c1c783a3075e) (w 0x77401d80110afa 0xde012806b0302 0xdb420082a90aa9 0x2b6c1b68b428077))) (q (q (w 0x1de03f866880c7 0x31fc08280ab0639 0x340c08d6080ff 0x1e646f984ee8157) (w 0x2fdc1e48444817f 0xfaa067c00d0022 0x3be0aa81d30926 0x18c4149820f0a39)) (q (w 0x215442187dd132e 0x1794077871082f7 0xcc00a40ef90c2 0xf0c2c880e109e6) (w 0x17442d485a703a2 0x17946dd821f0ae2 0x1e0c060802b0e86 0x5602986dd0d9a)))))) (q (q (q (q (q (w 0x5402d80ef1041 0x1efc4f6817b00e6 0x1e0c2d885bb0b7a 0x1b3417f838f151a) (w 0x210c22d80cf0bca 0x1ac42f886110aa 0x15d415989ca802b 0x73a019c59517ee)) (q (w 0x6ec23787a51592 0x1da401985e513da 0x16f43df8aa1096a 0xe3c1d187830b76) (w 0x213c1cc86cd05fe 0x218442a88430b2a 0x26c5fb403390be 0x26e42a88431096))) (q (q (w 0x265c3df8adb02a9 0xdb4546878308fa 0x1b342b5838f1592 0x26c10285e50b06) (w 0xcc00a885314fe 0x212c421885f10c2 0xdc2ca80250002 0x49c0498178802b)) (q (w 0xce295853f0c0a 0x193c0328bbd1a21 0x24e00a80250302 0x2ef409380490129) (w 0xe64295853f0c0a 0xac39780931192 0x236c01280150302 0xbfc31f82068127)))) (q (q (q (w 0x19fc0f880110a0a 0x273c08080cd01ae 0x193c0328c7f020a 0x233429883991192) (w 0x233c46c88db0126 0x1ac0c0804110d6 0x24e00a8037004a 0x1fec3fc82b300c5)) (q (w 0x2d1c14880270a56 0xc841f28591019a 0x1240328179063a 0x24c2ca8bbd024e) (w 0x1efc3c681cb0022 0x1dfc0298a37071e 0x5401b8051075e 0x207a013c0250302))) (q (q (w 0x9c302819100b6 0x144008838f0f7e 0x24c00a80250302 0x13c44f98398804f) (w 0x1834187405191fe 0x2c141cc857911fa 0x14401981470cf2 0x5e406683a3144e)) (q (w 0xce0358181024e 0x64440f853f0a19 0x9400880330c0a 0xce0138015006e) (w 0x1460bc80cd00a1 0x604028812713ed 0x49c055405180d6 0x6042e38c9b0082))))) (q (q (q (q (w 0x9400a80270066 0x16e02d860480c7 0x54049805100c6 0xe8c513838f0f7e) (w 0x9e0198025004e 0xbcc06d823713cd 0xdc4a28047103e 0x9403583a3144e)) (q (w 0x3241ed4033804e 0x5e46f980450cf2 0xc744e7812300ca 0x9c00a80370302) (w 0x12a41cb4045804a 0x4ea023c7ef0ff2 0x19540238c7f0202 0x1814683819306de))) (q (q (w 0xe3c3df8033008a 0x5401b80250302 0xce00880270126 0xdc0c0807f02b1) (w 0x1fe2022c025002a 0x1dc01d87df15b6 0x1fc6f984ef0192 0xdc2ca81810396)) (q (w 0x1d5c0198093002a 0x28dc1c787bf0f1a 0x9c1d7877f00a6 0x11402d8045004a) (w 0xcc049838f0f7e 0x15d438286a68067 0x1ac178809d032e 0x48419f842c8077)))) (q (q (q (w 0xc401d82f30232 0x604000804100e6 0xe8c5508595001a 0x24c00a8037017e) (w 0xe3c3ab80110066 0xc5c09e8027004a 0xc72000c033004e 0x1cbc4b88049139e)) (q (w 0x15c46dd403b8056 0x46c4f383c30242 0xe8c51380410062 0x171c01d83af0efe) (w 0xdc05f818100d6 0xe3c3ab8093002a 0x9401380330002 0xf0c03a40018102))) (q (q (w 0x162c2c28610802b 0x10ac5d181e8804b 0xc61d98c32804f 0x15fa019c42b05cd) (w 0x279a01bc1d10b62 0x1b7419880bb002a 0x56015874300a6 0x1e8201dcd9d0fe1)) (q (w 0xc46240198032 0xac3a182968007 0x20bc28488fe808b 0x1461a08000808f) (w 0x423586210e21 0x41ea81a880b7 0x3fc0ab81a680c7 0x34407b85c315d6))))))))) (q (q (q (q (q (q (q (q (w 0x19603180010352 0x2e5c231810309f1 0x14ac206875080e7 0x24e42f285330ba2) (w 0xaa40488573126e 0xf1c3c1812d10fe 0x2c640d640758002 0x84c2b9853d081a)) (q (w 0x17940e240778002 0x251203bc0771272 0x2182040c9370196 0x7543a088c5084a) (w 0xe3c3ab808100ee 0x4403a86050426 0x61c0d240778426 0x1d467986050127))) (q (q (w 0x410980770086 0x2184448807280ef 0x14f43c98589118a 0x15cc1fb80cb0812) (w 0x14c352838f0eae 0x9cc1e387831332 0x24e405e88f680e7 0x33ca039c073012b)) (q (w 0xa2c32f40938126 0x74407a80df05ae 0x3304302409b8c6e 0x189407c8af106d2) (w 0x6ac04d89390bca 0xe3c3df878d0002 0x204ec3c71332 0x31411240bb956a)))) (q (q (q (w 0x1240b482a3012e 0x6c145823d0502 0x1e4c50a8a6903a2 0x1e342b985b30c6e) (w 0x266402986a5071e 0x1cc04a8051078e 0x24e04980008037 0x6c47e8dd5172d)) (q (w 0x27405d86050126 0x1dc1c787570022 0x5141c1407780ca 0x25e0658860812b) (w 0x204ec2c30001 0xde400040bf858a 0x3261178000818b 0x2067c0d10001))) (q (q (w 0x4d400040d185fa 0x36e096800081af 0x206fc1330001 0x49400040e186ba) (w 0x3d6097800081df 0x2081c37d0001 0xd8400041198252 0x4961b280008247)) (q (w 0x2093c3630001 0x3ec000412986ce 0x4b6167800081f7 0x2097c3590001) (w 0x291c000413386b6 0x4ee2cb8000826b 0x208bc1170001 0x2c8400041458832))))) (q (q (q (q (w 0x55e0f1800082ab 0x20acca1d0001 0x2d84000417b9b9a 0x4fe09f800082fb) (w 0x207ec0fd0001 0x4e4000419394a2 0x53e0a780008273 0x20cbc7d10001)) (q (w 0x14bc00041a59496 0x73e15e8000838b 0x2076c0ed0001 0xe2c00041d38816) (w 0x5760ae800083bb 0x20afc15f0001 0x156400041e18ea2 0x5c60b8800083c7))) (q (q (w 0x20b9c1730001 0x25b400041898312 0x79e2a5800083cb 0x20ccc1990001) (w 0x66c00041138226 0x3de07b80008337 0x20f4c46b0001 0x2e5400041ed84ae)) (q (w 0x7c62df800083df 0x201fc03f0001 0x170c00041f78b82 0x69e0d3800083f3) (w 0x20d4c1a90001 0x21fc000416f82de 0xf601e800083f7 0x2085c10b0001)))) (q (q (q (w 0x6ac00041fd9532 0x80656e80008357 0x2054c0a90001 0x2dc0004203898e) (w 0x60e0c18000816f 0x2069c0d30001 0x14430542079632 0x617080008413)) (q (w 0x1a01ac0510069 0x4540b3400780a2 0x1240fe80fd00a3 0x3f63958bb30202) (w 0x6b208ac10303a5 0x1d0441441678c26 0x15f40b3420f918a 0x8720b3c07700ca))) (q (q (w 0x25210ac5b9088e 0x21a407e814903f2 0x7541a2852b038a 0x14c3ab86a5042a) (w 0x1dc032857d071e 0x144c023409582ce 0x1941c280db008f 0x76a032c09500ee)) (q (w 0x3f609281a501ce 0x40406d872b06a9 0x14c17486a501fa 0x59c04a806503aa) (w 0x256049860480cb 0x1960328077022a 0x24a03bc2d719e5 0x1040324093827a)))))) (q (q (q (q (q (w 0x3f653b81d480cb 0x2b644628b7d0c1d 0x4966838308822b 0x73c26d413d8206) (w 0xee40118309064e 0x84c00881250102 0x682011c3d50352 0x204011828b018e)) (q (w 0x6a410980650022 0x2fcc3fd402387aa 0x179412e41499486 0x23120b3c9151272) (w 0xe920d0c8bd0196 0xf0c3f8810d0206 0x18141dc8391064e 0x1ac02180930102))) (q (q (w 0xac3a180230302 0xf540d4821300ca 0xe8c55080a08047 0x10c15481268087) (w 0x6a403986050206 0x112021c08107aa 0x3f4251822b15ee 0x10c039c00d00d6)) (q (w 0x6a401587430022 0x194109802307aa 0x4404d81668047 0x42c1ea81a90087) (w 0xf1c4cc838f0f1a 0x6c0f286048137 0x1cc08583d50352 0x6a401587430022)))) (q (q (q (w 0x194011809b07aa 0xec437820e8037 0x40c0d281f103aa 0x15f40328203035a) (w 0x14c352801b019e 0x1da011c38f0eae 0x33c101803b0206 0x6c0328023001a)) (q (w 0x55c0d781288047 0xa00dc01b0046 0x19404740039afe 0x2e400440238036) (w 0x1ac0068a0f059a 0x1d0c011800983fe 0x6c1c7802b0f5a 0x8e0f28d508037))) (q (q (w 0x1242b981f30fe1 0x14c35281690256 0x812039c3c71332 0x4404080731592) (w 0x40403280cf0426 0x7c40d640738036 0x754073832e80ef 0x33c2be846100ee)) (q (w 0x16140108a728137 0x173c0ea8af7083a 0x179403b801f0ba2 0x5a4230809b0026) (w 0x14c352857d0426 0x156c06783c70f06 0x1cc00d810100ca 0xb42009c0cf0022))))) (q (q (q (q (w 0x39c3aa816d0786 0x75c42c401f819e 0x1a941ca801f1086 0x1ac1c787ad00a6) (w 0x4c0ff81010052 0x6aa009c01b00ca 0x26641c7878d0086 0x4c00fc063078e)) (q (w 0x5a402c402180ca 0x3dc028804905ae 0x344091404383f2 0x1a943ab804280a3) (w 0x1940108053071e 0x86009801b0202 0x7c02881031aa1 0x4e03280130042))) (q (q (w 0x20c0b4804902dd 0x40403280530d4a 0xc8a00fc0130036 0x18448e88ff0282) (w 0xac3a785b3129e 0x38c06e83c71332 0x1844a2402188c2 0x38c06e8021111a)) (q (w 0xc09580a308c2 0x404032801f0106 0x2200dc0130036 0xac3a1838f0f5a) (w 0x1382004c0130036 0xf5409f40139bd2 0x2602080088037 0x152200fc0df0311)))) (q (q (q (w 0x7540a680cd01be 0x86004818301be 0x289c55080990229 0x8455483a3092e) (w 0x60c00f80df03aa 0x1312010c00907aa 0x840c0818f1936 0x60c1ea80df003e)) (q (w 0x9640c5401f8012 0x6e1ea80cf0036 0x6c010c0690075 0x23c0048183003e) (w 0x60c010403b803e 0x7fc178811a8043 0x60c00d802103aa 0x6e004801f0076))) (q (q (w 0xf641fa837105d9 0x2406f81a70afa 0x1a40b7401f8036 0x6c409f403b8012) (w 0x240d380f50076 0x7c010801f0036 0x8600f808f0012 0x584068813b19f9)) (q (w 0x2401081810036 0x72c07783168037 0x840c0801f0036 0x6b2004c0410012) (w 0x1fb200dc0cf02a2 0xac33a816b0a76 0x216404b885a803f 0x247406589168043))))))) (q (q (q (q (q (q (w 0x27f42a0403b922a 0x216c430884f10a6 0x1460d088be8087 0x230c45f80f91189) (w 0x18602480e480b3 0x182031c0811279 0xddc5d9810f01fe 0x3ec06281a500b2)) (q (w 0x19d4093806186d2 0x5cc181869d03aa 0xe440ea40658056 0x1812039c02b0e86) (w 0x19403bc09303ce 0xdc413440658012 0x49c0f38125038a 0x19603281ad00ee))) (q (q (w 0x1840ea801b0279 0xac33a81270012 0x6e03b817300ca 0x280c2068b1b0689) (w 0x15c4049802b0a7a 0x79c25986050022 0x84c00d817303ee 0x2ecc08f401b8252)) (q (w 0x6cc2d8804905ae 0x2741bb810f0346 0x75407d801b035a 0x19d418180090d3a) (w 0x3322030c0cf0056 0x2b4429584970946 0x230c45f88c517e6 0xe8c03087bf1542)))) (q (q (q (w 0x75400d82a9071e 0x33c18180090d3a 0xea4363860480c3 0x1b415182cd003e) (w 0x43c07f80e50092 0x2b455483770086 0x6b405a80a7013a 0x3ec067821300c2)) (q (w 0x344004801b025e 0x29641d2401f8036 0x2741bb810f01fe 0x4bc07d8009035a) (w 0x10c18180d08087 0x6c067801f0302 0x7a407b800a803f 0x10e00481c303fa))) (q (q (w 0x7c0be4061803e 0x1940e1830c80cb 0x7c030801b017e 0xe6c0a7401b8012) (w 0x14d428d401f8386 0x1754030c85310c2 0x6b408c80d70c0a 0xc0c004869d03aa)) (q (w 0x19600d8101019e 0x1de00d80d70359 0x6b408c81b90c09 0x19603b80650036) (w 0x1940d681190129 0x35c09240658036 0x6c09981ad03a6 0x4cc0e9407780ca))))) (q (q (q (q (w 0x19403b80950036 0x35c0d881ec80cb 0x4640a340778856 0x23c00f8170811f) (w 0x19400d800900ee 0x35c18e800880ef 0x12c2e240938036 0x44403681128097)) (q (w 0x314575406d826e 0x1b4049813f01ee 0x4e4004806500ee 0x6c0498065011e) (w 0x21a4240871080db 0x16a03bc3030d3a 0x1dc0158675020e 0x6c080800901ae))) (q (q (w 0x1da02dc06d00ca 0x14ca03bc1010232 0x231445b85e50a6a 0x181403085e7117e) (w 0x6ac34e81d500ee 0x19400d81010012 0x18602d806d0606 0xac50180c70e95)) (q (w 0x2408c831c80ef 0x12403b83828127 0x19400d810102d2 0x184015867500b6) (w 0x924049882080ef 0x216c429884f10c2 0x1b402d806100ee 0x25202dc01b0202)))) (q (q (q (w 0x6e00d805b0126 0x3dc00f830d0245 0x7e00481c303f2 0x6e02080650036) (w 0x2c7428e405b83ba 0x1e640d683fb0866 0x43c07f80e500d2 0x3ec0698377036a)) (q (w 0x16c00d8009019e 0x16c021801e80b7 0x72406981f6803f 0x7e00d8009003e) (w 0x2400f80f50639 0xf9a004c0410036 0x71c1238a2d0fb6 0x6e1e380c10dea))) (q (q (w 0x22a00fc3cd1235 0x31f429a88530fda 0x13c0a4401f803e 0x440338081048e) (w 0xac501802100a2 0xf1c060838f0f7e 0x51c0ae40438076 0xe2027c00905a6)) (q (w 0x181408181a5030e 0x85c26c405b8206 0x13742af840d1b86 0x1b1c6db852b1746) (w 0xac3a783d5033e 0xd12030c127014e 0x280c0308d071aa2 0xf54061805b0056)))))) (q (q (q (q (q (w 0x1814679801e80b7 0xac33a8103030a 0x7e1b4838f0f7e 0x103403384c3095d) (w 0x2e8c2ad85a30abe 0x54c0ad81810a56 0x3040158a030e9e 0xaa41d18a05078e)) (q (w 0x19c5564061824e 0x33cc18984e480cb 0x19d41ea8061030a 0x29c1c7878d0056) (w 0x16c12f801f024e 0x84c1ea80c90186 0x15cc5f98938803f 0x1efc03a80911af6))) (q (q (w 0x16e0088063071e 0xea030c19f02a5 0x184302805b000a 0x5741548609014e) (w 0x3a412882530426 0x1d45f38042800b 0xaa402d403b8022 0x33cc021815d022e)) (q (w 0x7c01080050076 0x161098009009e 0x18140d28187008d 0xb4c09381e7000a) (w 0x23423e851c803f 0x73c054820d0a56 0xa940388103033e 0x84c00d80c90016)))) (q (q (q (w 0x2c6a880468017 0x2e00f8009000a 0x24cc49c85e508d9 0x66c009805d0742) (w 0x7c00580510042 0x161098009000a 0x2e00283d502b1 0x4e295800d0611)) (q (w 0x6940738dc70a91 0x45c0aa801303aa 0x4e004836900b2 0x78c0098d510249) (w 0x140f4800b03ca 0xa8c01a8168800b 0x30401586750642 0x10f4224400b878e))) (q (q (w 0x14cc3b485bb0996 0x17c42ba86030c02 0x2b440fa8611051a 0x28141c7878d0c4a) (w 0x4e1d18aa1004a 0x6ba00dc02f10c1 0x140628127013a 0x230c5be84a0800b)) (q (w 0x8b200fc8bd118a 0x2072012c3c70182 0xd6193881f01e6 0x2cc052819509fd) (w 0x7241c680e1035a 0x75440b8035018a 0x1eb41ea872b01aa 0x19d423080cd071e))))) (q (q (q (q (w 0x7c00281010056 0x217c5708902803f 0x1eb400f8849006b 0x46401c401f871e) (w 0x1bf201dc1e3035a 0x20341ea803b0266 0x1184125801f01aa 0x7e00480050202)) (q (w 0x22dc5d8840d1311 0x22cc3f280270e42 0x5a4024801f118a 0x92c33a874f0ace) (w 0x1408083d50056 0x1eb401a401f8012 0x7e00f8849071e 0xd60808ccb08c1))) (q (q (w 0x126c2da8801002d 0x76406a80111a9e 0x118412583c71332 0xac33a816900aa) (w 0x1400f80350202 0x12d427340178012 0xac50186e50bfa 0x6ec0ec849b07de)) (q (w 0x324c42a80210432 0xe8c550886114f2 0x216c6a785b71086 0x216400f83c71332) (w 0x11d201ac009002e 0xd4024826709ae 0x1e0c0108b9b081a 0xf0c4308a79078e)))) (q (q (q (w 0x76400f885b0936 0x86004801710b2 0x8442783190069 0x218453c83c70f06) (w 0x76400f885b0936 0x5e004801710b2 0x180c20680850b3d 0x17945cd826d04ce)) (q (w 0x2d3c1c7878d00a2 0x2b641d7877f0746 0x231402488bf117a 0x212412581691166) (w 0x40402986a5002e 0x5e0048005003e 0x1a94230872b0651 0x16ac0ea401f80a6))) (q (q (w 0xcac18280128043 0x25f447f4013861e 0x15440158a030026 0x14c1518a370642) (w 0x5c00485c70b2a 0xd615481e68027 0x27c2e682a903f5 0xee42780830776)) (q (w 0x5c2e385950026 0xe3c3d6898a8027 0x17447e843100ba 0xea009c0130012) (w 0x4c00b85c70b2a 0xee1d582a28027 0x50c417819f0151 0x14ac00486f50202)))))))) (q (q (q (q (q (w 0x17d4230404386d2 0x1efc21886530086 0x23f46f48533071e 0x4c01d805d11fe) (w 0x95450b403b8012 0x173420681e08087 0x1cbc02183bb142e 0x1414295884f0056)) (q (w 0x2184009885b1592 0x36c05440138076 0x17342958103033e 0x213c1dd8b970106) (w 0x4c37a802b1406 0xe2009c0090076 0x125c2b88615006a 0x7540808baf0d3a))) (q (q (w 0xa8c5d98169019a 0xe8c550802b0cea 0xc0c34e8020806b 0x5940f54021806a) (w 0x4c0108049003e 0x5dc48e4013802e 0x4e009801a803f 0x22cc2b083b50005)) (q (w 0x6e00988490012 0x7544248087081d 0x6c127802d057e 0x4e0208013002e) (w 0x30842ec819705cd 0x2a413b830703a2 0x7ec05d81030552 0x7fc006818101b6)))) (q (q (q (w 0x1b740ff80e71b8e 0x5e009806b00a6 0x1ac34288750c09 0xa2c19381ce8037) (w 0xaa401283150fc2 0x40401181e70426 0x19d4073805d0af6 0x1ac1d18aa10056)) (q (w 0x27d401f4021831a 0x1ac010843111e2 0x39c00f801b0206 0xac3a7874303fe) (w 0x4c00b801b80d6 0x36c26240178012 0x5c0068dc70336 0x4c00d80090026))) (q (q (w 0x36c6e340178012 0x4c00b801b800a 0x1ac0ff80e7008a 0x5e02080170026) (w 0xca010cdc70025 0x36c009800d0062 0xb618181208047 0x2a418383df0046)) (q (w 0x2401080db0206 0x5c02080130302 0x5e00980410036 0x341c30281090a35) (w 0x16b200dc06b0d0a 0xc9c0e883a50096 0xaa41cf831504ee 0x7fc0c081e70152))))) (q (q (q (q (w 0x14c36e81030082 0x1040ff80e7011e 0x1cc1e1802d00d6 0x5c006801b0082) (w 0x246a00dc0090026 0x58c43c8915067a 0x17bc0158743003e 0x1ef400683a31542)) (q (w 0x1ac02081ff01ce 0x6c02080050202 0x7fa002c013002e 0x144308041005e) (w 0x6b40f440058026 0x27fc05e88728027 0x292200bc0f501da 0x9140ea401b84e2))) (q (q (w 0x2433c815c803f 0x8e6bd83088043 0x7740ce8179015e 0x4c00281dd0112) (w 0x104009402d8082 0x1400b802c805f 0xe7405a8126802f 0x10ac103402d975e)) (q (w 0x9f41d08a7a8063 0xac1098a03004a 0xb41ea803102b2 0x64c0bf81050092) (w 0x2400981dd01d6 0x9600280170082 0x840ae801b035d 0x17f46a7401b8012)))) (q (q (w 0x1941058a7b023a 0x28dc0158a0304fa 0x341c1d18b4f00a6 0xadc075817f0092) (w 0x4c400d804d005e 0x2401283030022 0x6e00b8041000a 0x12ec43b85e3096d)) (w 0x6fc67281b10bba 0x3bc0d681bd0382 0x6c00280df01ea 0x43))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,120407933051031),(1,981897980678684704),(2,1294451),(3,1072090532207275337998464704534),(4,46),(5,32040334496790677473714190),(6,1761313),(7,1062182780209906294825939099673),(8,1917034),(9,100065894088819),(10,1040398040214986777),(11,13825368096),(12,267425879267238103311576203295),(13,118207835693088),(14,986406528108871734),(15,981902378725695535),(16,129207045611552),(17,115459191160864),(19,129207784661199),(20,10604183585),(21,428),(23,10335961203),(24,1058466323385409683),(27,1058472913676345383),(28,129206509076512),(30,15167807602),(32,183),(41,432),(43,113260301123614),(47,1693473314376990775),(53,704545),(55,87421510402193),(60,55009482455701102111481881),(61,247615513834305568113009352727),(62,126454440845342),(63,1040445324114780305),(68,113260167823392),(85,819742553691799585),(88,103669853607938883508887577),(91,968361341395034226),(95,12148170866),(96,3481903),(104,1466482),(108,927798151778525217),(109,14698127515),(111,14698143899),(116,128654404575279),(119,10671595675),(122,10671579283),(129,1548445),(139,128657021624367),(142,6174670880),(146,14631010336),(149,126458467762208),(150,12013690994),(152,8523413693780991590447),(154,10671579226),(162,120410080436338),(163,1925266),(165,71032472508556702566834198),(175,128653196148783),(186,70730646769465117362405423),(189,103364831731866),(204,1053945678844493871),(214,1400978),(219,71032915266509249379713071),(230,129207314800786),(231,101166882201745),(234,1753174),(237,927789354141868054),(238,1302685),(239,93696215596118192817561625),(245,8523328037415396040726),(247,120409141166239),(248,124259243548786),(255,12214255649),(256,120408470012063),(260,3189387694595781412026389978047633681159471119),(264,8338910223695174844530),(266,1017933926738870386),(281,113812741693515),(314,1396146674501730326),(337,17594266599438),(349,3210093800229515288601),(358,117659959279639),(374,1196146),(377,129208120270962),(378,1058472920454709362),(380,11611119761),(385,15705333875),(388,753696),(390,98968060395688),(393,8389353504),(394,30790016974870),(400,166029410197518),(414,37783396438948740312875041),(418,23623073824),(442,986406526230118514),(447,7896026205548200976414),(452,69823804902845401920643094),(455,413),(483,424),(504,69823546725036846611693599),(505,100061665476640),(510,2914833287466285522969),(519,986336149297684502),(560,17594266632214),(586,31133049944347491539558414),(599,1558296054712582170),(608,563016481593065532),(644,8388870173),(646,13825704028),(650,4464575980033731199001),(667,64684246675837666111782943),(676,986372986628210710),(685,119857370890270),(688,355810211233259542),(694,8388845593),(702,15705358563),(761,990912328974418034),(770,1277980),(774,113254932619319),(788,311),(826,3514655),(837,10470178849),(878,3547447),(935,3514715),(1014,981884780364947479),(1152,12765664863547799822362),(1154,7600878300365559554063),(1202,3449209),(1204,193522435842080),(1267,1540278906014588953),(1275,10469998625),(1285,3383643),(1287,126454441230369),(1289,8486430102296889712670),(1301,3383639),(1523,10604380193),(1629,117659958239255),(1650,119857237606493),(1662,10470162465),(1667,14631010397),(1704,10604478497),(1716,1058472916629209118),(1725,115459191160925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2546919 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x12bc08e83c30465 0x40409a8ce502ea 0xac3a780f501de 0x84181813101be) (w 0x10400280090036 0xe400b401b802e 0x8a00bc00503ba 0x5c00481dd022e)) (q (w 0x22da00bc005005e 0x282c4b2890100be 0x7541a287570eb6 0x37c0778d070082) (w 0x1400d80170202 0x20fc2b6881c802f 0xda46bd89f70982 0x4c0ee817b015e))) (q (q (w 0x60400281790082 0x10400f4013802e 0x1a2a00dc00d01be 0x4a00fc0f501de) (w 0x2400280170036 0xbd40f880f0800b 0x36c2f9401385e6 0xdc32340178a56)) (q (w 0x28ac36e87ad04ea 0xe241e189e70e8a 0x6b4000401b85e6 0x606f80b706ea) (w 0x8040f7825101d1 0x8e17980268043 0x1fb406a8313103d 0x9e31481de804b)))) (q (q (q (w 0x1421581450399 0x8409680aa805b 0x23f2010c00901be 0x1584406402f8ac2) (w 0x14198801a8067 0x6c2b088b28037 0x754166802f0066 0x140048d690026)) (q (w 0x1c47b40138082 0x2400280530ac2 0x205c02e800a8037 0x74001400b901a) (w 0xbe06a801a8007 0x4c00485c70016 0x216428a885e8017 0x4c00587ff109e))) (q (q (w 0xe02080050006 0x22cc40384951179 0x2c44f3400b920a 0x1ffc509885910be) (w 0x2122019c00903b6 0x75416680330016 0x4c02080090006 0x200427580188007)) (q (w 0xaec00c400b8012 0x4e43380090906 0xff440f85e50015 0x14dc00480110b2a) (w 0x2e00180410012 0x142434686750411 0xac00782a308c2 0x183447f80d5071e))))) (q (q (q (q (w 0x2c4798871101a 0x22fc2f280128017 0x2c4598807118a 0x15c2ca80030082) (w 0x204c03d87ec8017 0x32ec06a8321042a 0x141e3801b0182 0x2402e80410afa)) (q (w 0x7403c88b6801f 0x3c40385611976 0x2c0048003000a 0xbc459400f8082) (w 0x104005800f101a 0xdfc10a855a801f 0x15f4007884f10b2 0x10400280030016))) (q (q (w 0xf406882108007 0x240db82f30046 0x7aa005c0050082 0x32ea007c00301aa) (w 0x25a40f5881107e2 0xe3c3ab800f103e 0x3e00280030082 0xc2442880171041)) (q (w 0x21842ad80150ada 0x1400787ff10be 0x7541668548801f 0x22dc414801d01b6) (w 0x231440383f30ada 0x104002800f0023 0x4e0188146801f 0xb340ea814b0005)))) (q (q (q (w 0x9400340158082 0x4c02980178256 0x3c00180050012 0x1c09540038082) (w 0x3c002800900a6 0xc00a8041059a 0x754166840e8007 0xc2be8005042a)) (q (w 0x14c00b8041001e 0x10400780050012 0x14008800f00fa 0x33403740038082) (w 0x7740008124800f 0x1522000c003000a 0x7540ee8089000e 0x494016800301be))) (q (q (w 0x600181dd0002 0xc2468380df02bd 0xc0ee80090002 0xf41764001800a) (w 0x283a001c00505e6 0x7fc004800301b2 0xc52003c0010082 0xc3415281cf064e)) (q (w 0x3e0cc82a9017e 0x7fc0028009000e 0x40c020800d059a 0x46a88be705f2) (w 0x200419e881e800f 0x2c50780271026 0x1040ff806b0012 0x3c00380010052)))))) (q (q (w 0x2f9c6a8810305f2 0xb340ff80050012 0x1e0208001001a 0x207c40e833d102d) (w 0x18140c888131002 0x400381dd03fe 0x82001c0030082 0x1c0008041000a)) (q (w 0x1fc67e40098006 0x77468381810a1a 0x260008009000e 0x15f401e801f0155) (w 0x1c02080010012 0x3000a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h55 h56 h59 h61 h67 h69 h76 h95 h96 h97 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546919 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3920 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z997 82),(R u98 Z1836 98),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z377,Z4005,Z377,Z377⟩,(R Z1176 u95 95),(R u48 Z2016 48),Z3384⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3603⟩,⟨Z777,Z1534,(R Z2539 u97 97),Z3805⟩⟩,⟨⟨⟨Z147,Z3940,Z147,Z147⟩,Z1039,Z1875,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1216 96),Z2074,Z3464⟩,⟨⟨Z643,Z4142,Z643,Z643⟩,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3661⟩,⟨(R (R Z825 u76 76) u112 112),(R u128 (R u96 Z1651 96) 128),Z2623,Z3839⟩⟩,⟨⟨⟨Z287,(R Z3960 u126 126),Z287,Z287⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z481 u2 2),Z4047,(R Z481 u2 2),(R Z481 u2 2)⟩,Z1265,Z2109,Z3524⟩,⟨⟨Z677,(R Z4165 u124 124),Z677,Z677⟩,Z1447,Z2354,Z3721⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2671,Z3874⟩⟩,⟨⟨⟨Z323,(R Z3980 u126 126),Z323,Z323⟩,Z1126,Z1965,Z3319⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,(R u18 Z1297 18),(R u98 Z2158 98),Z3577⟩,⟨Z726,(R (R Z1495 u95 95) u125 125),(R u63 Z2402 63),Z3763⟩,⟨Z940,Z1780,(R (R Z2752 u119 119) u125 125),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3924 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1840 98),Z2912⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,(R (R Z1181 u95 95) u119 119),(R u56 (R u48 Z2025 48) 56),Z3415⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1347,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3620⟩,⟨Z782,(R u63 Z1566 63),(R u34 (R u18 Z2560 18) 34),Z3817⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,Z1048,Z1886,Z2971⟩,⟨⟨(R u65 Z441 65),Z4031,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2083,Z3488⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,Z1397,(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨Z300,Z3964,Z300,Z300⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z3194⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4053,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1273,Z2117,Z3538⟩,⟨Z694,Z1453,(R (R Z2378 u112 112) u126 126),Z3735⟩,⟨(R u82 Z910 82),Z1753,Z2706,Z3878⟩⟩,⟨⟨⟨Z346,Z3984,Z346,Z346⟩,Z1134,(R Z1982 u55 55),Z3324⟩,⟨⟨Z550,Z4097,Z550,Z550⟩,(R u18 Z1306 18),Z2166,Z3585⟩,⟨Z748,Z1500,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3773⟩,⟨Z952,(R (R Z1796 u67 67) u97 97),(R u56 Z2757 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3930 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),Z1856,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,(R Z4015 u126 126),Z406,Z406⟩,(R u56 Z1192 56),Z2041,Z3437⟩,⟨⟨Z630,Z4125,Z630,Z630⟩,(R Z1365 u59 59),(R Z2297 u61 61),Z3637⟩,⟨(R u48 Z790 48),(R u63 Z1572 63),(R u98 (R u82 Z2586 82) 98),Z3828⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R (R Z1903 u69 69) u97 97),Z2984⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1247,Z2091,Z3495⟩,⟨⟨Z657,(R Z4152 u126 126),Z657,Z657⟩,Z1404,(R u48 Z2332 48),Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1724 34),Z2647,Z3860⟩⟩,⟨⟨⟨Z309,Z3970,Z309,Z309⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,Z1282,(R u34 Z2135 34),Z3546⟩,⟨Z709,(R Z1470 u61 61),(R u63 (R u48 Z2388 48) 63),Z3741⟩,⟨Z917,Z1764,(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3993,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R Z1152 u55 55),Z1997,Z3333⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z4104,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,(R u82 Z1322 82),(R (R Z2193 u44 44) u59 59),Z3591⟩,⟨Z752,Z1519,Z2488,Z3787⟩,⟨(R Z967 u67 67),(R u34 Z1811 34),(R u56 Z2768 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3935 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1867,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4020,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1210 96),Z2065,Z3458⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,Z1370,Z2307,Z3644⟩,⟨Z805,(R u96 Z1646 96),(R (R Z2615 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1075 u69 69),(R u34 Z1910 34),(R (R Z3012 u124 124) u126 126)⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1259,Z2100,Z3505⟩,⟨⟨(R Z666 u69 69),(R Z4157 u126 126),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1420 u32 32),(R u48 Z2342 48),Z3710⟩,⟨(R u18 Z898 18),(R u98 Z1737 98),Z2655,Z3864⟩⟩,⟨⟨⟨Z317,Z3975,Z317,Z317⟩,(R u82 Z1115 82),(R u98 Z1950 98),(R u63 Z3246 63)⟩,⟨⟨Z520,(R Z4063 u124 124),Z520,Z520⟩,Z1288,(R u98 Z2148 98),Z3560⟩,⟨Z721,Z1478,(R u63 Z2396 63),Z3759⟩,⟨Z935,Z1769,Z2745,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z364,Z3997,Z364,Z364⟩,Z1156,(R (R Z2009 u111 111) u119 119),Z3341⟩,⟨⟨(R Z587 u44 44),Z4109,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u82 Z1331 82),Z2200,Z3596⟩,⟨(R (R Z773 u95 95) u111 111),(R u96 Z1527 96),Z2513,Z3794⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),(R u56 Z2872 56),(R Z3916 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3921 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z998 82),(R u98 Z1837 98),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z378,Z4006,Z378,Z378⟩,(R (R Z1177 u95 95) u119 119),(R u56 (R u48 Z2019 48) 56),Z3385⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1342,(R (R Z2222 u111 111) u123 123),Z3608⟩,⟨Z778,(R u96 Z1538 96),Z2541,Z3806⟩⟩,⟨⟨⟨Z148,Z3941,Z148,Z148⟩,Z1043,Z1877,Z2965⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1222 96),Z2076,Z3465⟩,⟨⟨Z645,Z4143,Z645,Z645⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),(R u128 (R u96 Z1652 96) 128),Z2630,Z3840⟩⟩,⟨⟨⟨Z288,Z3961,Z288,Z288⟩,(R u18 Z1087 18),(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4048 u124 124),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1267,(R Z2112 u97 97),Z3525⟩,⟨⟨Z681,(R Z4166 u126 126),Z681,Z681⟩,Z1448,Z2362,Z3722⟩,⟨(R u82 Z906 82),Z1746,(R Z2697 u124 124),Z3875⟩⟩,⟨⟨⟨Z334,Z3981,Z334,Z334⟩,Z1129,Z1971,Z3321⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3578⟩,⟨Z729,(R (R Z1496 u95 95) u125 125),(R u48 Z2450 48),Z3764⟩,⟨Z941,Z1789,Z2753,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3926 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),Z2920⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,Z1182,(R u56 (R u48 Z2028 48) 56),Z3417⟩,⟨⟨Z625,Z4121,Z625,Z625⟩,Z1355,Z2276,Z3632⟩,⟨(R u48 Z784 48),(R u63 Z1568 63),(R u34 (R u18 Z2561 18) 34),Z3823⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z3945,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1051,Z1892,Z2972⟩,⟨⟨(R u65 Z443 65),(R Z4032 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,Z2086,Z3489⟩,⟨⟨Z651,(R Z4149 u124 124),Z651,Z651⟩,Z1398,Z2329,Z3683⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2643 u119 119),Z3854⟩⟩,⟨⟨⟨Z304,Z3965,Z304,Z304⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z3195⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4054,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,Z1274,(R u34 Z2122 34),Z3539⟩,⟨Z695,Z1455,(R (R Z2379 u112 112) u126 126),Z3737⟩,⟨(R u82 Z912 82),Z1754,Z2707,Z3880⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3985,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1135,(R Z1983 u55 55),Z3325⟩,⟨⟨Z551,(R Z4099 u124 124),Z551,Z551⟩,(R u18 Z1308 18),Z2170,Z3586⟩,⟨Z749,Z1507,(R (R u48 Z2459 48) u64 64),Z3774⟩,⟨Z961,Z1799,Z2761,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3932 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z1860,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),(R Z4016 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u56 Z1198 56),Z2044,Z3439⟩,⟨⟨Z631,Z4126,Z631,Z631⟩,(R Z1366 u59 59),(R Z2299 u61 61),Z3639⟩,⟨(R u48 Z792 48),(R u63 Z1573 63),(R u98 (R u82 Z2587 82) 98),Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3951,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1070 u69 69),(R (R Z1904 u69 69) u97 97),Z2989⟩,⟨⟨(R u65 Z450 65),Z4038,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1248,Z2093,Z3496⟩,⟨⟨Z660,Z4153,Z660,Z660⟩,Z1410,(R u48 Z2333 48),Z3703⟩,⟨(R u18 Z885 18),(R u34 (R Z1729 u2 2) 34),(R u56 Z2652 56),Z3861⟩⟩,⟨⟨⟨Z310,Z3971,Z310,Z310⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z517,Z4059,Z517,Z517⟩,Z1285,(R u34 Z2137 34),Z3551⟩,⟨Z718,(R Z1471 u61 61),(R u63 (R u48 Z2390 48) 63),Z3745⟩,⟨Z922,Z1765,(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z353,Z3994,Z353,Z353⟩,(R Z1153 u55 55),(R (R Z2005 u111 111) u119 119),Z3335⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4106,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,(R u82 Z1323 82),(R (R Z2195 u44 44) u59 59),Z3593⟩,⟨Z755,Z1520,Z2499,Z3789⟩,⟨(R Z969 u67 67),(R u34 Z1812 34),Z2778,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3937 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z1868,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1211,Z2067,Z3460⟩,⟨⟨Z637,(R Z4131 u124 124),Z637,Z637⟩,Z1375,Z2311,Z3647⟩,⟨(R u96 Z806 96),(R u128 (R u96 Z1647 96) 128),(R (R Z2616 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨Z262,Z3956,Z262,Z262⟩,Z1076,(R u34 Z1912 34),(R (R Z3013 u124 124) u126 126)⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,Z1260,Z2102,Z3506⟩,⟨⟨(R Z669 u69 69),Z4159,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1421 96),(R u48 Z2343 48),Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u56 Z2664 56),Z3866⟩⟩,⟨⟨⟨Z318,Z3976,Z318,Z318⟩,(R u82 Z1119 82),Z1958,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z522,(R Z4064 u126 126),Z522,Z522⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3572⟩,⟨Z722,Z1481,(R u63 Z2398 63),Z3760⟩,⟨Z936,Z1770,(R (R Z2747 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨Z365,Z3998,Z365,Z365⟩,Z1158,(R (R Z2010 u111 111) u119 119),Z3347⟩,⟨⟨(R Z588 u44 44),Z4111,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1332 82),Z2211,Z3598⟩,⟨(R (R Z774 u95 95) u111 111),(R u96 Z1528 96),Z2525,Z3800⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),(R u56 Z2875 56),(R Z3917 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3922 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z999 82),(R u98 Z1838 98),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z400,Z4007,Z400,Z400⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2020 48),Z3399⟩,⟨⟨Z620,Z4117,Z620,Z620⟩,Z1344,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3612⟩,⟨Z779,(R u96 Z1540 96),(R u34 (R u18 Z2551 18) 34),Z3808⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,Z1044,Z1880,Z2966⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1225 96),Z2077,Z3467⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),(R u96 (R Z1653 u95 95) 96),Z2636,Z3841⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3962,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1089 18),Z1929,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4049 u126 126),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1268,(R Z2114 u97 97),Z3531⟩,⟨⟨Z688,(R (R Z4167 u124 124) u126 126),Z688,Z688⟩,Z1449,Z2364,Z3724⟩,⟨(R u82 Z907 82),Z1751,(R (R Z2699 u120 120) u124 124),Z3876⟩⟩,⟨⟨⟨Z335,Z3982,Z335,Z335⟩,Z1130,(R Z1979 u55 55),Z3322⟩,⟨⟨Z530,Z4091,Z530,Z530⟩,(R u18 Z1303 18),(R u98 Z2161 98),Z3579⟩,⟨Z735,(R (R Z1497 u95 95) u125 125),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3765⟩,⟨Z948,(R (R Z1794 u67 67) u97 97),(R u56 Z2755 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z3928 u76 76),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u82 Z1010 82),Z1852,Z2922⟩,⟨⟨Z404,(R Z4013 u124 124),Z404,Z404⟩,(R u56 Z1186 56),(R u48 Z2029 48),Z3432⟩,⟨⟨Z627,(R Z4122 u124 124),Z627,Z627⟩,(R Z1363 u59 59),Z2283,Z3633⟩,⟨(R u48 Z786 48),(R u63 Z1569 63),(R u98 (R u82 Z2577 82) 98),Z3826⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3947,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1053,(R (R Z1900 u69 69) u97 97),Z2977⟩,⟨⟨(R u65 Z446 65),(R Z4033 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,Z2088,Z3491⟩,⟨⟨Z654,(R Z4150 u124 124),Z654,Z654⟩,Z1402,(R u48 Z2330 48),Z3684⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨Z307,Z3967,Z307,Z307⟩,Z1100,(R u98 Z1938 98),Z3196⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1277,(R u34 Z2125 34),Z3540⟩,⟨Z697,Z1464,(R (R Z2381 u112 112) u126 126),Z3738⟩,⟨(R u82 Z914 82),Z1756,(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3986,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1141,(R Z1984 u55 55),Z3327⟩,⟨⟨Z554,(R Z4101 u126 126),Z554,Z554⟩,(R u82 Z1316 82),Z2185,Z3587⟩,⟨Z750,Z1509,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3784⟩,⟨(R Z964 u67 67),(R u34 Z1800 34),Z2762,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3933 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,Z1862,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4017,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u56 Z1201 56),(R (R Z2063 u112 112) u120 120),Z3445⟩,⟨⟨Z632,Z4127,Z632,Z632⟩,(R Z1367 u59 59),(R Z2300 u61 61),Z3641⟩,⟨(R u48 Z795 48),(R Z1574 u32 32),Z2594,Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3953,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1072 u69 69),Z1905,Z2990⟩,⟨⟨(R u65 Z452 65),Z4039,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1251,Z2096,Z3498⟩,⟨⟨Z663,Z4155,Z663,Z663⟩,Z1414,Z2339,Z3706⟩,⟨(R u18 Z894 18),(R u98 Z1735 98),(R u56 Z2653 56),Z3862⟩⟩,⟨⟨⟨Z314,Z3973,Z314,Z314⟩,(R u82 Z1109 82),(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,Z1286,(R Z2140 u44 44),Z3553⟩,⟨Z719,(R Z1472 u61 61),(R u63 (R u48 Z2392 48) 63),Z3756⟩,⟨Z924,Z1766,Z2732,Z3885⟩⟩,⟨⟨⟨Z361,Z3995,Z361,Z361⟩,(R Z1154 u55 55),(R Z2006 u111 111),Z3337⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z4107,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,(R u82 Z1325 82),(R Z2196 u59 59),Z3594⟩,⟨Z761,(R Z1521 u32 32),Z2511,Z3791⟩,⟨Z970,(R u34 Z1815 34),(R (R Z2805 u120 120) u126 126),Z3913⟩⟩⟩,⟨⟨⟨⟨Z113,(R (R Z3938 u76 76) u124 124),Z113,Z113⟩,Z1037,Z1872,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4023,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1213 96),Z2070,Z3462⟩,⟨⟨Z638,(R Z4132 u126 126),Z638,Z638⟩,Z1381,Z2320,Z3651⟩,⟨(R u96 Z811 96),(R u128 (R u96 Z1648 96) 128),(R (R Z2619 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3958,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u18 Z1077 18),(R u34 Z1916 34),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z472,Z4044,Z472,Z472⟩,Z1262,Z2103,Z3517⟩,⟨⟨Z671,(R Z4160 u124 124),Z671,Z671⟩,(R u96 Z1425 96),(R u48 Z2344 48),Z3718⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),(R u56 Z2665 56),Z3868⟩⟩,⟨⟨⟨Z320,Z3978,Z320,Z320⟩,(R u82 Z1120 82),Z1959,Z3317⟩,⟨⟨Z524,Z4079,Z524,Z524⟩,(R u18 Z1293 18),(R u98 Z2154 98),Z3574⟩,⟨Z724,Z1490,(R u63 Z2399 63),Z3761⟩,⟨Z937,Z1777,(R (R Z2748 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨Z366,Z4002,Z366,Z366⟩,Z1161,Z2011,Z3375⟩,⟨⟨(R Z590 u44 44),(R Z4112 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1334 82),(R (R Z2217 u111 111) u123 123),Z3601⟩,⟨(R (R Z775 u95 95) u111 111),(R u96 Z1529 96),(R Z2537 u97 97),Z3801⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R u56 Z2878 56),(R Z3918 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3923 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R u98 Z1839 98),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z401,Z4008,Z401,Z401⟩,(R (R Z1180 u95 95) u119 119),(R u56 Z2021 56),Z3412⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1346,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3613⟩,⟨(R u48 Z781 48),(R Z1551 u126 126),(R u34 (R u18 Z2557 18) 34),Z3809⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,Z1046,Z1881,Z2969⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1231 u120 120),Z2080,Z3470⟩,⟨⟨Z648,Z4147,Z648,Z648⟩,Z1394,(R Z2327 u125 125),Z3675⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3963,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z1093 18),(R u98 Z1932 98),(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1271,(R Z2115 u97 97),Z3536⟩,⟨Z689,Z1450,(R (R Z2376 u112 112) u126 126),Z3733⟩,⟨(R u82 Z909 82),Z1752,Z2700,Z3877⟩⟩,⟨⟨⟨Z336,Z3983,Z336,Z336⟩,Z1132,Z1980,Z3323⟩,⟨⟨Z531,Z4093,Z531,Z531⟩,(R u18 Z1305 18),(R u98 Z2163 98),Z3582⟩,⟨Z747,(R (R Z1499 u95 95) u125 125),(R u48 (R Z2457 u44 44) 48),Z3767⟩,⟨Z950,(R (R Z1795 u67 67) u97 97),(R u56 Z2756 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3929 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1011 82),Z1854,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z405,(R Z4014 u124 124),Z405,Z405⟩,(R u56 Z1189 56),(R u56 (R u48 Z2031 48) 56),Z3434⟩,⟨⟨Z628,(R Z4123 u126 126),Z628,Z628⟩,(R Z1364 u59 59),Z2294,Z3635⟩,⟨Z788,(R u63 Z1571 63),(R u98 (R u82 Z2583 82) 98),Z3827⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3949,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,(R (R Z1901 u69 69) u97 97),Z2978⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1242,Z2089,Z3493⟩,⟨⟨Z656,(R Z4151 u126 126),Z656,Z656⟩,Z1403,(R u48 Z2331 48),Z3686⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1720 34),(R (R Z2646 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨Z308,Z3969,Z308,Z308⟩,(R u82 Z1103 82),(R u98 Z1942 98),Z3197⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,Z1280,(R u34 Z2134 34),Z3543⟩,⟨Z705,(R Z1469 u61 61),(R u63 (R u48 Z2385 48) 63),Z3739⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3991,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R Z1151 u55 55),Z1985,Z3328⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,(R u82 Z1319 82),(R (R Z2191 u44 44) u59 59),Z3589⟩,⟨Z751,Z1510,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3786⟩,⟨(R Z966 u67 67),(R u34 Z1802 34),(R u56 Z2767 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3934 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1026,Z1866,Z2958⟩,⟨⟨(R u1 Z417 1),Z4018,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1203 u32 32),Z2064,Z3456⟩,⟨⟨Z633,Z4128,Z633,Z633⟩,Z1369,(R Z2302 u61 61),Z3642⟩,⟨(R Z798 u32 32),(R u128 (R u96 Z1645 96) 128),Z2604,Z3831⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3954,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1074 u69 69),(R u34 Z1906 34),Z3001⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,Z1256,Z2097,Z3500⟩,⟨⟨(R Z665 u69 69),(R Z4156 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1415 u32 32),(R u48 Z2341 48),Z3708⟩,⟨(R u18 Z896 18),(R u98 Z1736 98),(R u56 Z2654 56),Z3863⟩⟩,⟨⟨⟨Z315,Z3974,Z315,Z315⟩,(R u82 Z1113 82),(R u98 Z1949 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,Z1287,(R u98 Z2145 98),Z3559⟩,⟨Z720,(R Z1473 u61 61),(R u63 Z2394 63),Z3758⟩,⟨Z934,Z1768,Z2736,Z3886⟩⟩,⟨⟨⟨Z362,Z3996,Z362,Z362⟩,(R Z1155 u55 55),(R (R Z2008 u111 111) u119 119),Z3339⟩,⟨⟨Z571,Z4108,Z571,Z571⟩,(R u82 Z1329 82),Z2198,Z3595⟩,⟨(R Z772 u111 111),(R Z1526 u32 32),Z2512,Z3792⟩,⟨(R u18 Z971 18),(R Z1824 u44 44),(R u56 Z2871 56),Z3915⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z3939 u76 76) u126 126),Z146,Z146⟩,Z1038,Z1874,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4024,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1214,Z2071,Z3463⟩,⟨⟨Z639,Z4141,Z639,Z639⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3654⟩,⟨(R u96 Z817 96),(R u128 (R u96 Z1650 96) 128),(R (R Z2620 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3959 u124 124),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),(R u34 Z1918 34),Z3086⟩,⟨⟨(R Z480 u2 2),Z4045,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1264,Z2106,Z3521⟩,⟨⟨Z674,(R Z4161 u126 126),Z674,Z674⟩,(R (R Z1444 u76 76) u124 124),(R u48 Z2345 48),Z3719⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R u56 Z2666 56),Z3873⟩⟩,⟨⟨⟨Z322,(R Z3979 u124 124),Z322,Z322⟩,(R u82 Z1121 82),Z1962,Z3318⟩,⟨⟨Z525,Z4081,Z525,Z525⟩,(R u18 Z1296 18),(R u98 Z2157 98),Z3575⟩,⟨Z725,(R Z1494 u95 95),(R u63 Z2401 63),Z3762⟩,⟨Z938,Z1778,(R (R Z2750 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨Z373,Z4004,Z373,Z373⟩,Z1167,(R u48 Z2013 48),Z3380⟩,⟨⟨(R Z591 u44 44),(R Z4113 u126 126),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1337,(R (R Z2219 u111 111) u123 123),Z3602⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,(R Z2538 u97 97),Z3803⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3919 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
