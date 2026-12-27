import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577457 : Store4 := (node (node (node (node (node (lf 90119) (lf 62125695688721) (lf 120960977617050) (lf 3424633)) (node (lf 46731190542357) (lf 833265998702641304) (lf 62129454243881) (lf 126454307012636)) (node (lf 18144022421519) (lf 12027628456416746422278) (lf 68727329366109) (lf 12214640694)) (node (lf 127005875364007) (lf 53331750412361) (lf 3391803) (lf 15435956326))) (node (node (lf 110512261243017) (lf 63225610002451) (lf 121510733455517) (lf 85771570872336)) (node (lf 1253401) (lf 1548349) (lf 129758144512170) (lf 10604027934)) (node (lf 18144022437905) (lf 15638077641) (lf 3482023) (lf 12483231802)) (node (lf 15637881001) (lf 12470404363979179180050) (lf 3195211) (lf 15637881001))) (node (node (lf 43431850270727) (lf 12148170901) (lf 12986944727638820388896) (lf 9664659472)) (node (lf 50029859676187) (lf 4228309039) (lf 1657386792527921200) (lf 13825761358)) (node (lf 10805813393) (lf 1053955576194228418) (lf 3473695) (lf 1597560)) (node (lf 837765199746654370) (lf 14295916693) (lf 3342685) (lf 837765199746654370))) (node (node (lf 26939175837705) (lf 100617260679318) (lf 1941733) (lf 128653061865496)) (node (lf 102265185861787) (lf 1663171) (lf 68727597867123) (lf 1015843)) (node (lf 1417379) (lf 1695823) (lf 3326251) (lf 14630715482)) (node (lf 26941189316623) (lf 66526963769417) (lf 3391851) (lf 26941189316623)))) (node (node (node (lf 1589410) (lf 11879702701) (lf 1810525) (lf 3375485)) (node (lf 1237015) (lf 32439015923739) (lf 66528037642281) (lf 10469965852)) (node (lf 86441664369572614550765582) (lf 15503843527) (lf 1711436585126035516) (lf 12214796342)) (node (lf 1035927981128999074) (lf 62128917192781) (lf 3178813) (lf 15704391786))) (node (node (lf 1812062219) (lf 133603213615283) (lf 121510263619740) (lf 100065222246416)) (node (lf 84628054252200188107210760) (lf 68723570810909) (lf 68727060930667) (lf 10604183582)) (node (lf 53328528777241) (lf 50033081294923) (lf 3490055) (lf 14630469699)) (node (lf 58827026571307) (lf 133605361361107) (lf 3408207) (lf 58827026571307))) (node (node (lf 25840603750411) (lf 1499191) (lf 106994141352965631956762658) (lf 10200834072)) (node (lf 32437673615379) (lf 1548473) (lf 64329148424243) (lf 1335392)) (node (lf 352291) (lf 6241755211) (lf 3178789) (lf 13825253454)) (node (lf 3288703019) (lf 14832803989) (lf 3440993) (lf 3288703019))) (node (node (lf 7674566190327676371080) (lf 31339772715033) (lf 1612345848116297766) (lf 10201563160)) (node (lf 85837127663781805736280084) (lf 1646787) (lf 68727329415221) (lf 119858445107246)) (node (lf 1482925) (lf 100948774286038799349235726) (lf 3457327) (lf 15704342624)) (node (lf 11142112670088899641358) (lf 14564368537) (lf 3285391) (lf 11142112670088899641358)))) (node (node (node (lf 2617434119) (lf 11879653521) (lf 53332555816989) (lf 3359103)) (node (lf 30238650343447) (lf 11584834533905444192282) (lf 1925227) (lf 95668115193886)) (node (lf 88521357582479) (lf 5973352521) (lf 3187075) (lf 113262180548666)) (node (lf 3825606697) (lf 114912858284177) (lf 3547567) (lf 983152))) (node (node (lf 5033385995) (lf 1089973376486105250) (lf 6376087631) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 68727060930605) (lf 12214255651)) (node (lf 88521357631641) (lf 58829979607051) (lf 3211543) (lf 1597541)) (node (lf 58827026554891) (lf 7852433491) (lf 3162451) (lf 58827026554891))) (node (node (lf 43433863667727) (lf 11437260579666835849238) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 50031738740763) (lf 1450145) (lf 1666395641519685682) (lf 15436374118)) (node (lf 1400995) (lf 14027432139) (lf 3326245) (lf 133054732320846)) (node (lf 12684992683) (lf 118761350283414) (lf 3539297) (lf 12684992683))) (node (node (lf 1543675923) (lf 66524279021593) (lf 127558852821190) (lf 95667980976156)) (node (lf 121508719730843) (lf 1745097) (lf 112434528969722038816768052) (lf 11677859886)) (node (lf 56628540153895) (lf 114363102478534) (lf 3359031) (lf 15435874405)) (node (lf 792729753094504590) (lf 51133398212635) (lf 3482023) (lf 792729753094504590)))) (node (node (node (lf 22541666230281) (lf 63225610018867) (lf 68725987057741) (lf 3473791)) (node (lf 10256632912558071889926) (lf 103366643826858) (lf 1630362445917470762) (lf 13087522846)) (node (lf 87971601760398) (lf 14564270279) (lf 3293443) (lf 126456320278586)) (node (lf 12416524455) (lf 1728595) (lf 3293509) (lf 12416524455))) (node (node (lf 112161729937549) (lf 7852204085) (lf 12986944728738600517712) (lf 126453501706256)) (node (lf 1269787) (lf 851282596235411612) (lf 62129722695761) (lf 1597475)) (node (lf 10805829785) (lf 129206509478091) (lf 3490077) (lf 15705071722)) (node (lf 102816082665643) (lf 7852433429) (lf 3391835) (lf 102816082665643))) (node (node (lf 113811198713999) (lf 100617327796375) (lf 893029) (lf 119856968712216)) (node (lf 102815008792731) (lf 614467) (lf 134156727894194) (lf 1335408)) (node (lf 434217) (lf 15906513101) (lf 3326247) (lf 14630559834)) (node (lf 15906250925) (lf 1777753) (lf 3424615) (lf 15906250925))) (node (node (lf 5570256915) (lf 12416639129) (lf 127008761233574) (lf 13087506460)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 1693419988130267224) (lf 13087719478)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 3178809) (lf 983141)) (node (lf 96218677297294) (lf 12765570287405265141786) (lf 3309941) (lf 96218677297294))))) (node (node (node (node (lf 286727) (lf 62125695672337) (lf 120960977551514) (lf 3449251)) (node (lf 99516339658901) (lf 1531963) (lf 66527500755017) (lf 128653330300956)) (node (lf 17044242358287) (lf 12027736542807803314182) (lf 1711436585663037532) (lf 126456051843126)) (node (lf 819750800968704162) (lf 62128917192783) (lf 3473723) (lf 133056342933606))) (node (node (lf 109962438246537) (lf 92487031301390908245950482) (lf 121510666338508) (lf 86871082516496)) (node (lf 84626873552489231146975240) (lf 68723570860085) (lf 129758144315562) (lf 126454441230366)) (node (lf 53328528793625) (lf 15638143177) (lf 3514795) (lf 12483264570)) (node (lf 15637749897) (lf 12470512450370236071954) (lf 3244363) (lf 15637749897))) (node (node (lf 25840603766799) (lf 16443154611) (lf 1859683) (lf 9664692240)) (node (lf 50029725442067) (lf 4228309023) (lf 1657386792527724592) (lf 14630469667)) (node (lf 10805780625) (lf 1053962173263995074) (lf 3490079) (lf 1597564)) (node (lf 1053937981860438178) (lf 14832836821) (lf 3318163) (lf 1053937981860438178))) (node (node (lf 82209907429036952849072136) (lf 1515577) (lf 2007269) (lf 10201464856)) (node (lf 119859250970779) (lf 1728707) (lf 66528306159701) (lf 1335420)) (node (lf 1482915) (lf 44535523139599) (lf 3359023) (lf 14630748250)) (node (lf 25841409253391) (lf 53332287234073) (lf 3457387) (lf 25841409253391)))) (node (node (node (lf 1543626759) (lf 11879702697) (lf 53332555817045) (lf 3391869)) (node (lf 17044108140563) (lf 11584834534455804051498) (lf 62129453998121) (lf 10469998620)) (node (lf 86441664369572064459407374) (lf 1035941177416278210) (lf 778303) (lf 12214829110)) (node (lf 3288670247) (lf 62128917192777) (lf 3309885) (lf 15704457322))) (node (node (lf 2885804043) (lf 133603213631667) (lf 6510338139) (lf 102264245534736)) (node (lf 84628054252200188107194376) (lf 68723570745373) (lf 62129722712109) (lf 10604216350)) (node (lf 53328528777233) (lf 58829979623499) (lf 3211535) (lf 14631329882)) (node (lf 58827831877675) (lf 16309248211) (lf 3457359) (lf 58827831877675))) (node (node (lf 43432789794827) (lf 30239992635415) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 50029859659795) (lf 1548449) (lf 63228563054643) (lf 1335397)) (node (lf 417827) (lf 6241787981) (lf 3227941) (lf 126457662455886)) (node (lf 4094009387) (lf 14564352199) (lf 3473761) (lf 4094009387))) (node (node (lf 7674638256168252850316) (lf 66524279136297) (lf 1612345848116068390) (lf 86871887822876)) (node (lf 85837127663781805736280076) (lf 1679555) (lf 68727597867093) (lf 11677728814)) (node (lf 1026919682631073954) (lf 12322848423588720623630) (lf 3522863) (lf 917600)) (node (lf 11142112669538808283150) (lf 14564270233) (lf 3375473) (lf 11142112669538808283150)))) (node (node (node (lf 4765048839) (lf 797232803100295312) (lf 68725718605853) (lf 3383707)) (node (lf 30238247673863) (lf 103916399648939) (lf 59930565173291) (lf 100066161770526)) (node (lf 87421577519247) (lf 7047159881) (lf 3195139) (lf 119859250413626)) (node (lf 7046832169) (lf 114912791199944) (lf 3178821) (lf 1015920))) (node (node (lf 5033517067) (lf 1482805) (lf 6376087583) (lf 119856431841296)) (node (lf 7969822190145161576596) (lf 12685107357) (lf 110016824868412175078228012) (lf 12215148598)) (node (lf 88521357631633) (lf 99739700883462732043010058) (lf 3473689) (lf 1876163)) (node (lf 58827831861259) (lf 6241853525) (lf 3277139) (lf 58827831861259))) (node (node (lf 81605370723237347941498886) (lf 11437260579116744491030) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 50031738707987) (lf 103366442483872) (lf 1666395090623021106) (lf 15704342563)) (node (lf 1466531) (lf 14832738507) (lf 3162407) (lf 13825409102)) (node (lf 11611234445) (lf 14497235094) (lf 3162467) (lf 11611234445))) (node (node (lf 1812127763) (lf 11511025036863824265240) (lf 127558852821158) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 1745101) (lf 112434676543674628493180980) (lf 11677925422)) (node (lf 30239724199943) (lf 936862535504150670) (lf 3424567) (lf 15436914790)) (node (lf 96768768688294) (lf 12765570287955625001034) (lf 3506545) (lf 96768768688294)))) (node (node (node (lf 40133852274697) (lf 63225878454323) (lf 53332555702301) (lf 3506559)) (node (lf 10671562903) (lf 103366643826842) (lf 1630362445917274154) (lf 113260301500446)) (node (lf 87421510402190) (lf 15638012103) (lf 3326211) (lf 128655343566906)) (node (lf 11342766217) (lf 63228026200147) (lf 3342661) (lf 11342766217))) (node (node (lf 112161730035853) (lf 7852236853) (lf 12986944728738600517664) (lf 128652524994576)) (node (lf 17044376608787) (lf 4228341815) (lf 62129722695729) (lf 1335363)) (node (lf 10805829777) (lf 129207314784459) (lf 3522845) (lf 917571)) (node (lf 129204361732267) (lf 14564368595) (lf 3473755) (lf 129204361732267))) (node (node (lf 113811198828687) (lf 101167352135846) (lf 958565) (lf 10201333784)) (node (lf 120407194837147) (lf 680003) (lf 134156727763122) (lf 16241680498)) (node (lf 434221) (lf 15906611405) (lf 3162411) (lf 126458467762266)) (node (lf 15906349229) (lf 66526963769429) (lf 3457383) (lf 15906349229))) (node (node (lf 5570453523) (lf 101717107875993) (lf 1908841) (lf 113260167282716)) (node (lf 1302559) (lf 43435608825863) (lf 1693419988130267192) (lf 113261912113206)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 3277113) (lf 1015909)) (node (lf 1450033) (lf 121510733439179) (lf 3342709) (lf 1450033))))) (node (node (node (node (lf 548871) (lf 62125695639569) (lf 990912328639266970) (lf 3187075)) (node (lf 116560313385109) (lf 33539064487963) (lf 66527500754985) (lf 10469900316)) (node (lf 86441664369572614550798358) (lf 13893181639) (lf 1711436585663037500) (lf 128655075131446)) (node (lf 8486322024707362447522) (lf 53331750412305) (lf 3506491) (lf 15436021862))) (node (node (lf 109962438312073) (lf 102816619602099) (lf 121510666338460) (lf 10939924496)) (node (lf 84628054144109948558278664) (lf 68723570860077) (lf 129207784521898) (lf 128653464518686)) (node (lf 53328528793617) (lf 15638012041) (lf 3547567) (lf 13825065027)) (node (lf 1400875) (lf 14698586323) (lf 3342667) (lf 1400875))) (node (node (lf 43432789811215) (lf 12685090997) (lf 63229100089443) (lf 85772107743256)) (node (lf 50029725442059) (lf 4228243487) (lf 1657386792259289136) (lf 14631067738)) (node (lf 1335331) (lf 1679437) (lf 3522847) (lf 119860592590926)) (node (lf 1053944579064422562) (lf 16443449557) (lf 3375457) (lf 1053944579064422562))) (node (node (lf 97316510998665) (lf 31339772813337) (lf 1892455) (lf 133051108442136)) (node (lf 1286173) (lf 1859779) (lf 66528306159669) (lf 100067235512366)) (node (lf 1417385) (lf 43435743043599) (lf 3408175) (lf 827488)) (node (lf 11142112670088899674150) (lf 66526963769369) (lf 3506539) (lf 11142112670088899674150)))) (node (node (node (lf 2617368583) (lf 11879702673) (lf 53332555817037) (lf 3416479)) (node (lf 30238247673875) (lf 11584834534455804051482) (lf 108807751456828358694338600) (lf 10603487262)) (node (lf 88521357615255) (lf 5973286983) (lf 25636356158) (lf 12482797626)) (node (lf 3825541159) (lf 62128917192721) (lf 3277119) (lf 15704490090))) (node (node (lf 5033287691) (lf 837769598330101922) (lf 6510338127) (lf 9664225296)) (node (lf 119307280507029) (lf 11658900734476825231388) (lf 68726792478765) (lf 11677319203)) (node (lf 53328528744465) (lf 58829979639883) (lf 3244303) (lf 786499)) (node (lf 32438747488267) (lf 5973385299) (lf 3490127) (lf 32438747488267))) (node (node (lf 25840603750407) (lf 11437260579666835947558) (lf 133606435250403) (lf 95667712540696)) (node (lf 32437673615371) (lf 1515697) (lf 1666395641519816786) (lf 1876131)) (node (lf 811043) (lf 5436448781) (lf 3260709) (lf 128656685744206)) (node (lf 4094042157) (lf 14161600663) (lf 3490145) (lf 4094042157))) (node (node (lf 7674638256168252850312) (lf 66524279136281) (lf 1612345298024710182) (lf 10469269532)) (node (lf 85837127663781805736230924) (lf 1745091) (lf 68727597867061) (lf 126455514972206)) (node (lf 1368103) (lf 12322848423588720590862) (lf 3178801) (lf 983136)) (node (lf 97318524510351) (lf 119311240331416) (lf 3408241) (lf 97318524510351)))) (node (node (node (lf 79187223900077411688054791) (lf 1466419) (lf 68725987057749) (lf 3408255)) (node (lf 30238650327059) (lf 103916399583387) (lf 59930564976683) (lf 102265185058846)) (node (lf 87971601793174) (lf 7047028745) (lf 3227907) (lf 12483035194)) (node (lf 7046897705) (lf 941365585509941392) (lf 3195205) (lf 16241328242))) (node (node (lf 95118293082253) (lf 4094074931) (lf 6375989279) (lf 9664462864)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 130307900154029) (lf 12482723875)) (node (lf 10805829789) (lf 99740291179273090748661770) (lf 3522841) (lf 15436636262)) (node (lf 90067113590792198824411146) (lf 7852466261) (lf 3342675) (lf 90067113590792198824411146))) (node (node (lf 96217938927759) (lf 101717107957927) (lf 827491) (lf 13087473688)) (node (lf 50031738707979) (lf 1597507) (lf 133605898215603) (lf 15704809578)) (node (lf 1859747) (lf 15906480331) (lf 3211559) (lf 13825441870)) (node (lf 15906218155) (lf 14497136790) (lf 3309923) (lf 15906218155))) (node (node (lf 3422740499) (lf 12416639157) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 8117414157133615939732) (lf 1026937276964864194) (lf 134705476960436) (lf 11677958190)) (node (lf 56628540203047) (lf 114363102478478) (lf 3473719) (lf 15704342629)) (node (lf 96768768688270) (lf 12765570287955625000986) (lf 3391859) (lf 96768768688270)))) (node (node (node (lf 40134926082057) (lf 32439284424723) (lf 68725987057693) (lf 3539327)) (node (lf 12282175639) (lf 103366643761306) (lf 1630361895557480490) (lf 119857371365406)) (node (lf 1318945) (lf 13490512009) (lf 3350935) (lf 12483166266)) (node (lf 15637749927) (lf 50033483997203) (lf 3211591) (lf 15637749927))) (node (node (lf 1171471) (lf 12416622771) (lf 12986944728738600452128) (lf 9664593936)) (node (lf 17044376608779) (lf 4228341807) (lf 62129454063665) (lf 1597603)) (node (lf 88521223381137) (lf 129207314800843) (lf 3359007) (lf 1597552)) (node (lf 129205167038635) (lf 14832804051) (lf 3490139) (lf 129205167038635))) (node (node (lf 113261375783055) (lf 101167352135830) (lf 1876195) (lf 10201374744)) (node (lf 120409073885339) (lf 811075) (lf 133605831098546) (lf 983075)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 3244331) (lf 128657491050586)) (node (lf 1433647) (lf 53332287332377) (lf 3211625) (lf 1433647))) (node (node (lf 15944596496403) (lf 12416622745) (lf 66528037642343) (lf 119857237147676)) (node (lf 18144022454295) (lf 56629748359175) (lf 1693419988130136120) (lf 119858981978166)) (node (lf 127005338443943) (lf 53331750412365) (lf 3309881) (lf 1876092)) (node (lf 62125695688749) (lf 120410684874907) (lf 3252619) (lf 62125695688749))))) (node (node (node (node (lf 9518817198302440800262) (lf 11216124826914660876304) (lf 120410617757850) (lf 3219847)) (node (lf 116560313417877) (lf 33539064422427) (lf 66528037642313) (lf 133051376877596)) (node (lf 86441664369572614550798350) (lf 15503794375) (lf 1711436585662906428) (lf 12214730806)) (node (lf 1035923583082487970) (lf 62127843434513) (lf 3522875) (lf 15436054630))) (node (node (lf 1006739467) (lf 133602945179827) (lf 121510666272924) (lf 95667175669776)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 1941613) (lf 10604118046)) (node (lf 18143888220177) (lf 1663051) (lf 3383707) (lf 13826023502)) (node (lf 32438747504683) (lf 16309199059) (lf 3359055) (lf 32438747504683))) (node (node (lf 43433863553039) (lf 16443187381) (lf 106993846205060452603936802) (lf 86871619387416)) (node (lf 50031738724379) (lf 11732412989545260630046) (lf 1990771) (lf 786467)) (node (lf 319523) (lf 5436448843) (lf 3277089) (lf 13825212494)) (node (lf 1417261) (lf 16443482325) (lf 3408225) (lf 1417261))) (node (node (lf 6493974569610265067656) (lf 66524279136309) (lf 1612345848116297798) (lf 10201530392)) (node (lf 33537051025429) (lf 11953940565911115726914) (lf 68727329415253) (lf 13087653934)) (node (lf 1482921) (lf 12322848423588720623686) (lf 3440943) (lf 15435874400)) (node (lf 11142112670088899674126) (lf 66526426767385) (lf 3244397) (lf 11142112670088899674126)))) (node (node (node (lf 4764852231) (lf 11879686289) (lf 68725987057755) (lf 3473789)) (node (lf 17044108140551) (lf 11584834534455803985946) (lf 128108407095464) (lf 10940039198)) (node (lf 88521357615247) (lf 7047028807) (lf 3162371) (lf 13087752250)) (node (lf 7046766631) (lf 114912858316945) (lf 3350935) (lf 16241279088))) (node (node (lf 2885902347) (lf 1089971177462849698) (lf 6510338079) (lf 13087408144)) (node (lf 119309428007063) (lf 12685107381) (lf 68727060930637) (lf 11678277678)) (node (lf 10625756950164750401552) (lf 50033081278475) (lf 3522833) (lf 1597536)) (node (lf 58827831894059) (lf 6241820755) (lf 3539279) (lf 58827831894059))) (node (node (lf 43432789794823) (lf 11437260579666835947542) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 50029859659787) (lf 1515681) (lf 1666395641519816754) (lf 15435874339)) (node (lf 1368227) (lf 7315628109) (lf 3309861) (lf 13825343566)) (node (lf 11879686315) (lf 14497235142) (lf 3514795) (lf 11879686315))) (node (node (lf 7674638256168252833928) (lf 66524279119897) (lf 127008828350631) (lf 10940022812)) (node (lf 103914386186389) (lf 1679561) (lf 68727329169461) (lf 128654538260526)) (node (lf 30239724216359) (lf 12322848423038629232654) (lf 3277107) (lf 1015904)) (node (lf 96218744414351) (lf 1794139) (lf 3457393) (lf 96218744414351)))) (node (node (node (lf 13745036271623) (lf 32439284441139) (lf 53332555767837) (lf 3441023)) (node (lf 30238650327047) (lf 102816351084699) (lf 1630362445917470794) (lf 10603749406)) (node (lf 87971601793166) (lf 14027399367) (lf 3260675) (lf 12483076154)) (node (lf 11879653543) (lf 114912656949392) (lf 3227973) (lf 1015928))) (node (node (lf 112710479126669) (lf 4094107701) (lf 53332555800609) (lf 9664503824)) (node (lf 7969822190145161576584) (lf 12684992669) (lf 130307430383788) (lf 12483584058)) (node (lf 88521357598865) (lf 99740291233316286277107722) (lf 3244315) (lf 15704342595)) (node (lf 90068884478223274941366282) (lf 7852499029) (lf 3359067) (lf 90068884478223274941366282))) (node (node (lf 113810124972175) (lf 101717107957911) (lf 860261) (lf 113259898847256)) (node (lf 85231410240267290920763402) (lf 581699) (lf 134156727894226) (lf 917539)) (node (lf 335907) (lf 14832771277) (lf 3309863) (lf 14630518874)) (node (lf 11879686285) (lf 14094483606) (lf 3342691) (lf 11879686285))) (node (node (lf 5570224147) (lf 12416639145) (lf 127558852591782) (lf 10469531676)) (node (lf 8117414157133615939724) (lf 1630279) (lf 66528306077785) (lf 102266795671606)) (node (lf 56628540137479) (lf 114363102445710) (lf 3522871) (lf 917605)) (node (lf 96768768655502) (lf 12765570287955624935450) (lf 3424627) (lf 96768768655502)))) (node (node (node (lf 92919001391241) (lf 63225878470707) (lf 105181121517887267174711324) (lf 83572547584016)) (node (lf 12282224791) (lf 102816283967642) (lf 129758144512202) (lf 10603986974)) (node (lf 53328528793629) (lf 14564335817) (lf 3449251) (lf 133053390143546)) (node (lf 15637815465) (lf 63228026183699) (lf 3162443) (lf 15637815465))) (node (node (lf 43431850270731) (lf 12685058227) (lf 12986944728738332016672) (lf 133050571571216)) (node (lf 32437673631771) (lf 4228341791) (lf 1657386792527921232) (lf 13825064995)) (node (lf 10805813401) (lf 981897982156300482) (lf 3408159) (lf 16241942642)) (node (lf 129205167055019) (lf 16443416787) (lf 3539291) (lf 129205167055019))) (node (node (lf 1187857) (lf 101167352037526) (lf 1908965) (lf 126454038577176)) (node (lf 120409073901723) (lf 1630403) (lf 2007157) (lf 1335416)) (node (lf 1384611) (lf 15906480269) (lf 3309867) (lf 14630649946)) (node (lf 26941189349391) (lf 66526426865689) (lf 3359083) (lf 26941189349391))) (node (node (lf 29139004497941) (lf 12416524441) (lf 62129454243913) (lf 10469769244)) (node (lf 18144022454287) (lf 56630151012359) (lf 1693419987324829752) (lf 12214599734)) (node (lf 127005875314855) (lf 62127843434573) (lf 3359035) (lf 128658296356966)) (node (lf 62125695688745) (lf 120960977617098) (lf 3375481) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1baa3ccc3ab079d 0xd9a3cdc6350402 0x119a3cec383085a 0x11a23cfc2d705ba) (w 0xbd23d0c147029a 0x184c29e47a3863e 0x1d9c23e876c8a7b 0x1e9e1f2865e8f4b)) (q (w 0x1e443b583e50cc5 0x1eae1c783748f53 0x1e9e3c287a70ecd 0x1c523d6c6030c01) (w 0x113423847af81a2 0xfae1f582f48f63 0x17222b1c6130ac5 0x10fc300c6010c06))) (q (q (w 0x1ed623e84f88f67 0x1ede3ad80d10e31 0x4243dcc53d0b89 0x186e30d850c8f77) (w 0x1efe2a187bd8a46 0x184428647c18212 0x1f162ff87c38a4e 0x17123e3c6130bfd)) (q (w 0x184c30847c98c26 0x10fc3e5c50d0b8a 0x15fe309857e8f9b 0x1f3e3c0838d0c71) (w 0x1f46353838d0c45 0x5742cc85c30a9d 0x1f1427e47d385ce 0x1f5e29085da8fab)))) (q (q (q (w 0x1f1c2b847d988da 0x1f6e19e83fe8f8f 0x1e8a3eec19d091d 0x1f861bb87df86a2) (w 0x18443f1c6130bd5 0xe3c1c882f48fcb 0xe462928544871f 0x12cc2cb85fd0bcd)) (q (w 0x5d40f244b385ce 0x165e2b185ea8a8b 0x179e2b485f10a81 0xde23f3c0d1020d) (w 0x6bc0f347e18fc2 0x1fae0a980088fd3 0x135a3f6c09f0235 0x1fbe1d383d3078a))) (q (q (w 0x1412123c24709e9 0x13023f8c4ed0546 0x4623f9c1ff0912 0x15a40f447f5859e) (w 0x150608485410a42 0x1fde305860d0b8d 0x4623fcc09b0229 0x16c08b47fb8136)) (q (w 0x1be435980088ffb 0x1b8c3a180088d67 0x20062e785cc8fff 0x1fe22d5c5f10b55) (w 0x173c2d648038272 0x201628f85728b5b 0x17142dbc6130b6d 0x20263068580900f))))) (q (q (q (q (w 0x1ade38786b70011 0x1b1639586c50011 0x1822098c1310ff1 0x1cbc004480b8b6e) (w 0xc241b8480d8d92 0x185e30b850c901f 0x15a21f5c3e907d5 0x1b3400448118a42)) (q (w 0xb8417183fe8d9b 0x20563e382509027 0x186240bc2150519 0x15a628685690be2) (w 0x14942b5481983d2 0x206e306860a8ad7 0xb9a291c5230a85 0x1b8c0b545438b26))) (q (q (w 0x14742a846e38efa 0x1a3c004451d82ba 0x1f2c21e45518d32 0x203421586c48efb) (w 0x7a42b185c4903b 0x53c0a982608ac7 0x208606f86c4903f 0x208e16f82e307ad)) (q (w 0x1714412c6130b4d 0x20a630685b8904f 0x21a415c30506ed 0xb9423c40ef81de) (w 0x11f4235482d85be 0x1abc3738008905f 0x208c40f80088d5f 0x1c9c3608008903f)))) (q (q (q (w 0x20c622286a48d83 0x21a419c4450ed1 0x10bc34740878482 0x118c26b468f8d92) (w 0xb142a046c988ba 0x61e0a781868a83 0x20d615782250531 0x1d5a2f7c5210bdd)) (q (w 0x20de33f876f0826 0xa3a309c6130bbd 0x101a41cc2a7035e 0x17da41dc3270732) (w 0x1f8c2ef45f78c06 0xb7c17183d0907b 0x1bf40ba875a907f 0x210e30084409083))) (q (q (w 0x126a422c5ff09fd 0xdda41ec4c3107a 0x91414d484786f6 0x18142874849847a) (w 0x57400385491097 0x6c60d481b1109b 0x1aa227ec3e509f9 0x18342fa484f89c2)) (q (w 0x21460d781ea8beb 0x1aaa429c2a10a09 0x143c003484f909e 0x177c24c450f8a22) (w 0x206c2f645118a4e 0x17b627084d08bbf 0x1bca0c2c14f0309 0xf4242ac721035e)))))) (q (q (q (q (q (w 0x9b432343d185ee 0x21660ba81ea90af 0x13f2292c5250b0d 0xf9442184fd84da) (w 0x210e044811a8b0f 0x114242dc17508d9 0x1822228c15508ba 0x217e146885d8afe)) (q (w 0x141a430c41d0a05 0x4e432d485f90be 0xde2431c76d04da 0x180427f4865867a) (w 0x80426244418882 0x11f427f4601871a 0x169e3f185a690cf 0x13123f1c1bf03e9))) (q (q (w 0x142c42c4869871a 0x2034217869890b3 0x178a347c68f0012 0x65c0fa45e38be2) (w 0x21ae10f828c8be3 0x1b022f0c60d0bc1 0xa2a436c80d085a 0x165c0f3486f8a4a)) (q (w 0xb8417184068b2f 0x164c30285b090e3 0xe3423e84408b63 0x167e302859e8883) (w 0x22439c4e10ea9 0x16c35748758e82 0x21e6254850890ef 0x130a43dc3ab080d)))) (q (q (q (w 0x180c2ec487d8952 0x180e18483788bb3 0xdd243fc3c305e9 0xc641e9488180b6) (w 0x22161a984009107 0x79423484930981 0x160430685a88927 0x159c2ed84928b53)) (q (w 0x149c28f85210bd6 0x9442b885730aea 0x5d4285826d08fa 0x16c1bc44938402) (w 0x195432580088a3f 0x1c42585928a43 0x6c00b852785ce 0x29c054808100fa))) (q (q (w 0x874426401b824e 0x57c0044567842e 0x113e22e844e82bf 0x109621282f3084d) (w 0x17ca213c38d087d 0xeac1e945718b9e 0x15d61e384d68ae7 0xf5a2c9c33d06e1)) (q (w 0x1ee421d45db9106 0x192e44284068be7 0x1142425c22b09b9 0x183429f488388de) (w 0x221627087d48a7f 0x1852443c7cb0875 0x14341f988899052 0x2236215840f1117))))) (q (q (q (q (w 0x223e194832f0a4d 0x10e2448c34107fd 0x224e1c1836b104e 0x9244ac4a9092d) (w 0xafc0824897863a 0x14fc2dc489981a2 0x14fe06883f71132 0x16e619680c107ed)) (q (w 0x11f41f287b309fd 0x96012806e8f67 0xfda44dc30907ad 0x17c40fc489d881e) (w 0xfd4403843a8be3 0x146c2c785a4913f 0x462450c007066a 0x15c42e64137826e))) (q (q (w 0x11fc1c584be8ae3 0x228e06d81168b9b 0x229621f882706cd 0x10fa453c383097d) (w 0x1efc44c48a98702 0x22b630a850c9157 0x221a457c41d110d 0x183430a48b1881e)) (q (w 0x1856286860b8c16 0x166c17348b38a06 0x22d630485048b37 0x16f245bc2c30dc9) (w 0x186428647bd8f7a 0x18443e484388c33 0xa44292861c8c23 0x16442bb47c98a1a)))) (q (q (q (w 0x1434127861d0aef 0x141245dc26d1173 0xa32305c50d0c16 0x15c421c48bd854e) (w 0x169c25f48bf897e 0x94a3cec3830f3a 0xc2c1e748c18aee 0x137412184f49187)) (q (w 0xf641e748c589ae 0x1f163e287b4918f 0x2312464c18704b5 0x201c21e48cb889a) (w 0x1f963f2850c919b 0x96a467c47d08cd 0x1f7423c48d184ee 0x183445647dd88e2))) (q (q (w 0x183614785818b02 0xfda148c0d10521 0x2741f648d381a2 0xb9a46ac3cf07ae) (w 0xcec1ff45998b32 0x27413c825c91af 0x184428648d98456 0xdac413843c8c23)) (q (w 0x16c417348db808a 0x16f62e785bc8b63 0x127a46ec057072d 0x160414648df867e) (w 0x1a4645b86908b03 0x2226286888907e9 0x11a245bc309079d 0x11408348e182da))))))) (q (q (q (q (q (q (w 0x239617b836c91c7 0x220a228c2e508a1 0x554227488385be 0x8c60a98230889f) (w 0x114a0c1c14f0305 0x54c117445382aa 0x7060a881c0845f 0xcfa0e1c1510385)) (q (w 0x53c0c4433f85c2 0xc2e16f830a8313 0x91a0a9c1530459 0x118c27a422d88c6) (w 0x7160a881c4848f 0xd021a1c2e10685 0xb843ef434185c2 0x123e22f848e88c7))) (q (q (w 0x6da230c461096d 0x116c27941b78292 0xc0e16b8302896f 0xcd219bc2d9066d) (w 0xb64199433585b2 0x123622b848c8667 0x88a278c45b09e1 0xb6c1d042238296)) (q (w 0xe8e16d83a28743 0x5ea0dac1490369 0x51c0bc417b828e 0xc0616b830082f3) (w 0x111a224c14d0891 0x5342254447829a 0x13ce21988988897 0x21d227ac42b1139)))) (q (q (q (w 0x54400446df8dbe 0x1f7e16c88a082a3 0x223a0d8c1490361 0x10b4452487585b2) (w 0x226621588b0911f 0x1a44ec42b113d 0x146c00345198a32 0x144e28980068a37)) (q (w 0x1a28ac515000d 0x14a400a40078a2e 0x145e2a4815c802b 0x572294c54b02b9) (w 0x153c0ae45498a9a 0xb1e2c682c682bb 0x1432173c59505cd 0x173c29c450d8c3a))) (q (q (w 0x562e780148a73 0x14d2297c5910a5d 0x164429d45358b22 0x152e30285d28a77) (w 0x156a2a6c6050aa5 0x181c2d0454f8c0a 0x144e30385128aa7 0x1452173c60705cd)) (q (w 0x17f429445158bfa 0x1e2f480068a53 0x14622a4c5e90a91 0x170c2cc45198b86) (w 0x15662c785588ab7 0x146a2b0c58f0ac1 0x53c004451b8b1e 0x58e0b18008829f))))) (q (q (q (q (w 0x220aac1550011 0x5840044145828a 0x163635d800882c3 0x222c7c6cb0011) (w 0x1b6c00445918da2 0x166636c80088b2b 0x222d0c66f0011 0x189400445c38daa)) (q (w 0x5ae35e816a8013 0x111a224c2dd0891 0xb74225444785ba 0x112622a84488897) (w 0x112a223c455088d 0x1ccc366444b88aa 0x113e172844e8b9f 0x552229c45d08a5))) (q (q (w 0x1ae40a2415585ca 0xb5616a858c828b 0x5aa2c6c7310b1d 0x1cd42c8416b8e66) (w 0x164639f85948b1f 0x16822cac73d0b31 0x1ce42e145998cf2 0x2631780088b43)) (q (w 0x224a15ec2bd1071 0x10cc29f45c3885a 0x174e06388bc8a7f 0x1f4a2f4c3110fa5) (w 0x70a2fec483090a 0x74614f829b03a2 0x15d2302c7e50985 0xefc26e4575877a)))) (q (q (q (w 0x104c2dc43bf89b2 0x18761cc84da8c0f 0x1002302c4a90c09 0x412312c0b90732) (w 0xd9a337c61b0a46 0x118233cc4bf0b4e 0x127c25286bb83aa 0x1b2e04483d48d7b)) (q (w 0x1f4a305c4a90c15 0x12fa366c4b1095e 0x12a425f46d18fca 0x1af619e86bc8dab) (w 0xc0a36cc39907a5 0x16c41d143038b3a 0x16c6196888a8747 0xf4a308c3830c21))) (q (q (w 0x12a428146db8136 0xbdc1cc83ce8e67 0x2e41cc83f48e7f 0x20e6226849e8fcb) (w 0x12da445c30707a9 0x135a25bc4ff0472 0x13e2449c3c5074e 0x36c20144b7896e)) (q (w 0x22863fb843a913f 0x2d2399c4e10e65 0xc6c23948a5810e 0xd4c46f431b88f2) (w 0xf5a1a9c44d1072 0x8fc11748b18112 0x118245ec29f053a 0x237e252849f037a)))))) (q (q (q (q (q (w 0xdfc473c4af097d 0x1b6604486d886ff 0x10f2474c22b04b5 0xd6c35d48eb883a) (w 0x142235dc49f094a 0xf408b47f78fee 0x23be0c1847291db 0x98412f823d0461)) (q (w 0xf5401e88e491e3 0x118a479c11b11cb 0x12d40e044638776 0x1e8a25ac49f094a) (w 0xa623d1c3c306ae 0x153c0da48f5845e 0x17dc266454f8a2e 0x11ec23848f78c2e))) (q (q (w 0x23ee00f80b691f3 0x22fe1c184a9117d 0x1b5247ec35705e9 0x40c1fa48ff8706) (w 0x15c09981169203 0x241618484709207 0x1f6a483c057022d 0x7540e049098776)) (q (w 0x150c2cf83349217 0xe34095843c8b3f 0x243e2b884c2921b 0x13a62748219099d) (w 0x141a484c3c31211 0xc8c3ee491189c2 0x244e173859c8fbb 0x1216242817108d1)))) (q (q (q (w 0x13c248ac32706e9 0x8ec1da855b0bf2 0x1eaa1dac5090a06 0x8fc0a943398672) (w 0x17e62ad85f88f57 0x245e25f8571087d 0x11c225ac4b50d79 0x5c05247dd8fba)) (q (w 0x246e2b884c49233 0x131248ec38d084e 0x1fac14d491f88fa 0x10743fb843a9243) (w 0xe3448784268fef 0x248e02b8118921f 0x2496191819f091d 0x249e27684eb0d99))) (q (q (w 0x24a6244827109fd 0x193a495c0c707e9 0x24b638483e50136 0x7da497c44d0949) (w 0xa9c2844931841a 0x24d60d281f49267 0x146a49bc3fd06f1 0x146249cc0c9019a)) (q (w 0x101a49dc0cb019e 0x37414e493d81be 0x2506208889c927f 0x224a47cc44311f1) (w 0x6240fc4943889a 0xd441a149458be2 0x10ec40383f286a3 0x25261148298928f))))) (q (q (q (q (w 0x12942508355067d 0x12de2fc84b6867f 0x1bc0d183250049 0x1be27b8502804b) (w 0x41a0bec17d03e5 0x19aa060c0c10866 0x205443341a38256 0xd5e1ab8396864b)) (q (w 0x165a294c5290b45 0x1dba2cbc87d035e 0x1e6c3b545f9912a 0x100c1de88fc8f37) (w 0x54a18bc317080e 0x205626e84d70486 0xf521a8c35106ed 0x1412231c37708c6))) (q (q (w 0xc641854867895a 0x137247ec3d707a6 0x90c26e494b8756 0x1372121c3ab09ae) (w 0x54e1d5824302a6 0x110226bc38d0e9d 0x27c40f444187ca 0x5440a781f8929b)) (q (w 0xb7c170851e929f 0x254402d894e92a3 0x2556347886d12a7 0x11c423c819d0305) (w 0x9b41f2832492af 0xc96285875f0ec2 0x127a4acc4430939 0x93a485c4a51216)))) (q (q (q (w 0x138413684fd0f8e 0x256e28587ff0dbe 0x256c4aec21f0d6d 0x1acc04484c7117a) (w 0x25860a9859092bf 0x257c14f896382aa 0x1a3c40e880d0226 0x44c43887eb02a2)) (q (w 0x1a3a4afc68f103a 0xc2423c4965813e 0x257e4b2895e92cf 0x257c4b2c09b0a41) (w 0x107442f495f8d1e 0x1b7c270821f054e 0x36c4b186b70b32 0x200c3ff80b901be))) (q (q (w 0x203440e850b0d66 0x257c290881f0d1e 0x84c14082d290bf 0x207c06f80db0572) (w 0x57c0b08163022a 0x257c42f80a11046 0x2554347886d00ae 0x1a3c08c8281903a)) (q (w 0x257e17b846c90bf 0xc5e1bc831706e9 0x54c2c8821f12b5 0x1acc08b80df0d6e) (w 0xa9c3ff495b82aa 0x1484044895a92d3 0xde24adc09f0136 0xbd24b5c2df05c2)))))))) (q (q (q (q (q (q (q (w 0x256c42f496d860e 0xa04406881d0d1e 0x217e18489568503 0x256e2d0833d0949) (w 0x160c3eb846d088a 0x5542858969051a 0xf5a2c1c175043e 0x160c2c74937926e)) (q (w 0x164449b82f70612 0x54440f86b302a6 0x1abc2cc81550d6e 0x208c05c80df01b6) (w 0x160e118825c82a7 0x23c40c381670332 0x4340a9881c8333 0x43634789550502))) (q (q (w 0xc920a9c26d0881 0x2554374865902ea 0x26c044880d0856 0xc96347810d0236) (w 0x110616b89130601 0xde41ba830506ad 0x124c00443058806 0xcf435785210b42)) (q (w 0xa044aa813b060a 0x43408d809b0112 0x1acc36f83250d1e 0x46e347810d0fda) (w 0x792182c5f509a1 0x87c12643258ad6 0x117c482877286af 0x5544ab445d88ba)))) (q (q (q (w 0x1fb42c7845f8612 0x434347811b12aa 0x180c231889a821b 0xf2c3f0411b8612) (w 0x115442643bb8776 0xc2423b43cb85ba 0x436086859488c7 0x21b2249c175088d)) (q (w 0x20ec269410d821a 0x15942f085f5093a 0x100a2b2c44510b2 0x6bc2b246e98d76) (w 0x1dce27084fa8acb 0x258c4ad821f0ac9 0x217c14f858f0d6e 0x5540a888770d66))) (q (q (w 0xf44aa881f0fd6 0xa040888823021e 0x2074347810d10da 0x85c151828a821b) (w 0x1f4074410f8576 0x111426741118186 0x12841aa84a48503 0x11c028862286ab)) (q (w 0x1a6c02186308acb 0xe0c48b45658aca 0xb1416086928d1f 0x1fb602887c08fc3) (w 0x1c4434d80bf0cf5 0x20ee20e843a903b 0x143242cc38306d5 0x23341fb486d90de))))) (q (q (q (q (w 0x157a437c50b0822 0x1ada0dac1b50a32 0x7ca466c6b30576 0x5ac0a888f1829e) (w 0x245e14a81f49227 0x24de0a887eb0531 0x8ba348c7e10d21 0xb8c1768299118a)) (q (w 0x55448989370372 0xb0446686af0b9e 0xb0c35947e18d66 0xb3416487e0919b) (w 0x1f8613c827d04fe 0xcb443e85a706d5 0x8b22d3c50b070e 0x21ba4aac4d9077e))) (q (q (w 0xa624adc32d070a 0x135a11ec23d048a 0x10443454245870a 0x256c41044d7881e) (w 0x168436085990d6e 0x1c724b4c0b90012 0xf94322496f8706 0xf9432c49718d12)) (q (w 0xf9439049738ec2 0x4b41c687b292eb 0xaec4a686b292ef 0x25e6049801a8577) (w 0x25ee28e85d70891 0x1ada4bec32d06cd 0xfb41e7497f8576 0xba417182df05da)))) (q (q (q (w 0x8340fa898182a2 0x224c1c7e10012 0x260e4c1898580aa 0xd06203864b0681) (w 0x261e06f887102a1 0x7d24c4c7e11301 0x20324c5c989059a 0x1664093833f12d2)) (q (w 0x17c14180df01b2 0x14840aa89891306 0x25fc4c5805b0fc2 0xb8c17688c480bf) (w 0x212414f87eb045e 0x5542e7894d00be 0xa7202fc97f1312 0xb04359484981be))) (q (q (w 0x1bfa4c1c6af12ff 0x1d8a375c6eb0582 0x135e26b867d083a 0x18fa4c4c8730ea1) (w 0x260a4c5c64309c2 0x1bc24c6c05f129a 0x1c0a378c7070582 0xb04314498f888a)) (q (w 0x7c03646278c4e 0x2336466855080db 0x254409588df12d1 0x253c40682e105d6) (w 0x554141820d0012 0x245c1694969822e 0x245e4c1811712d2 0xa7a4b4c7e10b32)))))) (q (q (q (q (q (w 0xa74157816b0fd6 0x2646104820b03da 0xcfc095895b0b41 0x5541698295101a) (w 0x1ffa4c9c0b90d82 0x165419f85a10b4e 0x20844c981fb03da 0x55436087f901be)) (q (w 0xf43f089850b32 0x14844b4898300b6 0xacc16941ed919a 0x7b44c180d91322) (w 0x15423f0c5210fc2 0x1f8446647f98586 0x233406c81168fc3 0xb4a0f6c1ed0fc2))) (q (q (w 0x45c4c687e19322 0x25a64c180d90566 0x5f420e81530e69 0x165436f880d02be) (w 0xac415789130ffe 0x17c4c089910fc2 0x26143598599024e 0x25a40f680a11306)) (q (w 0x21dc4a74153822e 0x554252833f05c2 0x18720bec1dd037e 0x5f42d0433f89be) (w 0x5f60a980df1306 0x187619683871079 0x260c089805f122d 0x17e0a989690b32)))) (q (q (q (w 0x1b04093895b1019 0x1b1405c805b130a 0x1fd448b405b81be 0x5f42cc805f00b6) (w 0x7b44c1896902a6 0x17e26b883680b7 0x2332093c4a90d49 0xd2c2f4405b80b6)) (q (w 0x12fc0e68191046e 0x54e26085050a06 0x13020bec3830879 0x17dc26941ed88fa) (w 0x1f8619683f68bd3 0x123a368c4a90da1 0x20de0d087f58646 0x1a7241ec1af0931))) (q (q (w 0xc643d84877881e 0xefc12343238646 0x1fac12d424789b2 0x11143ec8618877f) (w 0xc86190848e8f63 0x12fa3ecc3e50c8d 0x14a419a49178bd6 0x256e118825a8a53)) (q (w 0x191c35483e50d3d 0x19ac1c688ea92d3 0x4740a1813f0c46 0x260604e825e91d7) (w 0x100402f4197832e 0xc7401149858812 0x1bea05bc3d5016e 0x114a18ec7070706))))) (q (q (q (q (w 0xb8c0a7445385ca 0x264e02c86ae9323 0x234a4cac0570aa1 0x10c42dc48d38866) (w 0x238e21a88e28b73 0x1f9a303c4310c0d 0x10b434747e78866 0xf2e0a683ca8d1f)) (q (w 0x2312448c8131121 0xb6c1d148c58d92 0x167e16c859e8747 0xeea0dac1490369) (w 0x10b445f43bb85c6 0x1b3622c86cc917f 0x17f2493c459124d 0x5ac3f545fd88ae))) (q (q (w 0x1f9e15f87e6932f 0x5f242cc42d10b1 0x10b4308417d885a 0x16c621885b08c23) (w 0x14a475c13911d5 0x1a2a4ccc5150a5a 0x11a24cdc76f023e 0xcf418b499d888a)) (q (w 0x1fde28587f6862f 0x267e3aa83850c85 0x268631083850cf5 0x268e13b82751225) (w 0xc6e239831b091d 0x1e5a15fc2bf0aa1 0x3b24d2c78708fa 0x1282030c0ab00c2)))) (q (q (q (w 0x10403140ed8382 0x18d41c38746934f 0x12841aa84609353 0x1e0c23e87949357) (w 0x26b60b5894e8f07 0x243a4d7c2090416 0x27c41149b18952 0xaee15d82be9367)) (q (w 0x20d215fc32d0939 0x1f4a41ac1690386 0x27412e427184e2 0x8ae1158954936b) (w 0x26de123817f089d 0x1ffc4dcc4e10b21 0x8944cb49bb8dbe 0x1e4c270878e937b))) (q (q (w 0x153e0e5854e937f 0x13ea4e0c4e10e11 0xb4447849c388fa 0xb46168805a938b) (w 0xb9417082eb11bd 0x271e165805a91bf 0x2ee05e80bb0a35 0x21f205ec50b1219)) (q (w 0x143a285c8790bbe 0xc6443f439f873e 0x177e1e983d71046 0x21fe4d581d90941) (w 0x2442486c2010c45 0xcfc28346158c2a 0x16f4304833f87ea 0x18524e4c61b0f86))))))) (q (q (q (q (q (q (w 0x13b40ae4615821a 0x273610f824e9397 0x1bea4e7c155048d 0x19f24e8c74b02ea) (w 0x274e08387e7017e 0x27563a3832d0ead 0x275e15d82c10ded 0xf3e17182df079d)) (q (w 0x27660b681a503e5 0x276e37b81af0e09 0x1c5432883e5110d 0x4ac00449dd821a) (w 0x4a430f49df8b32 0xaec1ab412b8256 0x31c068866a86af 0x484091863493c3))) (q (q (w 0x278e1f284388243 0x14324f2c3270935 0x177c2004325864a 0x1eea4f3c3ab0c96) (w 0x18624f4c17d00a2 0xaec2c049eb8576 0xd7e1af84608b03 0x116c0c6823902b9)) (q (w 0x1506028854088c3 0x20f24f6c2c50aa1 0x9540f9483d8952 0xbb446249ef8532) (w 0xc6a4f8c2e505c6 0x10542ad49f382da 0x239e1c488e68ab7 0x7d41ba81a513c9)))) (q (q (q (w 0x10542cd49e580b2 0x264447449f58832 0x22a2115c22b1096 0x10642ad48a987c2) (w 0x27de2ea84488ab7 0x27e627084ed12f5 0x7940f3800d02f5 0x46008817882f7)) (q (w 0x2792037c06f0871 0x99c28e41e5841a 0x36448149e584d6 0x245601e89149207) (w 0x12ca4fdc055022d 0x14442ff44b3869e 0x27f615082d28a23 0x10f24ffc5e30931))) (q (q (w 0x146c4fa4a01881e 0x28163f8815c9407 0x143a503c1290fed 0x27fc4f54a09819a) (w 0x12541fb4a0b8952 0x20a419f44958a12 0xf449a433f9036 0x28061c68a00926b)) (q (w 0x149a506c0970a1d 0xee4038800b0622 0x10f4283834d004e 0x3a408381050876) (w 0x148c400860901d6 0xa342c2857f0a72 0xaec15380bf083a 0x10444954027885e))))) (q (q (q (q (w 0x3a615d886a80e3 0x1df2075c7bf11c5 0x21321a6c2bb0822 0xee604a809704d6) (w 0x10be135816f0499 0x14e60f5810304a5 0x145c2bfc0c91411 0x14e4152817302de)) (q (w 0x15ac3e4828b021e 0xaec28685250aee 0x161604a8a0c821f 0x21b23dfc3e10871) (w 0x133a426c2bb035e 0x17540ae844709ca 0x134024851889cb 0x103c068833e90d7))) (q (q (w 0xcfe15d80d1102e 0x128a40bc32d11a5 0xefa0ecc1cf03b2 0x111450543bf8302) (w 0x21b602887e68947 0x97a471c2bb0f85 0x7ac084816d0112 0x1a1c270868a9413)) (q (w 0x1e5c20787608d0f 0x28363dd843e8d17 0x179e08485e703d5 0x5b40f081f70d5d) (w 0xdca0f0c1fb007a 0xe343c94a0f85ee 0x284e20785069423 0x91431883830c79)))) (q (q (q (w 0x103c1c28744848b 0x54250ac43b087e 0x5d440c4a1782d6 0x28660a7825a9033) (w 0x15c60be8571114d 0x246e1c1891b02f9 0x286e321840f0c65 0x166a43bc8770d55)) (q (w 0x1cda20bc41b082e 0x106e16d87290b62 0x256a50ec2150b01 0x115c27c4a1f82fe) (w 0xb7c2384a2188b6 0xd1c1fb4a2385ca 0x1034456877d1052 0x289e06886f6944b))) (q (q (w 0x1e2a514c7eb1431 0x9ec47d485590aa 0x266298809884f7 0x1602298c1a50649) (w 0x14dc06b48fb843e 0x14de03c80d78a2a 0x1d3a3dfc3810f7d 0x1f4a515c74d0952)) (q (w 0x1f4e36b87770e76 0x28b63c6840f0eb9 0x28be06980d50a31 0x1012518c4f50559) (w 0x279445c44058812 0x6bc1484a33842a 0x16e620885b88523 0x28d6067833107f1)))))) (q (q (q (q (q (w 0x267251bc1cf142d 0x47c4e94a3982ea 0x1d1434e867d00a2 0x494310467d8e26) (w 0x24343534a3b823e 0x306060867c921b 0x1e224cdc99b0d55 0x1aaa51ec71d035e)) (q (w 0x26d251fc7230fce 0x84a452c09d114a 0x188a520c16702d2 0x1a520d1ca3b0346) (w 0x1aba51dc71100a2 0x1a4409c805b13ae 0x290e50b89aa93af 0x274c060c0c10ce9))) (q (q (w 0x2916170815e93a7 0x1964328886d0c8d 0xf943a94a478cae 0x27b44e94a498cae) (w 0x18ac436863293a7 0x1c74436875e9497 0x1d840688720949b 0x291c4368974949f)) (q (w 0x187a436c9731492 0x29241c2864107ca 0x18824bac43b087a 0x4ae0958645025a) (w 0x75649781d51071 0x20e633483e50f2d 0x30634a8a3b0181 0x1d52497c41d0d11)))) (q (q (q (w 0x267a523c67b083a 0x294621f843b081e 0x294e3c9841d0d09 0x29564ba840f1071) (w 0x2942497c92f0f2d 0x24ec4e54a5194aa 0x23c35a870d0e42 0x116c08481070fce)) (q (w 0x29241c187a88e1b 0x191a49dc43b087a 0x187a4e5c125025a 0x272e4e586230246) (w 0x29563a280470c65 0x18cc52a820103d1 0x28ac3aa4a558ebe 0x95612a831a94af))) (q (q (w 0x1d2a52cc8850b21 0x1d4c318874f12ee 0xf2404246318cae 0x13ca042c0f301ee) (w 0x280a079c40f0be6 0xe2c024804d0192 0x1d243a787c10cde 0xb4a1e4c7250d7e)) (q (w 0x5ea2f9c141041e 0x12e427c417b834e 0x12e630b87ad1166 0x3ce38880f30e89) (w 0x27b42b282451419 0x1d7c10089b0941b 0x26c62078a1b145a 0x11421dbc3b7096d))))) (q (q (q (q (w 0x252a25bc167143e 0xc6c46587ef04b2 0x1fbe1d586c9089a 0x102408287b91275) (w 0x1ee620383ff0172 0x27c43f589f11431 0xbc41e288c29197 0x224e44983ec878b)) (q (w 0x23f21e2c3c50459 0xf161e284db04ae 0x2242516c3ab13e2 0x8b611682f3078e) (w 0x28b21e3c3830f99 0x95c40f47ef8fde 0xeac3f7822d09b6 0x1fac468422d9196))) (q (q (w 0x29143dc47ef82fe 0x27c43f788fd0112 0x2844f6822d0756 0x8042cb422d8246) (w 0x23222cbc043071a 0x55435d47b98fd6 0x1fbe1d5833d0fb6 0xc2445b81550fb9)) (q (w 0x113c3f5894a945b 0x1b243f789f1145a 0x19f2116c22d0756 0x17441c880c109e6) (w 0x13ce20789e88183 0x1b8c35b840f0a7d 0x30449d453f8d8a 0x2932060c9ed00be)))) (q (q (q (w 0xe440f48a4b0402 0x18c421f85d10ad6 0x18c64f68565048a 0x16dc4e989010cf9) (w 0x24ec2e885c50722 0x19f64f6805f0182 0x1b042d0832d0a7d 0x25cc50a46c98d8a)) (q (w 0x25d45288a1b0ec6 0x3441f2889c8fdf 0x1b8c35b86df081e 0x1d8a44ec1230d8a) (w 0x265c4e74901947e 0xc6a4bac2751297 0x27c422689d3829e 0x15943dd87ee93d3))) (q (q (w 0x292407947bb93da 0xad436440f38eaa 0x15040fd82d3056e 0x5b43dd814101e6) (w 0x3ce12e825b0112 0x27a407984d513a5 0x8b41cc867d13e2 0x9212dc0a10246)) (q (w 0x1eec23b80350642 0x53c1308089079a 0x135412a402593e2 0xb3c166889d004a) (w 0xe6433e825b04ea 0x96091822d0142 0x22422680f30181 0x17ca079c25d09ba))))))))) (q (q (q (q (q (q (q (q (w 0x11bc1eb4255856e 0x9543dd425b84be 0xc1c44940c18182 0x2241eb83d304b6) (w 0x3cc11389970182 0x96e4f8816081e7 0x28401280f312ea 0x1f12012c123045a)) (q (w 0x1c64390871d0e1a 0x7a431880d10322 0x21b4083890114aa 0x97c2b5839102da) (w 0x15943f780890ba2 0x227412a81c70182 0x48c05089ed0cfa 0x265c04480c081e7))) (q (q (w 0x89c079839911fa 0x8b405081dd1192 0x2272060c0250246 0x9d4116839904b6) (w 0x9406083c50182 0xf3423c402593e2 0x27c40af40c189aa 0x26c45084025804a)) (q (w 0x3ce21f843b1436 0x71e39180d10ec5 0x25cc3d48a010c81 0x8b6050883907ca) (w 0x30423b87f5116d 0x3061848a1904b2 0x940ee89f10f72 0x13543ee83d484b3)))) (q (q (q (w 0x119444d830908ba 0x97412f818704b7 0x9601281dd04b2 0x273a079c22d01e5) (w 0x8b640f827504ae 0x964f8815f004a 0x234212bc2f307d9 0x8aa12cc167136e)) (q (w 0x96012822b82aa 0x1b1436084f30b29 0x296436f42618ffe 0xb3e36f83e50dc6) (w 0x10c38e87e70ebd 0x10ec21f8a1b071a 0x1e4c442878e878b 0x10fc1c18a4688df))) (q (q (w 0x22143aa44778876 0x165c3c844d58ea2 0x1c843cb86410f16 0x1c8c0d7878c89e7) (w 0x17ce3f6874e8a83 0xe0c38883c90ea9 0x58429f43c98be6 0x164c19382e102c6)) (q (w 0xdec1e48309101e 0x1f0a29fc43b087e 0x14fa318c5c513da 0x27b436f863107ca) (w 0xc841bb453f8246 0x1443a98309120a 0x77442a85e7007a 0x10ec1e4843e8643))))) (q (q (q (q (w 0x22da1e4c9ed0c62 0xc2422e87dd1322 0xf2222ec31b08ca 0x5b4190845d07ca) (w 0x27b429f84530636 0x12d2190c0890246 0x226436244b5867a 0xf941e484b50ffe)) (q (w 0x114409189ed0dbe 0x128c3c8453f83ba 0x1e543c2878b10aa 0xd0a251c7210f2e) (w 0x3cc0a08069006e 0xf3444b89850802 0x2e4400837706ea 0x186c1bd8409007a))) (q (q (w 0x1f3444387c10cde 0x14fc25183e50792 0x2840ee80890642 0xde4f680250246) (w 0x105428783810a85 0x1cec36b87770e9e 0x1d52034c34b0f26 0x1d2435f87251406)) (q (w 0x1a603483830716 0x41a01bc037103d 0x1d4a079c1eb005e 0x3ca190c791078e) (w 0x186c28685230ad6 0x98c44240f38092 0x33412f87230e3e 0x124079810702da)))) (q (q (q (w 0x22c047852300d2 0xf2430d87cd110e 0x1a609189ed0642 0xf22045c167143d) (w 0x1a609180690112 0xf41bb82df02bd 0x48c4f680890212 0xdec2918199006e)) (q (w 0x27b403487cd0c36 0xdc13b808b0246 0x26aa034c1dd004a 0xf94251808f8382) (w 0x9dc25b808b00d2 0x940ee803702ca 0x1a63f68752806f 0x1d4a079c7ed09a9))) (q (q (w 0x1fb4360432189aa 0x1b021a1c08913da 0x1e421a5c595078e 0xd0c40f43c988de) (w 0x55422e43438246 0x21c413043438686 0x19ba130c0890fd6 0x98604482610172)) (q (w 0x984464826301e5 0x48c4f6808900d2 0x1a60ee8343004a 0x774079c18704bd) (w 0xc841e383c884c3 0x27b4034826104c6 0x1a61a180250246 0x1f3c31e898b0f69)))))) (q (q (q (q (q (w 0xb7c0a842618c82 0xf405c8377053a 0x1f343e0866f06f6 0x3cc190c2b10112) (w 0x207a20ac8c9137a 0x98c13a82cf0642 0x7741a18069082a 0xdc012812313da)) (q (w 0xacc0a082d280d3 0x17cc3e58476859f 0x27b45068211059e 0x5fc416815e8643) (w 0xc84044881e8687 0x48c01b806904ee 0x84416789848643 0x10c1bb8261079a))) (q (q (w 0xdec2ff80b9007a 0x221c3e1866f0f82 0x207c13b80890f9a 0x27b403483430642) (w 0x9601b80250246 0x1b7a01bc30907a9 0x96012806987ca 0x2112167c16b029d)) (q (w 0x3443a243218f86 0x42408280511476 0x11f4190410593da 0x1f0c28089168687) (w 0xe0c23e87c50c22 0x960128550882b 0x306060825b04b9 0x186c40084b90871)))) (q (q (q (w 0xe241c583b684b7 0x1f3444387c50bfe 0x26021dbc47d0f86 0x8042b1447782fe) (w 0x1a12251c043084e 0x1cec36b8777004e 0x5b425187930e3a 0x27412e825f042a)) (q (w 0xc9422189f2804f 0xb4a12ec1af1416 0x8fc4da42b98572 0x86c25484e48947) (w 0x15f4139815b0fe2 0x13e424384890ab6 0x96c2ff86090bea 0x138444287c3115a))) (q (q (w 0x19a433186650cce 0x197432486530ca2 0x9142c983c482b7 0x1f342e2852306f6) (w 0x21fc44187c30c36 0x84c52081cf12b6 0x22433741cf83ba 0x3d403280b90162)) (q (w 0xb3c4ad406581f2 0x221c20480650106 0x22c16981cf04aa 0x5545214065827e) (w 0x194058c2b5056e 0x1194465815b0116 0x19612489ed004a 0x286c0f4833d0ac9))))) (q (q (q (q (w 0x27ac0b6825b1022 0x18ac0ec895b09c2 0x18f431f86410c86 0x27b40ee82131482) (w 0x5ec2a441cf83f6 0x9cc2bc857b0a9a 0x11bc4df84f9032a 0x14342b5871d0dae)) (q (w 0x5ee3e185ff1442 0x3b61af815501d9 0x58a0cac9b904b5 0x3e420481950e86) (w 0x20c36f817b01da 0x73c12a81fb0466 0x2c41698065024a 0x11940ad813f03ba))) (q (q (w 0x22c12489ed004a 0x14c443f40659196 0x1944ad815502da 0x22c05882d303f6) (w 0x1194465815b027e 0x19612489ed004a 0x190c4c5841d04b5 0x9e01386210c7a)) (q (w 0x68c013892f110d 0x55425a402793da 0x774443805f0696 0x1662058c9ed00ca) (w 0x19405880ed823e 0x16840d786b680cb 0xb4c0fd83250163 0x194229831b02da)))) (q (q (q (w 0x232c0ad813f0116 0x9244f6802508ca 0x26ec30586e281f3 0xad415b85a10b2a) (w 0x19404580f90542 0x19d207cc9ed1196 0x150420e868304ba 0x160a0bdc325147a)) (q (w 0x7ec16984a3013a 0xc6c0b6888702f6 0x9c0a1808b08a6 0x232c0ad806501f2) (w 0x9244f6802508ca 0x182442982d282f7 0x12a412e87c303f6 0x1a2434186750d0e))) (q (q (w 0x5ec08f899b0d0a 0x19407c80270286 0x924465808b02b6 0x9e232802513da) (w 0x2822032c09d016d 0x148205bc1250086 0x11dc4f440f9804a 0x2cc041823082b7)) (q (w 0x56c041c09d136a 0x3e20bdc3d9027e 0x90405a415b82b6 0xf5418382310046) (w 0xf640cac09d136a 0x56c045802701f2 0x2cc1e0808682b7 0x21e04e89b507a6))))))) (q (q (q (q (q (q (w 0x3e40bd815b0286 0x187a0adc02707b2 0x19a433186610b2e 0x8c452417b8ca2) (w 0x5fc0328307027e 0xf4c12f83d5074e 0x8e1ec817b013a 0xcb41b785a90521)) (q (w 0x1b0417b86c500a2 0x15cc10a85a10d6e 0x2744da80c107aa 0x9ea032c9f107b2) (w 0x50c1ec8065013a 0x944f6802301f2 0x5ea011c15b004e 0x19604583d9032a))) (q (q (w 0x7f4304855b1409 0x9743e188b303fe 0x199425483e109c2 0x19a433186610cce) (w 0x197432486530ca2 0xf6404140c193da 0x3040a180870286 0x56c011808b00ca)) (q (w 0x944f6802707b2 0x9e23e86008047 0x197c3e185eb0cc6 0x944f686670c3e) (w 0x20e04e819880cb 0x774043c09d01e5 0x1944f8815f0117 0x77404180c18046)))) (q (q (q (w 0x265a032c02300ca 0xae2079c8c9044e 0x56e0b381650422 0x23a0b3c18712b5) (w 0x21fa047c45104aa 0x5a411f82d30382 0x23c0ad88c902ce 0x3e40a188cb08a2)) (q (w 0x196032802303ba 0x1e1c3bf85970c71 0x7b2047c7810e32 0x190c31d863d0952) (w 0x9c51e80b682cf 0x148c2b58167016f 0x1f0c30d850d0bd6 0xadc16981fb011e))) (q (q (w 0x2324113894b09e6 0x18ea0bdc13f03ba 0xa8405b862b109a 0x148c2b5819705a6) (w 0x1f0c30d850d0bd6 0x23c12c84f3042a 0x3ca047c13f02f6 0x9544f8815f03ba)) (q (w 0x19401189ed011e 0x56c045406581f2 0x19407c80c10286 0x26fc14040658046) (w 0x20a045c78f0f12 0x19407c802303ba 0x9e429040238aa2 0x2472011c0250046))))) (q (q (q (q (w 0xdec48a40258402 0x20e25488b280cb 0x23e47489f1029d 0x28a205bc8df1451) (w 0x67c23940c182d6 0x10c00440f382fe 0x15ac060825503d2 0xacc16981fb0a1a)) (q (w 0xc6c0b681dd106a 0xb4c05b845301e6 0x30613c82b3027e 0x8c07c8279016d) (w 0x168420e873281e7 0x1ffc2ca85910b32 0x3cc3e1860902b7 0x3e413c808f0182))) (q (q (w 0x23e4f680230dbe 0x1f34130838d14a5 0x3ce3e185ff110e 0x5ee159813f05a5) (w 0x3e40478279010d 0x65c0bd408783ba 0x3e4043802304f2 0x22941e080b482ff)) (q (w 0xf6412f83d30336 0x21c0bf80f3013a 0x3e404788d904f2 0x26f2043c9ed0046) (w 0xac4169409d841e 0x23241128997013a 0x2d60a18279013b 0x8440bd80b702b5)))) (q (q (q (w 0x1f0c3048087016a 0x8c07c88d904f2 0x1b7c04781dd13da 0x18e405b8166810f) (w 0x7ec3e185eb0182 0x9e44f681a302f6 0x3e404388d9024a 0x27205ac0230dbe)) (q (w 0x2760ee8023023a 0x1a1c34282a10c15 0x5ec16986831336 0x23c04e8211016e) (w 0x47408f88d9016a 0x1b7c07c8279010e 0x8e2a8802313da 0x21e4cf841d1341))) (q (q (w 0x23e310838d0d09 0x8a04ec8790ebd 0x27743904023929a 0x11f415d8320816b) (w 0x163c36f86b70b2a 0x3060898550816f 0xa32079c14708c1 0xaec14740f98576)) (q (w 0x5fe15d828a82b7 0x174a0c3c2bb058d 0xaec3f441958576 0x666218897c832f) (w 0x28d2038c42b00e1 0x10b4454419b8866 0x68e2158a00833f 0x27e20e7c1490a9d)))))) (q (q (q (q (q (w 0x116425941d9829a 0x86e16088188427 0x159a112c2bb0f91 0x10d43f642278296) (w 0x8fe15d860c8463 0x14e2075c43501d5 0x10ac19f4241858a 0x96609c87fa8493)) (q (w 0x273212ec1351145 0xb04217425f8576 0x9ce21687be84c3 0x76213dc4310fc1) (w 0xb1411841d988b6 0x1e4404587808463 0x1d84013875e8117 0x1da2013c75b0c66))) (q (q (w 0x22144d2428b8952 0xacc49f428d8642 0x1fc422a897a851f 0xa46254883d0fe6) (w 0x26aa011c0231019 0x60418d41db83b6 0x6fc46f88f08563 0x12a422285108573)) (q (w 0xc841468782858b 0x4c220428d8792 0xbb446a42c788d2 0x11f42c7430785be) (w 0xcfe2ca89bb09f6 0x19fa1a5c2f70d95 0x67422e435f92e2 0x9ea1e2c90512ce)))) (q (q (q (w 0x31c208817d100e 0x10ae09284268793 0x233a011c0230d5d 0xb1419f442d85ee) (w 0x16542d0858f0dc6 0x6940dc85910dbe 0x9dc16482b913de 0x9d61318275059a)) (q (w 0x28a417482e3060d 0xb141158274858b 0x6e44f7422b8046 0xefc16682c91346) (w 0x8c1158181105a 0x11f443481668457 0x9d615d86b682cf 0x17fc332847d0ee5))) (q (q (w 0xf943d388390f52 0x26aa183c28d0f86 0x9d4183433f82a2 0xb1413c82630456) (w 0x8ac11682c48457 0x8b4229422b8dbe 0x6040f989a30376 0x8c11582b1059a)) (q (w 0x8e40682c504ee 0x4da115c37b141d 0x2284509405580aa 0xe2c493422d881e) (w 0x1e843e281ed098a 0x1f0c2f5847d0f3e 0x24820f6c6170bb2 0x3642cc427781b2))))) (q (q (q (q (w 0x52c0a684d284f3 0xb1643f81f48563 0x108a183c445057d 0xd1c2fe43bf8aea) (w 0x13b4275843909ea 0x1f5419085c51052 0x10be20787c3115a 0x10c617b8399118d)) (q (w 0xdc616f82e106e1 0x10ce0a7815512cd 0x97a21ac3990bd9 0x44bc445d8f8e) (w 0xbcc1d488908003 0x11860b0833e85e7 0x11be0a7815f0635 0x554230447782aa))) (q (q (w 0x75e0eb803a88c3 0x128e3cc83cf12d9 0x2052053c07f014d 0x1d8a259c2e505c6) (w 0x12de3c6875504f6 0xfd204ec09d0eb9 0x190a25cc10d01a2 0xc2c1ea44d5808a)) (q (w 0x48434f44f3813e 0x21e2090c9cb0cb6 0x182424d827b050e 0x186c3e185e30b7a) (w 0x43425482bb13d6 0x1d7c40b86a68a03 0xaec50e89c88a23 0x256440a4531821a)))) (q (q (q (w 0x14e645683990bc2 0xbc617782f10845 0xa0c15d85391119 0x15a40f54539821a) (w 0xefa29fc10d02ea 0xd4e1a9844d06b6 0x14021adc0d10a61 0x22445d43bf865a)) (q (w 0x1b6c1e982890cc6 0x1e4438383990a72 0xefc2d8827b0ed6 0xaec4568829065a) (w 0x26c4724501821a 0xe0c4f1866104b2 0x14043b487890f16 0x186c40085ad0046))) (q (q (w 0x1442280c10d0576 0x1440db43bf877e 0x1dc2b082250216 0xa941d1859b00f6) (w 0x9241ed832f0652 0x9cc06888d30972 0x1e243c586a50c22 0x14041df87690eea)) (q (w 0x20a440086c10836 0x22b430d83910a4a 0x43415d84c70a1a 0x13dc368407b8812) (w 0x4341c186110106 0x1d843ae87570107 0x102403d87450ebe 0x1afc294407b8576)))))))) (q (q (q (q (q (q (q (w 0x140613989268837 0x20ba288c7670d9e 0x28bc37f852982ee 0x249c0ae827305f2) (w 0x106c288847d0f42 0x230c1cc83f305b2 0x13b422c80d509e6 0xbe608684af0962)) (q (w 0x1a7c34b868d0a01 0xbe606882f90d36 0x7417e81770029 0x167c3ef86fb0cae) (w 0x184200ac1570e96 0x94200ec7670f4e 0x10520b8c26b02e2 0x740b886ff125a))) (q (q (w 0x116417c84eb002a 0x14342bb85090a0e 0x2004456881b1052 0xaec30b85d90c36) (w 0x26c04480d301aa 0x58c0424015821a 0x26c2ca80150542 0x4d408b8115007a)) (q (w 0xfd405c80230922 0x20a4461839907e6 0x5608682bb115a 0xf6c43a82ff0a51) (w 0x1a34349841504e6 0x1a9c35086a30d36 0xd141ae80150d3e 0xfd41f9842301a6)))) (q (q (q (w 0x230c1cc83bd0972 0xbc421284090046 0x186c40088ad1052 0x1ec1a986170bb2) (w 0x21d200ac10d0576 0xdb41ee83e305fe 0x45c04d803d0cce 0x1aa405c80d311e6)) (q (w 0xe6425c83f507e6 0x1d4c3bc86dd1186 0x5f408e810d0f0a 0x1d4c3c883830c22) (w 0x16b440080150eda 0x1024456861b1052 0x1ec1a982f10576 0x8dc27d4015821a))) (q (q (w 0x62c49386cd0a0e 0x150c2a5844b08d2 0x229c13984c507b6 0xdfc3ab8383082a) (w 0x20042f585ff0bb2 0x186c3e186171036 0xaec2638409115a 0x1b0c3ac87290922)) (q (w 0xd4c3ad847d0e8a 0x543b0875f00f6 0xbdc47c4015821a 0x17bc0cc849711fe) (w 0x182430788250c26 0xcb443c84a90706 0x21e4405827a803b 0x21609386a680f7))))) (q (q (q (q (w 0x1ffa06ac7bd11a5 0xa2c3b54015802a 0x5c61ad869e824f 0x22b405c882904f5) (w 0x4341f6809b022a 0x1da43a382bb026a 0x62c06a869e8317 0xcb41e182bb0812)) (q (w 0x1d5c08687470ed2 0x168206ac2f1084a 0x43436087bd04f6 0x26c08a80b90d8a) (w 0x1614519418b827e 0xe2c2a1859b09b6 0x137c27583310732 0x96c46984b90872))) (q (q (w 0x1d3c4148801054a 0x344456861b0a62 0x1d4c3a6869b0df6 0xd143a487250d7e) (w 0xfb40c580230846 0x109406a82f10786 0x102415d801507b2 0xefc3c4425b821a)) (q (w 0xaec45686111052 0xfb40c5825b021a 0x109406a82f10786 0x102415d801507b2) (w 0x1d14308875e8317 0xaec204818b04b7 0x35600a80d507b2 0x452023c0470011)))) (q (q (q (w 0x43404d88fd0fca 0x42c022812e8317 0x145c2a385851156 0x231422184850a92) (w 0xa8c152832f0732 0x5c406888d30972 0x148c2ec818b0d3e 0x22b430d86171052)) (q (w 0x1d1c3b3876d0dfe 0x1d5c3b2872d0d8e 0x43401180a10576 0x1d141c1875e8143) (w 0x20a4400818b0872 0x4be08688ad0c36 0xb4c0fd81ed0e9d 0xa94217826304d6))) (q (q (w 0x1c9415d85310542 0x1bec08680d10d7e 0x5c63a9869b0e96 0xd8c21783b90215) (w 0x234c15182a5065e 0x1e0438380d10492 0x1e443bb86d70e76 0x20240b886110d4e)) (q (w 0x10e429188ad1052 0x43415d861b1002 0x4fc050812f04b6 0xf6415d83ed0046) (w 0x3541a9810d01ca 0xf0c204842505e2 0x18443c940a1802a 0x1d541ec82bb0812)))))) (q (q (q (q (q (w 0x5600a80a10ede 0x28634d83830d4d 0x18a200ac9f10029 0x236a06ac63902ea) (w 0x10429b412f870a 0xdac1f9827b0052 0x10f42e288250b6e 0x5c6086832d070a)) (q (w 0xf42097c10d025d 0xf6c1d1418b8732 0x926159827683db 0x17ac304806f11fd) (w 0x12a42f286131002 0x1e22037c10d0706 0x28ac24c425b8706 0x96a13bc7550e9a))) (q (q (w 0x4341b7836d065a 0x1adc159893684b7 0x4ba00ac425002a 0x9fc0bd412f824a) (w 0x1e040ba87068517 0x4de04d813685e3 0x5217cc10d1111 0x26243a9401593e2)) (q (w 0x3e442e891085fb 0x426086810885ff 0x10ea198c10d087d 0x4340834345821a) (w 0x42e086810a820f 0xfd21a9c10d07ed 0x4341f9435b821a 0xdfe086843c86bb)))) (q (q (q (w 0xdaa1dcc10d07f1 0x4341b6436b821a 0xda6086836886db 0xdba1b3c10d06cd) (w 0x4343e0436f821a 0xefe0868886877b 0x1eca1e1c10d084d 0x43445c43d1821a)) (q (w 0xfd6086867887e7 0x1f521fbc10d0f85 0x43428643f9821a 0x106e0868616882b) (w 0x186a212c10d1159 0x43430c4427821a 0x8960868224885f 0x238a21cc10d0cdd))) (q (q (w 0x434487443b821a 0x10fe08687cc887b 0x1b42275c10d1255 0x4343d844f3821a) (w 0x141e08688f68a03 0x1df2286c10d12ed 0x4343e24511821a 0x14c608688ea8a53)) (q (w 0x160229bc10d1165 0x4344f54539821a 0x151e0868a0a8a83 0x213224ac10d0929) (w 0x4343024549821a 0x43e086810e8a9b 0xc921a6c10d0699 0x43410d4325821a))))) (q (q (q (q (w 0x153e0868a248437 0x24ea11fc10d047d 0x43447d4561821a 0xede08683b68ac7) (w 0xa32012c10d0049 0x4341a1428d821a 0x2de08680b68687 0xc822b2c10d1075)) (q (w 0x4340824321821a 0x159e08688ae820b 0x8b2011c10d0045 0x4341e3422d821a) (w 0x15a608688aa878f 0x251a215c10d0855 0x16f4213410d821a 0x38607088708aeb))) (q (q (w 0xdb22bcc0450211 0xf8c2cd434b8696 0xd3c26143dd87ba 0xe242e285eb06fe) (w 0xdf4206837e869f 0xf8e05f81068713 0xdac4fa80310a35 0x1e4293457b86fe)) (q (w 0x209c1bf43af875e 0x160605c810a8afb 0x42c2c1c3910829 0x165e40d84248217) (w 0x164a2d4c1af0449 0xde218cc31f0632 0x60423c431f86a2 0x16bc1c881068303)))) (q (q (q (w 0x8f611e88f486a3 0x41a1a8c35106d5 0x10241bf45938086 0xc1618284248b5f) (w 0x174e0a4814d0939 0x4ba2f2c40f0689 0xacc14e412f865a 0x6e410488f0853b)) (q (w 0x17ce2f1842e8bcf 0x17d625483f71169 0xdfa2fec18903e5 0x10441a94601871a) (w 0x42404b80ba8c0b 0x103c28840bb820e 0xeb401685268c17 0x153c27588d300ee))) (q (q (w 0x148c083800b0b7a 0xc4405f8439084e 0xcca05fc511077e 0x10742884311868e) (w 0xd1e06386048667 0x145a275c4e10a6d 0x1272302c2a90556 0x34438e449d8be6)) (q (w 0x8c4e345f38ebe 0x185e46084148c1b 0x190230cc21f0449 0x1cda30dc61f04da) (w 0xb6616c82dd092e 0x197a16ec38307a1 0xf4635187670246 0x1aaa24bc8330ecd))))))) (q (q (q (q (q (q (w 0x1a9434d86a711fe 0x18c643b869e8c53 0x91612289a90ed5 0x1f9a2cbc59710f1) (w 0xdc4393463f8b06 0x3ec3fc810a8c93 0x1b044a985508217 0x194c16086ae8ca7)) (q (w 0x2332329c0230d66 0x194c07d865d8046 0x199609d89228ca7 0x5440aa82e31095) (w 0x84413f82d28cd3 0xb042a2466f8286 0xf8e15d83e28a8b 0x194a30ec61d0ca5))) (q (q (w 0x3ec08245a78b4e 0x15a615d8568820b 0x2ea16dc2db075d 0xc00040bb8586) (w 0xe15d80be8003 0x205fc2c10a7d 0x103c00e4001800a 0x760978170800b)) (q (w 0x70a097c0510d5d 0xa94433417182c2 0xb0e063867e8387 0xefa1d7c4d50d55) (w 0x204a043c43f010e 0x386070887101e2 0x3c632c80910df9 0x1c4226ac26d07f1)))) (q (q (q (w 0x14fe34d874501a2 0x143a2fec1bb0bf9 0x270c3544659801e 0x104400146798d46) (w 0x158440084268007 0xb7613682dc8823 0x1314260838314ad 0x158601e80be8983)) (q (w 0xf7c1f3826f04e1 0xdcc17b846a84df 0x15140ba803d097a 0x1372138c37b017e) (w 0xf7e1d587eb02aa 0xd14198838113e9 0xf9e2ba827a868b 0x8fa235c32d06d5))) (q (q (w 0x289c37e4575835e 0xb1e16384668cfb 0x191413680230ce5 0xb9417084a48ce7) (w 0x6d234bc1bf0d0f 0x31406181c903be 0x9ec24d887d001e 0x16dc30985ef0332)) (q (w 0x5f42e285cb104a 0x18b431e82450952 0xcb431a841d06c2 0x18b4412846a8c5b) (w 0x9140be83c90b8a 0x18d420e83610c7a 0xf22316c11d0793 0x18b408a809b0256))))) (q (q (q (q (w 0x9ec31180b90c6a 0x39421385bd0c0e 0x8c316805b0826 0x31c03d863c8257) (w 0x104c095862b054e 0x4ae1cc835c80f7 0xf261d383e907a5 0xbd21f4c98f0e09)) (q (w 0x252218cc9090632 0xc8c17a4607855e 0x4b421f43239286 0x125c2fc462d870a) (w 0x19e224bc76b0ed2 0xf6436c45f9909e 0x11cc0d0831a8c7b 0x76e0ed84a08343))) (q (q (w 0x65c2a2886b13ed 0x2fc2244473835e 0x145c0ae854b10d6 0x20f423981fd03fe) (w 0x13cc3534449835e 0xc9c30144738d56 0x152e05c880289e7 0x12042cd84ef02b9)) (q (w 0x8c4bf447f88fe 0x180e011898289df 0x16c0df88df1389 0x194233cc6030046) (w 0x1bdc08e81390b0e 0x19e413a45878046 0xb1430384508ca3 0xb160df87e3135e)))) (q (q (q (w 0xf9417b896507a9 0x103c45f879d07b2 0x194c196865d0e2a 0x194438d84a90e42) (w 0x1b2623d86798576 0x72c16981d90b0d 0x225424d80050542 0x103c03783830e32)) (q (w 0x19e438a847d0912 0x1c84329832d0cba 0xaec328871b0952 0x7e42388188800b) (w 0xbdc221820b0046 0x20943098367112a 0x21f401e81a50bd6 0x18ac1c385a70c3a))) (q (q (w 0x1b2400281fb041a 0x1c6c19686030952 0x1c7432982bb0ca2 0x1632e898d0576) (w 0x6d41ae807906a5 0x17ac020803f0b6e 0x21f42d3861d0396 0x18d4396832d0a16)) (q (w 0x77415d8769024e 0x4d402f86510c06 0xd8409d824507de 0x8c002805b0ca6) (w 0x204293406f8cba 0x2a4055803f011a 0x400c848b00c6 0xb44002403f88ae)))))) (q (q (q (q (q (w 0xf943c540638046 0xaa40e740818ed2 0xac03c80d70326 0x126c2618509001e) (w 0x9ec1ae85d305b2 0x17bc40d819908d6 0x171c41285b70c26 0x3ec15d85c50b96)) (q (w 0x17c328860303ba 0x4ec12283ef026a 0x8c002805b06c2 0x194c19684570cba) (w 0x24d424d40d78952 0x180c2d585e308d6 0x18c1b0813b048a 0x197432984a9065a))) (q (q (w 0x18e011800500b6 0x143c04980170145 0x1e406280e70c0a 0x183c13d835d0a12) (w 0x81403185330b76 0x1bfc363872d00de 0x35c0be86350cfe 0x115c040832d0952)) (q (w 0x4ec08e86510ca6 0x1402d813500be 0x28e1f7865d0046 0x3c01580790369) (w 0x11ac13d835d0936 0x20942db86130406 0x17ac16b863500de 0x12a436a83f50ae2)))) (q (q (q (w 0x180c0ee82bb065a 0xfbc09a805f023a 0x194c1b0813b048a 0x1974011800500b6) (w 0x82e3288081039f 0x35c0be88630dfd 0x194c10580a30102 0x4d402f811d0ca2)) (q (w 0x1974011800500b6 0x35c0e740a387de 0x194432d866106fe 0x4d402f8139023a) (w 0xd8409d824507de 0x8c002805b0ca6 0x24c48c420b8cba 0x39c30280938a1e))) (q (q (w 0x14240c98079018a 0x1cb4037827b06ba 0x18d433f86ff0d8e 0x5f429985bb0c1e) (w 0xcb425480d700c6 0x17c09d811d0ca6 0x8c002805b026a 0x82c05183ef0cba)) (q (w 0x31432c406388ae 0x223c2e1810d00f2 0xe7a037c65310de 0x121c12d84f10082) (w 0x115c1d8859b061e 0x39c04940418bf6 0xcbc02089410186 0x145c28e806f0652))))) (q (q (q (q (w 0x140c15582a90326 0x91408e87f7087a 0x82c051865306c2 0x1cdc369870508ae) (w 0x171441285d10a6a 0x1a0c05e85c71036 0x18c3b4813b0c76 0x16c09a805f0ca2)) (q (w 0xfbc32e8023000a 0x5e00b89a68083 0x11fc27683150919 0x99403f822d0156) (w 0x146c2ee85170c0a 0x115c289850f0a32 0xe7418a86cc80df 0x2341ad82a9014a))) (q (q (w 0x474061811100fa 0x1b4c382820b0146 0x174429d85350e6e 0x1a0c05e85c50b6e) (w 0x18c3b4813b0c76 0x16c09a805f0ca2 0xfbc32e8023000a 0x31443740798082)) (q (w 0x1ba03ec653065e 0x1b4c38280a300f2 0x12bc25885350e6e 0x14bc02084bb002e) (w 0xfbc02f80bd0ba2 0x1da403e820b0c76 0x194409a80630d06 0x194c1b0813b048a)))) (q (q (q (w 0x1402d811d0cba 0x9a401f40178046 0x10425784bb002e 0x2f42e8852f0a6a) (w 0x1cdc34187690c76 0x194403187050da6 0xfbc09a805f023a 0x194c1b0813b048a)) (q (w 0x1974011800500b6 0x18200bc20b0146 0x143c28b860500fe 0x6000801b011a) (w 0x14ec000826d0f15 0x12c425782050a6a 0x1a3c03e891b0ba2 0x1a0c3b4863b017a))) (q (q (w 0x1c1436987370eea 0x82c0518017039e 0x19443298361048a 0x4d402f813b023a) (w 0x1974011800500b6 0x994053400187de 0x281c25685171086 0x30c28787770c0a)) (q (w 0x9ec01e800f0172 0x1f43c4819908d6 0x4d402f86510ca6 0x14d400083ef0cba) (w 0x17142db88250ba2 0x1402d811d0bca 0x1ec31d40178046 0x16c09d86510ca6)))))))))) (q (q (q (q (w 0x6e32e8023000a 0xe1400080170e0d 0x5e01186530036 0xcb40cc873f06b9) (w 0x209432983d90102 0x4741bf85c50b6e 0x5c01fc02300b6 0x17c329801b070a)) (q (w 0xfbc011805b026a 0x5e32e8651000a 0x5240a682bf0da5 0xb5c0cc87368083) (w 0x184c020801700c3 0xe141bf85c5104a 0x47432886530036 0x1402d813500be))) (q (q (w 0x5e1f7865d0046 0x19dc310801d0d05 0x9a4054401d8cda 0x30c00381871086) (w 0x9ec01e800f0172 0x3ec329819908d6 0x640ee878902ae 0xaec09d801d00fa)) (q (w 0x16dc41285d10a6a 0x194c1c2837f0b8a 0xfbc32e813500be 0x184011805b023a) (w 0xdfc01f85c5104a 0x7400d8017070a 0x194430186530576 0x4d402f813b023a)))) (w 0x1974011800500b6 0x43b5800107de 0x1402d81390cc6 0x6000865d0046)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389353535),(1,2028481148238286038349670804348957),(3,14794586003383372562438),(4,1179664),(8,10847144907794660253719),(10,133605495619790),(17,183),(18,34155991763778151293124625),(19,111229661888683680580976687),(27,127008090218646),(35,79170139185167),(42,788217356233130129),(45,102816552321087),(47,14631010397),(50,113804889907215),(52,6510288921),(54,62870636635070971071570062),(56,12765583798204147130397),(65,309521583996834510408291835966),(66,1053929182612791326),(67,62265435742876078438858784),(69,13651680614313188261938),(71,702640713217220636),(76,14462490561363849658374),(78,114856586921469712085499964),(80,927828391167139870),(88,128655343083563),(90,6862873393145009618976),(91,126456320163896),(93,8296213649545309759541139105619982),(95,463901001343385614),(96,85222285762590),(106,8486322008206566809616),(112,986395533462945950),(116,11585073225236054728730),(117,2914864804417272758289),(118,85768416796703),(119,954867036932235413),(120,8043600154838469697559),(121,1819518574713471015),(124,1414163272303001626),(130,708167596529302768272017711126),(131,10551816850933027127310),(132,10551816850933027094542),(133,247715023680618510),(135,20771215838525594552040946039781605407),(141,1040456872140914830),(144,86871620321313),(147,128651249950816),(149,1558361475721683018),(151,95662813470735),(152,87421711761561),(155,87421443252366),(162,35),(167,1589415),(168,1589419),(169,34714767393885933500583382057903757640672481845282),(170,227),(173,1414163272302936090),(174,14905419600110310195234),(175,1589417),(176,1589421),(177,1589429),(179,911194596387694629045058412592),(181,107214464712872),(184,128655880994987),(188,10847144907794660253702),(189,842274297200484505),(190,12987016787981905813536),(191,1414163272303001642),(192,1040455772025577647),(193,100067236446375),(194,1035927981531660455),(196,126456052383911),(197,118757322809415),(202,11585118278274758623261),(203,11142315338119512449038),(205,12765628834200420605963),(207,12987052816778052313120),(208,127008761127078),(209,106390084321065885076029457),(216,2170465435547780508135207559380998),(218,163425616307353245215308726278),(219,10994736874783114616842),(224,102266259734699),(225,14020088509751536082989),(226,128655344124075),(227,981886981669904411),(232,1053945129088696474),(234,1094503917571096749),(235,112162065580173),(236,37783396502000237560561704),(237,129207784415402),(240,3288653839),(242,109415461452999943349174379),(246,2454453842597533747582325095989266),(265,307042076882487431396084695084),(269,463901001410535438),(273,11289920813158069854226),(274,32438948806682),(275,2028404386284037923462673126735878),(277,932356183070220359),(279,133053122248883),(280,355810211233259542),(286,8929070911222122463402),(287,32989308600346),(288,6288294709540321106910483858055195),(289,133605831172277),(290,13825605713),(291,133605830852786),(292,106665178554525),(298,101166680875153),(299,119310770569368),(300,10671562894),(302,120407194837134),(303,11437499272096421175318),(304,11437526291494759424041),(311,2454419176951112886146214660423705),(312,59489078611643519304379446552884011050),(313,12987052816778924777545),(314,1523775),(315,13356496664934795034666),(316,102815008776220),(320,13651113095330943262770),(325,842269898684211353),(326,8929260026116077764664),(327,120409073991837),(328,34714767716475112885402438281566097306805923577890),(334,102815746990234),(344,203417369329699),(348,129205167063215),(350,94905289007684416478355482),(353,702614324535320603),(354,1058472368820052110),(355,7261360160768999016160686343028808),(359,98967590600871),(362,67),(365,2028471242300489109506482273075206),(366,299615645461932311582196629529),(371,14499591248083033849922),(376,1035927977369919527),(377,8966171583096624423118),(380,414381199000584218),(382,133054732345422),(383,309521584070553912365539541018),(384,1468216364308684806),(385,1765467133854670854),(386,522480784197009458),(387,109412029908202684592807978),(389,126457663258823),(392,12175256457150223441930),(395,71032804604059206437519502),(396,71032804604064704868483266),(397,127008760987814),(398,927841585306673206),(399,1053962173465280654),(400,544992735422562360),(401,73450914551760238665105602),(402,279249568330498086),(408,1585320401054597152),(409,4612122911575868964893),(410,12175328513094859710474),(411,12175328519691929477130),(412,1058459725644046478),(415,129207784456364),(416,1053962723422486682),(417,4464621029226359275576),(418,8276094665860160089353458796740640),(419,12765583798203610259485),(421,12323397862743259406350),(422,3579078221850168524829),(423,15200626076826045120544),(424,198094285300995596590237564942),(425,1558296054712582170),(426,129207784546474),(427,11437499272096421175334),(431,85772108242972),(435,1504246261309063238),(436,12322785372643846045710),(437,1504246261309063182),(438,1504246261309030414),(439,1504245711217672206),(440,13960339651),(447,1585320401323032608),(452,12986944727088460570656),(455,8412670175645416308881),(456,3547423),(464,1522266157712302098),(465,34458075586179676921987090),(471,711647914283884559),(474,517249969341432039186687935647780430217282),(475,168800160878696225129110040429047577034784),(476,1558295504352788506),(477,1026940026213752974),(478,279240771163570190),(479,436899747295903776),(481,12987016787981636993041),(482,15503999183),(483,4169401058206027333664),(484,133604958216342),(485,29922832695026112912244742),(487,1769667),(488,1035914785915191329),(494,123314123386405014953541657),(495,16309248194),(497,10551803340134145040398),(499,3948017612972643303450),(500,8634112154473641828406),(501,1026940025743884441),(505,279253966913945622),(507,3383358),(508,544999332492329016),(514,986403780672307293),(520,7600743158844184051744),(522,3539006),(523,123314123386407213708361757),(525,3440702),(530,3407934),(531,3506238),(533,12987016787981636984849),(534,13208765039629923311714),(535,3473470),(536,5973368903),(537,15503843522),(538,13651540942794041221170),(540,279240771163602966),(541,3383355),(543,436897547735777312),(544,30226244894692669781499910),(547,194620672491619),(548,2219279537822230558385116416974771931246406522015295201298),(549,194621209395299),(551,15705358563),(552,16242229475),(553,16242262243),(558,13909362977973501091862),(559,127007486034094),(560,1925314),(561,127558852665510),(567,15503999170),(569,5829653069632320815134),(571,1892546),(578,13208413748962376736809),(583,15638003880),(585,13060772240176380764199),(586,7708172341677700124820318760296474),(587,13356496678130075566154),(590,481939041164967978),(593,73450766964291902237212876),(601,133603750527158),(602,8670987648569691291822),(603,104580717454789896468922394),(604,12765561280206010277919),(608,111229809408576032768532528),(618,4464634531777159290905),(619,119857237205085),(626,549957784193497929607120731413282958934050),(628,13651153627726985224245),(629,4612231017211466842174),(631,516143),(633,127007485706315),(634,12765709902292852490266),(638,13872496542762679066649),(640,4243233078742872473638),(643,522480785270915134),(646,36574175471427282584936465),(647,14351864145614343323654),(648,436899746759032864),(649,14499438098204019736582),(650,14647012050793696149510),(651,14315123789751604543522),(652,14942159955973048975366),(653,15089733908562725388294),(654,15089887040847405711394),(655,932356186829086879),(656,1245208),(657,3514655),(658,3547451),(660,4464634545523806371902),(664,106391412666798571898282014),(667,563013732344234046),(668,32989308665882),(670,3383583),(671,8043708259925788049435),(672,3473467),(673,14315123807345938333762),(674,11142297321521979711530),(675,4612194984015730008106),(676,481918149437308975),(677,10671562779),(678,4612194984014522073136),(679,3579078220201102409754),(680,1294366),(681,3219787),(684,3350823),(685,122408351372412926619615298),(688,644071375254183978),(689,517946946456313882),(690,12987070831177165439005),(691,4612122915973915475997),(692,409860003831472150),(693,3547439),(697,133605361385622),(698,481918149437284378),(699,3547447),(700,86441110967250403264217105),(701,2158003661430264906565246617357488003359393888857611157510),(702,1508759207657734176),(703,117570471193471488694116358),(704,10552235702191046967310),(705,2351166),(706,117570471175457090184601610),(710,101),(711,1884262),(712,1982578),(713,86440483710397902728937489),(714,112),(715,4612194984015327379516),(716,1277980),(717,15052993570294320398402),(719,262473514573395310948597170186),(720,1917034),(724,481917599077490714),(725,3481935),(726,3514703),(727,1585388571379499040),(728,3948017612972844769342),(731,3383643),(732,104576031436796394391986205),(734,3514715),(742,13577312604388663763017),(743,229),(748,3449191),(749,14094508182),(751,1026942225169875094),(752,3416427),(753,3481963),(754,12987070831177367224352),(755,106665178685613),(756,1896078671618916402),(758,13651153631026661179442),(760,96218677321870),(761,981886980864598043),(762,4612208498113751007292),(763,3449203),(764,113647513257681019443019806),(766,71032878224385271357874344),(768,12987016787981905428497),(771,133603213615274),(773,4612122917624391122976),(774,12685107263),(776,4169401060405654708286),(777,3383659),(778,4612231017210392854588),(779,279253416822489110),(780,517946396431958042),(781,684626312023171088),(786,120960976576539),(787,819750799357239312),(788,111229809408600771780157470),(790,3579064710501731868689),(792,119857371389982),(798,5973368855),(799,3357586677029776121870),(804,13960241230),(805,120410617782426),(809,639039),(814,1294399),(818,113810125013137),(820,133603213631659),(823,103365435662481),(825,702645112874147868),(830,8043618185727237677083),(835,15772180650),(837,119854821285981),(840,100067236364351),(843,129205704024239),(855,1425454),(857,1490998),(859,1523770),(861,129207784677578),(862,1058470171944542412),(864,1687630),(866,1785946),(870,2535581007851665260734022372622370),(876,14496194583),(877,118761349963929),(879,120),(881,98967590600828),(884,1058470171944501402),(885,100067235856447),(888,100067235987519),(973,95667176079409),(976,196819561537571),(977,1026942225639678146),(978,126451421356128),(980,10201464921),(981,103916332564659),(982,3449209),(983,837722313356206107),(987,8486484160886587252763),(999,1035907085978312785),(1000,711647912471961630),(1001,33853022344527157685223464),(1003,3481959),(1004,5829855740962542395422),(1005,1058466873409683663),(1013,1589427),(1016,14020088512500382261301),(1021,87971601784974),(1022,932341340871843994),(1023,124),(1024,3514721),(1025,10671571097),(1026,3449143),(1028,3416379),(1030,96),(1031,127007553347786),(1033,14765744323),(1034,1094498968359354550),(1037,3416445),(1038,7600896314770914394139),(1040,102815008776282),(1041,1597590),(1044,3416411),(1045,114363102470286),(1047,13208413754460270542886),(1048,8633787858466026315806),(1051,15638143161),(1052,83571206004825),(1055,14497112214),(1056,8486484158686758821927),(1057,87421510336535),(1059,113812742193233),(1060,986391685037899935),(1063,86869271273502),(1064,91277847263391892178780174),(1067,5829855740959857762334),(1068,12322934001327489499150),(1069,13208332681418425950255),(1071,1040455772629549230),(1072,14020088509751603503133),(1074,1058466322848465038),(1080,14698438810),(1081,927808051544481870),(1084,14020088508102268911676),(1085,133605361270938),(1087,129207784317098),(1088,936862535503962271),(1093,127008090169494),(1094,4612122917624525439038),(1098,13356005721448725102666),(1100,4612122917624927993888),(1101,127007687565462),(1103,990912328102043805),(1107,13577312604388730871887),(1112,14094483479),(1115,127008090243279),(1118,1089973926376063130),(1122,133605831114962),(1127,13208413754460270772294),(1129,12765561280205473407007),(1131,1058466873409683661),(1134,7711671380097067376783),(1135,15772180667),(1136,1612380482799722594),(1139,13577366650333038387277),(1142,87971601793039),(1143,8560329705972183711912),(1146,8929070911221921120426),(1150,126457931743382),(1151,111225787599529900205940815),(1153,932347937874485393),(1155,932333094467485841),(1157,1058470170803519662),(1158,711647909250457630),(1161,810744701695393960),(1167,13577348635934461657136),(1168,106665245892762),(1170,15638143153),(1171,2535600817311215543840439949131810),(1172,13872496541112807530521),(1175,85769960824925),(1176,96218408689806),(1177,14020088505352482938909),(1180,123615100291544634567647238),(1182,986403780672577695),(1183,986391685037899933),(1186,1035927981598785678),(1190,1499295),(1191,13020553358),(1192,113812541137055),(1193,13892968607),(1194,133605830893746),(1195,1040455772025569454),(1198,102262299353139),(1199,1612398074918617126),(1200,1017933924792713330),(1201,120409006981234),(1202,10671546392),(1203,127008761307302),(1204,86871619870750),(1205,13893132430),(1207,837722862441324602),(1218,115459191160925),(1219,120409074000031),(1224,1728679),(1225,113809185431598),(1226,113809185431582),(1227,98968060395688),(1228,1582191371073917348503010435743750),(1230,13208386729564038815782),(1234,126452159619177),(1237,129207784276138),(1238,810744151738220686),(1241,13087727775),(1245,1982581),(1247,133049028092016),(1248,819723859510845494),(1249,13872496542763753201720),(1256,8486430115490425069607),(1258,981897975645864011),(1259,100067236323391),(1260,96768767647783),(1261,8633913996085943459883),(1263,85771571437601),(1264,711654509138894875),(1266,123617129618052973334986786),(1267,1094500068474699926),(1272,1990851),(1274,123315045737123898500644930),(1277,788217906391629969),(1278,101166882226237),(1279,1914089222441812010),(1289,14020088509750865256508),(1291,98967590625448),(1296,206716307021912),(1297,15571148995),(1304,57495520299320238845096499909224529946),(1307,98967926169768),(1308,108203104088588605979025455),(1315,927827291655610446),(1319,981886981401468955),(1321,85769423954013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577457,get4 s2577457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc21f838b13e9 0x6fc43f82b8800b 0x166a00cc155002f 0xefc21f840b0702) (w 0x109c400838907ba 0x10e403b83b88037 0x7621385bd0196 0xc9c204857d06d5)) (q (w 0xffa01fc4070802 0x14f419385c50b5e 0xfc05c810706a2 0x1061c18332807f) (w 0x1862bc80450695 0x17d2031c2a70c29 0xa9c29c406f89c2 0xd5c4ec817e80f3))) (q (q (w 0x102c206854280f7 0x1fe0d7810e80fb 0x87c10b821d0891 0x10bc03f856b0bc6) (w 0x18941824081882a 0x1d4a046c21f0c32 0x1c0a049c641008a 0x1642051c6ed0582)) (q (w 0x77442f40a589ba 0x2a61238590814f 0x41a055c4d90b21 0x83432040bd8b06) (w 0x2f602880bc8187 0x185a023c0470d81 0xb0430c821f03c6 0x1a640288726818b)))) (q (q (q (w 0x39e3ec86a881af 0x1642086c3ab0b21 0x136c2c8410f8452 0x55e22685908223) (w 0x8ba0c3c4c708a5 0xe9c2c84199898e 0x8161d48590839f 0x1142105c87b0b21)) (q (w 0x23142c84217898e 0x8a61218590843b 0x1642116c4c71179 0x131c4df422f92aa) (w 0x91e26389ba8487 0x164212dc9f10b21 0x15cc2c84269902a 0xaa64f3859084f7))) (q (q (w 0xa320eac1d50b21 0x131c045428d898e 0x5600a85908117 0x164215cc2f30b21) (w 0x12cc2c842bb8946 0xb4626382fc857f 0x23d211ec4c70479 0x19a42c842d7898e)) (q (w 0xbce1ef859085b3 0x164217ec6070b21 0xf242c843158646 0xf405881ea8647) (w 0x438540b18232 0xb2c49043298dfa 0x275424b42cb84b6 0x10bc2f184110ed2))))) (q (q (q (q (w 0x8c4c3822c865f 0x1b1400087fe8697 0xd2c02f832f06a3 0x4d408e801912a6) (w 0xd42197c2cb0272 0x20321a8c2cb0696 0xd2c02f83510a22 0x61c19783c5048a)) (q (w 0x47409a813b0596 0xf9431642cb8032 0x2440686c112ca 0x1ff408a89fb0dbe) (w 0xb2e01182cb00b6 0x1ffc000841307cd 0x168441082790172 0xb2c4a986c10032))) (q (q (w 0xa9c24a815a8003 0xfca00cc0c70826 0x11144ff415b843e 0x1f4426142cb885e) (w 0x2672197c6a70d3e 0xf4423434b88fa 0xd6e10f85a886a3 0x19721aec1290acd)) (q (w 0xbbc12b43878002 0x44610a811084af 0x158a10ac157002d 0x10c10d42ef8172) (w 0xb0e16187568087 0x4612780110499 0x22076c0ed1019 0x42a092c80d024a)))) (q (q (q (w 0x7fc0f440c5818a 0x4042c2851702de 0xab40e681e68203 0x133a0f3c287046e) (w 0x15240d3844701e6 0x17542c581e702fe 0x3240ba81730a32 0xfcc12980cd01fe)) (q (w 0x15dc2b5821f018a 0x106c2fb84150a4a 0xd5c24984ce81ff 0x4042ea82370476) (w 0x18640d381ad0a32 0x25407e85a90ac6 0x15dc2fb80ff012e 0x87c20a841b0ad6))) (q (q (w 0x3fe26f811081fb 0x1ea088c2c10651 0x1a2c3b6407b843e 0x8c11e82d282e7) (w 0x7a625482ca83cf 0x302021c2010085 0x30601e80890b02 0x1a9c239838d0d3d)) (q (w 0x1ffa100c6a50c46 0xb8c230423d911a 0xca60928550849f 0x1114269822d12b9) (w 0x16840a886b30b1e 0x3061cc82e30182 0x16542c780430011 0x8b635785510d66)))))) (q (q (q (q (q (w 0x304116815103f1 0x109c20d85230bee 0x259c17183610ca6 0x8c12781871322) (w 0x3041bb422d821a 0x109c20d85230bee 0xd84329822d071e 0x259c17183a5079a)) (q (w 0x8c12781871322 0x10ca060c5cf021a 0x61c1e2422d85c6 0x106c10f85e8873b) (w 0x16842c786b7088a 0xe9601e8378873f 0x163c22282470a0d 0xe641b086530b42))) (q (q (w 0x93c0c3899112ce 0xef401e831e874f 0x4941d4c3610ca6 0x93c06083cd0112) (w 0x2241d443ab8aa2 0x154412780c1079a 0xe3c1e683768753 0xe9c0e782e30756)) (q (w 0xa7435b43a78b9e 0x2fc08581af0172 0x5c42d0858f01da 0x22435783a7007a) (w 0x8b42a8824f05c6 0x3b601183a90d66 0xeac0768059063d 0x3061e6824f0182)))) (q (q (q (w 0x7441cf409f813e 0x8b43f589530d66 0xd84329810d07fa 0x30404f839905c6) (w 0x203411e86c481db 0xe641b0865302e3 0x5c2076c0ed064e 0xd8432980ed067a)) (q (w 0x2fa076c3270732 0xa7c2d086b7035e 0xde401e8113094a 0xb8c0a881550fd6) (w 0x8b42c7809f0d66 0x3b41e6851f0d5e 0x5d4280409f8182 0x306359858f0b42))) (q (q (w 0x7e010801f0729 0xfaa010c5cf05e9 0x173c3d140ed8b9e 0x46e2e7811a8227) (w 0x177a0b8c5cf0775 0x173c154422d8b9e 0x93e2e782ba847b 0xc5a14ec5cf071d)) (q (w 0x173c18a42a98b9e 0xbd62e783188577 0x91218ac16d08c5 0x27c01b4317878a) (w 0x22411e4037916e 0x55c10a89608633 0xdc089880e842b 0x41a18fc7db0227))))) (q (q (q (q (w 0x134a067c04b019e 0x8b20c5c4670316 0x253c097422d87f6 0x4be01e86c10aa2) (w 0x612105c33d0415 0x75c0b281d303ea 0x5942fe403b8076 0x8415d888a82cb)) (q (w 0x73c1e941859046 0x61641182bb030a 0x6141aa882302a1 0xc3427c418582ae) (w 0x1aba0e7c48308ce 0xb0432741118222 0x1c220e9c9d70c9a 0x1b920ebc6f30582))) (q (q (w 0x11f41f282dd004a 0x1bc408e80a303ae 0x4ec329862703a6 0x8c02d86910dd6) (w 0x11843774025870e 0x69415581d90932 0x107449388490a12 0x121c08886f50c1a)) (q (w 0x1ab427e826d09fe 0x13bc37286710dce 0x184c40d87ad1252 0xcc42e285c70b92) (w 0x9423281d707ca 0x4ec09a82450dd6 0xe1c34886f103a6 0x194c1b0805b023a)))) (q (q (q (w 0x9613a82d50046 0x1f202dc4df0155 0x148c1c080cf0b0a 0xb54213843f077e) (w 0xe0418140a3804a 0x25c1b5836f0a26 0xb5421383bd0b5a 0x9421340ab804a)) (q (w 0x74e22287888223 0xefa0ebc02507ed 0x4cc4fd41d9804a 0x7ae01281ea84eb) (w 0x41a084c0250211 0x941284107804a 0x936012824c84a3 0xef2129c02504a5))) (q (q (w 0xb540d842ab804a 0xaee01288988363 0xfe2160c02507e5 0x9430842dd804a) (w 0xcc601284148607 0x10921aac0250835 0x94217436f804a 0xe3e01285b0870f)) (q (w 0x1a1cac2d50a29 0xb5428c400785aa 0xea616a851a874f 0x166a1d5c2d50a85) (w 0xb5417343bb85aa 0xef616a850e85cf 0x10e21dfc2d50a25 0xb541da43c9804a))))))) (q (q (q (q (q (q (w 0xf3616a86cc876b 0x10fa1eec2d51271 0xb540da43df804a 0xf9e0128500836b) (w 0x14420a9c2d502a5 0x9429443eb804a 0xfd616a855a87e7 0x18521fbc0250a6d)) (q (w 0xb544fa43f9804a 0xff6012854c87f7 0x89a208c2d50b09 0xb542bf422785aa) (w 0x3ae01280ea8827 0xc92109c2d50425 0xb5420b4325804a 0x105e012854e882b))) (q (q (w 0xede16a8025076d 0xd0a146c0250519 0x941904343804a 0xf1e01283c68643) (w 0x20a17cc02505f1 0xb542bd4083804a 0x2ee16a80ba8837 0x1272212c02509d5)) (q (w 0xb540014427804a 0xcce01283328007 0x21a217c2d51331 0x941824087804a) (w 0x9be16a826e860b 0x18fa21cc02509a9 0xb541a2443d804a 0x2d601280b4868b)))) (q (q (q (w 0x6a21fc0250b25 0x1200dc2d5004a 0xfa002c2d5004a 0x9400e403f804a) (w 0x1060128040803b 0x20616a80250101 0x1f205ec0250179 0x94046407d85aa)) (q (w 0x1860128060811b 0x1fa037c02500dd 0x94060407f85aa 0x80601282008183) (w 0x18a0f4c02503d1 0x941ae4063804a 0xe7e012839e86bb 0x182a0adc02502b5))) (q (q (w 0x942cb4449804a 0xb2e01282ca889b 0x402228c02510a1 0x42080c2d5004a) (w 0x9407e4011804a 0x9405840fd85aa 0x9601280ce8163 0x33e16e80ff0581)) (q (w 0xff2001c11f0005 0x43420040ff86f6 0x26743eb838685ab 0x114e1de851687fb) (w 0x542233c1bf12ad 0x224411446b857e 0x2014239c25308e3 0x5b435b821f06aa))))) (q (q (q (q (w 0x5540a882df08f2 0x120e48581c488ff 0x55423f86f90302 0x11fe0a882e105be) (w 0x6040e281d50381 0xb7c0aa847f08d6 0xb3a0c0c15105c2 0x288c23c81b9033a)) (q (w 0xfa0cec2df12ae 0x374214403f8706 0xbac17688711026 0x29206ec1510302) (w 0x132c239410f821e 0xe3c1aa8427100a 0x25ac360832d021e 0x11e42d0816d03de))) (q (q (w 0x694233819d12ae 0x54416f82e302aa 0x103c01186b30302 0x1ffc06e86c5101a) (w 0xd941bc872681bb 0x111405f8427007a 0xb7c0d285a10182 0x163c359815105c2)) (q (w 0x120c46f86af01ba 0x8c0aa815105c2 0x1acc0d280be821f 0x544170848305b2) (w 0x3742c7810f02aa 0xfb41e741818d5e 0x11c17682e9026e 0x1abc0c0803d01ae)))) (q (q (q (w 0x25aa023c36102a2 0xb6435981a50ac2 0x43c0aa82e10906 0x1c9c35780dd0b1e) (w 0xaaa023c151008e 0x164092855108e2 0x25442a8896b007a 0x35e02381510e4e)) (q (w 0x34430c80230df1 0x1ce40df86b7021f 0x6941c385e3060e 0x163c06b804702a2) (w 0x3d2092c6c501ba 0x23f414b8293015a 0xb8c00a80a5079e 0xea400d8655027a))) (q (q (w 0xcb42dc801d0b32 0x16340a286970b42 0x4442de836102aa 0x35c06e8151008e) (w 0xf6441f40158d8a 0x15bc11180a3015b 0x22403a8235000e 0x3442b48225047e)) (q (w 0x5140d280150d6e 0x54436280d70b1a 0x12c3178125101a 0x54406b8045009e) (w 0x11ac0008046802b 0x54400a86991366 0xea400d852081eb 0x210c12981770262)))))) (q (q (q (q (q (w 0x34c0638599101a 0x186410f80b90052 0x6fc35b894d0d66 0x178c40283070e72) (w 0x1a6407a838706aa 0x16340a281a5002a 0xf406e858f01ae 0x560a880470d8a)) (q (w 0xafa00dc11d11d9 0x2e406c86b70c32 0x5440d286b30036 0x19a00dc94d002a) (w 0xec0c4806b003e 0x4a4106865503ee 0x1664011880d13be 0x3740a882eb0036))) (q (q (w 0x47401e80d706c2 0x1b200dc047002a 0x19540fb81890726 0x20340918023041a) (w 0x154408e82eb05d2 0x37406b8361003f 0x1143178151008e 0x54400a801b0aa2)) (q (w 0x7a00ac03d01ae 0x224056401b807a 0x2e420483c903b2 0x18bc00d88711026) (w 0xd8400a8551008a 0x54406e804701ae 0x10a200dc1510e5e 0xbb4438881301b6)))) (q (q (q (w 0x54400a801b05d6 0x8fc1538598802b 0x168200dc0b901b6 0x165435d87410106) (w 0x5543ff88130812 0x54440680d705c2 0x16b442c873c803f 0x5406b832d0222)) (q (w 0x11c0a886970b42 0x9a2014c01f0d8a 0xa417181550046 0x43c2a8403b82a2) (w 0x3dc13a803880cf 0x166415081350846 0x87c05c80c702fe 0xbb401186b30c32))) (q (q (w 0x6ec198852505d6 0xe1c2f183070e72 0xa435b803b00ce 0x35c00f86c5008e) (w 0x6940a880dd0b1e 0xbd2014c1510e5e 0xf1401b82e504ae 0x67c208807c8073)) (q (w 0x1dec2918801004a 0xfaa01dc40f0dc2 0x16b41be836b0692 0xef403e40478222) (w 0xd9c1b5800f061a 0x19e01280cb07e2 0x762035c40f0849 0xeaa036c3ab07b6))))) (q (q (q (q (w 0x9420880a307b6 0x1aa2041c1110a46 0x1542051c6670246 0xf9419040ad8246) (w 0x1652063c6410c36 0x1b12069c6c10606 0x34a06bc7ff081e 0x258a034c0d700d2)) (q (w 0x96c2cc80230492 0x1a6056812900d2 0x1ffc1f284e10871 0x1a401186b30dbe) (w 0x2b6094859880d3 0xf94136815b019d 0x1b7c35b8089013e 0x4b400489030cca))) (q (q (w 0x1a9a004c0230d66 0x46c35180cf8686 0x48c0738121132a 0x2b400480a304da) (w 0x34e01186b300d2 0x11ec1e8831504a1 0xcc419080cf0aee 0x48c07380d30112)) (q (w 0x2b400480a304da 0x2601186b300d2 0x15ac15181ad0201 0x31419885630c32) (w 0x1a601186b301fa 0x3f403482a50ac5 0x1482034c0230d66 0xe6417c40098012)))) (q (q (q (w 0x26004880c8147 0x145a056c0790edd 0x6b426783bd08b6 0xf2c0a4821f034e) (w 0x33e1df859c818b 0x129412d83fd0e71 0x11d439a847d02ea 0x249439e86af0306)) (q (w 0x5ac15a82d3041a 0xb8416f82e50046 0x2bc12a87410052 0xbfa057c823079e) (w 0x87c395840f01a2 0x1c3c07082bf0e86 0x844337828b0542 0x1a643978741015e))) (q (q (w 0x240af80af8046 0x34e08e80230d66 0x3dc13e80350dc5 0xadc371403585a6) (w 0x38c01a40db856a 0x47400480d301b6 0x1b14207880c806b 0x2da01ac409006a)) (q (w 0x55416782630342 0x10dc169827d02c2 0x8c35980af101a 0x2de004811d01a6) (w 0xe6410f82470609 0x374177840081bb 0xa840aa86b712c2 0x1acc2048035016e)))))))) (q (q (q (q (q (q (q (w 0xfe436f40358046 0xa8406d815512c2 0x2de01a80d30046 0xb74160863d0609) (w 0x1b8c35b821f09c2 0x1acc0aa86df12c2 0x9f413180d30046 0x2408e80b705a6)) (q (w 0x1acc00480af02c2 0x2a205bc11d0046 0x28c13440dd82aa 0x244c06886af00d2) (w 0x5542c681450b2a 0x1b140b086b70aa2 0x2bc07282d304fa 0x47401186b30012))) (q (q (w 0x28e05b803501a6 0x34410f82ff0dbd 0x38635b81550152 0x1824074805b1425) (w 0x12e42df85b70a4a 0x16e35b80d102aa 0x1b143d580e101b5 0x28c15082b50aa2)) (q (w 0x8c3598035016e 0x79c117403581a6 0x5840aa8a17132e 0xd40bd82b304fa) (w 0x8c3598009015e 0xa6201ac0d3023a 0x58c1078a37132e 0x47401186b3015e)))) (q (q (q (w 0x28e004803501a6 0x3f4040887f0b41 0x39401186b312c2 0x16340aa8a370d6e) (w 0x265c06e40b7828a 0x2dc36280d100d2 0x16542a8858d028a 0x39405181630d6e)) (q (w 0x8c3598009015e 0x1abc10780d3023a 0x292051c035041a 0x103c034805b0732) (w 0x16340a286c501a2 0x16540aa880d016e 0x15443d580db0d6e 0x28c15082b3056a))) (q (q (w 0x34c01a820d0d5e 0xd607280230d66 0x16642a8811f1019 0x2a201ac329006a) (w 0x208c02dc1550fd6 0x1a600480350136 0x26c034882302c5 0x1b7a034c009006a)) (q (w 0x1740c18463051a 0xd403480230ff6 0x2413f8263023a 0x244a02ec83707b2) (w 0x26c411805d02c2 0xb34004827f006a 0xa6418d839e80bb 0x554014814f08c2))))) (q (q (q (q (w 0x23ba051c3990332 0x15402b830b02aa 0xf4c1eb848f00ba 0x9fc16480a30bb6) (w 0x1acc04d88230ff6 0x2401a80690046 0xfcc2c74055823a 0x1b7c2ca831b09c2)) (q (w 0x208c0aa87ff029e 0xf04077405d8136 0xf6436d80b30146 0x200c02a815f00ba) (w 0x8c359809b1046 0x474004803500d2 0xd404d882302c6 0x15d435240098012))) (q (q (w 0x7c435740358d2a 0x1760b1805a80ab 0x1b7c136815b057e 0x35a034c6b70d66) (w 0x5f41938409113e 0xf402b86c110b2 0x224034409b8012 0x26c12c81190a42)) (q (w 0x150408885ab1002 0x4cc35b894d0b2a 0xf540b883d680d3 0xf2436c82f88137) (w 0x29613584fa8147 0xf22054c3990609 0x16b420680670106 0x4441f083eb0a46)))) (q (q (q (w 0x1b4c3a683c70706 0x19e3c480090eea 0xf22057c04f07b9 0xc421340b38196) (w 0x179c357402f805e 0x2de1b288948063 0x34e011820902c9 0x36e0bc83a70aad)) (q (w 0x42a06ec7af0ead 0x15541df804b019a 0x97c129826b02f2 0x3861988577043e) (w 0x7aa071c38b07bd 0x175a072c149028e 0x1de2074c44b0752 0xd8c1a940ef9442))) (q (q (w 0x2240c240f587d6 0x1bdc0cf808281ef 0x20041c487170e42 0xec38540838222) (w 0xf2407a8173081e 0x3d60888523020e 0x1c52030c3d900c1 0x7b41c740838106)) (q (w 0x1c5c390871b04e6 0x71c1c4840f0bca 0x32e06e80d10196 0xdfa07ec03d08a1) (w 0x157a080c37d0832 0x182085c1b7074e 0x4441ef83910b5a 0xda2030c3850662)))))) (q (q (q (q (q (w 0xfd4027838105f6 0x134c22385d5074e 0x10042018399064e 0x229a087c4910812) (w 0xd1208cc45708b2 0x4040cf83bb07b6 0xd5c0c78010823b 0x4742ac89e509f6)) (q (w 0x87c27081c300fe 0x102405c82d48243 0x224091c1d90792 0xdc08683d91136) (w 0xae40aa821c824b 0x42604b81088253 0x2be15580af0791 0x2bc04b80950751))) (q (q (w 0x4c61528290825b 0x132c26481cf058d 0x234c1dc82250816 0x75c2ff802d0056) (w 0xd542ec81110b7a 0x14ac2a983348267 0x762178053003a 0x34420987590a2d)) (q (w 0x4f60258106826f 0x4442de80d101e9 0xa1421a840081eb 0x138421285050812) (w 0x20ac01041458172 0xce432f8323053a 0x208c38186390122 0xfc3b640218112)))) (q (q (q (w 0xf64051403f8f22 0x1042051c40f0576 0x10ec2f5414f8336 0x25bc38841198232) (w 0x426027810882b7 0x1b820b2c0a30ea9 0x5240a686d30a8e 0x6340a380da82d7)) (q (w 0x1d3400c867a81b7 0x171408e87628033 0x1d6436181d7015e 0x1d843ab87450ad2) (w 0x171406540af8ad2 0x4aa065c1d70792 0x103c13485bd06c6 0x1c8c08882ab0892))) (q (q (w 0x1c4406581570e26 0x8c05787150e26 0x4b41ee813c815f 0x1b0c3ac8763023a) (w 0x75c2e280f50ec2 0x2034065c1110a46 0x592095c0970046 0x4ac3a287470a7e)) (q (w 0x1c4209ec0af01f6 0x4f435a87130106 0x1aca057c023015e 0x2be057813d8046) (w 0x324361800d01c1 0x4141298a4f0a7e 0x3ec15583c90ad2 0xd5440281110a46))))) (q (q (q (q (w 0xd6c0084105843e 0xab40ac826709ca 0x1d243a380030146 0x16242aa812b0ea6) (w 0xac20883bf074e 0x18642b181490396 0x201423280d1087a 0x25410f83550bee)) (q (w 0x32c3a24011812e 0x41404b80110eae 0x4605784650046 0x2cc1de807d00d9) (w 0xe2408480250106 0x1c543898711033e 0x4438b86b50e42 0x75c08885c50a46))) (q (q (w 0x3d437f40118046 0x8c37b86fb0dfa 0x482008c01100db 0x6dc04983af0c6e) (w 0xe540fa855d041a 0x6940e5802b007a 0x18642b181070292 0x171404b809501f6)) (q (w 0x148c21d86090bfe 0x1abc1aa88050222 0x138c273879680fb 0x104c22d83810756) (w 0xbdc15884d106da 0x16b41e983d50732 0x20e1aa85f70222 0xeec26884e30f2d)))) (q (q (q (w 0x1b5c1ee82db07f6 0xf7c0ec80ef0702 0x11c04183d9078e 0x119403e80cd0206) (w 0x18410f80970112 0xd542fb843b0bfe 0x5f41d9841e80fb 0x81c08c8081078e)) (q (w 0x11440cb816f039a 0x15b405583370a92 0x104c06685a50b82 0x2f402383e307ba) (w 0x15ac03e805101ca 0xcc403085c50a46 0x119410f843b0222 0x11e04b809507de))) (q (q (w 0x12c083815b0835 0x1c5c391811d0752 0x148c2d6819f0d6a 0x2540eb81110b8a) (w 0x20340238721012e 0x38406140478022 0x94c0b6814703ee 0x11402780c90d5e)) (q (w 0xf241188805007a 0x119410f83550556 0xea408e872280a3 0x7dc0b682530442) (w 0x13c357862b041a 0x201401e804b008a 0xd5415582310b8a 0x1c8435a871703ae))))))) (q (q (q (q (q (q (w 0x1b04406804700a2 0x7642048128808b 0x43413d83d9101a 0x11400880f70112) (w 0x43410a8340808f 0x441e480b90046 0x12c11886ae8097 0x93a025c047008a)) (q (w 0xb5432583d90842 0x2e440e810d0246 0x12c3a380fb0792 0x460088045008e) (w 0x97c06480db04a5 0x4409e4045843e 0x22441184328023 0xdec1ef40478022))) (q (q (w 0xc241ec837701ba 0xaac1e4803d006e 0x13e02380110097 0xc2401e88650739) (w 0xd441ef40518556 0x14400840618556 0x186184806080a3 0x11e0238051009d)) (q (w 0x4402381251019 0xf421e86c4808f 0x11c03080890236 0x13e008803707b2) (w 0x46c01e843d0ead 0x11c027804b0112 0xaec391404b8022 0x1c4c008803707b2)))) (q (q (q (w 0x12c38a804b008e 0x9b422e84fc8023 0x202400c403789c2 0x27f200cc81b1052) (w 0x24008404784c6 0x276c2a3870a8023 0x12e1f487050e0e 0x5d43b8807f0f0d)) (q (w 0x87c1ad8241028e 0xd5440281af0096 0x8c00883310ad6 0x2043c3404b8b42) (w 0x7f4113404f8ee2 0x8c4b0405183fe 0x12c0088061889e 0x28c385404b8d5e))) (q (q (w 0x1f633e86fd0dfe 0x20203fc0230096 0x17cc0e386c30eb2 0x1154234408181a2) (w 0x1764027805108ae 0x6bc192814b06aa 0x1e4c051875e809f 0x124027876b0107)) (q (w 0x16a408380970496 0x44429180810792 0x1abc2d0801100fe 0x1012025c0090096) (w 0xc9c26988790732 0x7a444a8289050e 0x258405c870307d2 0x75c30487070b42))))) (q (q (q (q (w 0xdbc2f083550bee 0x8c3858011089e 0x7a40d28944809f 0x1c1c381804b0b42) (w 0x258401e80110046 0x148c385804f020e 0x44011844f0222 0x8ec2408452809f)) (q (w 0x134c267818b00ee 0xd542fb85d901f2 0x1fe04483310a4a 0x13e011804f00f9) (w 0x1e1c25481450f09 0x17dc0eb86090022 0xec41d0407d86aa 0x1114040c4d3099e))) (q (q (w 0x25c1ee85b500fa 0x32406883550bee 0xb2a03ec16b043e 0x133c07984ab0356) (w 0x341d38045088a 0x1f4155825f04a6 0x17dc40281dd02d6 0x87c06480cd06aa)) (q (w 0xd542fb821f0116 0x113c01189610022 0x44027804b0b42 0xa1c188849a801b) (w 0xfec04e83eb02fa 0x75c30485c50b4a 0x12a43ac836f0bc2 0x3c4178a4e808b)))) (q (q (q (w 0xf7404b81770556 0x1b0c25485cd008a 0x343db85f3038e 0x20342d080d1019a) (w 0xd542ec81d70bd6 0x292006c011009e 0x145c3c284e10912 0x1e043b887870546)) (q (w 0x1c2d98081088a 0x72c0a481b3077a 0x25842b1821f0c32 0x75c2ff802307de) (w 0x1e1a003c3550bee 0x762022c75b0146 0x145c1ec848502e6 0x104422d823b00fe))) (q (q (w 0x11140e581b3099e 0x17642b1821f0c32 0xf2404b83550bee 0x5f4300805280fb) (w 0xe541d4852d07f6 0xb4015849a80a7 0x28c2e6875900a6 0x75c2f585c50952)) (q (w 0x148c083836f0bc2 0x53c1d5402d8222 0xedc1f083db0746 0x1d8c3bd84170f2e) (w 0x16840b5807d005a 0x4442de880d03ba 0x20c1e48097012a 0x25404b8007008a)))))) (q (q (q (q (q (w 0x1684227800d0792 0x44027804b101a 0x43c0be40078012 0x87c374833d0e96) (w 0x32406680b9042e 0x17143c086cf0ee2 0x17dc08885ad03ae 0xbca006c78706aa)) (q (w 0x1c0c00680110e6a 0x1d9c00887b70046 0x232006c0070022 0x40c116885905a2) (w 0xc9c08885ad0112 0x91448f80928097 0xf40b681e11262 0x17ac02582ab04a6))) (q (q (w 0x87c1aa88050876 0x34c4d5800d034a 0x2e4374833b067a 0x12e0038011042e) (w 0x1d3c096811d0f21 0x12c36b87770f26 0x2e400386e9067a 0x10ec2e28217019a)) (q (w 0x34c19f404b8022 0x1cac0088217000e 0x8c35980d10096 0x22409782aa8097) (w 0x21c407d820b047a 0xf841ed82c6809f 0xf742eb80050896 0x1b0c1aa85d90196)))) (q (q (q (w 0x11f447380d10eb2 0x20ba002c1d70bd6 0x25c0bb82ab001e 0x293c00283550bb2) (w 0x124402785f3038e 0x1c025800d0172 0x203401186b30046 0xac0e5810a800b)) (q (w 0x158c30c80950292 0xb9c04c400d8016 0x239c1ed826f07c2 0x270423e84f91386) (w 0x8c35887010e12 0x89411f8075054a 0x34c4d5870b034a 0x10ec2ff85eb042e))) (q (q (w 0x3438387030016 0xf240888523020e 0x12440ee80050022 0x23f2007c023000e) (w 0xf640ec84090fb6 0xf24044810d04f6 0x1c0028011001e 0x110c21683d6801f)) (q (w 0x343b68961021a 0x148c2ec8089020e 0x1dac08883550792 0x8c00786ff0ece) (w 0x1c0ee84910022 0x80c109400f800a 0x131425f840b07c2 0xe340d186010856))))) (q (q (q (q (w 0x11f41b08133003a 0x17ac2e2870900da 0x1c04381800b0876 0x1bfc37e84170d62) (w 0x4442918107001a 0x12440ee80110792 0x41c00687070046 0x8c08883c90a46)) (q (w 0x140ee80070922 0x28c3ff400d801e 0x76002800f0d8a 0x175c498844b11c1) (w 0x94075812d0c6a 0x41c01e83550bb2 0x8c37f81110a46 0x92c11240258d8e))) (q (q (w 0x251417b81a5105e 0x1e9401287470136 0x1d9c3b587570eda 0x41c01e801d0dfe) (w 0xf2429185d90112 0x3c006811106aa 0x1c24880110046 0x27441294005800a)) (q (w 0x2a401f400d8462 0xf2c13382390ea6 0x86c1ab81a70322 0x2042238175017e) (w 0x3941ee85d70b6a 0x124406680c90206 0xfbc198856b0bee 0x85c25a800d012e)))) (q (q (q (w 0xd54402821f000e 0x8c00880050d5e 0x145c1308752801f 0x69c2088357046e) (w 0x1afc3a489d10092 0x2f408385630c32 0x8c25a800d001e 0x44429186af000e)) (q (w 0x85c0028355100a 0xb4a007c21f0022 0x50c10d81fb03b6 0x40c07881a504c6) (w 0x94c12083570c66 0x1edc2f988410086 0x2014357802301a2 0x85c198856b06aa))) (q (q (w 0x28c200ec21f0022 0x1d841a78003066a 0x312001c7910ef2 0x168c11b800304c2) (w 0xef41ca83570b12 0x5240d381e303be 0x186404a80970092 0x2f41e481070ac6)) (q (w 0x124410f800f003a 0x148c0eb86af000e 0x17dc40281110b7a 0x1512001c00506aa) (w 0x1d3c007c28900a2 0xaa4006874b0e92 0xaac118803d009a 0x2e406688710632))))))))) (q (q (q (q (q (q (q (w 0xcc42b58355100a 0x235c0768656801b 0xb940ec84090fb6 0x9ec4b0810d07b2) (w 0x2f41e480890122 0x99c527400d801a 0x69c0ff824d026e 0x25c05f821b0512)) (q (w 0x1edc1aa88050206 0x1b0c01180111082 0x134007401d81a2 0x1d6400e82ab04a6) (w 0x3343db85f31082 0xd54402802301a2 0x3e00883310ad6 0x1d4a00ec14d01d1))) (q (q (w 0x1d3c4e8846908fa 0x2f41aa85d90e96 0x26c0ba895e804b 0x12400e80250042) (w 0x22404a8097007a 0x3c21f83c9020e 0x12440118003001a 0x44429186af000e)) (q (w 0x4400283550bb2 0xf840714003901a 0xe001813c800b 0x5b411f804704a1) (w 0x20140fa81f7034a 0x24001400786aa 0x25406783008007 0xc35b400d812e)))) (q (q (q (w 0x1d1400c87548007 0x2e44838550801f 0x26541ba40118006 0x13d4224832706f6) (w 0x6634f869d0d56 0x1c8c20782590169 0x1a00ec7150e26 0x110c1344007841a)) (q (w 0xa7430c8547040a 0x8340fa81e5034a 0xdbc2f0802300b2 0xc35586a70d2a) (w 0xa4423280608043 0x1abc01a835b054a 0x1a9c35580850042 0xc34686950d52))) (q (q (w 0x17840eb86090bd6 0x11842d0801106de 0x1abc15e87fe8043 0x9742cc86b7000e) (w 0x8433280570112 0x168400883310a4a 0x16f400c402188c2 0x13cc21340198222)) (q (w 0x6bc1348443089e 0x7400386af06b6 0x199402b8089013e 0x11842d080210032) (w 0x1e00180230022 0x85c2698399063d 0x18640d284a50886 0x1a541aa85f7043e))))) (q (q (q (q (w 0x68c3c34011867a 0x660ba80d505e2 0x1c7200ec02308bd 0x1c4c31587230346) (w 0x259401b86de8043 0x2e408a80890ffe 0x25842d086b706b6 0x254c3578023089e)) (q (w 0x10cc001855108c2 0x130c032849a804b 0x1abc3cd81af032e 0x118409385a112a6) (w 0x1a7c38a876f0ed6 0xcc42b58003004a 0xdbc2f081d70bd6 0x68c3554025800e))) (q (q (w 0xae34e86230d4e 0x9c08b801901f9 0x61c1ad83c50172 0x9a404f80b0806b) (w 0x7422780270032 0x16844a986af006a 0x8c010802b08c2 0x15ac08888010006)) (q (w 0x1c0eb85eb0662 0x8c359880d004a 0x28431883ea800f 0x1d4c43982808033) (w 0x11f447f401d8e96 0x17ac36f87ff0b1e 0x17dc10f801d03ae 0x1adc10f808b06aa)))) (q (q (q (w 0x762d083550bee 0x72012c0d702f9 0x764068461000e 0x118400e818708dd) (w 0x9e0018550803b 0xfd43f881c302b9 0x5f4254848909ee 0x1aac31483c7033e)) (q (w 0x1a5434d86a70d52 0x44440086a10d1a 0xd60eb86090bd6 0x7600e802312c5) (w 0x3c22480690489 0xdbc38887550e8a 0x4444008024801f 0x1ea42a584f4804b))) (q (q (w 0x1e4c3af82bb065a 0xd42de800f004a 0x3e2d080030222 0x20342308007003a) (w 0x25aa003c0230d66 0xbac174837111ba 0x1c0148686803b 0x241c1cb8648804b)) (q (w 0xbac174835b0172 0xa64a886af06c2 0xed200dc01b080d 0xe2c138844d0262) (w 0x112420785e50656 0x12a424d801b0e56 0x18242ec85e10e86 0xdbc400856b0bd6)))))) (q (q (q (q (q (w 0x44419881d706aa 0x1cc435c82e105c6 0xa44a886af035e 0x3a00dc73d0e5e) (w 0x1c9c0be840907fe 0x168408888010036 0xb84171873d004a 0xc34c870f0e5e)) (q (w 0x2e40084007800e 0x3e19e80030806 0x3c35d8113042d 0xe6c2cf400f867a) (w 0x186420b838b0066 0x27841a6834700e2 0x4442de86a10cd6 0x188c07383c28023))) (q (q (w 0x2004008813f0282 0x12441b080070222 0x1a74353869f0d2a 0x2202007c00f0006) (w 0x12d424f86bd06b2 0xe410b4011867a 0x3c008c1390022 0x654319401b800e)) (q (w 0x6543af40258c86 0x87c012838d0f26 0x2004292808f0042 0x135c088833107d6) (w 0x3c09a813b0036 0xb0c056401b800e 0x1c5433f821f0022 0x1c00781350036)))) (q (q (q (w 0x3c00e8698801f 0x1074499400f8006 0xa8c132807a8023 0x80c1fd86af0a3a) (w 0xc4c0fd890d0326 0x80419786010786 0x4433581410c46 0x1aac04285310c8e)) (q (w 0x15dc29285eb0c12 0x44419881d71002 0x1a3434a869f0d4e 0x3c00380030d42) (w 0x4625480108037 0x18ac33a838d0665 0x166200ec71d0e46 0x75c30487ff0022))) (q (q (w 0x4432140218b2a 0x8400e4011871a 0x4d409d800f0b42 0x3e40680070036) (w 0x1c355853112d1 0x1a9c1e381111002 0x3c001869b0d3e 0x166402088388037)) (q (w 0x21c1f58a4714a6 0x4ec12281350272 0x3e00780070036 0x18c2f683991309) (w 0x1dbc03c80b90eda 0x19fc10f83550bee 0x6c09a800f0e2a 0x19cc286400f800e))))) (q (q (q (q (w 0x188432286810d12 0xf7c19988388037 0x187c23e80c68043 0x843e7838d0c82) (w 0x1ea41ae401b8036 0x198c34280258f26 0x4e409d81350036 0x8200dc007004e)) (q (w 0x4ec09a8599062e 0x6c2a881570272 0x2034001800f000e 0x182400880208007) (w 0x23c1ef400f83ae 0x94331401186be 0x4d400e8011001e 0x1c01381390276))) (q (q (w 0xe40680030b42 0x1aba003c1f30d5d 0x17c4357400f83f2 0x6e0ee81d08023) (w 0x1aba00ec9ad0d5d 0xb143574017802e 0x600086ae8043 0xe09e80090005)) (q (w 0x1f4a012c1d30f01 0xf641ef4027895a 0xce14180028053 0xd60018217002d) (w 0x5e0018155002d 0x5f41b280bb0829 0x1e140f48796806f 0xfe08f85508073)))) (q (q (q (w 0x1c2c35586e1006d 0x9dc21388cf08b2 0x171422282cb03d2 0x1f5c198839103ae) (w 0x1600283870bc6 0xde3c380410e95 0xd8c05d4005800a 0x9408e8333084e)) (q (w 0x1ddc3a786a70f26 0x171400287070dae 0x16198839103ae 0x59a01cc0390f21) (w 0x3c003899303f6 0x1662003c34b02da 0x1bc43082a1127e 0x1c3c384a909c2))) (q (q (w 0x17ac2ca80030dbe 0xe1c3eb81d70c12 0x10e1478002801f 0xaac039802f0369) (w 0x72402a803d020e 0x13040b6801303f6 0x11f41a588cf0c52 0xe440eb85eb088a)) (q (w 0xcc1c387d70662 0x9a002c005006e 0x121410c886107b6 0x90c080819f0aca) (w 0x1e043c980250116 0x171400287070e9e 0xe1c3eb81d70c12 0x5f2002c3550bee))))))) (q (q (q (q (q (q (w 0x143a98791125e 0x3c0218599007e 0x75c2e285a1101a 0x1aaa002c017003e) (w 0xabc001400f83d2 0x7e0de80028027 0xa013c0df0005 0xa6c001402f81b2)) (q (w 0xde14f80028067 0xa01fc2950005 0x9e400140439042 0x6e00d8002808f) (w 0xa025c2d70005 0x24f400140318062 0x13e17e8002809b 0xa010c0210005))) (q (q (w 0x4400e40018002 0x1dc1f484d28007 0x16a008c09500ea 0x1400b844f0452) (w 0x12a403540058046 0x1c2a00bc75b0f0e 0x5a00ec70303d2 0x1fac01b4007800e)) (q (w 0x1124385401782a2 0x110201bc31d0dfa 0x11b415d8097075a 0x105c0e784cd0496) (w 0x22c01287930792 0x1a9c3af87070486 0x168400387770f02 0x17ac36f83610172)))) (q (q (q (w 0xe1c3eb81d70bfe 0x54401a83550bee 0xaa003c005002e 0xc01e8993020e) (w 0xe442e2804f0062 0x14003833103ae 0x240a880170172 0x41c01e80208007)) (q (w 0x1419883910032 0x1e00180170172 0x1d8c3aa803b096d 0x16f423e87a1005a) (w 0x2541c387d70222 0x1e5a010c3c9012e 0x25401086dd005a 0x1d72010c3c9012e))) (q (q (w 0x114010878b00ce 0x1c2ca8019006e 0xc00b80b9000a 0x4011880d0012) (w 0x1a8c00786a48003 0x1c1400e87068007 0xe00186a6800b 0x148c083800b0791)) (q (w 0x11dc00040078222 0x664230801a8003 0xf340a9400b8002 0x1e344d28a38801f) (w 0xca00bc70b0f0e 0x2e00580130fd6 0xc92006c30f0019 0x544d5401382ea))))) (q (q (q (q (w 0x148c083821702d2 0x6600580b90222 0xc3434f83db001d 0x11f4417826b07e6) (w 0x5d4354884f0bf2 0x1a8c34986ab0d4e 0x1f5c00c868d0d42 0xe1c2f585ff0c12)) (q (w 0x3e119800103ae 0x76a00ac0150095 0x3c10b8015007e 0x2e40888523020e) (w 0x76c02540158016 0x1aa442b85f88033 0x4c50b890d0cde 0x1a8c0d2803f003e))) (q (q (w 0x640eb85ff0d4e 0x400780150d26 0x11a2007c00b042e 0x1b5c012885b001a) (w 0x360ba83870fae 0x13a422b84810361 0x111451c834b0072 0x1f5c00680170b42)) (q (w 0x4400380bd070e 0x1241e483550bee 0x2e40888523020e 0x2c007858f02ea) (w 0xfd41bf40078002 0x200410d84bd0d3e 0x5d41f3830f0222 0x1a8400181a902ba)))) (q (q (q (w 0x17dc355883109d2 0x1a9c240868d06aa 0xe1c3eb86a51472 0x400386a3001e) (w 0x77c07f8372801b 0x2254193800d007a 0xe1c2f186a70006 0xf9c17b86ab1062)) (q (w 0x1a8c0ba800f0d4a 0x32001c001000e 0xc34d86a7016e 0x1aac41883870bc6) (w 0x5d400786a507ce 0xe00080070d46 0x130c193822b08d9 0x12a444a81e303be))) (q (q (w 0x75c2f58707000a 0xdbc2f083550bb2 0xf4382870307d2 0x2f408386fb0e16) (w 0xcc41c880030d26 0x4005800f0172 0xe004802308ee 0x16543ff80410d81)) (q (w 0x2a002c80d008e 0xc00280078046 0x1b8c25383f6800b 0x17c0aa84a1048e) (w 0x5440af816302c2 0x1c0018027005e 0xbe421881d88017 0x10c406805f0182)))))) (q (q (w 0x29c013802f0172 0x4003800b030e 0x2400280230006 0xe171800180ba) (w 0x2002c2df0001 0xa41e7400785c2 0x1cbc00083830012 0x2e00085950e4e)) (q (w 0x2434c88b10555 0xe9400080050006 0x1600380050016 0x13439584490e85) (w 0x1c00180010e5e 0xc1bd83708007 0x1400480010016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h67 h69 h73 h95 h96 h107 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577457 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1192,(R (R Z2325 u111 111) u125 125),Z3860⟩,⟨Z472,(R Z1444 u124 124),Z2654,Z3955⟩,⟨Z729,(R Z1768 u43 43),Z3194,Z4042⟩,⟨Z961,Z2016,Z3591,(R Z4154 u120 120)⟩⟩,⟨⟨Z187,Z1251,Z2362,Z3896⟩,⟨Z565,Z1500,(R (R Z2748 u119 119) u125 125),Z3973⟩,⟨Z782,(R u98 Z1837 98),Z3335,(R Z4063 u124 124)⟩,⟨(R u82 Z1011 82),(R Z2086 u43 43),Z3663,(R u82 Z1011 82)⟩⟩,⟨⟨Z307,(R u82 Z1322 82),(R Z2461 u64 64),(R Z3916 u124 124)⟩,⟨Z622,(R u63 Z1571 63),(R (R Z2881 u55 55) u64 64),Z3994⟩,⟨(R u96 Z817 96),(R Z1901 u69 69),Z3464,(R Z4100 u124 124)⟩,⟨(R Z1070 u69 69),(R u98 Z2152 98),Z3749,(R Z1070 u69 69)⟩⟩,⟨⟨Z365,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 (R u65 Z1692 65) 98),Z2966,(R Z4015 u126 126)⟩,⟨(R u82 Z902 82),Z1958,Z3525,(R Z4131 u124 124)⟩,⟨Z1135,Z2240,Z3803,Z1135⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u96 Z1210 96),Z2329,Z3873⟩,⟨Z512,Z1464,Z2665,(R Z3959 u124 124)⟩,⟨Z749,(R u107 Z1789 107),(R (R Z3201 u61 61) u64 64),(R Z4048 u124 124)⟩,⟨(R Z967 u67 67),Z2025,Z3598,(R Z4158 u120 120)⟩⟩,⟨⟨(R u1 Z205 1),Z1268,(R (R Z2381 u112 112) u126 126),Z3901⟩,⟨Z590,Z1519,Z2755,(R Z3979 u124 124)⟩,⟨Z790,Z1854,Z3347,Z4083⟩,⟨Z1027,Z2096,Z3682,Z1027⟩⟩,⟨⟨Z314,Z1341,Z2512,Z3920⟩,⟨Z630,(R u128 (R u96 Z1645 96) 128),Z2922,(R Z4000 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z3488,Z4106⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3760,(R u18 Z1077 18)⟩⟩,⟨⟨Z401,Z1402,(R (R Z2616 u55 55) u59 59),(R Z3939 u126 126)⟩,⟨Z694,(R u98 Z1730 98),Z2972,Z4024⟩,⟨(R u82 Z910 82),Z1980,Z3540,(R Z4136 u112 112)⟩,⟨(R Z1154 u55 55),(R u107 Z2253 107),Z3823,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1225 96),Z2333,Z3880⟩,⟨Z518,(R Z1473 u61 61),Z2700,Z3963⟩,⟨Z755,(R u34 Z1810 34),Z3318,Z4053⟩,⟨(R u18 Z981 18),Z2044,Z3620,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u73 73),(R u63 Z2396 63),Z3906⟩,⟨Z612,(R u96 Z1528 96),Z2768,Z3983⟩,⟨Z804,Z1872,Z3424,Z4089⟩,⟨Z1039,(R u34 Z2125 34),Z3697,Z1039⟩⟩,⟨⟨Z320,(R Z1366 u59 59),Z2538,Z3924⟩,⟨Z634,(R u128 (R u96 Z1652 96) 128),(R (R Z2935 u59 59) u61 61),Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z3496,Z4111⟩,⟨(R u82 Z1107 82),(R (R u107 Z2218 107) u111 111),Z3764,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1414,(R (R Z2641 u119 119) u123 123),Z3943⟩,⟨Z707,(R u98 Z1736 98),Z2989,(R Z4030 u120 120)⟩,⟨Z926,(R (R Z2005 u111 111) u119 119),Z3572,Z4141⟩,⟨(R Z1176 u95 95),Z2285,Z3830,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z158,Z1239,Z2343,Z3884⟩,⟨(R Z536 u43 43),(R (R Z1495 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3968⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1827 98),Z3325,Z4059⟩,⟨(R u82 Z998 82),Z2064,Z3639,(R u82 Z998 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1303 18),(R Z2456 u64 64),Z3912⟩,⟨Z618,(R Z1551 u126 126),Z2871,Z3990⟩,⟨(R u96 Z809 96),Z1881,Z3456,Z4094⟩,⟨Z1051,(R u34 Z2137 34),Z3735,Z1051⟩⟩,⟨⟨Z336,Z1381,(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4010 u120 120)⟩,⟨(R u18 Z891 18),(R u98 Z1943 98),Z3506,Z4125⟩,⟨(R u82 Z1115 82),Z2223,Z3787,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u96 Z1426 96),(R (R Z2646 u119 119) u123 123),Z3948⟩,⟨Z723,Z1752,(R (R Z3092 u59 59) u64 64),Z4037⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),Z3581,(R Z4149 u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2302 u61 61),Z3848,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1198,(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨Z497,Z1447,Z2655,Z3956⟩,⟨Z735,(R Z1770 u43 43),(R (R Z3198 u61 61) u64 64),Z4044⟩,⟨(R Z964 u67 67),Z2019,Z3594,Z4155⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1259,(R (R Z2376 u112 112) u126 126),Z3897⟩,⟨Z586,Z1507,(R (R Z2750 u119 119) u125 125),Z3975⟩,⟨Z784,(R u98 Z1839 98),Z3337,(R Z4064 u126 126)⟩,⟨(R u82 Z1012 82),(R Z2088 u43 43),Z3665,(R u82 Z1012 82)⟩⟩,⟨⟨Z308,(R u82 Z1323 82),Z2488,(R Z3917 u126 126)⟩,⟨Z625,(R u63 Z1572 63),(R (R Z2883 u55 55) u64 64),Z3997⟩,⟨(R u96 Z820 96),(R Z1903 u69 69),Z3465,(R Z4102 u126 126)⟩,⟨(R Z1072 u69 69),(R u98 Z2154 98),Z3756,(R Z1072 u69 69)⟩⟩,⟨⟨Z378,Z1394,(R u98 (R u82 Z2587 82) 98),(R Z3936 u120 120)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 (R u65 Z1694 65) 98),Z2968,(R Z4016 u126 126)⟩,⟨(R u82 Z903 82),Z1962,Z3536,(R Z4132 u126 126)⟩,⟨Z1141,Z2241,Z3806,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1213 96),Z2330,Z3874⟩,⟨Z513,(R Z1469 u61 61),Z2666,(R Z3960 u126 126)⟩,⟨Z750,(R Z1795 u67 67),(R u63 Z3246 63),(R Z4049 u126 126)⟩,⟨(R u18 Z971 18),Z2028,Z3603,(R Z4160 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z1274,(R u63 Z2385 63),Z3902⟩,⟨Z591,Z1520,Z2757,(R Z3980 u126 126)⟩,⟨Z792,Z1860,Z3384,Z4084⟩,⟨Z1032,(R u107 Z2102 107),Z3684,Z1032⟩⟩,⟨⟨Z315,Z1355,Z2513,Z3921⟩,⟨Z631,(R u128 (R u96 Z1648 96) 128),Z2932,Z4003⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z3491,Z4108⟩,⟨(R u18 Z1081 18),(R u107 Z2198 107),Z3761,(R u18 Z1081 18)⟩⟩,⟨⟨Z403,Z1403,(R (R Z2619 u55 55) u59 59),Z3940⟩,⟨Z695,(R u98 Z1731 98),Z2977,(R Z4025 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1982 u55 55),Z3543,(R (R Z4137 u112 112) u120 120)⟩,⟨(R Z1155 u55 55),(R u107 Z2258 107),Z3826,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1231 u120 120),Z2339,Z3881⟩,⟨Z520,Z1478,Z2707,Z3964⟩,⟨Z761,(R u34 Z1813 34),Z3319,Z4055⟩,⟨(R u18 Z983 18),(R (R Z2058 u112 112) u120 120),Z3632,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R u63 Z2398 63),Z3908⟩,⟨Z614,(R u96 Z1529 96),Z2778,Z3984⟩,⟨Z805,Z1874,Z3436,Z4090⟩,⟨Z1043,(R u34 Z2128 34),Z3703,Z1043⟩⟩,⟨⟨Z323,(R Z1367 u59 59),Z2539,Z3926⟩,⟨Z637,(R u96 (R Z1653 u95 95) 96),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z3498,(R Z4112 u124 124)⟩,⟨(R u82 Z1108 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3765,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1415 u32 32),(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z718,(R u98 Z1739 98),Z2990,(R Z4032 u124 124)⟩,⟨Z934,(R Z2006 u111 111),Z3575,Z4142⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2297 u61 61),Z3831,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z159,Z1242,Z2344,Z3885⟩,⟨(R u107 Z545 107),(R (R Z1496 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3969⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),Z3327,Z4060⟩,⟨(R u82 Z999 82),Z2070,Z3641,(R u82 Z999 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1306 18),(R Z2458 u64 64),Z3913⟩,⟨Z619,(R u63 Z1566 63),Z2872,Z3991⟩,⟨(R u96 Z811 96),Z1886,Z3458,(R Z4095 u120 120)⟩,⟨Z1053,(R u98 Z2145 98),Z3738,Z1053⟩⟩,⟨⟨Z346,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨(R u18 Z894 18),(R u98 Z1948 98),Z3517,Z4127⟩,⟨(R u82 Z1120 82),Z2235,Z3789,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1428,Z2647,Z3949⟩,⟨Z724,Z1753,(R (R Z3093 u59 59) u64 64),Z4038⟩,⟨Z941,Z2011,Z3585,(R Z4151 u126 126)⟩,⟨Z1182,Z2307,Z3849,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1201,(R Z2327 u125 125),Z3866⟩,⟨(R (R Z509 u66 66) u73 73),Z1453,Z2656,(R Z3957 u120 120)⟩,⟨Z747,(R u107 Z1777 107),(R (R Z3199 u61 61) u64 64),Z4045⟩,⟨Z965,Z2020,Z3595,(R Z4156 u124 124)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1262,(R (R Z2378 u112 112) u126 126),Z3899⟩,⟨Z587,Z1509,(R (R Z2752 u119 119) u125 125),Z3976⟩,⟨Z786,(R u98 Z1841 98),Z3339,Z4079⟩,⟨Z1023,(R u107 Z2091 107),Z3670,Z1023⟩⟩,⟨⟨Z309,(R u82 Z1325 82),Z2499,Z3918⟩,⟨Z627,(R u63 Z1573 63),(R (R Z2884 u55 55) u64 64),Z3998⟩,⟨Z830,Z1905,Z3467,Z4104⟩,⟨(R Z1075 u69 69),(R u98 Z2157 98),Z3758,(R Z1075 u69 69)⟩⟩,⟨⟨Z391,Z1397,Z2594,Z3937⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),Z2969,Z4017⟩,⟨(R u82 Z906 82),Z1971,Z3538,(R Z4133 u112 112)⟩,⟨(R Z1151 u55 55),Z2242,Z3808,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1216 96),Z2331,Z3875⟩,⟨Z515,(R Z1470 u61 61),Z2671,Z3961⟩,⟨Z751,(R u34 Z1801 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4051⟩,⟨(R u18 Z972 18),Z2031,Z3610,(R Z4161 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1282 u73 73),(R u63 Z2390 63),Z3904⟩,⟨Z595,(R Z1526 u32 32),Z2762,Z3981⟩,⟨Z795,Z1866,Z3385,(R Z4085 u112 112)⟩,⟨Z1037,(R u34 Z2119 34),Z3686,Z1037⟩⟩,⟨⟨Z317,(R Z1363 u59 59),Z2525,Z3922⟩,⟨Z632,(R u128 (R u96 Z1650 96) 128),(R (R Z2933 u59 59) u61 61),Z4004⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z3493,Z4109⟩,⟨(R u18 Z1087 18),(R u107 Z2211 107),Z3762,(R u18 Z1087 18)⟩⟩,⟨⟨Z404,Z1404,(R (R Z2620 u55 55) u59 59),Z3941⟩,⟨Z697,(R u98 Z1732 98),Z2978,Z4028⟩,⟨Z917,(R Z1983 u55 55),Z3545,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1158,(R (R Z2275 u112 112) u124 124),Z3827,Z1158⟩⟩⟩,⟨⟨⟨Z113,Z1235,Z2341,Z3882⟩,⟨Z524,Z1481,Z2710,Z3965⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1815 34),Z3321,(R Z4056 u112 112)⟩,⟨(R u18 Z985 18),(R Z2059 u112 112),Z3633,(R Z4165 u124 124)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R u63 Z2402 63),(R Z3909 u112 112)⟩,⟨Z615,(R u96 Z1538 96),Z2789,Z3985⟩,⟨(R u96 Z806 96),Z1875,Z3439,Z4092⟩,⟨Z1044,(R u34 Z2131 34),Z3706,Z1044⟩⟩,⟨⟨Z334,Z1369,(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨Z638,Z1659,Z2958,Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z3500,(R Z4113 u126 126)⟩,⟨(R u82 Z1109 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3773,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1421 96),(R Z2644 u123 123),Z3945⟩,⟨Z720,(R u98 (R Z1745 u66 66) 98),(R (R Z3017 u124 124) u126 126),(R Z4033 u126 126)⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),Z3577,Z4143⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2299 u61 61),Z3835,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z161,Z1247,Z2345,Z3886⟩,⟨(R u107 Z548 107),(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3971⟩,⟨Z777,(R u98 Z1829 98),Z3328,(R Z4061 u120 120)⟩,⟨(R u82 Z1000 82),Z2071,Z3644,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R Z2459 u64 64),(R Z3914 u120 120)⟩,⟨Z620,(R u63 Z1568 63),Z2878,Z3992⟩,⟨Z814,Z1892,Z3460,(R Z4096 u120 120)⟩,⟨Z1058,(R u98 Z2148 98),Z3739,Z1058⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),(R Z4013 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z3521,Z4128⟩,⟨Z1129,Z2236,Z3794,Z1129⟩⟩,⟨⟨Z460,(R u96 Z1432 96),Z2652,Z3951⟩,⟨Z725,Z1756,(R (R Z3094 u59 59) u64 64),Z4040⟩,⟨Z950,Z2013,Z3586,(R Z4152 u126 126)⟩,⟨Z1186,Z2320,Z3854,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1208 u32 32),(R (R Z2328 u111 111) u125 125),Z3868⟩,⟨(R (R Z510 u66 66) u73 73),Z1455,Z2664,Z3958⟩,⟨Z748,(R u107 Z1780 107),(R (R Z3200 u61 61) u64 64),(R Z4046 u120 120)⟩,⟨(R Z966 u67 67),Z2021,Z3596,(R Z4157 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z1265,(R (R Z2379 u112 112) u126 126),Z3900⟩,⟨Z588,Z1510,Z2753,(R Z3977 u120 120)⟩,⟨Z788,Z1852,Z3341,Z4080⟩,⟨Z1025,(R u107 Z2093 107),Z3680,Z1025⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2511,Z3919⟩,⟨Z628,(R Z1574 u32 32),Z2912,(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z3472,(R Z4105 u112 112)⟩,⟨Z1076,(R u98 Z2160 98),Z3759,Z1076⟩⟩,⟨⟨Z400,Z1398,(R (R Z2615 u55 55) u59 59),(R Z3938 u124 124)⟩,⟨Z677,(R u34 (R Z1729 u2 2) 34),Z2971,Z4021⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),Z3539,(R Z4135 u112 112)⟩,⟨(R Z1153 u55 55),Z2243,Z3813,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1222 96),Z2332,Z3877⟩,⟨Z517,(R Z1471 u61 61),(R (R Z2699 u120 120) u124 124),Z3962⟩,⟨Z752,(R u34 Z1802 34),Z3317,Z4052⟩,⟨(R u18 Z974 18),Z2041,Z3613,(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u73 73),(R u63 Z2392 63),Z3905⟩,⟨Z601,(R u96 Z1527 96),Z2767,Z3982⟩,⟨(R Z803 u32 32),Z1867,Z3399,(R Z4086 u112 112)⟩,⟨Z1038,(R u34 Z2122 34),Z3688,Z1038⟩⟩,⟨⟨Z318,(R Z1364 u59 59),Z2537,Z3923⟩,⟨Z633,(R u128 (R u96 Z1651 96) 128),(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z3495,(R Z4110 u120 120)⟩,⟨(R u82 Z1103 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3763,(R u82 Z1103 82)⟩⟩,⟨⟨Z405,Z1410,Z2636,Z3942⟩,⟨Z703,(R u98 Z1735 98),Z2984,Z4029⟩,⟨Z922,(R Z1984 u55 55),Z3559,(R (R Z4140 u112 112) u126 126)⟩,⟨Z1167,Z2276,Z3829,Z1167⟩⟩⟩,⟨⟨⟨Z146,Z1236,Z2342,Z3883⟩,⟨Z529,Z1490,(R (R Z2721 u55 55) u61 61),Z3967⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1826 98),Z3323,Z4057⟩,⟨(R u82 Z997 82),(R (R Z2063 u112 112) u120 120),Z3635,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z288,(R u18 Z1299 18),Z2448,Z3910⟩,⟨Z616,(R u96 Z1540 96),(R (R Z2805 u120 120) u126 126),Z3986⟩,⟨Z808,Z1877,Z3445,Z4093⟩,⟨Z1046,(R u34 Z2134 34),Z3733,Z1046⟩⟩,⟨⟨Z335,Z1370,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z639,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u18 Z885 18),(R u98 Z1942 98),Z3505,(R Z4124 u112 112)⟩,⟨(R u82 Z1114 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3774,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1425 96),(R (R Z2645 u119 119) u123 123),Z3947⟩,⟨Z721,Z1746,Z3085,Z4034⟩,⟨Z937,(R (R Z2009 u111 111) u119 119),Z3579,(R Z4145 u120 120)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2300 u61 61),Z3837,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1248,Z2354,Z3895⟩,⟨(R u107 Z557 107),(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨Z781,(R u98 Z1836 98),Z3333,Z4062⟩,⟨(R u82 Z1009 82),Z2083,Z3661,(R u82 Z1009 82)⟩⟩,⟨⟨Z304,(R u82 Z1319 82),(R Z2460 u64 64),Z3915⟩,⟨Z621,(R u63 Z1569 63),(R (R Z2880 u55 55) u64 64),Z3993⟩,⟨(R u96 Z815 96),(R Z1900 u69 69),Z3462,Z4098⟩,⟨Z1064,(R u98 Z2151 98),Z3741,Z1064⟩⟩,⟨⟨Z353,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨Z660,(R u98 (R u65 Z1689 65) 98),Z2965,(R Z4014 u124 124)⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),Z3524,(R Z4129 u120 120)⟩,⟨Z1132,Z2239,Z3801,Z1132⟩⟩,⟨⟨Z471,(R u96 Z1437 96),Z2653,(R Z3952 u112 112)⟩,⟨Z726,Z1765,(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨Z952,Z2014,Z3589,Z4153⟩,⟨Z1189,(R (R Z2323 u111 111) u125 125),Z3858,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
