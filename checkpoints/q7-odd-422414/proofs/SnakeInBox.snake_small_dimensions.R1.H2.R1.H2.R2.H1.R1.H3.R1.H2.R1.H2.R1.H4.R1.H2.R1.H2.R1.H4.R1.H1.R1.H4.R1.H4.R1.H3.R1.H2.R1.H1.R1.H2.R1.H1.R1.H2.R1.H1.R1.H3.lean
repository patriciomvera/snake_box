import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 35737953558553) (lf 6376087639) (lf 10603642910)) (node (lf 101715094462613) (lf 106115557171377) (lf 7584211051) (lf 12483264570)) (node (lf 417827) (lf 15906611405) (lf 4722911483303528431672) (lf 15436054630)) (node (lf 96218677297294) (lf 65426915254355) (lf 3211609) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 1531963) (lf 16242213091) (lf 548899)) (node (lf 32437673615371) (lf 1745101) (lf 4722875450107926020144) (lf 868419)) (node (lf 127005338443943) (lf 1712209) (lf 1056887) (lf 127005338443943)) (node (lf 97318524493969) (lf 8120901719) (lf 95667175669776) (lf 97318524493969))) (node (node (lf 113811198828687) (lf 68723570860061) (lf 127558852591782) (lf 126455514972206)) (node (lf 103914386137229) (lf 5973286983) (lf 16309313747) (lf 14362124374)) (node (lf 58827831894059) (lf 132505178579089) (lf 1056889) (lf 58827831894059)) (node (lf 32439284441139) (lf 977398781112287384) (lf 86871619387416) (lf 32439284441139))) (node (node (lf 117108525703317) (lf 4362592287) (lf 9150666052578913616040) (lf 16107044918)) (node (lf 2214846493) (lf 58829979607051) (lf 7986896999) (lf 15435874405)) (node (lf 12684992653) (lf 119861130461395) (lf 3309863) (lf 12684992653)) (node (lf 12685090997) (lf 6241869853) (lf 86871887822876) (lf 12685090997)))) (node (node (node (lf 1630345) (lf 66524279021593) (lf 6376054815) (lf 113260301500446)) (node (lf 119309428007061) (lf 12953551024) (lf 7449960551) (lf 119859653066816)) (node (lf 1482921) (lf 44535523139655) (lf 136905574121656) (lf 1015914)) (node (lf 26941189333009) (lf 4353854987594686316566) (lf 3309929) (lf 26941189333009))) (node (node (lf 43432789811215) (lf 279255615845777434) (lf 958565) (lf 16241279011)) (node (lf 120407194837147) (lf 1630279) (lf 132506990739664) (lf 1015875)) (node (lf 3825606697) (lf 5436465169) (lf 974959) (lf 3825606697)) (node (lf 132503030849681) (lf 8120901705) (lf 9664225296) (lf 132503030849681))) (node (node (lf 97316510998665) (lf 106115557187765) (lf 62129454243913) (lf 136351119769646)) (node (lf 990895282651873420) (lf 5436416009) (lf 68727597867123) (lf 131955757547606)) (node (lf 12483657899) (lf 1080978823225868432) (lf 1056833) (lf 12483657899)) (node (lf 133603213615283) (lf 423388948615282762) (lf 105563317338136) (lf 133603213615283))) (node (node (lf 30238650343447) (lf 4228309039) (lf 495455339820105770) (lf 105565599039546)) (node (lf 35736342749201) (lf 1679437) (lf 7986798647) (lf 16107044965)) (node (lf 61026184060967) (lf 6241853525) (lf 3277113) (lf 61026184060967)) (node (lf 16443220149) (lf 8389369933) (lf 105563585773596) (lf 16443220149)))) (node (node (node (lf 1368215) (lf 136901614280857) (lf 576512435524665424) (lf 126454441230366)) (node (lf 972878684850667668) (lf 614467) (lf 7449927727) (lf 131954281152576)) (node (lf 1876149) (lf 4058707078566841466894) (lf 1990843) (lf 136355683172466)) (node (lf 35737416605713) (lf 118211661586583) (lf 3309941) (lf 35737416605713))) (node (node (lf 11745239183) (lf 846779546229620890) (lf 2007269) (lf 102266258800686)) (node (lf 119859250970779) (lf 127007486189767) (lf 1990771) (lf 15369617486)) (node (lf 12416524455) (lf 7583965257) (lf 909375) (lf 12416524455)) (node (lf 106114751733905) (lf 136903762043093) (lf 15369109520) (lf 106114751733905))) (node (node (lf 936845489248256140) (lf 103916399599773) (lf 136905372803303) (lf 548918)) (node (lf 87421577519247) (lf 15638012103) (lf 136905641320629) (lf 14630559834)) (node (lf 3288702989) (lf 63228026216531) (lf 3350935) (lf 3288702989)) (node (lf 7852171315) (lf 121510733439131) (lf 119856968712216) (lf 7852171315))) (node (node (lf 10671562903) (lf 35738222010417) (lf 68727060930667) (lf 119859250413626)) (node (lf 2214830105) (lf 5436448781) (lf 66528440393817) (lf 16643981413)) (node (lf 4058562945234340462606) (lf 7852433429) (lf 3260741) (lf 4058562945234340462606)) (node (lf 65424633258023) (lf 121510733389981) (lf 15369207836) (lf 65424633258023)))) (node (node (node (lf 92919001391241) (lf 136901614182553) (lf 1859683) (lf 136350046027806)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 62129856946225) (lf 13825065027)) (node (lf 56628003282983) (lf 936862535504150670) (lf 576529479565672540) (lf 56628003282983)) (node (lf 106114751783085) (lf 118211594469526) (lf 3219847) (lf 106114751783085))) (node (node (lf 113811198713999) (lf 35738222026781) (lf 4353927053985891008550) (lf 117659421818926)) (node (lf 86322065875085) (lf 14430101703) (lf 531488535422320690) (lf 133054732320846)) (node (lf 15637815465) (lf 114912858316945) (lf 8658067569) (lf 15637815465)) (node (lf 7084346957107568115856) (lf 136903762043033) (lf 133050571571216) (lf 7084346957107568115856))) (node (node (lf 5570256915) (lf 851282596235411612) (lf 136905372803273) (lf 827446)) (node (lf 10671571086) (lf 8560262142083443769480) (lf 8121147507) (lf 131956025983066)) (node (lf 15906218155) (lf 120410953392339) (lf 3195173) (lf 15906218155)) (node (lf 7852236853) (lf 1810525) (lf 131951596797976) (lf 7852236853))) (node (node (lf 1253401) (lf 4722659250934311747632) (lf 110016382146554406048989228) (lf 12483117114)) (node (lf 4362346521) (lf 13758980237) (lf 66528305946681) (lf 15435907174)) (node (lf 96218744414351) (lf 16443449557) (lf 3162443) (lf 96218744414351)) (node (lf 4353710854812276670486) (lf 778331) (lf 133051376877596) (lf 4353710854812276670486))))) (node (node (node (node (lf 1171593) (lf 66524816023607) (lf 6376087631) (lf 102265185058846)) (node (lf 119307280507017) (lf 106115490054320) (lf 7584211047) (lf 12885450816)) (node (lf 811043) (lf 14832738445) (lf 4722911483302723125304) (lf 16107044970)) (node (lf 1450033) (lf 4353854988144777773126) (lf 3318163) (lf 1450033))) (node (node (lf 112161729937549) (lf 279256166205636650) (lf 827491) (lf 15435874339)) (node (lf 50029859659787) (lf 1876173) (lf 4722875450107657584688) (lf 16107044931)) (node (lf 15503581351) (lf 5436465229) (lf 1056879) (lf 15503581351)) (node (lf 132503030849705) (lf 5973401625) (lf 9664118800) (lf 132503030849705))) (node (node (lf 1187857) (lf 68723839311925) (lf 127008761233574) (lf 11677810734)) (node (lf 121508719730837) (lf 7047028807) (lf 16309313715) (lf 15369683030)) (node (lf 90068884478223274941366282) (lf 132505178546321) (lf 8658034753) (lf 90068884478223274941366282)) (node (lf 32439284424723) (lf 1117012018962432152) (lf 95667712540696) (lf 32439284424723))) (node (node (lf 116560313385109) (lf 4228341815) (lf 61030211084363) (lf 16241279030)) (node (lf 18144022437905) (lf 99739700883462732043010058) (lf 7986896983) (lf 15436914790)) (node (lf 15906349229) (lf 133055538430163) (lf 3244331) (lf 15906349229)) (node (lf 12416622741) (lf 68725718605853) (lf 95667980976156) (lf 12416622741)))) (node (node (node (lf 1237135) (lf 94300641436780481642561560) (lf 6375989279) (lf 117658348077086)) (node (lf 119309428007049) (lf 12953518256) (lf 7449960527) (lf 15369502784)) (node (lf 1876137) (lf 61028331806795) (lf 136905573990584) (lf 133057014022256)) (node (lf 35737416622097) (lf 119311441748167) (lf 3342697) (lf 35737416622097))) (node (node (lf 43433863553039) (lf 12685107379) (lf 1876195) (lf 16643981347)) (node (lf 120409073885339) (lf 56630687948871) (lf 132506990739632) (lf 117661569302606)) (node (lf 7046832169) (lf 62127843434513) (lf 974943) (lf 7046832169)) (node (lf 106114751766673) (lf 5973286937) (lf 113259361976336) (lf 106114751766673))) (node (node (lf 114910844559501) (lf 106115557187757) (lf 108807456308923179341512744) (lf 11677958190)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 112434528969722038816768052) (lf 133055269191766)) (node (lf 1417261) (lf 1728595) (lf 3162371) (lf 1417261)) (node (lf 12483723443) (lf 423388948615282714) (lf 10201096216) (lf 12483723443))) (node (node (lf 47830836387863) (lf 4228309023) (lf 495455339819909162) (lf 12482797626)) (node (lf 2214846481) (lf 6241755211) (lf 7986667575) (lf 16108003440)) (node (lf 4058562945784431853606) (lf 7852466261) (lf 3350935) (lf 4058562945784431853606)) (node (lf 9002857885867424759956) (lf 6241755165) (lf 113260167282716) (lf 9002857885867424759956)))) (node (node (node (lf 1630359) (lf 106115288604825) (lf 576512435524665376) (lf 10604068894)) (node (lf 972878684850667656) (lf 680003) (lf 7449731119) (lf 133053792796736)) (node (lf 125356406571176) (lf 4058707078016750108686) (lf 1794235) (lf 16241361010)) (node (lf 62126769446957) (lf 118761685926086) (lf 3162487) (lf 62126769446957))) (node (node (lf 13892722831) (lf 1548349) (lf 1892455) (lf 105564793733166)) (node (lf 1286173) (lf 127008023060679) (lf 64329148424243) (lf 126457662455886)) (node (lf 15637749927) (lf 5436416017) (lf 778303) (lf 15637749927)) (node (lf 132504104607913) (lf 119311441764505) (lf 126453501706256) (lf 132504104607913))) (node (node (lf 936845489248256136) (lf 106115557138589) (lf 132506789404873) (lf 13825065014)) (node (lf 87421510402190) (lf 14564335817) (lf 136905641074869) (lf 15369715802)) (node (lf 7315365933) (lf 102157552558725185994768402) (lf 3178773) (lf 7315365933)) (node (lf 4094107701) (lf 14698569931) (lf 15369175064) (lf 4094107701))) (node (node (lf 118208171548823) (lf 35738222010401) (lf 68726792478797) (lf 12483076154)) (node (lf 2214830097) (lf 14027432139) (lf 66528440393785) (lf 16644874360)) (node (lf 97318524510375) (lf 14564368595) (lf 3293509) (lf 97318524510375)) (node (lf 4353710855362368127014) (lf 121510666338508) (lf 126454307012636) (lf 4353710855362368127014)))) (node (node (node (lf 2885902347) (lf 864792845361676440) (lf 63229100089443) (lf 10604216350)) (node (lf 50029859676187) (lf 1679561) (lf 62129856913489) (lf 14362001475)) (node (lf 56628540203047) (lf 114363102478478) (lf 576529479565672508) (lf 56628540203047)) (node (lf 97318524526737) (lf 1777753) (lf 83572547584016) (lf 97318524526737))) (node (node (lf 11745353871) (lf 68723839311931) (lf 128108608413863) (lf 119858445107246)) (node (lf 103914386186389) (lf 15503843527) (lf 16443662563) (lf 136353267253326)) (node (lf 15637881001) (lf 132505178595529) (lf 1056893) (lf 15637881001)) (node (lf 8855301943827497320616) (lf 136903762026649) (lf 136349106503696) (lf 8855301943827497320616))) (node (node (lf 5570453523) (lf 4362592315) (lf 136905372803241) (lf 1876022)) (node (lf 10671538318) (lf 1663051) (lf 8121147495) (lf 133055537627226)) (node (lf 12685025453) (lf 133605092925651) (lf 3227941) (lf 12685025453)) (node (lf 12416622771) (lf 6241869909) (lf 133051108442136) (lf 12416622771))) (node (node (lf 3246879176145877778452) (lf 4722659250934311747616) (lf 132507057627309) (lf 131953878499386)) (node (lf 4362346513) (lf 14832771277) (lf 66527500640313) (lf 131956831289446)) (node (lf 96768768688294) (lf 14832803989) (lf 3162451) (lf 96768768688294)) (node (lf 1515577) (lf 778327) (lf 136349911810076) (lf 1515577))))) (node (node (node (node (lf 1237129) (lf 66524279136281) (lf 6376087583) (lf 105563719991326)) (node (lf 119309428007063) (lf 106115490054320) (lf 7584211023) (lf 113262583201856)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 136904835801273) (lf 16241279082)) (node (lf 26941189365777) (lf 4353854988144777773078) (lf 3309923) (lf 26941189365777))) (node (node (lf 1171471) (lf 279256166205636634) (lf 860261) (lf 868387)) (node (lf 50031738740763) (lf 1876181) (lf 132507057856689) (lf 16241279043)) (node (lf 3825541159) (lf 5436465225) (lf 1056863) (lf 3825541159)) (node (lf 106114751783057) (lf 66526426882073) (lf 102264245534736) (lf 106114751783057))) (node (node (lf 97316511015053) (lf 68723839311917) (lf 1908841) (lf 131953073193006)) (node (lf 846763051944411276) (lf 5973352521) (lf 1099011914909499570) (lf 126458199326806)) (node (lf 102816082665643) (lf 1080978823360118984) (lf 1056881) (lf 102816082665643)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 10200989720) (lf 63225878470707))) (node (node (lf 116560313417877) (lf 4228341807) (lf 61030076604459) (lf 16643981366)) (node (lf 35736342749209) (lf 120410416455883) (lf 7986896951) (lf 868453)) (node (lf 1433647) (lf 5973385299) (lf 3162419) (lf 1433647)) (node (lf 16443187381) (lf 8389369941) (lf 10469425180) (lf 16443187381)))) (node (node (node (lf 1368207) (lf 106115288703129) (lf 6241853521) (lf 119857371365406)) (node (lf 828746454143238280) (lf 106115490054320) (lf 7449960495) (lf 126456722931776)) (node (lf 1482925) (lf 4058707078566841499718) (lf 136904768684216) (lf 136355548954736)) (node (lf 62126769446959) (lf 119311441748119) (lf 3309933) (lf 62126769446959))) (node (node (lf 43433863667727) (lf 12685107371) (lf 1908965) (lf 1015843)) (node (lf 120409073901723) (lf 12027736550504451858498) (lf 132506990543024) (lf 119860592590926)) (node (lf 7046897705) (lf 7583965261) (lf 974911) (lf 7046897705)) (node (lf 132504104607917) (lf 8120901657) (lf 117657408552976) (lf 132504104607917))) (node (node (lf 792713258540826760) (lf 106115557187741) (lf 108807751456828358694338600) (lf 12482723894)) (node (lf 990895282651824268) (lf 7047028745) (lf 112434676543674628493180980) (lf 136353804124246)) (node (lf 3288703019) (lf 50033618231379) (lf 3187075) (lf 3288703019)) (node (lf 16241819827) (lf 423388948615217178) (lf 113259898847256) (lf 16241819827))) (node (node (lf 47832447000599) (lf 4228243487) (lf 495454789460115498) (lf 113262180548666)) (node (lf 4362346527) (lf 6241787981) (lf 113038991888536552793096246) (lf 16241279077)) (node (lf 4058562945784431853582) (lf 5973385237) (lf 3178821) (lf 4058562945784431853582)) (node (lf 65424767508531) (lf 8389369885) (lf 117658213859356) (lf 65424767508531)))) (node (node (node (lf 1630375) (lf 136902151184553) (lf 576512435524599840) (lf 131951999451166)) (node (lf 972878684850651272) (lf 811075) (lf 1974385) (lf 136352327729216)) (node (lf 1368103) (lf 114912858300615) (lf 16242131130) (lf 16644014200)) (node (lf 62126769446953) (lf 118761685926038) (lf 3252619) (lf 62126769446953))) (node (node (lf 96217938927759) (lf 35738222026805) (lf 61029942616135) (lf 11677491246)) (node (lf 3394471143134332141588) (lf 14430052551) (lf 531488535422451794) (lf 13825294414)) (node (lf 12416589993) (lf 7583965201) (lf 576525630872207422) (lf 12416589993)) (node (lf 132503030800529) (lf 136903762043081) (lf 9664544784) (lf 132503030800529))) (node (node (lf 936845489248239752) (lf 106115557073053) (lf 132506789404841) (lf 14362001462)) (node (lf 87421510402190) (lf 15638077641) (lf 1117027414004498644) (lf 126458467762266)) (node (lf 11879686315) (lf 102158438002440724053245970) (lf 3277077) (lf 11879686315)) (node (lf 3825639445) (lf 14698569883) (lf 126454038577176) (lf 3825639445))) (node (node (lf 14429659287) (lf 35738221944865) (lf 68726792478765) (lf 15369453626)) (node (lf 4362346525) (lf 14832738507) (lf 66528440164409) (lf 1015909)) (node (lf 97318524510351) (lf 14832804051) (lf 3342661) (lf 97318524510351)) (node (lf 4353710855362368126998) (lf 121510666338460) (lf 10469851164) (lf 4353710855362368126998)))) (node (node (node (lf 5033517067) (lf 1116998273120764072) (lf 106994141352965631956762658) (lf 442403)) (node (lf 50031738724379) (lf 1745097) (lf 62129856716849) (lf 14630469699)) (node (lf 10847144907794660253730) (lf 114363102445710) (lf 576529479565541436) (lf 10847144907794660253730)) (node (lf 132503030849709) (lf 5973401685) (lf 85771570872336) (lf 132503030849709))) (node (node (lf 13892837519) (lf 68723570860085) (lf 127558852821190) (lf 11677769774)) (node (lf 103914386186381) (lf 15503909063) (lf 16443662547) (lf 13825441870)) (node (lf 1400875) (lf 114912858284177) (lf 8658067521) (lf 1400875)) (node (lf 8855234388183685070992) (lf 136903761928345) (lf 9664692240) (lf 8855234388183685070992))) (node (node (lf 10182981059645553156114) (lf 4362592311) (lf 8855486620552901755048) (lf 15435874358)) (node (lf 87421510402190) (lf 58829979623499) (lf 8121147479) (lf 136354072559706)) (node (lf 11879686285) (lf 133605361361107) (lf 3309861) (lf 11879686285)) (node (lf 12148170901) (lf 6241869901) (lf 136349643374616) (lf 12148170901))) (node (node (lf 3246879176145877778440) (lf 4722659250934311682080) (lf 131957302001836) (lf 133053390143546)) (node (lf 319523) (lf 15906513101) (lf 4722911483303528562776) (lf 133056342933606)) (node (lf 96768768688270) (lf 9003002018649834406036) (lf 3277139) (lf 96768768688270)) (node (lf 35737953558581) (lf 778319) (lf 10469998620) (lf 35737953558581))))) (node (node (node (node (lf 1368201) (lf 66524816023577) (lf 6376054863) (lf 10603749406)) (node (lf 101715094446217) (lf 12953551032) (lf 7584210991) (lf 117660629778496)) (node (lf 1417385) (lf 1695823) (lf 136905574121688) (lf 16643981418)) (node (lf 35737416622121) (lf 4353854988144777674774) (lf 3211625) (lf 35737416622121))) (node (node (lf 25840603766799) (lf 279256166205571098) (lf 893029) (lf 16107044899)) (node (lf 102815008792731) (lf 125358554317000) (lf 132506789224625) (lf 16643981379)) (node (lf 7046766631) (lf 7583965263) (lf 1056831) (lf 7046766631)) (node (lf 132504104607919) (lf 8120901717) (lf 105562780467216) (lf 132504104607919))) (node (node (lf 114910844559503) (lf 68723839311901) (lf 66528037642343) (lf 133052584837166)) (node (lf 990895282651873428) (lf 7047094345) (lf 2007157) (lf 14362165334)) (node (lf 11678351531) (lf 941365585509941392) (lf 8657969217) (lf 11678351531)) (node (lf 92487031319405306755432466) (lf 1794139) (lf 102264782405656) (lf 92487031319405306755432466))) (node (node (lf 1237015) (lf 4228341791) (lf 495455339820105802) (lf 1015862)) (node (lf 2214846489) (lf 14631403723) (lf 7986798679) (lf 1876074)) (node (lf 61026184060971) (lf 7852433491) (lf 3211577) (lf 61026184060971)) (node (lf 12685058197) (lf 6241820701) (lf 102265050841116) (lf 12685058197)))) (node (node (node (lf 1630351) (lf 136902151184565) (lf 6241787937) (lf 15369224222)) (node (lf 972861642219094152) (lf 581699) (lf 7449927759) (lf 12885770304)) (node (lf 1876141) (lf 4058707078566841499662) (lf 1990875) (lf 16107143280)) (node (lf 62125695688721) (lf 119311441649815) (lf 3285391) (lf 62125695688721))) (node (node (lf 10671497359) (lf 12550758555) (lf 1941733) (lf 11677384750)) (node (lf 119859250954395) (lf 118211393167559) (lf 132506722107568) (lf 13825253454)) (node (lf 7046766601) (lf 5436448785) (lf 909407) (lf 7046766601)) (node (lf 132503030833297) (lf 103972048106303450790821912) (lf 119856431841296) (lf 132503030833297))) (node (node (lf 936828446616682632) (lf 103916399665309) (lf 108807751488355205353373736) (lf 12885426230)) (node (lf 1302559) (lf 14027399367) (lf 136905641320661) (lf 14362312790)) (node (lf 4094042157) (lf 63227757764691) (lf 3326211) (lf 4094042157)) (node (lf 16241868979) (lf 423388398255423514) (lf 117657945423896) (lf 16241868979))) (node (node (lf 47832447049751) (lf 1581121) (lf 1941613) (lf 117660227125306)) (node (lf 18143888220177) (lf 7315529805) (lf 2039929) (lf 16242221170)) (node (lf 4058562945784431820814) (lf 7852499029) (lf 3195205) (lf 4058562945784431820814)) (node (lf 65424767508519) (lf 121510733455517) (lf 119857237147676) (lf 65424767508519)))) (node (node (node (lf 10268844169) (lf 136902151184537) (lf 576512435256164384) (lf 133051511095326)) (node (lf 1269787) (lf 598083) (lf 62129856946257) (lf 12885917760)) (node (lf 30239724216359) (lf 114363102478534) (lf 68727329366109) (lf 30239724216359)) (node (lf 62126769446929) (lf 118761685827734) (lf 3187075) (lf 62126769446929))) (node (node (lf 113810124972175) (lf 35738222026797) (lf 4353927054535982596166) (lf 113261375242286)) (node (lf 3394471143134332141580) (lf 127008023109831) (lf 531488535422451762) (lf 131955220676686)) (node (lf 11879653513) (lf 132505178595533) (lf 8658067577) (lf 11879653513)) (node (lf 132504104607889) (lf 119311441666201) (lf 131951059927056) (lf 132504104607889))) (node (node (lf 3422724115) (lf 864795044787683500) (lf 136904835915945) (lf 14630469686)) (node (lf 10671571094) (lf 15638143177) (lf 1103514964915290292) (lf 14630600794)) (node (lf 12684992683) (lf 102158438020455122562727954) (lf 3178789) (lf 12684992683)) (node (lf 7852204085) (lf 14698504347) (lf 10201415704) (lf 7852204085))) (node (node (lf 14429708439) (lf 35737953509409) (lf 68726792233005) (lf 126456320278586)) (node (lf 2214797329) (lf 15906480331) (lf 66528306077785) (lf 1876092)) (node (lf 97318524477583) (lf 14832836821) (lf 3211591) (lf 97318524477583)) (node (lf 4353710855362368028694) (lf 121510666272924) (lf 131951865233436) (lf 4353710855362368028694)))) (node (node (node (lf 95118293082253) (lf 1116994424494424216) (lf 15436906723) (lf 12482723875)) (node (lf 32437673615379) (lf 1876169) (lf 4722875450107926216784) (lf 15435874371)) (node (lf 11745435815) (lf 113813011087502) (lf 576529479028670524) (lf 11745435815)) (node (lf 106114751783081) (lf 5973401673) (lf 86871082516496) (lf 106114751783081))) (node (node (lf 13892968591) (lf 68723570860077) (lf 127558852821158) (lf 15369355310)) (node (lf 121508719730843) (lf 5436416071) (lf 134706483716307) (lf 119861129461846)) (node (lf 58827831877675) (lf 132505178595473) (lf 8658034801) (lf 58827831877675)) (node (lf 1466419) (lf 1117012018962530504) (lf 85772107743256) (lf 1466419))) (node (node (lf 99516339658901) (lf 4362592303) (lf 9150634525732254580904) (lf 868406)) (node (lf 35736342749213) (lf 58829979639883) (lf 8121147447) (lf 14630748250)) (node (lf 15906250925) (lf 133605361377491) (lf 3326245) (lf 15906250925)) (node (lf 16443154611) (lf 8389369947) (lf 10201563160) (lf 16443154611))) (node (node (lf 84122774184073) (lf 4722659250934043246624) (lf 130307430383788) (lf 136351925076026)) (node (lf 352291) (lf 14027432077) (lf 4722911483303528562744) (lf 136354877866086)) (node (lf 96768768655502) (lf 1761367) (lf 3293523) (lf 96768768655502)) (node (lf 35737953558569) (lf 778271) (lf 95668115193886) (lf 35737953558569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c5e0c781970c65 0x1c5c2d0818d0b4d 0x120c24286b28e2f 0x1c6e16982a68e33) (w 0x1c7637d84870c81 0x1c7424184910c89 0x1bfc1d685d48e3b 0x8040cb827e8e3f)) (q (w 0x1c8e1db82a68e43 0x1c9622384db09f9 0x1c9e12f825d0c5d 0x3b4394c3ff082d) (w 0x97410181f28e57 0x1cbe09984608e5b 0x1c6a398c00b0639 0x1cd618e873385e6))) (q (q (w 0x1cde19c833d054d 0x5aa39cc2a90705 0x63413f473b8236 0x1cfe22284fc8e7b) (w 0x1d0619a80f7082d 0x1d0e327826b0c09 0x19323a2c075072d 0x1bea3a3c25b04ba)) (q (w 0x1afa3a4c4810912 0x18e23a5c3f907f6 0x19923a6c64909ba 0x19523a7c4dd09d6) (w 0x1d3e3a786cd09be 0x197239ac735063d 0x1bfa3a8c4db09be 0x1d4e3a8866509d2)))) (q (q (q (w 0x1d561fc83ff0c19 0x128a3abc14102d9 0x13ee13f841709f6 0x117a2b2c5970ac9) (w 0x9e221dc2d10876 0xbf425547598476 0xb4c1cb475b895e 0x111c281475d859e)) (q (w 0x72e0ed81ca8ebf 0x3b43b0c23b04f5 0x114425547638a76 0x1cce1b987328ecb) (w 0x36a3b3c20d0225 0x1cc06b476980e6 0x1db602080d88ed7 0x1dbe31780410ca5))) (q (q (w 0xa2a3b8c25b04f9 0xffc20a47738366 0x1dde200860c8eeb 0xc5a3bcc2630c05) (w 0x84c3b3477b856e 0x1c8e1d987228ecf 0x101e20184070d7d 0x1df635d84df0ca5)) (q (w 0x1dfe34384eb0c9d 0x1b323c0c1990511 0x1e0e34386550406 0x19923c2c4eb0ccd) (w 0x142a3c3c6550742 0x16642ac47898772 0x44a2b3c1050ace 0x196c3178249033e))))) (q (q (q (q (w 0x44a3c5c15b0c9a 0x1bdc325878d8332 0x196c12587668f1f 0x1040be47918c9a) (w 0x9a40cc86308f27 0x1e5633a864d0ece 0x1e3e3c7819f0c95 0xa623cbc6c30225)) (q (w 0x1bdc08947998ada 0x199c134878e8f37 0x180426f86188f3b 0x121c248844a8f3f) (w 0x4142a8855e8f43 0xa640ea85750aa3 0x157e12e860083ab 0x3723d1c2690c65))) (q (q (w 0x136434947a58082 0x137c34a47a78d2a 0x69c14247a98c9e 0x1c04228870e8f57) (w 0x1ebe1a883ca8f5b 0x1ec636484510d89 0x1923d9c1ad0511 0x1960f3837b0186)) (q (w 0x30e31b840b0bfd 0x1afa3bbc7770c15 0x1dde3bb8409080a 0x1ed630a84810c25) (w 0x1ede304848b0c25 0x1ee631984930d09 0x182a3ddc26104fd 0x18423dec3fb07fe)))) (q (q (q (w 0x106c30947bf87fe 0x183a3e0c3ff0c2e 0x9b40b747c387fe 0x12ac16a845e8f8b) (w 0x120c38147c7895a 0x10c428447c98912 0xb5c25747cb885a 0xbcc1a447cd85a6)) (q (w 0x1f3e18e831f05a6 0x1f46381848d0c89 0x1f4424384810c85 0x18e41d086488fa3) (w 0x1f5603681f68fa7 0x9ea3ebc2bb0639 0x43410f47d9848e 0xbf423f47db820e))) (q (q (w 0x42c09d84af0956 0x41c086821c8fbb 0x1f7e1d68500843b 0x12da3f0c4710a31) (w 0x4ec16c47e3838a 0x1f960f0825885b3 0x5c23f3c42f08fd 0x165c2a547e98282)) (q (w 0x1fae08280010aae 0x18623f6c44509fd 0x8cc28e47ef8992 0x1c1c101868e8fe3) (w 0x1fbe3f7861a8fe7 0x152e2a6854b0001 0x1f7a2a6c2330a3d 0x132428e47df840a)))))) (q (q (q (q (q (w 0x1fde238851e8feb 0x5223fcc0130639 0x60c13e47fb82aa 0x1ffe08a81f68ffb) (w 0x1772400c18304fd 0x11b2401c2010406 0x96414248058836 0x201e08381090366)) (q (w 0x20261fc83fd0d59 0xa9a405c2050a01 0xf406d480d8676 0x20461fd86aa901f) (w 0x128a409c20304fd 0x149419a8815831e 0x46c0f948178a5e 0xff41ff86089033))) (q (q (w 0x207611c827a9037 0x180240fc2030c09 0xff4408482187fe 0x208e03481f49023) (w 0x17fa412c1c503e9 0x19c0fb482787fe 0x20ae1ff86129053 0x20b60ab815b02f9)) (q (w 0x2022417c1b10099 0x11bc2544809807a 0x15ee2cb857a9063 0x165c2bc48338ada) (w 0xb8e14c82e30ada 0x140a2b6c4c90d79 0x62c2db4579888a 0x5940c688358c8a)))) (q (q (q (w 0x20d638b8834906f 0x37241cc2050d29 0x128241dc03d0022 0xadc18f483d88e2) (w 0x21061578316907f 0x117a399c733072d 0x210e25484ad0272 0x12d2422c2b90731)) (q (w 0x79426b48478992 0x1172424c5070a1a 0x212e283850b0276 0xc7a426c1390a19) (w 0x784144484f8082 0x4d410f48518516 0x1aaa429c289050e 0x101e20386ad0802))) (q (q (w 0x2156145815b050d 0x215e35f809d0bd9 0x1a5a20fc42b083d 0xfda42cc53b0a92) (w 0x105a1fac3f50542 0xd7c1ca43f7866a 0x1d16391874490b7 0x2176283813b0a15)) (q (w 0x8923efc4df0fbd 0x14d242fc2670476 0x14ec29a486189b2 0xb54167844090c7) (w 0x219e04c822690cb 0x9ea3ecc53d0fb1 0xc0423f48698a86 0x21ae2a3853488ff))))) (q (q (q (q (w 0x21b62428327061d 0x21be240847108cd 0xf32438c451095d 0x26c1e64873814a) (w 0x57c23f487585be 0x11b243bc4af0952 0x11ec153487985be 0x105a43dc7cd0956)) (q (w 0xeb4281487d8652 0x1ac1d1838690ff 0x15400180509103 0x221615b83989107) (w 0xc72443c3df0799 0xcc424f4889806e 0x2a406c44498892 0xa4194830e9117))) (q (q (w 0x223e0378386911b 0x104a448c3e10825 0x6c4145489387be 0x225e07385c2912b) (w 0xa1a44cc3ed0825 0x15d414c489b849a 0x227600b808c8aeb 0x208a44fc26b0c5d)) (q (w 0x3e413d482384d6 0x228e19084149143 0x105a452c3df0821 0xc8424f48a781d6) (w 0xe4c00983949153 0x22b619083169157 0x22be18d800f062d 0x13fa458c3210821)))) (q (q (q (w 0x2c18f48b383f6 0x202a45ac8450572 0x4c18f480b874a 0x168401b85fe916f) (w 0x22ee19384a09173 0x104a45ec39b0821 0xaac1c148bf8736 0x230e1fc83c89183)) (q (w 0x231631880ad0bfd 0x1642463c2db0791 0xa6426685730b06 0x232e19384109193) (w 0x115c21f81310a19 0x10f400a843e919b 0x234615d8442919f 0x1cbe21e872f0885))) (q (q (w 0x2292469c4510a0d 0xf7c20a48a587f2 0x225e44b85fe91ab 0x2316131826b1189) (w 0xa6246bc4e90a69 0x14fc27e45738ae6 0x113a46cc44709b6 0x49e21b8439024e)) (q (w 0x10e607680fb1171 0x1dc227c02f01b5 0x3ec2ff85a11173 0x14f429a48db81da) (w 0x20ce419829891bb 0xf3246fc3bb0a15 0x227c2ff48e1813a 0x238e1318630913f))))))) (q (q (q (q (q (q (w 0x104a1bec06106f9 0x8cc14248e581da 0x23a615b839291cf 0x9fa475c4510951) (w 0x10c426a48ed8402 0x135e21884d689ab 0x117221dc42d0875 0x10b4230445d885a)) (q (w 0x11f6217847c88c3 0x20d222fc42d08bd 0x20243aa483584de 0x231613488c49013) (w 0x112a0a1c0ff0285 0x10a4266444b884a 0x1cae2a4872a899b 0x1132156c28f0559))) (q (q (w 0x10a4265444d884a 0x40608081c68997 0xd5a0e3c42708f1 0xa4c1a943578526) (w 0xd56149835486a7 0x107208ec0fd0239 0x10943d041038206 0x109e2a087de883b)) (q (w 0x1d0223cc3f9110d 0x96c3ac47418a8a 0xfde2a283f68eb3 0x7e23b1c2610ec5) (w 0x13943f147a184c6 0x1f8e13581f48fbf 0x219a1c3c3fb070d 0x1524209486784ce)))) (q (q (q (w 0x102e205887c910f 0x220243ec3f91125 0x120c24f488187fe 0x23c61fc83ca91df) (w 0x14d2447c4eb111d 0x150c27d48f389d6 0x62a7800089f7 0x4122a7c5570209)) (q (w 0x156c08245578ab2 0x4162ae81048ab3 0xa622adc56f0531 0x164c27642998ae2) (w 0x16642ab44ed8b2e 0x156e2cc855a8aaf 0xa622acc5950ab1 0x160c2bf42998b1e))) (q (q (w 0x15be2c185728abb 0x40a000c56b0001 0x1082081c423052a 0x4cc21d44218856) (w 0x10ee29e87588847 0x21b22b5c4df0e59 0x1014439457187fa 0x102e075840a880b)) (q (w 0x223a2b9c53b10f9 0x117c25744098812 0x117e3f3815f020e 0x14d22bfc2630c5d) (w 0x163e32185838912 0xb7c1e4459389b6 0x165e11d87708b2b 0x14d22ccc06f0fc5))))) (q (q (q (q (w 0x1f4429a472d8916 0x21b617383168eb3 0x12a4257815f0fcd 0x223e103827a90e7) (w 0x23d6321886f0c89 0x190a122c2450aa1 0x1d3429a48f78e5a 0x23ee26788d291f3)) (q (w 0x21d247ec2550511 0x25c064487587c6 0x200640084ac91ff 0x84c10681ad0225) (w 0x240631f82870512 0x12ba481c45110ed 0x239a3fec4510ffa 0x143c31d48e783f6))) (q (q (w 0x60c1198288920b 0x83c10a8112920f 0x12b2485c63f1213 0x24360c1851f08de) (w 0x3622bfc57f0c61 0x121429a490f807a 0x71c2b7858c9223 0x161c225415382a6)) (q (w 0xd4446041c78aae 0x163626488d88aaf 0x230624582df0619 0x6b40d982530225) (w 0x236631f828b050e 0xa2c143815b0379 0x244e1258288837b 0x129c1454915835a)))) (q (q (q (w 0x24662718534922f 0x1144467491b8c72 0x247e263850a923b 0xe62490c0630199) (w 0x136447b4923801e 0x18fc08949258c92 0x20ce4198354924f 0x112a494c8cb0c89)) (q (w 0x1cc1ca492b825a 0x24be1a583c8925b 0xe4a498c4c90a31 0x18ca499c2a90696) (w 0x10f249ac8db1202 0x20c2159c2b308a6 0x6dc1444831888a 0xf2402c8354926f))) (q (q (w 0x11cc14c857d08f2 0xb7c31a863d0a32 0x23dc27886430c96 0x24941d383a10752) (w 0xe9e46583558c92 0x192a239c1b7095d 0x20cc23783670a32 0x18f41e683c900b2)) (q (w 0x104419283230c6a 0x190c16f84dd06aa 0x16649288f70c92 0x12b40db88db0c65) (w 0xc8419485a10826 0x23dc3a680590822 0x1661aa83a70c8a 0x16602c83df0c95)))))) (q (q (q (q (q (w 0x13f428181d70999 0x13f449585008647 0xd9e2ad858706ab 0x12dc25a805b06a5) (w 0x1dc03a889686a7 0x13642878646874f 0x16431d864911ee 0xa360db828c80b3)) (q (w 0x147225bc5510b15 0x3b413d44cd8476 0x161e26487e089e3 0x162e19380e70e51) (w 0x10fa08ec5610239 0x105a2b0c44305a2 0x7ec13d4833864e 0x249615e8396912f))) (q (q (w 0x25227cc4f90a39 0x21ca032c28700ca 0xc3a495c29b08a6 0x6dc145493985be) (w 0x16842e182171277 0x3d407980f10c66 0x1ff645187fc927b 0x50e2ac85630285)) (q (w 0x10522acc0771249 0x145c2334563864e 0x228e272862e8a2f 0xa9a49fc459054d) (w 0x1caa4a0c3b50762 0xeec15349438736 0x1bc31743bd877a 0x251e10b828a928b)))) (q (q (q (w 0x1c6e1bb82fb0e35 0xd4a4a4c2170a19 0x49c15583090a2e 0xa7416a8848824f) (w 0x145e0f484d68613 0x117622e810909ad 0x24a2451c8a30c8d 0xe6c443492988a2)) (q (w 0x170c239863301f2 0xca432285a10772 0x252e2088321064e 0x155a4a6c8a311ed) (w 0x24a4320455789c2 0x253e274862e9253 0x1641cd83df1252 0xf7c4a580589253))) (q (q (w 0x1ff202cc9290736 0xb4c49547fd8476 0x24ae275862e9253 0x192c02c894b8c72) (w 0xf7c49788aa80b3 0x1f82497c64305be 0x11ec49347e187be 0x252c497864a92a3)) (q (w 0xe6c394405980b2 0x253402c8904925f 0xdc06c405991ee 0x1f44228864091ef) (w 0x1d62482c6430912 0xadc21e494d88a2 0xdc1d380da92a7 0x39c07b85ff0b42))))) (q (q (q (q (w 0x168405488f692ab 0x3c407b85ff0bc6 0x74171495781ce 0xb8e1a88382803b) (w 0xe0e2e189550825 0x256602c86370772 0xe5a4adc4d30a15 0x1902398c2b90e62)) (q (w 0x1084482848912a6 0x44221495d8c86 0x245a4afc2b7072e 0x170c3198949042e) (w 0x168420a80f701f6 0x190248bc321067e 0x25864828489119e 0x228c29a86430842))) (q (q (w 0x258e07984149147 0xe0a2c1c5830c81 0x1ce418b43838e46 0x22f619088bc8e73) (w 0xeb41cb80750b85 0x3418e49658736 0xadc4b4c44312cf 0x22c402c86370842)) (q (w 0x25b615b896692d7 0x192415b896512d5 0x25ae02c86371146 0x18dc39c8351118d) (w 0x136431d835100b2 0x13643ac47399162 0x18cc3f88900918f 0x104c4ab84390b86)))) (q (q (q (w 0xc6c463864b0992 0x18e439c80590c6e 0x132439f47f18c8e 0x231c26c864b10e6) (w 0x16431b87f105ca 0x22c432386390e72 0x228c324896b0fa6 0xe9c1a583988e73)) (q (w 0xe9e18b82db0792 0x190c32484d90b05 0xf2645187390c8e 0x64e0c981950aa1) (w 0x132a39cc2db0635 0x1d62265c56f0b22 0x134449347f19256 0x142c143815b0272))) (q (q (w 0xee410b828b1292 0x255446d85c30c66 0x16431b87f10c72 0x1fc61e484130c92) (w 0x104c2088321074d 0xe9e02c8637056e 0x228e3e884ef11f1 0xe9c32084db0eb1)) (q (w 0xf24287863b1146 0x13044af43a78fe2 0x12ec46747f191d2 0x18e4495894d0a0e) (w 0x16431b839b0fe2 0x253c3ac47f18c92 0x132a3acc7f10c82 0x147c28c81d906d6)))))))) (q (q (q (q (q (q (q (w 0xe9c3ac83c883b3 0x146427b849e86d7 0x191432187d108e2 0x16431b87310642) (w 0x192c27787d30736 0x12a21b5c36b074e 0xcdc228877b05ee 0x132e4ac894a874f)) (q (w 0xa842d0833f10e5 0x13de2e183c101ee 0x10e4319890b11b1 0x12a40af82f70636) (w 0xeec15383370eb6 0x104c49e85e309ee 0x16431b863f1252 0x10e61b5845112b2))) (q (q (w 0x203227bc58f0c81 0x10e427b458f866e 0x12fc4a944398996 0x132e22888d311d2) (w 0xa9c19d845910e5 0x168619d884088b3 0x9544a381b3124d 0x24d42f1863304a6)) (q (w 0x25542e1893d11b6 0x16431b836b0826 0x134409a89508c67 0x143425484af10e6) (w 0x190c2c1845111a6 0x22c43acc6391256 0xdac1e484390c66 0x190c26585828873)))) (q (q (q (w 0x16431b86490736 0x132c320862f09d2 0x16431b86490736 0x245c324839b0eb2) (w 0x18dc1e484390736 0x10e61b5864900b2 0x110a265c135095d 0x1d444284c1001a)) (q (w 0xa8431f82b70e6a 0x104c2a689348b07 0xf142c1884308de 0xdac31f829b0542) (w 0x10e427780590c6e 0x1dea2a6c3c90736 0x15341c1458385ce 0xe6c02c86370c7e))) (q (q (w 0xe0e1cd88b10c96 0x153614d82a1077d 0x16431b82bb10d9 0xf2427b88bd0a1e) (w 0x13bc1c1854d0e9a 0xd6c2c743838872 0x13de31f88e90e62 0x18dc27b85930c81)) (q (w 0xbdc22f44f780b2 0x29401e85fe88bf 0xc7418b82db079a 0x11ec0d684ac8a9b) (w 0x18c415d854c8b27 0x18dc287863b0a22 0x117c421454d80b2 0x18dc31f854d115e))))) (q (q (q (q (w 0x1f4c45884ef00b2 0xb44439445f89de 0xcec14d850f10da 0xf241c184f708be) (w 0x10e402c863706d6 0x1114454896c85a3 0xcee15b89530886 0x23d423484490039)) (q (w 0x16431a863d0836 0x190c32284710fa2 0x16419d8636803b 0x11c400e86411236) (w 0xfa41f286450fa2 0x7616883df0c86 0x190419dc45112a5 0xdae26c84e10c92))) (q (q (w 0xe0e1b5895d0a69 0x191c3258421003a 0x254a1e4c0590c6e 0x14d424486410e7e) (w 0x190c1e486490992 0x192c210801d06d6 0xf2602c86370c8e 0x18dc32384210705)) (q (w 0xadc4b2438380b2 0x190420d83528873 0xea43cc857b0872 0xf241c186490992) (w 0x18d431e863906d6 0x16431b83e907ca 0xf7c210801d0c86 0xd4e325864705a2)))) (q (q (q (w 0xe1a1b5c9190c8d 0x190421e82a9128a 0x190c1b58489120a 0xdae32384e30842) (w 0xd9c27e82c3070d 0x251424a86350c7a 0x192426485350912 0x190c1f483e506d6)) (q (w 0x192c1688421003a 0x76323835309c6 0x743e989611231 0x190c210835306fe) (w 0xaec18f401d8c8e 0x17fc054890e8587 0x18dc1f685e3003a 0xb441ef863b00b2))) (q (q (w 0xaec220401d8c96 0x18ec287801c80b3 0x76168864b07be 0x1cba168c37306c5) (w 0x14321a9c43d05ae 0xc8a1b3c4570432 0xe12191c56f0b22 0x94c062436b86a2)) (q (w 0xb8e27182e28707 0x7600e853b0c95 0x14321e4c1c50f41 0xde426b4439842a) (w 0x117e0f485088893 0x36a26bc3ed0a39 0xbe401144f7806e 0xbe648f851c8047)))))) (q (q (q (q (q (w 0x194a2a6c0f70829 0x221a2bdc65f0916 0xdb40ea459187be 0x2d4094815105e2) (w 0x81c33240b5816e 0x54603985c4816f 0x15ca0eac0f30bc9 0xeb40a84207875a)) (q (w 0xb9a0a8c6650f0e 0x1cd2178c31f0672 0x211415c839706e6 0x17fe1d683f686db) (w 0x105a319c4811079 0x21fdc3a307f6 0x168a000c09f0142 0x21cc33046358652))) (q (q (w 0xb5c14d865f0902 0x120432f463d85a6 0x25a4329463f8cc2 0x197c244865d0916) (w 0x143c43646418842 0x148c2cb46458542 0x193407484ad0306 0x69c32785110cce)) (q (w 0x191415382f7095a 0xe430085a30c82 0x196c18b831d0ede 0x1984246862f0c7a) (w 0x197c24586530902 0x19061f088f081d3 0x229a322c03102fd 0xc8429785230736)))) (q (q (q (w 0x1204330833f0b46 0x197c245865301d2 0x1804173884e8c93 0x123431783c70c92) (w 0x194c2408661066e 0x1926074865f0916 0x36a39fc0770731 0x143c210474d80e2)) (q (w 0x1d341e18451087a 0x1974246876f0e7e 0xcdc15383730912 0x18f407484810cc2) (w 0x194c32486570cb6 0x18021e1c65f0916 0xcfc2d183c3114e 0xc84291839b0a5e))) (q (q (w 0x1204330848b0ca6 0xd82074c0e90cbe 0x1fec0c043c386e6 0x197231ec17f0a5f) (w 0x3a432f84890576 0x19261ef866681d3 0x15ea39fc1a902fd 0xbcc17340e981d2)) (q (w 0x1e8632d81128eb3 0x6c43e9c2130515 0x94c10682868fe3 0x20360d588fc8ff7) (w 0x13a41ec253050d 0xe40bf48418012 0x95412987a09147 0xff42a28410914f))))) (q (q (q (q (w 0x3c1cb48a9864e 0x4840bd48b181b6 0x92c12487a0917b 0x23660ad84ac918f) (w 0x18bc3b780350c69 0x1dbe29d88928c6b 0x168a1b5c4e306d5 0xf32449c6610656)) (q (w 0x84c3d048db85be 0xac415348f5841a 0xcdc40b86148563 0x167c41382a7088a) (w 0xfc1ac875d0882 0x22d4005800d0066 0x1f0c3bd82b7063e 0xffc3aa881b0f7a))) (q (q (w 0x205e07985e08ebb 0x1864397858d0f7d 0xc541c9839b1282 0xa9c1ac86151036) (w 0x185c30d87bd0f86 0xc563aa850f0842 0x1fbc3ae87250f7d 0x14941cd89410c32)) (q (w 0x20822c6c7bd0f86 0x186442584c70fbe 0x1efc3e088ef088e 0x11c418a858d11d2) (w 0x186c301882b0c2e 0x18541ac85130a1e 0xce419e833f054e 0x1ef43e185250642)))) (q (q (q (w 0x11a218ac7551036 0xcc18e433d8282 0x1ef418a858d8572 0x22d43de43159036) (w 0x1fbc3ef47259036 0x144c30b87c10c06 0x25043aa88210a1e 0x1cbe3e187bd0726)) (q (w 0x206c39782e50e49 0xae440d47258eaa 0x212a392c7bd0e4a 0x12d222ec84908ba) (w 0x209a25ac52b0fde 0x1cd4319818f007e 0x1f0c292845d0716 0x12d41ac84331036))) (q (q (w 0x167c19a882b0c36 0x185c3e08615062a 0xd2c3de875506be 0xc2418b43158e4a) (w 0x12d418a82af076a 0x185c1a5881b0f86 0xf4c3de835f0f82 0x22ba18ac7250eaa)) (q (w 0xc542d082a7066e 0xd6440d87c307a6 0xc563de87550e4a 0x13f21acc011072d) (w 0xe6c4a086190fde 0x10f4221844506b2 0x14ac29286170842 0xc5430882b70f86))))))) (q (q (q (q (q (q (w 0x206c3aa82e50f7a 0xc7a1c5c7550a1e 0x206c3de82b7001a 0xe2e18a86110716) (w 0xadc1c584210885 0xc54308850f1036 0x110a18ac7bd0eaa 0x504236438b8ffe)) (q (w 0x41c0ce87c6876b 0xc561ff831488bb 0x2114236c2d1072d 0x4431e44b58572) (w 0x16863ac831c8a4b 0x1ccc18e4725909e 0xae4422884f0e5f 0x1d5603b80da8e67))) (q (q (w 0x1cca3acc1970b2d 0x36a399c04100ee 0x1d2c18a80771012 0x1d7607c85d08e97) (w 0x34400783d50731 0x1ef615b844281a3 0x36406d83d7116d 0xc54408803d0f7f)) (q (w 0x34418a47c18e96 0x35a068c7c10e96 0xc54068874b8016 0x34618a87c10eaa) (w 0x23b208cc1190fd5 0x254c3714315831a 0x22123e0c42b085a 0x1cbe15b883f0e5e)))) (q (q (q (w 0x110a3e1c1410445 0xd223efc00d001e 0xc8439c434990ca 0x1fae228843e8e73) (w 0x98c0e0823d0445 0x20260c5827c8fff 0x602408c41b08d1 0xb42cf481b845e)) (q (w 0x9c2d5402b8056 0x72015c02b0c12 0x1e8c32740c38186 0x9a430047278e4e) (w 0x15cc34447a384da 0x209e2a288329043 0x20ae30280eb0b4d 0x19b430480990bd5))) (q (q (w 0x195c27586be9067 0x16e40d286929093 0x2216377811290cb 0x5223c6c19f0f19) (w 0x22de0bd88b582ae 0x36a477c6750225 0x240603888f98076 0x241633882630cad)) (q (w 0x238a3bcc7790c01 0x99431748e384d2 0xf323c8c8e30f22 0x183a485c2df0a66) (w 0x1e8413581131202 0x5f4006817a922f 0x83448989169233 0x9a449349138426))))) (q (q (q (q (w 0x244c14488c70496 0xa22489c213041a 0x19323c8c9130f22 0x246248bc26b04ce) (w 0xa2447a891b82ae 0xca44b1491f8f22 0x10401a866d0b4a 0x1de4299852702fa)) (q (w 0x55c2f383ed122e 0x1a04477828904aa 0x244c3c8891f04c6 0x18ba3c8c213041a) (w 0x98c13288f50332 0x2404307878c9227 0x8340cc87a104d6 0x227a48fc7910426))) (q (q (w 0x14440e647a38f46 0x242c31b41cd8462 0x1e3c321803d07c6 0x18ec2f1807101b6) (w 0x73404b80ad014e 0x18de49381550f46 0x197c33183e30b0d 0x179429385110f3a)) (q (w 0x73405680a70cae 0x19940aa89150cc2 0x1e8c31b826911ea 0xa044898795123e) (w 0x84c10b820d0f22 0x161e48b8778839b 0x1d0c2afc2610abd 0x12e61a884b88c6f)))) (q (q (q (w 0xf461e8837506c5 0x18ca321c60f0225 0x1a2c08947438656 0x1d0e29387428f1f) (w 0x1f9a3c8c1cd0c6d 0x12ac257879585fa 0x227e19484148f3b 0x7343c889010e4d)) (q (w 0x19a4131864e839b 0x4d4098817a9217 0x14cc29883129227 0xca419a86b68627) (w 0xf7c1f085fc923f 0x24a629983ca924f 0x242a320c09d0c81 0x98c3d047478e8e))) (q (q (w 0x1dc47c490b91de 0x24ae00880da91f3 0x238c2bf82650c99 0x1d0247cc8f911c7) (w 0x48c0bf4935875a 0xdcc2888362927b 0x3c1b9c399072e 0x2516289807701b6)) (q (w 0x252e31d82690cad 0xfb436f494d8a26 0x1ae2493c9270bde 0x251447c456d8ada) (w 0x19541348638928b 0x178c1f18928929f 0x178e3258097014e 0x178c494c00b01b1)))))) (q (q (q (q (q (w 0x253c288864706a2 0x1eba4a6c94d128a 0x1444333866307c6 0x24a404b80a70bca) (w 0x253413485131296 0x1ebe4a2894f0a66 0xc4a494c41b0cb9 0x110c16f865d0556)) (q (w 0x194c28884210cbe 0x203c012800d001e 0x25144a787af01b6 0xaae3d180ad0cae) (w 0xaac189c7af01ad 0xd442f142ab8f46 0x253c13485110c8e 0x23144a587a3128a))) (q (q (w 0xc4c3d142ab8556 0x92414342ab8556 0x175c46d85cc8627 0x177c00983e30e4a) (w 0x25c05685d10b7e 0x14cc06c890101b6 0xa2a2f1c2ab0076 0x1e443c5c2870f16)) (q (w 0x59411087a38b8a 0x1ebe2f186370556 0xa2c30783130f19 0x9ac3c6c5c10f22) (w 0xaac2f186370f5e 0x18dc3c682aa8bc7 0x1e3413587a28f1b 0xaac0b282210c6e)))) (q (q (q (w 0x1e4611689128f1b 0x29c3d1c03b01b1 0xaac2e2826b0b82 0x93414147af8bc6) (w 0x252e01d82aa918b 0x2536321826b0f41 0x178c4a5889b0c6d 0x3623d7c7af039a)) (q (w 0x1ebc3c6894b814e 0x1e8c15545e38bc6 0x36c008881a8f1b 0x1e34155803b0556) (w 0x198413586148f1b 0x1ebe10a828a8f47 0x184a4a8c41908d1 0x8843c5495588e2))) (q (q (w 0x1e3431b82ab02ca 0x14cc2ff495784d6 0x168c10786650bc6 0x18dc0d387a3034a) (w 0x168c071878d0556 0x9ac2f182ab034a 0xa243c6863712ae 0x17fe3c686370492)) (q (w 0xaac1448791118d 0x1e2c135878d0c6e 0x18dc15581650442 0x25323c5c26b0f1a) (w 0x17fc3c58199033e 0x17fe3c686370556 0xa1c10789350c31 0x6640cf894d0492))))) (q (q (q (q (w 0x6942cf81a70f46 0x14cc2f182ab0c6e 0x19122f1c78d0bfe 0x47e0a28643023e) (w 0x47e08f803102f9 0x92c12487910c85 0x17fc2f182890516 0xaae155878d0c6e)) (q (w 0x178e2888421087d 0x18de005801102fd 0x128a3c5c3df0a39 0xa841a3478d890e) (w 0x41c0a48912868f 0x1e8e2a488a08f23 0x23b2450c4e50c01 0xd0c15348c78a92))) (q (q (w 0x24d622886109227 0x18322c8c0d10b21 0x14ec3c5494d87be 0x14ec2a087148f17) (w 0x231e07c88c692af 0x171a4acc1cd0121 0x19521d2c67f074a 0x23e62c383a311f2)) (q (w 0x23e24aec01506b1 0x98c2e282630442 0xe841d185dc91f3 0x1b341d685ce92bf) (w 0xb7c384496192be 0x25961d185d692c7 0x5424b4c3a30bb5 0x79c0f489590a16)))) (q (q (q (w 0x67c143839b0f42 0x1d1c0e6828b0332 0x98c13282210c5e 0x99c3bc415191f2) (w 0x190a0a8c22102a2 0x190a0f3c25504a6 0x24d2133c1b3035a 0x1de6300879f09d2)) (q (w 0x1e7e10a820f0c85 0x23e609c813302fd 0x1e7249ac0f50b2d 0x65c250495988b6) (w 0x195412e868692d7 0x25be10b889a92db 0x25c607680fb0b3d 0x25ce0d981ad0f41))) (q (q (w 0x194a448c0e11121 0x1e824bac661064e 0x14d24bbc1ab0362 0x26411249798e9e) (w 0x25f602f809492f7 0x14d24bfc02d0ca5 0x12343ab4981891a 0xef4108897c8eaf)) (q (w 0xe361c683c29307 0x11fa1e1c5ff122d 0x25c4415447f885e 0x165e29e85968bff) (w 0x1fd2319c5390c65 0x14e43fb47f58a6e 0xdae200836a8fef 0x21d2415c071089d))))))))) (q (q (q (q (q (q (q (q (w 0x100c2ab48758806 0x158e2a285628aaf 0xc523acc5470eb1 0x13ac405431584ba) (w 0x245e08389589017 0x21824acc1111305 0x43c43d49718a6e 0x24462a2891090f7)) (q (w 0xf3a447c541111d 0xfe420a49838802 0x135e29d84d6930b 0x462476c25d11d9) (w 0x150420b411981fa 0x231e12e88c6930f 0x20024c4c25f0e79 0x137c1c548018a86))) (q (q (w 0x96e12d87fc8717 0xb8a3fec3f90825 0x144c1b942e38802 0x10061fe856286e7) (w 0x209a19ec48d0679 0x43c22e456387fa 0xc562a3831488bb 0x2442413c48b10f1)) (q (w 0x100c39643fd87fa 0x223e07c888e90f3 0x24d2392c0410e49 0x151c4c449118a92) (w 0x96e2a4825a926b 0x248a4c4c0e10bf9 0xec31749238016 0x98c110858704ca)))) (q (q (q (w 0x222c32486569317 0x752324c0f10bca 0x6940cf85a3114e 0x17140e6828b050e) (w 0x262c20884170c92 0x1d1c0a885330a4e 0x8842c382650c5e 0x69c449415184c6)) (q (w 0x18f431741d5834a 0x1926131822104ca 0x242a449c32702a1 0x5f40ac88f910a2) (w 0x224c33084ad095e 0x994317874703aa 0x54419082630442 0x224e00a831c83ab))) (q (q (w 0x98c32481d50ca6 0x54431a81510642 0x98c13282210b0e 0x14cc293889882a3) (w 0x1af419485bc83ab 0x9960ac814884c7 0x10bc255463582f6 0x130c2104649885a)) (q (w 0xc6c16d89828987 0x10fc2b0846091f3 0x5860b0828888c3 0x90426bc4c909ad) (w 0x260e1f187f68ac3 0xa1a226c4b70899 0x1bcc08944b783ce 0x263615483869317))))) (q (q (q (q (w 0x263e36584c90d9d 0xc16254830510e5 0x11aa4c8c3df0d2d 0xaac301499385be) (w 0xc721e1c3c302a2 0x44a211c17f0846 0x18ca4cac24b0492 0x132437b49978656)) (q (w 0x266608986f30dde 0x1ae24cdc42b0225 0x1c0a4cec5b90656 0x1b6435b85f710ea) (w 0x199243ac6150e1e 0xfc161499f8992 0x26861ef87f68587 0x7524d1c2330fed))) (q (q (w 0x112428641d581e2 0x112610a84570a12 0x171a3eac2050fa9 0x44a4d2c1510556) (w 0x1b9c08949a78ba6 0x26ae35881129353 0x1be24d6c151044d 0x724d7c491091a)) (q (w 0x2642f7457f8afe 0x26c60a887568bdf 0x1b523e1c1510f85 0x9a4326441b8836) (w 0x2942f749b382a2 0x26d616f84048bdf 0x26de08a813d02f5 0x26e603683a306d5)))) (q (q (q (w 0x173a4ddc4e90df9 0x7d24dec06f00d2 0x197a4dfc1c509ca 0x14d24e0c64d0282) (w 0x3c42cd49c38a82 0x5240be49c581e6 0x27405285e0938f 0x171403586549393)) (q (w 0x24e4329406b937a 0x5044c949398cbe 0x5440b649bd891a 0x272e068841082db) (w 0x44a4e6c3ad0a82 0x9c0b649cf8dc6 0x274e068853493a3 0x2746246814113a1))) (q (q (w 0x8924eac06f03ed 0x39413d49d782a2 0x115c21c49d98402 0x124c01687c493b7) (w 0x27761bc84d48f8b 0x31c062802107e5 0x139427586ca93bf 0x278e04c89d693c3)) (q (w 0x10c6218842d0a0d 0x1c5e41b87170d21 0x1d5c32f811b0df1 0x10ec347416f82de) (w 0x123435a47578e12 0x4d40dd49e58926 0x279e0d282888377 0x27a60a882ab0cd9)))))) (q (q (q (q (q (w 0x1b224f5c1ab0511 0x15ba4f6c6c70902 0x90c12249ef87ca 0xfa41f285748487) (w 0x27be1f489ee848b 0x2342081c5850205 0xb2c20b45858246 0x14ac2948331093e)) (q (w 0x14ae05388f6893f 0x1f5a468c2db0809 0xd406c49f18066 0x1474279827a93e7) (w 0x286050854a89e7 0x14d24fac1830b2d 0x114428449f782a2 0x14f40a8827a93f3))) (q (q (w 0x5643ce49fb8476 0x1b243d889fd8eca 0x5444e949ff8866 0x1224501c53d1403) (w 0x19544f086870d8a 0x1434267887a940b 0x60c3d889f90f3a 0x9ec3b881fb0f06)) (q (w 0x122436486c501da 0x8ec29e81510902 0x892503c6c70d0e 0x1d8c4fb81ed83da) (w 0x1afc3bb80a5140e 0x14f432a81510a1e 0x89630586870476 0x281e34387630c15)))) (q (q (q (w 0xcdc17281770635 0x143421f83bd0eb6 0x122c36487b10d56 0x108450284810912) (w 0x7ec36186c70a2a 0x281c10085cf0f06 0x1954343866f044a 0x195411289e11406)) (q (w 0x27ea0bbc66f0d0e 0x24042e742258406 0x18dc0c1843b0402 0x1a1c32a803b01b6) (w 0x1efa0bbc1770cde 0x9543cb475b8082 0x95410987968f7f 0x27da501c2890516))) (q (q (w 0x280a502c6c509d2 0x4540bd4a038ff6 0x27fc21184ae940f 0xfc20a817d0642) (w 0x122c355852307be 0x1b240d384890d8a 0x1efa211c6c70902 0x27fe14488510f5e)) (q (w 0x11bc23888eb0d91 0x137c27481d90d8a 0xb7416283210e9e 0x11e420984150a6a) (w 0x1b0434d853b07be 0x1b1c05284230caa 0x12c428786bf0eee 0x182c0bb866f02a2))))) (q (q (q (q (w 0xa2c41687e485bb 0x275a211c2891406 0x25ec2f646c1838a 0x1e5a3bbc1511406) (w 0x280c3fd819f0332 0x218e068886292f7 0x19544f08a0982a2 0x283624086c69417)) (q (w 0x1efa4f6c1a713d9 0x7ec14547bf84a6 0x182c3bb806b0fc6 0x27844f68655038a) (w 0x1dde33786550d96 0x1b243d581fb1049 0x25ec03586c70902 0x1ddc11982410bda))) (q (q (w 0x1b2c4f0860b02a2 0x281a035c66f0caa 0x7ec3f281f302ae 0x19ba3bbc2890516) (w 0x5dc16e806b1416 0x17b44bd85ce80d7 0x1b1a16ec0e101ce 0x182a412c6ab0916)) (q (w 0x1ae035817705ba 0x143c35f89830d8d 0x19bc3fd85ed0482 0x6643cb81a70d92) (w 0x261a16ec177033e 0x25ee06886cd12c2 0x260e268820f0a15 0xcd41fb897b0736)))) (q (q (q (w 0x6942d682dd01a2 0x1b240cf81990f2e 0x5da16ec177034e 0x14e44e943f793da) (w 0x1b2416e89e107ee 0x19bc32a8151034e 0x10441242dd82ee 0x12243d843f78846)) (q (w 0x1eac36384ab043e 0x1b243cb815702b2 0x54450187768847 0x108c08681488eef) (w 0x1040be817f0242 0x122c24486ab0d8a 0x5dc50683f70d8e 0x19ba1fbc2dd00d6))) (q (q (w 0x236a211c9e11412 0xf8c02086ab080e 0x1e5c2f68857105a 0x1afc36387910f7e) (w 0x108c203c66f0a1e 0xfdc144828b10a2 0x1ac0bb865505ba 0x1fec07985ec85bb)) (q (w 0x16b407b85ce87ef 0xd407b85ac8847 0xa2c3df813102fe 0x16b2355c5cf0512) (w 0x964077882d006a 0x3be2e786ab0bda 0x3be07787770cdd 0x16b43cb83f70845))))))) (q (q (q (q (q (q (w 0x5dc0cf81a50332 0x714077425985ba 0x214420386cb13c2 0xb7412c82890516) (w 0x1954337817700d6 0xef447d82a680d7 0x14ec1ff88d481df 0x9662a4827c82ef)) (q (w 0x1224363427d82a2 0x7b413d42dd8d8a 0xfde2408a0083db 0x165a035c06b0d9d) (w 0x123436343ff831a 0x14f40a88896880f 0xde443d46ab8476 0x1ec44fc879d0a1a))) (q (q (w 0x26f21bcc6c50d92 0x101c31c477788e2 0x5443a78535104b 0x19bc343853d00d6) (w 0x281243dc0d10d9e 0x237436748978a7a 0x7bc0b548d582a2 0x86a0b5c1510876)) (q (w 0xbf4086834301de 0x1d9448b879d095e 0xde436487b10b5a 0x5ac0c1818d0316) (w 0x23544f086c70282 0x21ec41288970866 0x195433786c301a2 0x1a1c367806b0c72)))) (q (q (q (w 0x1f3418082a681df 0x5441114379895a 0x20923d8c1c50447 0x14ec4bc47cd80d6) (w 0x19bc0a880d10d9e 0x27c05047cd8f9a 0x2860a086c6813f 0x14d2412c6330d8d)) (q (w 0xa1a43dc151080e 0x1efc3cb8897841e 0x1b244ff81b3035a 0x1afc42b83df0fee) (w 0x153235fc6c70a1e 0x3242d6833507b2 0x6b40ae81ab0d92 0x85c10a85cf0f2e))) (q (q (w 0xa2414385ed041e 0x25c35f82330482 0x14ec06880ef0cde 0x26b22a6c7cd0d9e) (w 0x2092050c6390142 0x6ac36485ad066a 0x83c10a8797035a 0x8cc14482870306)) (q (w 0x1ac337854d0142 0x2863e680ef0d9e 0x21ea077c1511301 0x284068853b13c2) (w 0x1ac31c86550cde 0xddc1bc406b8d9e 0xde62a484f08143 0xeba278c3df0fe9))))) (q (q (q (q (w 0x24fa1d7c55b0b02 0x11ee25684af08f6 0x11ec2a6c3411225 0x1afe00f80508b03) (w 0xd0e2298343095d 0x13a229c4470f19 0x1f2437c40838106 0x80c13d47498e92)) (q (w 0x1c1424586b88f1b 0x1f3641086968f7f 0x209638a83df0db9 0xe2242bc03f02fd) (w 0x24f21c4c28f0526 0xe041e5487b807e 0x100438143818826 0x235627585988797))) (q (q (w 0x23760b1815b0ec9 0x1b62489c03f0301 0x120435b493f8902 0xc9c2db49798916) (w 0x1aca48fc91f0b56 0x11024bdc4930922 0x139c32e445788ae 0x6d425744e789d6)) (q (w 0x18024c0c33f08b6 0x2dc2e2497f92fe 0x20e42e440b79006 0x122c2eb48399006) (w 0x16624f6c5cd137b 0xaa417145998406 0x1cf6101873c85c7 0x22ea1c0c3810a69)))) (q (q (q (w 0xf6445f48bb831a 0x124c24386b693ff 0x16ec10185a29407 0x281e43c8612940b) (w 0x16ba4c2c3df1309 0x186a504c5bd07be 0x1e3430c494d929a 0x2941c0478d8c02)) (q (w 0x89c0b387708703 0x59e29a823b014a 0x89e214842509f9 0x10a62f284df0bf5) (w 0x54a505c4510a19 0x54e28c851d05de 0x15ca35fc1af0d7d 0x640264a0d8742))) (q (q (w 0x28461218244941f 0x1932509c5730ccd 0x7bc3e24a15814a 0x285e130827f03df) (w 0x142a39ec5430e79 0x23a50cc21109a2 0x34a50dc37706f6 0x21e250ec071005e)) (q (w 0x93c3214a1f89c6 0x11c435b424f84a2 0x80c35d42518d6a 0x80c4c54a218ca6) (w 0x1e143674a238f42 0x1b1427486548f0b 0xf7c36b44e789ce 0x159c10546c58e12)))))) (q (q (q (q (q (w 0x289626885088acf 0x12aa2f4c0e10bd1 0xb6c23c4a2782c6 0x5560aa81129453) (w 0x1972450c8a10c2d 0x198a515c4e509c2 0x179a4ddca2b1376 0x6b44cd4a2d81c2)) (q (w 0x23d426f898a9337 0x195a4c5c20d0426 0x1672517c6dd09be 0x1c3a518c0e101d6) (w 0x186a519c5450a76 0x137c38a49899312 0x205c2cf4a358cce 0x138437c48179462))) (q (q (w 0xaac4d9857e946f 0x193426f867e9367 0x28ee12589ea9473 0x5da3b7c0eb0edd) (w 0x3e43484a3d81d6 0x39c2e44a3f8bb2 0x3e42e04a4181da 0x137c3864a4381da)) (q (w 0x13a42ea4a458cc2 0x3842df4a478b8a 0x3c42f04a4981ce 0x44a524ca490b82) (w 0xeb435d4a4b8dd6 0x29433f4a4d8b9a 0x1b4c0894a4f8dba 0x16ec1d6859a94a3)))) (q (q (q (w 0x104c20a8a4d0652 0x29562d8811294a7 0x27142df80f70b39 0x6ac0db8a4a8b3b) (w 0x295e0d887ae938b 0x170252cc4010db1 0x166a52dc0eb01ee 0x297652d859f01ce)) (q (w 0x297e2e680f10bd5 0x3dc2e883df0bbd 0x3c42f84a619412 0x147a531c113134e) (w 0x18a532c6bd04a2 0x18e06280c906f6 0x22121bdc1ab0505 0xcd43194a6784a6))) (q (q (w 0xcd40c7863294d3 0x29b61ef840094d7 0xdea537c0a511e1 0x6cc48b437b84aa) (w 0x1dec17b84ac94e3 0xcfc0db85838b06 0xd4e1a9839694e7 0x16e253ac2fb07e5)) (q (w 0xd4a53bc6b90652 0x1c221a9c2b70f82 0x118253cc6810282 0x10cc1a944618022) (w 0x29ee15b839686a7 0x1cd253ec1411359 0x11543ce4a7f856e 0x2a0e08381b31503))))) (q (q (q (q (w 0x2a1625682f710d9 0x28c42d887fb0225 0x1fdc30a4a3181d6 0x2a260d88112950f) (w 0x2a22545c5f10225 0xa1c14582490496 0x1b6244dc89b0be2 0x25943634a898fee)) (q (w 0x171c1d1866e92cb 0x6b451382888747 0x2a3612a87b2944f 0x262a38bc1650e2d) (w 0x6c44e2498b842e 0x8a60a88228938b 0x2752460c4031181 0x42422449d589d6))) (q (q (w 0x276612e89d88893 0xc223e3c6490f8d 0x10942264309853e 0x1f5626f87d4889b) (w 0x1dba24fc545093d 0x14a40b5476f87f2 0x22ee24988ba82d7 0x1cf21fcc3f91121)) (q (w 0x1504280473d84d2 0x5be0a8816e8a03 0x204a2a0c53709fd 0x43c23d481384ba) (w 0x1606087858088f7 0x13ca448c4db0a05 0x122440244f38a42 0x1e361e1878c900b)))) (q (q (q (w 0x26ca191c2270645 0x9ac4ea45338a66 0x26fe0a889be9367 0xc22201c40311b5) (w 0x151c45d430985a6 0x5be4d7816e8a8f 0xde22a1c5431025 0x1924050437984c2)) (q (w 0x16060d785808143 0xd1a279c52d09e5 0x3c2364347853a 0x3dc2e3446d9246) (w 0x63c4cb48138b4a 0xe961d2866e9177 0x236e33883e30bcd 0x1b524cbc2530505))) (q (q (w 0x19ba04ec5f3013a 0x123c35b466f8742 0x1bf238cc7190df6 0x1c024eac7050912) (w 0x1b3a547c7090912 0xcd42da4a918742 0x1e0612a87809527 0x2a5633c84890ced)) (q (w 0x2a5e2f984890be9 0x2a6636a84890dad 0x118254dc3351411 0x254c3de83530266) (w 0xd4e3bb8a508267 0x1b22230c48b0d65 0x19fa3bbc70d0742 0x67c1454a9d8cde)))))))) (q (q (q (q (q (q (q (w 0x27242f7860c953f 0x2a8e0d882829543 0x1812223c4471121 0x169a448ca411486) (w 0x3e42e34a4181ee 0x8ec4474aa58cd2 0x2aa601a80da954f 0x1722555c23b1341)) (q (w 0x17a43024a419482 0x105c24e827e8bd3 0x3b42f0449d8a6a 0x18222f4c5e901ea) (w 0x1842556c68501da 0x1a3a557c68d01da 0x22b2558c68d0912 0x118437c48ad85b6))) (q (q (w 0x163e2c7831688c3 0x2ace0a8855f0cd1 0x1184244848f0d69 0x1844244861288c3) (w 0x3ec07c859a956b 0x183c076868a956f 0x2aee01f863c9573 0x2af6216842f0951)) (q (w 0x199c2d187590c99 0x2afe038880e8eb3 0xd6c28581cb0989 0x86c3e541cb899e) (w 0x1432560c1110216 0x233422884d30436 0xb9c18f44d391a6 0x22c603b88b0919b)))) (q (q (q (w 0x1d82561c1970b49 0x137c32f4ac58402 0x34426f89f6958f 0x2b2612085fa93ef) (w 0x193a565c4030cf1 0x121438148399072 0x2a2436b4acd92f2 0x2b3e31a84ac9513)) (q (w 0x3e007800b072d 0x1c2435e89b50dbd 0x14e43864ad18c36 0x23043094ad38a6e) (w 0x1822460c60d0c12 0x16f2503c60d140e 0x27d42564ad58052 0x193c274868c93eb))) (q (q (w 0x1656068859495af 0x2b662ca85970d1d 0x10ea1a3c34714e9 0x1722486c23b121a) (w 0x1ea441c869510fe 0x8ec510837890ff 0x118446b86b294eb 0x5443298a751206)) (q (w 0x182434280d1157a 0x80c48648d790b2 0x255c0688a52921b 0x2b642cb868894a7) (w 0xfcc18084ad0306 0x235c455834b06ea 0x29d62ff834707b2 0x181430c8aa70b81))))) (q (q (q (q (w 0x165c3024aa782a2 0x29d64588a7495b3 0x26a456dc14102d9 0x294a56ec1b30306) (w 0x94c3fd8287041e 0xac4f28a8d15ba 0x294e0a881a70186 0x29743fd8a3104cd)) (q (w 0x11fc2568a530366 0xfd41ec8a75151a 0x2232133c3471162 0x1b7c2de848b05be) (w 0x99c30d87090d7a 0xde2133c0d11162 0x2a9c43f823b016e 0x78405889de90ff))) (q (q (w 0x12f4285821b03c6 0x21fc22d88ab06ea 0x216413383f50a22 0x2af443b84451162) (w 0x181411d878c90ff 0x6a44ae817a93bf 0x26b40b3813d0afe 0x1a3c383823b09be)) (q (w 0x54405289b50cbe 0x1d8a0b3c0d110b2 0x195c36e86890406 0x216428889df02ce) (w 0x26a42ca8a5082cf 0x12f42c0850b0422 0x116c455834b06ea 0x21dc46b887f02ce)))) (q (q (q (w 0x99c45883d9157a 0xfcc1ba88aa82cf 0x18620b3c16705f6 0x12f63028601121a) (w 0x1a222cac0ed0d1d 0x16544da887f81da 0x2ab442c84bd11af 0x1de63bc8a06897b)) (q (w 0x30c3bc802d02dd 0xc0425681830352 0x240c455837507e6 0xf6455e8877097a) (w 0x2ab442c826702a2 0x2302180c8b102ce 0xdd41c982a911ae 0xc0419082fb07e6))) (q (q (w 0x22c41ec8167155a 0x4ee09d811282cf 0x24ec32488510f3a 0x2b42180c1b7101a) (w 0x22c4133830102ce 0x29920b3c3f507b2 0x2164133c6850476 0x1de6068841486eb)) (q (w 0x18523b0c1510ec1 0x1de419388c1936a 0xdd41e58a5911af 0x3b4543437590b2) (w 0x101430243cb8476 0x18321e5c2df0796 0x1654309490d90fe 0x24341e5c3cb0b2b)))))) (q (q (q (q (q (w 0xf644588375155a 0x22c430d437582ce 0x1a5c193877901da 0x21641ba86bd0e1e) (w 0x10521bac16707b2 0x225a486c0d10a76 0x276c4d589df84a6 0x13a426f86b30d76)) (q (w 0x5dc48f880d0ca6 0x1ab429d89790a6a 0x3440a886090d6a 0x235e1ec88d6940f) (w 0x235c36c83271219 0x5da46bc53b07b2 0x184c36b8703064e 0xfd44588a0711ae))) (q (q (w 0x64109806491af 0x1fec40689ab00cb 0x39c07585cd0b56 0x1fda486c8b10c12) (w 0x128623884a1120e 0x1282483c4050c29 0xb7c4838a07864e 0x281c36c49078a76)) (q (w 0x26a2483c53b120e 0x16d43fd880d00ca 0x184c07380eb0bae 0x243456688b1120e) (w 0x1961fa83d911ae 0xb7c45884050c35 0x19438486bd0dbe 0x1961ec816706ea)))) (q (q (q (w 0x137c33b89030cfd 0x21e4326867509d2 0x2acc07687790642 0xf6433488b10c06) (w 0x14ec33c866d0ce2 0x59e28880650d02 0x11fc47781b30959 0x1de44098a8d0ff6)) (q (w 0xc042d283470652 0x19b41fa83d902ce 0x144403286810a76 0x1fdc13a866882cf) (w 0xc9c3bc84a10c66 0x14ec24581670cf6 0x19433686790d02 0x2382032c51107b2))) (q (q (w 0x14141e2416781a2 0xa1a13ac83d0ff6 0x26d430d43479346 0x21644ff43758dbe) (w 0x20ac2da447f81a2 0x26c4347850581f6 0x36c012803b0afe 0x2b5a409c0d100e6)) (q (w 0x1a2241eca4701f2 0x3e42eb475d8eba 0x20f429a48d78d1e 0x204c1e2890308c2) (w 0x216414d815108fe 0xddc1f982fb0546 0x34445f447f81a2 0x2840c1847e8a6b))))) (q (q (q (q (w 0xddc1f982fb0a22 0x99c35e447f80ca 0x344209426790b2 0x1a2411d8a88917f) (w 0x1a44415883491c3 0x36c01285710076 0x28fa409c0731026 0x34416f88131196)) (q (w 0x20d641585d69027 0x1a3c07d80f90b6a 0xe6c29a88e11026 0x204c465870e9027) (w 0x14441ec847f04ce 0x34442c80650736 0x22441dc84bc88ff 0x12f61cd8859117e))) (q (q (w 0x1a5c30d80ed0a69 0xfcc17d83d9097a 0x11fc42c806506ee 0x23841e588be897b) (w 0xf2c1ba87088797 0x216423f84bd04ce 0x99e032839b07b2 0x2a3409c82750225)) (q (w 0xa8c14d88770142 0xfd41bb83f305f6 0x344519841286eb 0x18cc415891e8797) (w 0x11fe35b86b5078a 0x20344ef8a571355 0xee42e680f70b56 0x35c05f8288897b)))) (q (q (q (w 0xf1423f80730306 0xf6435e83cb097a 0x292a05fc3770736 0x20343fd89c50fa6) (w 0x277c52b8a4a88ff 0x247c406847f078a 0x2b1c383447f864e 0x2fc23f8410897b)) (q (w 0xe6c1ec83751466 0xddc1f9829b07ea 0x2fe068826700ca 0x1fec1e2890302dd) (w 0x30c4f2802b15ba 0x2840c181ad034e 0xa6c1fa81510602 0xddc1f982fb0546))) (q (q (w 0xae05f826700ca 0x30e1cd83d90795 0x26ac00c81b100a9 0x16ac2e6880d0ff6) (w 0x182406180eb01ce 0xfcc18182fb07ea 0x230436c40c386ee 0xbee06889fe82df)) (q (w 0x5be06888cb02dd 0xff42eb83b90979 0x5bc309870301ce 0x5441cd83d905f6) (w 0x2fc0158a330186 0x1692015c06504ce 0x19a455280fb1056 0x1941cd83d90826))))))) (q (q (q (q (q (q (w 0xac34086690a7a 0x239205fc0d10a22 0x14f4032839b07b2 0xac30186810cd2) (w 0x2fe0688511017e 0x6b4477827507e9 0x21dc05082d70272 0x144433a871b06ee)) (q (w 0x14e424584a08143 0xf64050867b064e 0x2fc28886790d02 0xac28880650cda) (w 0x196102838a8057 0x28614d829d07e5 0x234a05fc0d1113d 0x122c34740c389a2))) (q (q (w 0x122c35641398d0a 0x13e41bc416f8dae 0xbe2133c0d10826 0x123c346427583f6) (w 0x24dc2d1429d8d0a 0x6dc42842d7914e 0xb5c27485b3139e 0x195a16bca71151a)) (q (w 0x136c34642f989d2 0x2b3435a42fb8d2a 0x13a4329430192f2 0x13a432f43758d66) (w 0x10c442543798df2 0xf2e4aa8614878b 0xfd637d84e90cc1 0x104610a884d0f5d)))) (q (q (q (w 0x1b62209c4e90b45 0x273a23fc6ad064e 0x16cc4ef8a57101a 0x136e1098a9e8943) (w 0x199a17cc2f90da9 0xad43a244f989d2 0xd0e0d483428a6b 0x209a3a2cab71481)) (q (w 0x279c52e48138282 0x11c429c8518904f 0x21360838a809097 0x191243bc0d11119) (w 0x6d447746458246 0x7c0a3488d835e 0x230629d86bc913f 0x110a22bc12108ad))) (q (q (w 0x2312465c2bd0246 0xa941f948c58426 0x20406242a38546 0xfce07580be854b) (w 0x270a470c1970f75 0x3b430c48e581a2 0x24360768600920f 0x255626f84e50e21)) (q (w 0x255433184d90cc9 0x1aec245870692f3 0x1af424587089347 0x34418584149363) (w 0x105a185c0d1079a 0x3443a0441581a2 0xf3606883cc882f 0xf3a1c2c0d10709))))) (q (q (q (q (w 0x34427d43cf81a2 0xc3e068830e89f7 0xc32188c0d10621 0x344443430d81a2) (w 0x221e06889708e83 0x2182479c0d111e5 0x34412d486181a2 0x76068801c84b7)) (q (w 0x24e24b8c0d1130d 0x3442bf493981a2 0x3be06880ee8aff 0xe221c0c0d10701) (w 0x344396438981a2 0x21ae068886a8e5b 0x127244cc0d11131 0x14ec38940d181a2))) (q (q (w 0x10e622d8438893b 0x59a4adc20f12b5 0x11ea0b3c2df07c6 0x90433b43e3835a) (w 0xb943bd447b8be6 0x111408a8440930f 0x11b6005846c8883 0xadc25a800b0b41)) (q (w 0x1ef24e1c9bb13c2 0xb944a0842106b2 0x25544e182b70dde 0x16e24e1c9bb13c2) (w 0x176c19c870b082e 0xec41dc89410b1e 0xadc4aa86ef0736 0x27844dd89c30ef6)))) (q (q (q (w 0x27844e1883f001e 0x7bc49a44179376 0x267440a41ef831a 0x105c29485210b72) (w 0x14a429084a2902b 0x24d61f68712907f 0x7b6296852103d9 0x26ec4f083b91249)) (q (w 0x26764f0807512aa 0x1cac1d58a110e25 0x12bc4ec83210ef2 0x1eec2288183030e) (w 0x1a9437681ef0e16 0x26ec4aa85210c52 0x39410084170d72 0x134a0c3c99d0bb6))) (q (q (w 0xbf44a082a70842 0xd0c0d48765095e 0x27844aa86ef08a2 0x61c00e899d04de) (w 0x7be4dd852d1142 0x176c0728521125d 0x148413f4343933a 0x1de2269c0e50a5a)) (q (w 0x1c4c2908243048a 0x654193852113b2 0x1c2c269862901ca 0x1ae44ce85db0402) (w 0xeac37686a5082e 0xc9c20a899d0bb6 0x1ae429081ef0e16 0x26742ed80e5082e)))))) (q (q (q (q (q (w 0x79410d41959142 0x234c505845703df 0x1c2c18883430552 0x16e453b802911c2) (w 0x3940c3801d032a 0x14b4290826f0402 0x1ae44dd89550a52 0x26742ed88a1082e)) (q (w 0x656210891c830f 0xd12121c9bb12aa 0x19121a1c243082e 0x16e4016801d10ca) (w 0xab62bb82ac868b 0x10541f283ab0ab6 0x14a429083110802 0xd0c174834501ce))) (q (q (w 0x1a9437683210612 0x1ae427584e90a5a 0x1c2c4ce85db082e 0x26ec4aa88a10486) (w 0xa0a184c713030e 0x83c4ad850b0a2e 0x1bbc44181610226 0x5864dd895513b6)) (q (w 0x83c2868445107d 0x5840c181ab0226 0x26ec4aa89db0dde 0x1ae4121870b064e) (w 0xc2434985b9082e 0xe6c2c54161830e 0x105c35c852102c2 0x90c385899d0bb6)))) (q (q (q (w 0x277c08941619142 0x100449a85f90f02 0x26ec4aa86ef08ae 0x176c07183110552) (w 0x5841958029133a 0x61c34982430e16 0x105c35c85291142 0x205422087c481c7)) (q (w 0xaa40718647031e 0x10c014832b0622 0x14a4121870b02c2 0x228420b86b91376) (w 0x19f44a585f88087 0x148410087610fb2 0x10c4ce85db0a5a 0x17e444586da81c7))) (q (q (w 0x1c820b0c3ed07be 0x1ae20c3c52d0a42 0x63e49a84170802 0x2fa031c0a900c5) (w 0x57403186db07be 0x203412a85b90512 0x1bbc38984490226 0x105c35c89bb0a42)) (q (w 0x63c2fc89df133a 0x1c4a031c9550086 0xc5400e803501c6 0x1a4c0c385b90a5a) (w 0x26742ed804300c6 0x295c406811280c7 0x3c42dc85f913be 0x18c07c869301ee))))) (q (q (q (q (w 0x26742ed89550dde 0x1c2c0ca89ba80c7 0xc42031c95500c6 0xf7c4da40e3805a) (w 0x63e29088be830f 0x57e475815f10e1 0x198a096c12d0899 0x121c4e9406380c6)) (q (w 0x3ec41585b8832b 0x3b430b80f90bb6 0xc2603189d28487 0x27320b0c1610e25) (w 0x1d7c37e89f10642 0xff435c8545040a 0x277c442431180c6 0xc443888a5713d6))) (q (q (w 0x198c2ed89370e16 0x5443aa86cb12d2 0xc4606c80a70cfa 0x94c05e882f1109) (w 0x584188831584aa 0x1a4c01780d9000a 0x176c07b85b90486 0x15140ca416180e2)) (q (w 0x3c403885da832b 0x22120b0c1610bf2 0x17c026837b0362 0x221203fc07f0102) (w 0x6c404a8081841a 0x134066871b0356 0xc46377807f009e 0x2c21a1c3fd0d71)))) (q (q (q (w 0x7aa1a2c3c71136 0x1b6c05581cf13ba 0x8344ac8095068a 0x7c18a81b1110a) (w 0x2ae2fc80b90042 0xa0c040c2130101 0xc54188801f0156 0x176c349800b000a)) (q (w 0xa2a002c5f90b72 0xc4600f80ab8102 0x13540f5889b039d 0x25644be80c706ee) (w 0x124442805f04a6 0x8404083110362 0x283a0e7c5f9003e 0x95412988850362))) (q (q (w 0x17e40e7807f018a 0x221402f838280ff 0x11605580450362 0x7c12a82a506f5) (w 0x17e4002807f008a 0x3ac07085db0b72 0x1a4c0b0861701ce 0xce41a140058486)) (q (w 0xb4c2a682a70e16 0x19f4049805502a2 0x22140d888c50032 0x18c377806100be) (w 0x299a022c80d0102 0x11404680c50032 0x2212022c80d0102 0x17c060807f9546)))))))))) (q (q (q (q (q (w 0x265c44240ab8102 0x2ac04680190092 0x17e44068081008a 0x185c07580e10b72) (w 0x14121869301ae 0x643fd8884808b 0x1fa00cc081011a 0x20400c80bb00be)) (q (w 0x23c38d80548033 0x17e440680188093 0x1a4c07580e10b72 0x6602280050486) (w 0x124c03188630e25 0xf40a886470d72 0x36c053867d0076 0x3cc01785b880ff))) (q (q (w 0x185c06d807f0bf2 0x6600280450032 0x3dc30b844f0b71 0x1400c85db01ce) (w 0x6602580cc800b 0x21aa022c49313a5 0xc7a03fc48704be 0x2ae0bc80818b42)) (q (w 0x5860a882ab0cd1 0x20206ec81b01b9 0xc844b84179802a 0x90e0e288d4839f) (w 0xa9610c82110225 0xb4e32789b90b91 0xc46286845b0995 0xc3a18ac0b71071)))) (q (q (q (w 0x2941e743398052 0xd1642c89d28687 0x23b21c1c7270039 0x288434243ab81ca) (w 0x105e19f84ac879f 0x1106018801700a5 0x17b410980f10b9d 0x173c415860a889b)) (q (w 0x8c2227c0f901da 0x78c0ed80c5113e 0x39c2f6860b014e 0xa1c10685cf01e2) (w 0x1ac4288249034a 0xa2c126844c88af 0x115c3cb81b10512 0x1a1a226c06b1476))) (q (q (w 0x1aa226c44d089e 0x182c03880d7014e 0x3cc21180eb0bda 0x274a211c44d0b5a) (w 0x14e4367444d8e9e 0x2e4005808e889f 0x115e00b805500a6 0x132e16f848b10ed)) (q (w 0x197a22ac455095d 0x117a269c6c709d6 0x148450b41e183c2 0x13561078a2488bf) (w 0x145e124824b0f2d 0x1ac32a851113c1 0x141c0f7850c8a8b 0x14362a289d283df))))) (q (q (w 0xb941584577929e 0xac639b831b063a 0x244a2c5c48313a5 0x120428645a18246) (w 0xaac035450d8d8e 0x150a227c44f0a1a 0x4ac0e3450d8846 0x1b2448e86cc8257)) (q (w 0x150c34341c7889e 0x108c2d6c183034e 0x16e622786c90caa 0x13bc2a2878309fd) (w 0x1eaa305c5370bf3 0x182c314c5171166 0x1ac36785370a8a 0x305c44f0d92)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733922307694649371),(2,16241279009),(7,14497276047),(12,66498631664601462463430801),(14,11677450286),(17,111611974123661),(21,1094496220117393614),(33,1089957979229143095),(34,576525628791570479),(36,4624936612328326437093035213947016),(44,127558852665510),(49,16241320050),(50,571996609764109536384212213782),(53,14362820694),(63,64878769872943),(64,119860660584590),(65,65591900248762061748813964),(78,8486484144393913065499),(79,14351864159359312584731),(80,14832845001),(85,8043712770123626799271),(90,9135411188751258165245873797788206449078548275226),(91,136349642924089),(95,576511335140163601),(97,9187573055923462799541),(104,316948317538096495098686013472),(110,6899870504772298784910),(113,4058644027621698297887),(116,14563532854),(119,576525630670594095),(128,11289920815357093109778),(129,222109000056931),(130,14905419600110310195234),(140,2089335797133173826439968242941962),(142,1819510327638032423),(143,56523923687580201645121566),(147,1213336651434709854225462877293230616804341222807568832172872042143816),(149,2271889873848535090615370587144226),(150,297137347494716231541116469282),(153,9150666051479267893455),(156,113262583472192),(157,1049464069919506604),(161,2150183021712667094620374800023562),(168,516155),(169,174245343403991477236379598329606440550466),(170,1026919682966642856),(175,1121528813870252205),(176,12885426239),(179,4612167953620597694493),(181,309520977762821076142776508458),(182,4058549434985549742094),(183,119860592762970),(187,562999986569347103),(188,119860660330638),(195,4612167953620597694495),(199,65427116589088),(201,123616834470152191827386402),(202,64878769848367),(221,8855301948225745174700),(222,8855306451275415355536),(227,1040455773098803286),(229,75264598406562766439227578),(230,12416393279),(231,114907085996064),(234,562998336161030169),(236,174245343485126068015606331356558073069634),(240,136904768463029),(243,7121294485151041167390),(246,35967941480513217115717658),(247,9187523502581048737944),(259,563016479981961241),(270,136352328261805),(273,32989308665898),(274,4612230989720387510304),(275,576527280676577368),(276,32438948806682),(289,4243142982560129671199),(290,15053106169082238533698),(295,6973711525362110013470),(296,1080977168656080974),(300,292768064666468384),(301,616566985867709920896671506464),(305,113259362353233),(306,15906324651),(307,316950433453446740277469642783),(314,75263601840979986606424121),(318,292766965087731744),(326,1085473625686343825),(332,14794739153262386675778),(334,1035941176878686272),(337,15369740506),(338,1121521663957368985),(341,1531967),(342,1765467134794203207),(344,69823878784447326914224270),(345,1085494518957662409),(353,127007486197935),(360,133055538471123),(361,7084234334675854352448),(363,75264524637588221833699344),(364,65289669010057027776749704),(366,126458199400534),(369,896279553872953431),(376,8043721782272227156110),(380,126458467901530),(381,1117019164310954048),(384,16107815023),(386,132506722107533),(388,1089941486219149374),(389,38689721819233695910068250),(390,495439944778072134),(391,495439944778072078),(392,9187564043775399035049),(393,106115422945461),(394,136352327991353),(401,174245177351918909838624457204208132227138),(412,4058644027621966602257),(413,9187564043226314367183),(414,486447590205251631),(417,409872651033993247),(418,105561036013630),(419,7121271943510384009308),(420,8855477601807164031120),(425,36225114144769767848094665902962204719),(426,7301984406539018407394448899768392),(427,12470512453668838203410),(428,118761685827751),(435,1121523315305160857),(437,517963990832963606),(438,1026938926433222798),(441,118210789073046),(442,126457662595150),(444,15436013674),(445,869295894763380881),(446,73752592536779443454320793),(448,2596420803884708148330868529954847),(449,12886327342),(450,531473140380483606),(451,531473140380385302),(452,64877025058838),(453,571996609764109536384279568406),(454,119861331779735),(465,963872585039945786),(466,9150548933144977547322),(467,9187564043225576104141),(469,4722659247085215539225),(471,2434136767347830231678982132613144),(474,4058765635257266298927),(478,1121521666105114777),(481,1294399),(482,9187577558973267247304),(484,4353949547791886106646),(485,1080950780377014302),(486,50583642390554),(487,1117005970171084857),(488,133055739748507),(497,9187564032779745763501),(505,576511335140155409),(506,131956831346800),(507,576525631073640507),(508,576510785988321309),(509,576508586428203033),(510,64878769987646),(511,4612194960923368480800),(512,62128581632032),(513,481935743771074586),(514,414381198463688735),(515,117655193960495),(516,396364600662482975),(517,576509136116899857),(520,136903694753961),(521,79172823998480),(522,70374650413088),(523,1085497266461343889),(525,8486484121854260568154),(526,13282155690358707970088),(527,1884387),(528,1982691),(529,14362001441),(531,66528238559257),(532,136349911801884),(536,16711983320),(540,1121528812863496361),(541,562985691509096496),(544,936845491261612177),(547,4722911480553876947000),(548,1121529363625943209),(549,13282160193960348811304),(550,1117010363922890814),(551,14362222678),(553,38690090848697359412887599),(554,1085494517749383337),(555,65289668897444495090720913),(556,9187564041576107335884),(558,9150670557827942441133),(559,294653608033182348305372545055),(560,15436726383),(566,133055538454671),(569,1085495067505336465),(572,68725584248858),(573,8486340029207381065789),(574,16108069036),(575,1080983771161509969),(590,16241401970),(591,535990485312413728),(592,9187514482735060926480),(602,1089990971021189270),(603,7121271967152904314910),(604,4353954082180255375410),(606,16643973226),(609,1859763),(613,481935193209561105),(614,4722929496600915484731),(617,14362271850),(618,1121529913448865973),(619,563016481592803357),(621,106114617516185),(627,15436791927),(630,117572463712091412198244406),(632,563016481593057340),(633,37783396511001936975593504),(635,113810125013137),(636,8322474087),(637,299615645720110159724353552416),(640,545000433883217976),(642,716156460505505825),(646,7895751446385962442800),(651,7896075762192170156118),(658,102266326671502),(661,932347937874485393),(663,837766849215381646),(665,1425471),(666,1026938926232314009),(672,4612231018861271253048),(673,544971292731113504),(674,14362271830),(675,508966136822898735),(677,1751936541212688394),(678,1085492868750647441),(679,14315123789751604543522),(680,15089887040847405711394),(683,4243215057748501389391),(684,127008090284191),(685,14499591248083033849922),(686,3318099),(687,10603733055),(688,563016481592795165),(689,62128313196576),(690,3186995),(691,2434136759790973803798492227059736),(693,544971292731129894),(694,1089984367642452046),(695,14942313105852063088706),(696,62127709175822),(697,68725584363552),(698,15052993570294320398402),(699,963865986359738454),(700,8596759265629327523896),(701,13825335350),(703,12483674158),(704,1121528812594897041),(705,72846304009446391815987376),(706,127008761307311),(707,12483543103),(709,576525631073607742),(710,118211460325521),(711,8892357580805170086086),(712,562999987106488352),(713,1085481873164476589),(714,105563720335393),(715,562985691509030944),(716,36574359866792833389576223),(718,85772108693537),(720,127007485976746),(726,596751782997838273716421058592),(732,963867638781386838),(753,127558852501670),(756,105563720744993),(759,981870484633411611),(764,64684615475634245856985174),(767,105563720646689),(773,64683988466479724827050070),(788,2687531110200443054116550353910106563873144918),(793,563012083009585200),(794,1067455378080784550),(795,11812593815),(798,102266326794382),(799,16107036726),(800,50033282474013),(801,810742502202261534),(802,127005405601937),(804,16175112368),(823,963872582959571002),(853,833234654902837280),(863,8892267487368790024334),(864,517946946456313882),(866,14630600797),(907,1080969473349263407),(908,131956832059503),(909,125359158403281),(910,131956831797359),(911,1117019161626460249),(913,1026940026482163865),(914,981898531509231775),(916,576509136184016927),(917,48383880863775),(918,576525630670757950),(919,8523422700980246069390),(920,118761685909711),(921,1026938926433427615),(922,8412692695292820635790),(923,1026937277300465809),(924,113808983597131),(925,33249260347934903160397866),(926,4464621008333423632416),(927,1085463728604979342),(928,50583440990240),(929,37783101309046415134425105),(930,105563317993505),(931,12886425663),(932,16108011631),(933,10671571087),(934,10671562894),(935,16644751479),(936,15436030071),(937,16644882551),(938,14429708430),(939,864749406531289136),(940,6862837375893064040480),(941,120410416210079),(942,981890282084319265),(945,562985691509096479),(946,1121528814205984944),(947,1026926830329102489),(948,118208171548814),(949,118208171557017),(950,113811198828698),(951,562999987106209809),(952,4722659249834732945440),(953,132504104665257),(954,576511335207272479),(955,1117024663345430617),(956,70374918848544),(957,1040449725382910154),(958,136353267245134),(959,117660630048832),(960,106114617548957),(962,14362312823),(963,136353803870262),(964,1121530462063755417),(965,68727262109756),(966,74959230563730791508213790),(967,864790096045736000),(968,102266997956777),(969,932341891634380959),(970,15906513068),(972,14315123807345938333762),(973,98967590600828),(974,132506721845420),(975,9187347845151808798750),(976,98967590600758),(977,292768064666533913),(978,932341340804694166),(979,1117025761380720704),(980,136352327721024),(981,1085473625686343855),(982,1121524408642306150),(983,136902151110825),(984,517946946456313898),(985,132504104698029),(986,131951999442974),(987,113260301770782),(988,927847088032440384),(989,4722659247634971361311),(990,1040455773166624934),(991,133054732320879),(992,125908511481958),(993,481918149437308975),(995,9150670557827942449320),(996,16107036775),(997,16711983288),(998,981890277789138976),(999,8855414550312466382990),(1000,16107552879),(1001,106114684625049),(1002,4464503913093844484121),(1003,127007553347726),(1005,136351858401432),(1006,1085469226834428073),(1007,15503999119),(1008,4722929496602325114971),(1009,4353683833214512390166),(1010,851282596570955932),(1011,15906472108),(1012,33249407921889691792883726),(1013,1121528813870399654),(1014,8596759265629327753272),(1015,1116979576859156510),(1016,106114214731921),(1017,1116998267818156087),(1018,563016481593065532),(1019,563012083009683516),(1020,114363102060686),(1021,106115020071065),(1022,576511335945928736),(1023,562982392705753130),(1024,596758433233301061579059953696),(1025,1116976274834137143),(1026,517972787932512298),(1027,8892199940523017183388),(1028,38688024583653881232490513),(1029,4722911482202070376473),(1030,106114483200145),(1031,13892837526),(1032,4243246592293017018410),(1033,3948044634570407501871),(1035,86871888756769),(1036,35667111987164711735410735),(1037,842269348727054478),(1038,38688024583653332080656413),(1039,7084261359569871495198),(1040,8043645175991202480160),(1041,4353683833214512390169),(1042,136354072559709),(1043,7121289985399704453153),(1044,5571448169104933314598),(1045,10671562897),(1046,103915594293390),(1048,132505110683753),(1049,7600896314770914394139),(1050,87420906061848),(1051,1080943079768596527),(1053,113810661957786),(1054,1035933477613002785),(1056,936858133631975564),(1057,74962293209726508034818248),(1058,118211594543254),(1059,4612231018861204095058),(1060,119861129699418),(1061,563013732679901276),(1062,132506654736553),(1063,932356186829086879),(1064,12953493680),(1065,1116998823077904536),(1066,12953518253),(1067,113811266068646),(1068,1572993),(1069,1094495120471548054),(1070,136905573990569),(1071,4611978784842115702810),(1072,576527280475324478),(1075,270248416054075421),(1076,4464404833902378024992),(1078,981899081869263046),(1079,563012083009732682),(1080,1121528813870252208),(1081,132506722107596),(1082,8855419053359653683312),(1084,4722897966455654572094),(1085,127007485984943),(1086,576529477887787040),(1087,981890277923102751),(1088,531472589483401241),(1091,563016481593212990),(1092,936862535235395729),(1093,120407194837134),(1094,8892168412026620747834),(1095,544971293200973849),(1096,105563720712225),(1097,114363102191758),(1098,106115221495953),(1099,136902151209141),(1100,576529477686001693),(1102,828746454143238289),(1104,133051511136286),(1105,932341891634348177),(1106,576529477887787088),(1107,869298643206905910),(1108,62128581705807),(1109,14497276114),(1110,113812741693515),(1111,13960339658),(1112,14497276063),(1114,12685099179),(1115,851282595967000742),(1116,14429708433),(1117,4612194984014454841361),(1118,1040428282691272873),(1119,70374918914080),(1120,13825482830),(1121,50583642456138),(1123,35737819283481),(1124,2515308503280075497729613917339700),(1125,127008761372847),(1126,981898531912073358),(1127,15571149026),(1128,914281307998478367),(1129,1121530463808970968),(1130,391843957598208031),(1131,105563317682209),(1132,1085497266528559277),(1133,8043618171438351753274),(1134,1121528813870096557),(1135,1121530461929537689),(1137,12483674175),(1138,66528373227582),(1139,106114683740217),(1140,1040450275608510671),(1141,1121528814205984976),(1142,4722659247085215547417),(1143,837768498281513018),(1144,50583642456090),(1145,576521231281930295),(1146,869296444452053046),(1147,113810125045905),(1148,62871780211568413543907354),(1149,9187573055923462799573),(1150,106114684657821),(1151,990895282651758619),(1152,11745353881),(1153,9187564043226448634064),(1154,119859250413631),(1155,1116979577060073505),(1156,1121521664494346412),(1157,837768498281513023),(1158,86865781112865),(1159,13892837530),(1160,562985691509030941),(1162,132504104689837),(1163,136905372336297),(1164,11812593834),(1165,103915661418669),(1166,136905372786914),(1167,131955220938833),(1168,66498742345067553988214924),(1169,14430126223),(1170,127008090284182),(1171,14631010397),(1172,1035891143395270710),(1173,11208482958),(1174,972895731106177177),(1176,4722929499351238410332),(1177,118761684885575),(1179,132504104698001),(1180,7600554004360494235662),(1181,132504104665233),(1182,127005405601934),(1183,1080983764786307162),(1184,1121521666105204940),(1185,119302380855327),(1186,14429708351),(1187,136902151110809),(1188,1121523865061171353),(1190,119857371389982),(1192,1022377595801264170),(1193,1044962122311327951),(1195,2031745),(1198,14497276071),(1199,136349643120727),(1200,136353804386393),(1201,68175828475979),(1202,117657945587801),(1203,114363102445735),(1205,38689795687284129957158929),(1206,117660629778495),(1207,1121502422637977753),(1208,66526359715872),(1209,1085473625149415478),(1210,131955220422710),(1211,869293696008462390),(1212,16644980855),(1213,126457662529583),(1215,927828388281180175),(1216,1121528812259319953),(1217,1121529912375124149),(1218,576529477887721504),(1219,8523382168583667310797),(1220,86871888592929),(1221,869296444452053111),(1222,896281202939060246),(1223,1089988765688963158),(1224,105559358136384),(1225,4058770143805837008938),(1226,1026926830597660840),(1228,9150675030637351862389),(1229,8892353066758370107560),(1231,1116961434917298230),(1232,563012083009675324),(1233,136353267253359),(1234,10201063448),(1235,810742502202212376),(1236,98967590600810),(1237,927840490828922958),(1238,32989308600346),(1239,15435948079),(1240,13825441903),(1241,391843957598109727),(1242,3948017612972643278879),(1243,96768767647783),(1246,83570333442072),(1247,517946396499173398),(1248,102258205646891),(1250,869293696008462448),(1251,837766299459616910),(1252,711654509138894875),(1253,70374918914128),(1255,1035926881885814886),(1256,3947868970543292342289),(1257,70376663924798),(1258,133056342933615),(1259,32989308665882),(1260,4722659249834464370713),(1261,1121523315305357481),(1263,136902151151773),(1265,270248416590946333),(1266,13825335343),(1267,106115489980561),(1268,13825065023),(1269,106115489964177),(1270,113259899117592),(1271,14942425704639981224002),(1272,127007553347729),(1273,96217939001489),(1274,72846488431801645016768544),(1275,576527280139362359),(1276,1121530463808970936),(1277,562985691509096480),(1278,9187564043776405405867),(1280,70376663924795),(1281,131955220668463),(1282,1116971876787626000),(1284,119856431865872),(1285,1121528813870317752),(1286,563016479982411808),(1289,50033685086240),(1290,837719562094108699),(1292,1121529912375025817),(1293,995412625906122888),(1294,87421510426769),(1295,38689869460740280534294590),(1297,9150395803062139101241),(1299,132506721984685),(1300,111608819572762),(1301,15436013683),(1302,837755296490463263),(1303,136354072551514),(1304,58337017233056073467043871),(1305,1966209),(1306,16644014199),(1307,126451824091242),(1308,136351925067834),(1309,106115422855313),(1310,562999986569338897),(1311,1080969473886650401),(1313,86871619674145),(1314,136355548946544),(1315,126454038716440),(1316,86871888822305),(1317,1080962878159519856),(1318,1117005967486820430),(1319,9150566947541339070491),(1320,981883686357368922),(1322,810742502202146832),(1323,136902151053457),(1325,86871619411985),(1326,86871620321313),(1327,927827295346475041),(1328,981868291314917409),(1329,6641602578040793268257),(1332,563012083009323025),(1333,563012083009314833),(1334,563012081935835168),(1335,414381199000559647),(1336,136905372475561),(1337,72846304009446391748763793),(1340,102262903267371),(1341,1040450275608486038),(1342,481918149437284378),(1343,69823878775441777262977166),(1345,132506654875817),(1346,72845824349060080711811248),(1349,810742502202245148),(1350,132504104575133),(1351,15436054639),(1352,117656066662489),(1353,79172421369937),(1354,126456320352314),(1355,126454307086364),(1356,126458467835994),(1357,981863891188031569),(1358,1117010367815032890),(1359,106115221545129),(1360,981871590654828571),(1362,864793393237540897),(1364,96217938968721),(1365,4612194984015260295227),(1366,927847086958428193),(1367,1035933478015516705),(1368,126456723005504),(1370,126454441304094),(1371,83572547919905),(1372,125906967576609),(1373,113811937157286),(1374,16175112400),(1375,13892837529),(1376,136904567160984),(1377,6862837375893064073265),(1378,316950431387276292734308319257),(1380,9150287690829337698363),(1381,6862603176618752426010),(1382,131955220668495),(1383,8892267494516890919078),(1385,136355549028477),(1386,648586521364127759),(1388,58034269075611884840026142),(1389,4058765613815044628494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f43058445119d 0x1b2432a84230b5a 0x18a42fc45ad889e 0x16e4426879d088a) (w 0x14dc4c785ad028a 0x1b240358545038e 0x1e720e3c6cf089e 0x1b3c29b81450fda)) (q (w 0x69c48c45ad834e 0x93426b85ec8b73 0x16b40fd82850466 0x1ac2a281a70b72) (w 0x135e367844f0d92 0x5143ce84450bf1 0x14dc22786c900d6 0x14322d6c9190d9e))) (q (q (w 0x135c34385ad0306 0x274a26bc6cb0caa 0x143642c896d05ba 0xa122d6c1c70a8a) (w 0x51448b89090a2e 0x145e2dc81a70d86 0x1ac26b86cd0b5a 0x1aa26bc44f0d92)) (q (w 0x143422786c90a2e 0x71c26b84c90d9a 0x108436585450d9e 0x113e1018868838f) (w 0x18e420381c70aed 0x12344e941c7838e 0x71c29d86ce880f 0x264a0e3c06b0a22)))) (q (q (q (w 0x118c1e644d78916 0x124439d44638a3e 0x544155864c8a1b 0xe741cf85748a2f) (w 0xa1c09a81548a8b 0x14ec44c41558512 0xd1613783448aef 0x247c18082df0671)) (q (w 0xce62db87030d6e 0x33c2af80df1039 0x19fc101866881bf 0x1b64052867a8abf) (w 0x14e629c858a8b5b 0x22fa0c9c2350325 0x80441142358742 0x16e62b886bc8b17))) (q (q (w 0x5822f6c19d0225 0x97e42c89d304be 0x274a2fcc1a70c91 0x14ec30d460b88c2) (w 0x132e26586848c53 0x86a1c0c3df0701 0x133c47d89f90776 0x436083810d0b02)) (q (w 0x18e606783c313a5 0x10432ac01301b5 0x1a02343c3c3109e 0x10449546a58c66) (w 0x1c92297c0410a5e 0x5fc41d801507ae 0x1a1c15580410a5e 0x14442b643d78786))))) (q (q (q (q (w 0xf5e1eb89e88a5f 0x9a40a882ab0c61 0xfb433343d787ae 0xf5e1eb85168adb) (w 0xbce18f82f30639 0x12ba318c1ad1355 0xe8428046878352 0x6c410982828d73)) (q (w 0x1b261838acc8363 0x38a021c4e50085 0x9a428640e38926 0x14d614d85348a1b) (w 0xf5a366cabd1085 0x9b40b846cf8e86 0x9ae13581f682e3 0x2392136c4e313a5))) (q (q (w 0x3fc0a146ed89ba 0x50e271838681ff 0x114a095c4250255 0x152406844258a7e) (w 0xc2e291830a81a3 0x962133c54904cd 0x594299426184c2 0xa7e14f853488a7)) (q (w 0x24c2223c53f088d 0x11443ce45358a6e 0x21c408687948a6f 0x2a406b410d8eca) (w 0x1bbe40f86008a7f 0x1f7c15b8a7f06b1 0x12fc1c943598f7a 0x66441682888727)))) (q (q (q (w 0x1c8656a861a8dfb 0x14da393c1770b5d 0x100443a453791ba 0x137c4e9473b924e) (w 0x180c56c861a8e87 0x1ab4052866c8ebf 0xce436c47618c12 0x104e20985b28673)) (q (w 0x1b7a135c06904d5 0x1c3c2dc878392c6 0x13e438045b98d7a 0x1e5606485e889f3) (w 0x18623cbc9070d29 0x157c32646ef8dde 0x1a44101870c8abf 0x13a433b47c58cc2))) (q (q (w 0x8ec4ec46778c9a 0x194c33686850b9a 0x96c30c47d990b2 0x8ec4d0888f0c2a) (w 0x180c30285c10c26 0x161c306861b129a 0x65c2cf45c19122 0x167e3af86050c2a)) (q (w 0x1d7e33383ab0bbd 0x15ca40ac3df0d79 0x48c31e481d8736 0x205640a86ac903f) (w 0x17b2417c9910d11 0x1fec40b45ed8346 0x3dc20a483994ba 0x1a44241868c9077)))))) (q (q (q (q (q (w 0x1a441938684907f 0x213e193867a9087 0x3fa431c91f0829 0x275c111801b029a) (w 0x2d616280b48037 0x47c0cd81a10c85 0x22441268a4881ff 0x47c4f38890823f)) (q (w 0x9241258642823f 0x5360d284db0512 0x17a2084c10901fd 0x1fda0cdc11f029a) (w 0x9dc1398633081e 0x5c046806703ea 0x7240ed86011142 0x17c30283c3037e))) (q (q (w 0x8bc38d80c68393 0x110431b817d011e 0x17c3078031002e 0x7ac263884a818f) (w 0x72429a86190422 0x31c0d486150796 0x185c4a680ff00be 0x186c30985110a26)) (q (w 0x66c127811f029a 0x1fb425740c78212 0x19ec240867881ff 0x24c0f1808e8213) (w 0x53624585f4823f 0x19c404d89c90bcd 0x5342f5417d8bde 0x26fc47386c0829b)))) (q (q (q (w 0x72650a86568337 0x22fa0edc32b12d5 0x1dc413d8779016a 0x18a05ac23902a2) (w 0xc4a0f1c4e50a22 0xbf443841eb841e 0xecc1ca424f8eca 0x1d7c34b427386b6)) (q (w 0x199a13bc8590c36 0x266a162c5df118e 0x10ec55243cb9506 0x3ba207c85904fe) (w 0x14620b5c14102d6 0x3d42e444418a76 0x24a432f45198b7e 0x6060bc81808a6b))) (q (q (w 0x22b420a45bf8082 0xe840e745ef8686 0x18ce01d893c839f 0x20ea31bc50f105d) (w 0x1d2c445475f8652 0x18dc4e547718152 0x1fb61d089708c6f 0x1fe216ac2d510d9)) (q (w 0x14ec38447f98016 0x69c45a8918905f 0xe6c0c748658f56 0x21ae01c85ea831f) (w 0x17d22fdc8870bf5 0x17ee2fd886d8902 0x126629d84990a3d 0x165c0c1813d1231))))) (q (q (q (q (w 0x8ec404801d135a 0x27ea29ec53d02a2 0x143c0314315862a 0x100c383480989ca) (w 0x1d540e348758d76 0x1304491487789d6 0x139403188770fbe 0x1f7e3a984eb038e)) (q (w 0x186243bc0970ed5 0x1a3a441c4df0fbe 0xc3a442c5b5032e 0xc1c2948495123e) (w 0x204e20c8812911f 0x139403185210c6d 0x11bc47583210876 0x12ec4fc81fb08ce))) (q (q (w 0x13940318529034e 0x106416f81830736 0x10ec409801c8877 0x3432a443b8a5a) (w 0x114421d843f087a 0x16f4131883a8877 0xb1434b443d8a42 0x10ec2ef843d036e)) (q (w 0xc1c0c183b90736 0xb163ef84eb038e 0x10ee46b85910d1d 0x2a0c26a81ad1351) (w 0xe6c16287090876 0x18c3ef84510772 0xb1627581c709ca 0x60c344875d0b2d)))) (q (q (q (w 0x13540d68a508877 0x143c36f843b1506 0x1f7c22883b9058a 0x13ac0e384e500c6) (w 0x2a0c26a8630858b 0x3e42c8443b88a2 0x1ab435e843b0d0a 0xee41cd85cd0a1e)) (q (w 0xe9c3e089408877 0x16461278940887b 0x164221dc43b0d62 0x10f421d82c50c92) (w 0x18c27581c709d2 0xaca162c7df09ca 0x10ee12782a70976 0xa9c16783930565))) (q (q (w 0x24b40f742b390e6 0x30c46983cb097e 0x2474505813508a2 0x23ec46984310876) (w 0x13ac0e387df058a 0x234a0f7c4e500c6 0x93c4a088fb0566 0x2472159c4510c92)) (q (w 0x1a3a162c8d30976 0x1f64016845f15b6 0x224413b850f0b82 0x88427280630a52) (w 0xf2a13bc52d003a 0xee40c1827709aa 0xb1422884e9087a 0x139403181ef0566))))))) (q (q (q (q (q (q (w 0x114446784eb038e 0x1a2426585a684ef 0x14b4290827f0eae 0x7ec28785c10a1e) (w 0x2b0408984d113f2 0x68c0ce81a714ba 0xee421e82770352 0x13a41598183058a)) (q (w 0x139403184eb038e 0x259a13bc1ef0442 0xadc4a987bd094e 0x7b611d81ec858b) (w 0x1c1c16f84791469 0x28bc0528a2f09be 0x7bc26f82770c32 0x34008836c859f))) (q (q (w 0x2024167400d8f7a 0x1aec40e88e8859f 0x13ac0e384df059e 0x9dc51a8809145e) (w 0x29cc41288748727 0xe4c07585bb0f2e 0x28bc05284eb038e 0x137c13b86191012)) (q (w 0xb6c1a1439383de 0xb3c35d82b70b1e 0x28bc1c9834b06b6 0x18c27581c71012) (w 0x1bcc0f7861909ca 0x24b20f7c4df04ee 0x3c43088a470772 0x13ac0e384e901c2)))) (q (q (q (w 0x72c22c42cf8ea6 0x72e3718941083e 0xd2c52d85ef0c21 0xdb44228413007a) (w 0x14843fc858d0572 0xee41cd84e90dc6 0x1cc427581c70ea6 0xc421b6c4eb038e)) (q (w 0xdb417c431188b6 0x13a40e583370a1e 0x139403184eb038e 0x72e0f787530442) (w 0x84411d87a3148d 0x260c285868d03f6 0x14b418889cf09a2 0x1d4c27280630e02))) (q (q (w 0x17ca1b6c1ef09d2 0xe4e07b883d0942 0x291c2748753059e 0x143c43e82f8859f) (w 0x18c380839b0a42 0xb3c0f784e909ca 0x1d4c27581c70772 0xf7c0c742cf83de)) (q (w 0x1c04167835f05f2 0x71c1b684e500c6 0x63e27481ef09d6 0x20f407882d70be5) (w 0x291c0c782cf81ee 0x13ac0e3836d0772 0x63e27481ef0ea6 0xee41d883e31079))))) (q (q (q (q (w 0x7bc3a984eb038e 0xb3c52342d7831e 0x251a167c75309d2 0x3c35f435f835a) (w 0x3ec07a85b30be6 0x13a4167835f0d1a 0xb5c3a984eb038e 0x215216bc18f03de)) (q (w 0x1a321b6c753042e 0x1c0416b836d03da 0xdb60f784e9031e 0x2941f1c50f05f1) (w 0x18c274861106da 0x23c21b6c1ef09ca 0xd2c17c83df10ee 0xdb4039892d10b6))) (q (q (w 0x1c0427581c70772 0x13a427280630ea6 0x1484562436d83de 0xb5c27487010a5a) (w 0xb5e0f7836d148e 0x1acc1ef840306f1 0x7bc27487010396 0x72c47e809c8397)) (q (w 0xbe416b868d035a 0x63c0f784e91012 0xec41ad88aa813b 0x10e41af89ce831f) (w 0x3ec167868d1306 0x1d4c272806309d2 0x148438083df0ef2 0x63c2a684130642)))) (q (q (q (w 0x71c27280630ea6 0x13a4371809d09d6 0xb3c20a41cb83de 0x14840e5839b0772) (w 0x7bc3a9809d0642 0x7bc1f184eb038e 0x248204ec4e500c6 0xa1c4e7821702ba)) (q (w 0x1a320e5c2890822 0xf7c2748521099a 0x7be263880905f2 0x72c2088255139d) (w 0xac380818f03de 0x13a427581c71012 0x1d4c272806309a2 0x7bc23d851c83df))) (q (q (w 0xf7c1108521098e 0x13a4404870105f2 0x1a3410b878883df 0x100407880f5148e) (w 0x13ac0e384e90be6 0xf7c3a9809d07ea 0x72a07ac80905f2 0x260c42e89cf04aa)) (q (w 0x20ac2d941cb831e 0x1a34557883d01f6 0x1c040f780f50396 0x13ac0e388090056) (w 0x1acc3a984e500c6 0x1c041ef840109d2 0x1acc17c809d07ea 0xbe207ac80909d2)))))) (q (q (q (q (q (w 0xc9c1cd8809114a 0x1484359809d07ea 0xe4a07ac4e901ea 0xee452384e901e2) (w 0x72e27581c70ea6 0x21f207ac0f509f1 0xbe4290839b0396 0x72e27487011012)) (q (w 0x141c14d82af05a9 0x13ac0e381cb078a 0x3d44048753013a 0xfd429087e081eb) (w 0x1c0440482f9013a 0xde427480f5098e 0x13ac03b81c681eb 0x7be05780d68397))) (q (q (w 0x88626082bd0731 0xabe215803d14fd 0x13ac0e3822101e9 0x72e0e584e500c6) (w 0x13ac110c8b9038d 0xb563e08358859f 0x72c16a82cf10c5 0x3d404e84e90a42)) (q (w 0x33c44183b10736 0x71a0e5c4eb038e 0x72c07a84eb0ab2 0xb560098442859f) (w 0x20c216bc2ab0e8d 0x1e04477435b8642 0x66448d828886bf 0x14cc10a820f1216)))) (q (q (q (w 0x664145436d85ae 0xe4e1b682d70a66 0xd1a1e2ca9f1215 0xe4c1e289df11b6) (w 0xf1c1b688650cf6 0x54433c853305ae 0xdb614582d6868f 0x60c0d286cf0b49)) (q (w 0x14cc16b836d0727 0xa2a1b6c1510cf2 0xdb433d83c5834e 0xdb60a882d70a66) (w 0x7ec0d385790f39 0x1e44428821e87c7 0xd1c16b81cd0a66 0xf8c33d839306da))) (q (q (w 0x25140e687db074a 0x19e41a3867f06da 0xf0c296852702a2 0xaac0e6c53305ae) (w 0xdb648a879c868f 0x2ae3de82b70155 0xa2c42889150275 0x55209dc36d0c92)) (q (w 0x242410789191236 0x274a1b6c28b0c92 0x12040a8849515a6 0x21e21c9c67f0e0e) (w 0xd1c38943a5868e 0x54433e85130db6 0x15da184c30907c7 0x123438243f58742))))) (q (q (q (q (w 0x100e1f1806313a6 0xc220aac89702a9 0x100c323442b893a 0xf43aa4403893a) (w 0x10ee48084028873 0xc243df85a113a9 0x4ea184c49d0806 0x5cc3ce413b834e)) (q (w 0x1c4422887eb087b 0x2ac1ef86cb046a 0x1c2c38985130db6 0x12743df89d50902) (w 0xc240a287050842 0xf8c4e98403000a 0x27f2031c063093a 0x224c0bf40ab88a2))) (q (q (w 0x198c47686928613 0x1c14240870b034e 0x10ac24e80050806 0xf8e21d85db0306) (w 0x100c21dc87b13a9 0x10ac3df83e30856 0x100c21d87be87c7 0x8ec389443b8856)) (q (w 0xf8c30b800504c2 0x1c2c0d386930306 0x100c21587050902 0x16031867d0876) (w 0x18e137885913b1 0x95a130c4a51231 0x143c00243e391ba 0x8ec13a89fa8807)))) (q (q (q (w 0x170c24685d684eb 0x36c05385248857 0x10ee21589f3006a 0x110e1ed83dd0f31) (w 0x173a22cc26f04bd 0x26942e288b911e6 0x146421d8a430a92 0x10ee55b8a4304de)) (q (w 0x44a22dca57134d 0x69414588510f22 0x171c2eb80ef0b86 0x143c289880d0086) (w 0x174c45c85df0a76 0x10e21d85c90b8a 0x10e021877114b9 0x10c52488b90b39))) (q (q (w 0x3be29d85de8087 0x269a22fc8b91491 0x11ee52b880d13be 0x117c23d89f70bb9) (w 0x10ec2e480ef0b8a 0x168c014865288bf 0x168c05f865288f7 0x186407585ba893b)) (q (w 0x129e29d8a788943 0x1e6a260c4b10a29 0x29c40f584cb8a76 0x28cc4ab8859122a) (w 0x144400241eb894e 0x133629d8700894f 0x132a283c53b0b79 0x14ec33345118492)))))))) (q (q (q (q (q (q (q (w 0x146640c84cc8a2b 0x92e42c824b0a21 0x27e4266850d0a29 0x255c265820f03be) (w 0x21640d681b30306 0x25420efca3303d6 0x148428c451188de 0xa140fd85150a4e)) (q (w 0x77e0df885903be 0x28cc0ef84c31239 0x58c26541df92ae 0x141c0db8981082e) (w 0x18a401680271182 0x1a02013c85912ae 0x237426544c38a76 0x141e4ab88591506))) (q (q (w 0x8cc0df82230985 0x77e0f581df0456 0x88e42c8a7112ad 0x26b404b882901ad) (w 0x149c290828b03f6 0x88c12584c30236 0x7ac28a88590466 0x143c1c681ee8457)) (q (w 0x7a41298983098a 0x14115815b0996 0x255c0ef81eb0f62 0x107c11988590a2a) (w 0x88c12584c30866 0x11440f0850683bf 0x77e4ab81df099a 0x114448e84d50841)))) (q (q (q (w 0x7bc28684cc83df 0x255c10782850306 0x14540f5885903be 0x88c3d984ca8457) (w 0x77e11581df10b2 0x7ec10b826b01dd 0x77c3148521050a 0x21644ab85150236)) (q (w 0x88e29d85fc81df 0x7ac07781830a19 0x144425540ef8a2a 0x114448e81ef0796) (w 0x5c2115c8590a46 0x3bc08d8523004e 0x20bc4ab822b099a 0x77c314851503d6))) (q (q (w 0x130c4338222804f 0x8cc42c824904a6 0x8ac26680ef004e 0x20bc4ab81df0c52) (w 0x2972013ca3303d6 0x69c51940ef851a 0x21642938027003a 0x149c013801d1232)) (q (w 0xa240ab89088237 0x192408d89570516 0x9c00e8859034e 0x1134013ca330a4e) (w 0x77e24487068237 0x606289803f0301 0xe920f5c02713a5 0x9c3964223804e))))) (q (q (q (q (w 0x9260138a008457 0x92e0af80c30225 0x112135c02708c5 0x10ec2e44045804e) (w 0x24140e68680851b 0x28c432141cd82a2 0xe960d28946871b 0x24e2226c02711e5)) (q (w 0x8ec360446388f6 0x12ae013863888f7 0x4a40e281fd0035 0x2fe01380be8037) (w 0x1d0a094c02707ed 0x134400243f7804e 0x108625884208987 0x1225dc4bb0009))) (q (q (w 0x9c13f44bf897e 0x9e6013827884ff 0x10521b1c4b106c5 0x9c45f4415804e) (w 0x132e0138502898b 0x13fa266c02709f9 0xd7400244d1804e 0x1356013851e86bb)) (q (w 0x1de227ec0270a35 0x9c4e544ff804e 0x141e013851c8a07 0x9ea267c4cf0009) (w 0x9c251427b804e 0x143601387748947 0x1eea287c4b10f4d 0x9c2054511804e)))) (q (q (q (w 0x145601387288817 0x202a1aac02706a9 0x9c4304519804e 0x76601381d88a37) (w 0xc8a28ec0270ff9 0x12c41e84323804e 0x147e258899887a3 0x1e32224c4b10891)) (q (w 0x9c1fc4521804e 0x89e013822687f3 0x11b20a9c02702a5 0x12c425a446d8962) (w 0xfce01383f2896b 0x12291c4b112f1 0x30c002402b8056 0x9b6013826c8187))) (q (q (w 0x121d5c0270755 0x9c06f45259306 0xfee01383fa81bf 0x8d2293c027143d) (w 0x9c1c04235804e 0x43608680048703 0x182a168c4b105a1 0x9c07f44b1804e)) (q (w 0x76e01381da81ff 0x261205ac0270169 0x9cc002452d804e 0xace159800484e7) (w 0x1d7a0b5c02702d5 0x63c002453b804e 0x101e0138406831f 0x127213ac02704e9)))))) (q (q (q (q (q (w 0x92c0024027804e 0x1650c80048497 0x1cba24eca050b4d 0x14dc3d545498082) (w 0x541b94537834e 0x37601d807701ba 0x1f720b0c25d02c1 0xd1c3334107820e)) (q (w 0x13940f5425d8cae 0x15e618081ea86e7 0x163636b83470e11 0x7aa2c7c4c70a0d) (w 0x13a40f545919456 0xc0422884608b4f 0x2fe1ef80be8b83 0x207a2e1c13903d5))) (q (q (w 0x15242e145cf8076 0xb3c345874700ee 0x19e22a4c0dd0cd2 0x9b22e1c66d0916) (w 0x204435a45db81d2 0x11a22f7c4610d66 0x1b7220dc4d70836 0x11bc20d44698742)) (q (w 0x144c0a4441b827a 0x17bc23081590836 0x22aa20dc46f027a 0x16341fb45f386c6) (w 0xee446b458d8a26 0x17cc1cd857302aa 0x10bc32f858d0e0e 0x1b5c384822d08c2)))) (q (q (q (w 0x1f9c150841b0a26 0xa94285415582b2 0xe842208707098e 0x155c1cd89650d8a) (w 0x1c2436b81550d8e 0x17bc0ac842f0a26 0x106c37c846f027a 0x554124867882ab)) (q (w 0x556230841b146e 0x4ec34782030a81 0x1fac22287070992 0x1c2423e8421087e) (w 0x51c0a4865f09ca 0x51c091815502b2 0x2aa152c15502b2 0x10fa055c7eb02e6))) (q (q (w 0x148c0f54173887a 0x14c4246801c8837 0x741a3863a887b 0x2ac20d443f8c96) (w 0x11f40aa8421028e 0xf3c2a0453182b2 0x26c424589a30992 0x2ac29182a50a62)) (q (w 0x10840a38173088a 0x14c60ac847d02aa 0x26c44d184c901fd 0x14bc264878281ff) (w 0x1b72268c51309a2 0x11ac26886bb09ae 0x14c414281fb01fe 0x144c152813d08de))))) (q (q (q (q (w 0x1114055852305fa 0x10840a38173094a 0x8b43f3847d02aa 0x52415581590292) (w 0x129c13240ab82b2 0x2740f540ab8156 0xcdc17b88ae81ff 0x11f405581590fce)) (q (w 0x24fc36b40ab82b2 0x2c605880c8828f 0x194a064c9450b0d 0x38430941558ac6) (w 0x3a40f541598bea 0x14ec45c85a282e7 0x99607884c4845b 0xe6c1db822d0b89))) (q (q (w 0xee413285c4845b 0x193412087f50cca 0x2a405686670bca 0x168a054c39b07b2) (w 0xe6423688410a76 0x146c33283b90b8a 0x145c15383030152 0x1c6c074839b0ca6)) (q (w 0xf441ca83770cb6 0xf443298395045a 0x2a413681c68153 0x13f2054c0e90a2e) (w 0x15b4262422d88de 0xe6c1dc85c501e2 0x145c0b942658bca 0x9220b9c2650a46)))) (q (q (q (w 0x176a132c64d0a46 0x5cc152c1c70a2e 0xbf6289864c82e7 0xc0e07488870cc9) (w 0x193c52b88a70511 0xd40bf437781f2 0x23d20d0c1210342 0x1c406a4395901a)) (q (w 0xf46075860081ab 0x1712235c0fb0c9d 0x3cc2d180f11056 0x11b62f280e10c02) (w 0x25da045c08b00a9 0x1c4486864f0ff6 0x193a23ec46d011a 0x25dc06a84a5921a))) (q (q (w 0x14c23e805f0172 0x243206ac46d009e 0x2e4141864f143a 0x193a060c46d0182) (w 0x234038890d0516 0x25da23ec04b0182 0x1c448644d184a6 0x6426884d78c9e)) (q (w 0x196c04a808d0e36 0x20ac48644d188da 0x134402f89770c9e 0x11b406a847d009a) (w 0xa0c3f888a681ab 0x11c017890d0c9e 0x23223ec46d01aa 0x1292268c0d50016))))))) (q (q (q (q (q (q (w 0x30402a44a592ee 0x1292060c4d108fa 0xbc060846d00be 0x332060c0d509a2) (w 0x84c4bb88a70092 0x214236865b041a 0x15340dd40498112 0xbc06ac04d009e)) (q (w 0x193c10e890d1552 0xee439180210092 0x214236865b0766 0x56c00c41bb8182) (w 0x13402780d50e36 0xa844868aa9005e 0x224042846d0cb6 0x46a00cc64f0182))) (q (q (w 0x196c00c8085877a 0x660dd80e90a2e 0x196c00c80210109 0x6ec074846d0a2e) (w 0x23d400f80488033 0x66060846d0032 0x1c404780b91439 0x193c486846d0032)) (q (w 0x304236801f11ea 0x25dc005804c8033 0x6406084d7041a 0x6406d890c8033) (w 0x64017890c8033 0x193c1ca80c08033 0x6600b846d0032 0x1f4c09b80710119)))) (q (q (q (w 0x11b414388a707a2 0xa22024c0190b46 0x23d412a80cd02ba 0x168c235846d0092) (w 0x11ac2d140498032 0x2afc30040858032 0x642d180b981d6 0x2a401583be8183)) (q (w 0x2340478a1b042e 0x36c29f80030142 0x1804060807101ae 0x11b4024808501d6) (w 0x71a001c0190b46 0x109432e86ed124a 0x25cc3328661123e 0xa2410b80890306))) (q (q (w 0x17c00c8517050e 0x194c480862f0926 0x1c406b80030176 0x642d1846b08da) (w 0x2e400c85a307a2 0x18ba001c0190b46 0x111c32e81a1032a 0x22e43a789610a2e)) (q (w 0x229c14581fb0cca 0x168c4bb837710a6 0x193c073860101ee 0x11b400185c501f2) (w 0x6408386608033 0xddc42988a70516 0x11b407b85a312ee 0xc2e280f90c9e))))) (q (q (q (q (w 0x193c12982888033 0xc2e2846d01f2 0x145c37640498032 0x277c33288b9038e) (w 0x11b400c80e70c02 0x19840d2862f090e 0x193c07b85a3036e 0x12400185c501f2)) (q (w 0x6620186568007 0x543f382f70631 0xe40bf833f082e 0x21604e8a388093) (w 0x2260b783e10299 0x1b02046c3210a05 0x111426540a1812e 0x19bc1fc86028153))) (q (q (w 0x246205cc5e70ce2 0x11dc26a40bb828a 0x35619083fa8183 0x35e32e848903d5) (w 0x25209bc8390bfd 0x97a04ac767002e 0x136c3214145887a 0x174c07b85b0829b)) (q (w 0x29540798a8a82bb 0x87627281948377 0x193217bc3210a29 0x25dc0de43198492) (w 0x85c3fd84490516 0x19743bd83c1077e 0x11c41ff88110c9e 0x3a4001865f1382)))) (q (q (q (w 0x125431782a10536 0x5cc289864d0cce 0x144c4e0417385ca 0x197445782db100a) (w 0x16241aa41bd8cbe 0xf9426682c70ade 0x267c262841505da 0x10cc48e86650a46)) (q (w 0xe6c00186510cb2 0x105214dc4210cc2 0xa6c0de82c78642 0x71a0dec39b0006) (w 0x196c27185231282 0x9741aac0e903d6 0xd540a882fc86ef 0x114c18142fd86ee))) (q (q (w 0x552181c6670c5e 0x15cc32b82fd02e6 0x55620a83210cce 0x14d20b9c39b0006) (w 0xd560b986670536 0x197c14d81270cb9 0x16241aa830309de 0xc9414c857d13de)) (q (w 0x18bc0b981bd0ca6 0x196420a85730cae 0xc1cd84c507ca 0xbf4174866701d2) (w 0xa6c33341278ca2 0xe6c0aa81271456 0x6a412741278006 0xc9c19486610b46)))))) (q (q (q (q (q (w 0xe6c50941558ca6 0x261c0aa41738006 0x49c15284150642 0x28ac1cd800305fa) (w 0x3a40f581730cae 0x3a428b841b0a2e 0x49e242867a81d3 0x14620aac26904b9)) (q (w 0x132428041738992 0x93e2428660837b 0x1c3a12ec0fb04fd 0xc8413187ad0d0e) (w 0x234c0f2811284c7 0x7960d1819d1416 0x51a134c48103d5 0x10842c2429b86d6))) (q (q (w 0x108409182d4854b 0x10fa16ac03b01b6 0xb5616a82e98a26 0x54433f81730b8d) (w 0xbf60d3887082e7 0x1bda181c5f90dd5 0x19d428986d3068e 0xd560f5832582a2)) (q (w 0xdde0fd87cb1445 0x60c0d4825d0b61 0x43c088810b0f1e 0x1e3c1bb8649064a) (w 0x97608781110216 0x196a1bbc43d0dcd 0xddc1aa839589ca 0x2ae21dfc4a704ba)))) (q (q (q (w 0x165c2f886d31116 0x1bcc28f85610f16 0x42c3cd878f0476 0x9e21e0c111021e) (w 0xc941e087cb03f6 0x42c3cd878f0476 0x17c213cc111021e 0x244416f83cd11fe)) (q (w 0x1b4c15186e707be 0x1e6c3c782790806 0x1ac4088810f0216 0x6e419f804b008e) (w 0x10b425486490306 0xefc33a8257085e 0x974088810f0216 0x80c1d080d0808f))) (q (q (w 0x1bac24083548097 0x1b4a0dcc0470dce 0x1bac3fb83df0806 0x1e3c3cd823b008e) (w 0x19d408781110216 0x11e0dc83950dce 0x6e40238395094d 0x1bac1cd88a8808f)) (q (w 0x9dc21886b107be 0x1b8c3e086750da6 0x129c20186c30de6 0x139427584df09d2) (w 0x43c085879b0cb6 0x242c0f581b98222 0x95e0858111021e 0x95c24083030879))))) (q (q (q (q (w 0x11a12bc0470dce 0xddc0f5425d8bf2 0x1b4c1a381b904ba 0x42c3cd82570a26) (w 0x183a12ec111021e 0x57453186b10a56 0x174c2b983fd01ce 0x10c43e582170736)) (q (w 0x974375884b0a3e 0x1b4c373834707be 0x6e412b8513094e 0x43c085879b008e) (w 0x2a4438a40478222 0x4c1e9831e8217 0x4c466410f8016 0x43c1b082a10016))) (q (q (w 0x57650484fe8223 0x1a5c0c582010a21 0x6e62ef86670b7a 0x95e36f83430d01) (w 0x20207ac0f50ced 0x44408783910016 0x4462908604821f 0x11c1c783b30e69)) (q (w 0x16cc51e870084bb 0x199a13bc6110daa 0x1804001865702ee 0xae1b1802a84f3) (w 0x44a151c2130ee5 0x19c2181c0470f02 0xfc4015431f937e 0x1b1428e402b8542)))) (q (q (q (w 0x11c15343258dae 0xd1e0238722854f 0x240a1aac0470e69 0x11c0894361808e) (w 0xdde02389408227 0xef21c7c0470e35 0x11c3994391808e 0xef6023872e872b)) (q (w 0x15321dfc0471329 0x11c48443c1808e 0xf460238736879b 0x17b21acc04706b1) (w 0x11c15843d3808e 0x36023800c8563 0x252125c0470495 0x11c0f24095808e))) (q (q (w 0xa2c3c88112808f 0xfc654681e590a2 0x184a1fcc09d0491 0x1fec0a64425887a) (w 0xa54423414d8f02 0x129c354842d8526 0x108448e442f89be 0x10bc35384a70863)) (q (w 0x15fc21e83b4885f 0xed633582950522 0x792223c3430d39 0x1bc1c441e58f02) (w 0x29ea229c6070893 0x21ea087c8e9021e 0x8ac34c446b834e 0x54404e83b508d6))))))))) (q (q (q (q (q (q (q (q (w 0x19aa217c42f0cd6 0x8aa07fc48b01fe 0x10bc0b080ff03c6 0x5141c140ff8d32) (w 0x5861bb810e828b 0x1a9c34d81e3874e 0x1a9a1bbc4df09d6 0xb543034383885a)) (q (w 0x129c07f83770892 0xcec1c1442d82ca 0xddc354842d0d36 0x514253842101fe) (w 0x51607f8377085e 0xed4020806701b5 0xddc1c480ff028a 0x3fc1bb845301fe))) (q (q (w 0xcdc4c384468677 0x43c1498291068e 0x4ac26586a68527 0x7140c181910566) (w 0x162c1d585a90382 0x125414b86210072 0xe6c1bb83b50866 0xa4c2e58201021e)) (q (w 0x514335833b0d36 0x4ae217868301fe 0xadc09582f70639 0x172c072810f0736) (w 0x19ac19d869b0526 0x10bc34180ff028a 0x3941ca860681cb 0x5141da833b0d36)))) (q (q (q (w 0x1fec18140e581fe 0x39435040ff89b6 0xc341ad846681cb 0xa54148828f086e) (w 0x39434f84e90912 0xf5c2d3412b8d42 0x39434f86a10912 0xa4443740e58256)) (q (w 0x1aa407286a3052a 0x68c0bf40e58d42 0x5161ef82668257 0x19420d1c39b04e9) (w 0x8e44f140e581ca 0x4ae090812a84cf 0x232213ac7871425 0xa3e07283dd07b6))) (q (q (w 0xa460b287d108b1 0xa2c083891b1215 0xaac0d3828910a2 0x5560aa843e8527) (w 0x242a149c2930a65 0x144c0644295833e 0xf0c06e8154852f 0xa52064c2970192)) (q (w 0x1a920aac8e30332 0x54433d83d70656 0x6942d286790526 0x544471828b0306) (w 0x71c0b986808527 0x5ce0a8864d0192 0x5442e383a303a9 0x242c14482550bce))))) (q (q (q (q (w 0x5cc107821502aa 0xa4c06481510d02 0xaac1e188e31202 0x7320a8c4a70193) (w 0x3260a880c90806 0xb5a06ec0dd05d1 0x54629380c98192 0x11320aac0c903d5)) (q (w 0xe8428a41738192 0x7560648590839b 0x2a20f5c0c903e9 0x3b430a40a98736) (w 0xee409941f58d22 0x6943484293821e 0xa5e2488154852b 0xaae2fb80e10c29))) (q (q (w 0x552136c0c904d9 0x3242bc42d78e92 0xc0e064844e85d3 0xcae33d823b00c5) (w 0x7aa19dc7490491 0x139433d835b838a 0x15cc0e8828e86ef 0x235415f8501098a)) (q (w 0xa3e27584090a2a 0x1ba434887c501da 0x9fa1c1c70d0cc2 0x32412c427f8192) (w 0x7de06481f684b3 0x13ea13dc0c904f5 0x3240f943898192 0x7e606481f883e7)))) (q (q (q (w 0xff21d1c0c910d1 0x32440043b58192 0xa6607282988787 0x15d21ebc0e50add) (w 0x3942ad43fd81ca 0x10be072854a885b 0x76221bc0c90a35 0x32400e41d981ca)) (q (w 0x60728000803b 0x462191c0e50645 0x3241c5411981ca 0x10fe06487d48717) (w 0x912223c0e513dd 0x39404f424581ca 0x54e0728152813f 0x342115c0c90455))) (q (q (w 0x32403240d18192 0xd16064834480cb 0x15121d7c0e5075d 0x32429c444981ca) (w 0xe060648380889b 0xfda227c0c90961 0x39405a43f78192 0x103e064840e816b)) (q (w 0x101a229c0c90bf5 0x32402244078192 0x3960728442808b 0x12a0cac0c90329) (w 0x32406b404b8192 0x46e064811a81af 0x872221c0c90fd1 0x324134421d8192)))))) (q (q (q (q (q (w 0xdce064837284d3 0x5f2064c0c90835 0x12140ed417d819e 0x106e26e86b883b7) (w 0x12a1e5c3cb083d 0x26bc0aa404b89ba 0x1166136806a883f 0x193a233c7d102a9)) (q (w 0xf22235c6610eb2 0x1bc31f43c980de 0x9b40e3446d8f6a 0x11f60ea840288ef) (w 0x1a3c33c82250e0d 0xa24ac7090cbe 0x41c40344a586e6 0x12a65158402820f))) (q (q (w 0x7aa258c4e102a9 0x7ae10185010966 0x9fa268c9b102a9 0x27940aa44d78306) (w 0x13ee0fd827e89d3 0x139428bc7c902a9 0x80403483768a33 0xd0c232822886ef)) (q (w 0x146628c86fa88cb 0x146414983010689 0xddc2ec842109ca 0x19ec0e288d500d6) (w 0xf7425988f086ef 0x10bc14c81010146 0x1742a985550aca 0x1ec166805706e2)))) (q (q (q (w 0x132c0e880e700fa 0xeb40348823084e 0x16cc07b85d480af 0x1ee428811280bb) (w 0x28e01a80410b55 0x214452a41019256 0x16dc09081a7151a 0x404247848500ba)) (q (w 0x3dc03c87450b3a 0x2144322829c80bb 0x3e409c4101860e 0x24ec37d41d1860e) (w 0x1b22090c1310242 0x7440908113151a 0x123c02e80f90202 0x6a414a4101890a))) (q (q (w 0x48408085f48243 0x3e4078848b090a 0x4427b410180ba 0xa5603c8a5f03a3) (w 0x13406980bd126d 0x48c00380110e32 0x34e0e881a5006a 0x1a1429585cf1561)) (q (w 0x174080829501a6 0x120446b405d81f2 0xd40bf81a50242 0x1db4053863c81a7) (w 0x167407b80a30b56 0x1e407c805d01a6 0x40424585b48203 0x3dc03c805d01a6))))) (q (q (q (q (w 0xe43db405d81f2 0x2ad2069c1a502fe 0x224452e80d30246 0x176073807900ba) (w 0x87a069c2150225 0x24ec42880d3109a 0x1f4403c81b7151a 0xcfc05e805081a7)) (q (w 0x6dc49b803711ee 0x124c069871d0d66 0x3c42fa801d0922 0x39c02e8425087a) (w 0x17421e807911ae 0x3dc02e843d0b6a 0x17655f85d680a3 0x2aea05ec051087a))) (q (q (w 0x1db406d80a70022 0x269a008c0bd0082 0x4ac0d38a8d10a2 0x121400e85d50bb2) (w 0x1d342e68493091e 0x1fec15189aa814f 0x742498a03151a 0x4405389ed0076)) (q (w 0xa8c1c6401180a2 0x29e52e8a8d0ff6 0x2f62db80eb0c29 0x1fec3c084db14a9) (w 0x121c00e8a5d01d6 0x53400880a7017a 0x29c05e8487003a 0x1bf2008c01114ba)))) (q (q (q (w 0x16d421e848b0146 0x122c3c985ea8147 0x28c07985f5087a 0x6ec0d6828902ae) (w 0x205c2ce82a3041a 0x2afc2f540a38022 0x16d205ec59d102e 0x10f424980bd01e6)) (q (w 0x4405183c5003a 0x16dc24085b48147 0x21b42fb40bd8146 0x28c05e80f301a7) (w 0x24042ff40118022 0x16ac55f85fe8147 0xa34051801d0926 0x1ee2051c01100a2))) (q (q (w 0x17fc55f85ff1202 0x4414680a301f6 0x139c0aa40a380a2 0x10844c68064817b) (w 0x232a032c4e500da 0x1940e380eb8842 0x74c165812c80cb 0x40612c827f0ac6)) (q (w 0x48635684850db1 0x4b634283cf04fd 0x8a20a6c23b0745 0x1aec342856b136e) (w 0x7ca0bfc653038a 0xa140bd81fb022a 0x1b041148233027a 0x6d422a417b838a))))))) (q (q (q (q (q (q (w 0x1d400b811e835b 0x6d65168602823f 0x220c0ddc05102a9 0x1e7a0e8c0e70006) (w 0x12da0f9ca5d101a 0x297452481f314ae 0x10e40e880e703e7 0x2a340d98112842b)) (q (w 0xb7c44785b70566 0x104c20185af0b6a 0x29520d9c9df09ca 0x16aa10fca8d14e2) (w 0x277c10f85b7076a 0x16ac3aa80250366 0x74445c859d042a 0x13f207bc00301ee))) (q (q (w 0x3dc0f941b3898e 0xa073c0e703a2 0x74600e80f7843a 0x297422d89df1491) (w 0x292452e880d01ce 0x8563ed837a83e7 0xa0c0d281950039 0x269c12980ef0bb2)) (q (w 0xc2ee84df112a 0x292452e81f3042a 0x10ac0aa40ef81ce 0xc0f985dd09be) (w 0x17320cac82701ce 0x4c44de842b1146 0xa042e389a708be 0x3bc0ca824d04a6)))) (q (q (q (w 0x29240f9821501ce 0x4c645880ef94ba 0x4c41cd8a610a05 0xf42e683290086) (w 0x3bc45c859b0eaa 0x220c0aa404381ce 0x3be1fb800281cf 0x4c62fe84530bed)) (q (w 0x44a0cac7f10085 0x654144825304aa 0x17c03a889c83e7 0x8742014215841a) (w 0x262c203421d8006 0x10c10a82871352 0x69400e81ab032a 0x29f44d4421583e6))) (q (q (w 0x271410e8a51014a 0x93412981e711de 0x6ac00e82150466 0x7ce0ca81f3034a) (w 0x85654580e10c85 0x7cc02181b113d6 0x185420b87b6843b 0x6d40ac87f70492)) (q (w 0x58c4c485e107da 0xa0410a88831476 0x10c0018213042e 0x6d60f9821d0466) (w 0x84e0da81ab0515 0x6d410988950c85 0x7cc0ca8214836b 0x38411585ea832b))))) (q (q (q (q (w 0x105c0ac800309ca 0x7cc0b181ab036a 0x7420cac21d032a 0x38409885f7074a) (w 0x6540da81f30086 0x6563f882148263 0x10a410b81b30f11 0x564240847102aa)) (q (w 0x17dc11980431312 0x6d410e81f301c2 0x6d621e84aa8367 0x23641e0807504e5) (w 0x58c02181b30262 0x7cc0218195043a 0x4c4106893a8263 0x214409841638086))) (q (q (w 0x6ce2148154832b 0x58c15584870f12 0x3840ca81a5003a 0x7cc0218131041a) (w 0xaac24381b283a3 0x3dc26141b381c2 0x58c15581d10366 0x7cc0ca81a5003a)) (q (w 0x220c12440f78262 0x163c3c441b3890e 0xc12083ed0366 0x180c4c48043041a) (w 0x69400e80f70bc2 0x58c1558131032a 0x4c4106831303e6 0xfe430140f78086)))) (q (q (q (w 0xef412e810e8263 0x656051815482c7 0xe5a053c0a7102d 0x85c03a80930012) (w 0x12820d9c0430772 0x440d9800307ee 0x203c27440f781ee 0x220c01d801d00e6)) (q (w 0x33c3b4800f0772 0x10c07b80738006 0x1a5c07d85bc8087 0xe5c168839881ef) (w 0x74607a81548367 0x13602982ff0099 0x10c06d802f0e89 0x72017c07700e6))) (q (q (w 0xad416c40738c7a 0x8400f82a70226 0x5c007804e83e7 0x224401780430bfe) (w 0x2242109c02f0086 0x7ca10ac02f0086 0x47c049808f00c2 0x85403a85ff002e)) (q (w 0x17a401780430426 0x1e5a0f9c02f0086 0x84e1dc80ef81de 0x2ab4018801d0926) (w 0x8400b804f0066 0x10c2ff85e9068e 0x10c448802f03e6 0x10c2ff4021805e)))))) (q (q (q (q (q (w 0x5c4484031805e 0x5e01780430062 0xf541b184a70161 0x56c17f88ab0f2a) (w 0x47c04981350226 0x3c14f82a7009a 0x5c03a808f00c2 0x17fc01085e91122)) (q (w 0xa9c015802f0086 0x1841e8829f1156 0x224400b8075011e 0x10c01785ff0bd2) (w 0x121410940178042 0xf4455683c103ea 0x8400b83b30bfe 0x5e01780431122))) (q (q (w 0x72010c39b021d 0xe4c38a402b852e 0xc62428436805f 0x72019c75302a9) (w 0x15441fe40438072 0x13e0d4801c809b 0x23e33681cb0ca5 0x24e4f882bb05e1)) (q (w 0x1a3c2ca850511ad 0x1ad41da87028163 0x26a208fc3d10782 0x2c412982550fe2) (w 0x6940db846683e7 0x7c4d4820d0506 0x7cc0d8801709a6 0x2c041401f8162)))) (q (q (q (w 0xdec04a400b913a 0x20c1c7800a8107 0xdec4d4805f019a 0x7c05881f30362) (w 0x17e1c7808a8017 0xf6402f808d08ad 0xe8400f80c5019a 0x5c21182170e0e)) (q (w 0x2c10689a90356 0x17e05881f30362 0x184043811f00a9 0x8344d481ab00be) (w 0x6c400b84d30016 0x2e00f80b103e6 0x134c00581bb0bad 0x5c2698195002e))) (q (q (w 0x16d407888348017 0x2c2fa815901e6 0xca455f86b48017 0x20ac2da800b082a) (w 0x1c1c10b8a0a803f 0x26bc08786c70742 0x26a202ac39b13ca 0xa1c285841103d2)) (q (w 0x85c4a3828702b6 0x1b1c007876880bf 0xe6c02f87070742 0x21544d4401f803e) (w 0xee410b89db000a 0x13941bc84d3097a 0x100c36b40058cbe 0x20e002815480bf))))) (q (q (q (q (w 0x72043c13b0039 0x43c4d78749078a 0xee44a482170b82 0x1c1a045c00502aa) (w 0x5ea046c08b086e 0x4ec33c80958132 0x740d380ff0bea 0x197c4d78749018b)) (q (w 0x234002801f0c26 0x27940628300819b 0x197c04680cd021e 0x236002801f0c26) (w 0x69c07f80950be9 0x1400f86130cbe 0xd6402286b4812b 0x10840028095003a))) (q (q (w 0x1ad2022c08d0766 0x2c38182930ac6 0x144c19240c58842 0x2c06280450cf2) (w 0x26a2022c08d0736 0x16d40db82a310a2 0x105419083290b26 0x1102062c00b0d6a)) (q (w 0x144c23784c90d8a 0x31419b86cd0e12 0xd1c1cd808b0e0e 0x236022808d076e) (w 0x1be400280950055 0xae0468679008a 0x1be401587c9086d 0xae0458707008a)))) (q (q (q (w 0x2c26284030d89 0x246405587c6808b 0x112046c0ff020e 0xac25340458056) (w 0x740d3808c812b 0x11404a815500aa 0x1be2022c08b000a 0x11602280050a2e)) (q (w 0xe43848a930a59 0x1c0c3e8830102c6 0x1c2202ac0450016 0x29cc1cd85b50ede) (w 0x1b5c00f8613021e 0x3fc0444045808a 0x1ad44f2830b003a 0x1b5c0528055008a))) (q (q (w 0x184c00580830806 0x129c33c802b003e 0x15cc384402b8056 0x1102022c6d70016) (w 0x1561248177092e 0x154041c4a70cf1 0x282c26387030e12 0x1c1c10b850b0d8a)) (q (w 0x2c022839b0742 0x1b1c002801f0c26 0x54a02ac6d70056 0x142c263850d089a) (w 0xe841cf8707042e 0x1c24362839b073a 0x1400586e5008a 0x7c309802b0d8e)))))))) (q (q (q (q (q (q (q (w 0x17d202ac0550df2 0xe8404d870712de 0x1bc362836b11e2 0xd4400f86130cbe) (w 0xac36386d700aa 0x19e43628a6e8113 0x1b5c02a83510112 0x7c309802b0d8e)) (q (w 0x8fc060829880ab 0x22610585670ad2 0x2240e981d70a0d 0x1314092839d073e) (w 0x7144df81f9046a 0x9bc00586e50c4a 0x1bc33c870900f2 0x1b1c00f86130cbe))) (q (q (w 0x50a03cc0050056 0xc84206831d0552 0x197c12186788113 0xac363801f0c26) (w 0xe1c15f84148117 0x2361f482450892 0x1b0411f823d0aa1 0x7e4092808d0002)) (q (w 0x71438480790116 0x2c37286250cf2 0xac363806f000a 0x144c00f86130cbe) (w 0x602a840300aa 0x164ae800f0c79 0x41cd89650a26 0x16d40d281e4801f)))) (q (q (q (w 0x10542bb83350bea 0x1c2428987030016 0x7942fa401f801e 0x1c2400f81a70aee) (w 0x3e007800b0a26 0x69c1b6401f808a 0xeb4174802b8e0e 0x11600f80010bae)) (q (w 0xac022810f05ad 0x7c1cd8965075a 0x1ad200fc0010bae 0xc8419382db0ef6) (w 0x184c3818177080a 0x1c2436282cf013a 0xde426984a70cf2 0x3c36b801f09ca))) (q (q (w 0x1b12007c65f0016 0x131420a8321130e 0x2c08781610736 0x7c1bc841e803f) (w 0x55200fc00f003a 0x21c2015c01f09a6 0x24740f783cb01aa 0x2c01587d1135e)) (q (w 0x7c363800f003a 0x13a400fc0010bae 0x197c404800f003a 0x139404e80828057) (w 0x1b1427f40458cbe 0x2c0228703064e 0x554015801f0d6a 0x3c00e801f13ca))))) (q (q (q (q (w 0x162420e8154803f 0xbb41b7812f07ae 0x131421384cb0592 0xeb4102807d12e2) (w 0x3c00e800b0dca 0x175c00f8707097a 0x1ad2015c65f0002 0x22e42da84390a76)) (q (w 0x1b403486c70c26 0x1c1c1d6865f0056 0x600085d7003e 0x195a015c6ab1415) (w 0x9f2022c36b063e 0x2cc02b4055846e 0x187c33980b90c06 0x10d422540578c9a))) (q (q (w 0xf5c19185890936 0x13142b9834d07ba 0x220428a82bf070a 0x82432c86570c02) (w 0x54435d4079840a 0x55203ec6dd0e0e 0x15ec0aa40838f6e 0x2560f583848117)) (q (w 0x7da04dc36b0ce1 0x15cc30d40b3822a 0x3160fd84d68183 0x25200dc2710035) (w 0x120438340cd80de 0xa6a06ac7770742 0x1bfa078c0d508da 0x122432f40f383be)))) (q (q (q (w 0x2ee0ce80ba820f 0x47e32f81510cad 0x1972097ca690b45 0x44a09dc6610906) (w 0x4240aa414382ae 0x2e605c867e82a7 0x1c220abc203051d 0x1aa0acc70f0902)) (q (w 0x9a4330415b82e6 0xe84204419d8cbe 0x6de11386f08363 0x7220ddc1730845) (w 0xf7c56541d3810a 0xf7c27941d78d02 0x1ea43328a350476 0x2140e981d703bf))) (q (q (w 0x3be06780ef02aa 0x3be0778a2f02a9 0x1a54332847b0e29 0x122c24a41d3814a) (w 0x122c067859501de 0x89436f40ef81de 0x86010806a83af 0x1aec32982250d79)) (q (w 0xc5a0f4c6850cda 0x105416d832105c6 0x4b20f5c3510686 0x279400e817f0306) (w 0x3bc067866d0ec2 0xcdc1a385c6825b 0xb141c5858300d2 0x193433f810f056e)))))) (q (q (q (q (q (w 0x19fc54e809482ff 0x157c0bf806b00de 0x4b429486690c9a 0x145204ac4210192) (w 0x160c0bfc3210736 0x7ce210810f058a 0x199438381c508c9 0x7aa104c351014a)) (q (w 0x7cc03582090742 0x256064812d012a 0x197a096ca9d0ae5 0x7a20d8c7070362) (w 0x4b434041e981de 0x7ce40e8680825b 0xbdc15b803f0639 0x8260f4810f0736))) (q (q (w 0x1bd408581570ccd 0x1014412847902af 0x82e052831705b6 0xe020abc1570e29) (w 0x836052882504d6 0x83411287870ae5 0xaa40d881570476 0x283434a41b18416)) (q (w 0x1ac0d8c1b10d2e 0x2540f48209025a 0x55e0bb81568417 0xc840ab81cd0d29) (w 0x824035820b02af 0xd2c49141cd812a 0xc7416d82098686 0x6e2105c2b70ef6)))) (q (q (q (w 0xcfc19b834702ee 0x43c00e820b0642 0x7340f4810f03e6 0x4b40ab81b08373) (w 0x7a404a81b900d6 0x27d4264822c812b 0x2a44a9412d8476 0x75c32b40a9821e)) (q (w 0x25433886890dba 0x55e0678aac812b 0xe40d486bf0091 0x2c40da81b1867e) (w 0x17fc0ab874f0bd2 0x33c0778095002e 0x19b41da867a812b 0x121412440b18a46))) (q (q (w 0xdda077c5230e1a 0x6d604a86610f8a 0xc604a80ef0062 0x1af2077c19704fd) (w 0x294018865308f6 0x552018c0950162 0x25429180310242 0xe6c0878a9c8063)) (q (w 0x486087806a8163 0x3440cbc39b0742 0x7362af80d08373 0x11dc087839b0492) (w 0x75e0da85230062 0x74c0e6c0b10399 0x74e0188523036a 0xcd408787ed00d5))))) (q (q (q (q (w 0x7a6101849d01d2 0x12c010c02101a1 0x148c0f480ef0b46 0x1794030809081df) (w 0x23e4320806707a2 0x1ac3c3835106d6 0x80c05b80e902c6 0xd6a030c0a503f6)) (q (w 0x43c1de80e900ce 0x1ac1d080d08123 0x3bc01c80610122 0x121c00e81cd03a6) (w 0x148c01881b503ae 0x12c101802080c3 0x18436e86d90cae 0x3b42918031012a))) (q (q (w 0xc6240868e8043 0x1a4433480618492 0x8604a80210a1e 0x2541808a4502a9) (w 0xc9c08084a28123 0xc9c412850c816f 0xff2080c77d01df 0xea41c4827b0326)) (q (w 0x14541ed83dd09ea 0x196430e85290a1a 0x28e4193810109be 0x2441748a2f0efa) (w 0xe40494091812a 0x43c0bf820a8203 0x24451c8a2f0e9e 0x5fe2a8844882c7)))) (q (q (q (w 0x54a0c9c78701a1 0x1f3a0dac163012a 0xadc0e6c101007e 0x74e148801d021e) (w 0x74c03587770705 0x58c0488021012a 0x4a609487068043 0x74e101863f0491)) (q (w 0x346087839b01a2 0x1ac0e9804b0325 0x254010812901a2 0x860da81630122) (w 0x58c01081470689 0x1ea40304021812a 0x25401086690d22 0x12e08a89b28043))) (q (q (w 0x1a3a030c0ed0041 0x1a5434884dd04d2 0x8400b842300c2 0x121405b4021812a) (w 0x246242834480c3 0x194a02ac05500c1 0xc040644061849e 0x80c3b189b0812b)) (q (w 0x3244d185c30af6 0x34609c8154816f 0x2a205bc0b70a1e 0x136408780e90406) (w 0xbbc23a817e8253 0x16ea0b1c4ff09aa 0x60c0a581910092 0x2340b184c48093))))))) (q (q (q (q (q (w 0x18ac37880490aa2 0x1c5411d806f0e0e 0x96433281fd03fe 0x1bc4df87150476) (w 0x199421e88cb00d6 0x14a4210867f0e0e 0x1a02024c0b70192 0x14a4058855f037a)) (q (w 0x23602480b70192 0x80c33381cf0259 0x124046812900d6 0x199a096c421016e) (w 0x4b41d0814d019a 0x124046812900d6 0x2dc06485290842 0x1242c287d08093))) (q (q (w 0x3b405b84210192 0x3242c2843c8093 0x12434780b70842 0xe12010c0210806) (w 0x15442ae844906ae 0x4fc1f583e7020a 0x70c0e080b503fe 0x8e413380df135a)) (q (w 0xac2024c06f0132 0x80c017408d8072 0x35c32f40b58f8a 0x336083865c816f) (w 0x29404f86d10a9d 0x37e11280cc81af 0xca082c83f02a9 0x8454a41078042)))) (q (q (q (w 0x2a3c0834129820e 0x37c079412d8042 0x4a409681070042 0x5dc39c840481bf) (w 0x2ac4124412987be 0x8406f82fb0cd2 0x14a076c0ed01bf 0xe40d4873f000e)) (q (w 0x17fc003c33f003a 0x41c41f829d0922 0x8406f80ed0d1a 0x102c2de4021819e) (w 0x249c3a040df8d7a 0x41e188824a81db 0x130c28481fb081d 0xf8c49080ec825b))) (q (q (w 0x60c1828361025a 0x114443982a110e2 0x1422076c1070736 0x2472096c4c30422) (w 0x44c10c89f90976 0xe6c06f80ed025a 0x84228815f020e 0x234c25d88ce81bf)) (q (w 0x250c01084c108a2 0x37e26080df0642 0x44c26184fb0a11 0x57c43881ad0306) (w 0x37c01084c108a2 0x1424062810c81db 0x37c07683c1099e 0x31601084510982))))) (q (q (q (w 0x193206fc0e50989 0x213c33640e586e6 0x4fe424809081db 0xc9c38781ed02a9) (w 0x2940f6414b814a 0x3b40a581550d7a 0xc320a5c97508fe 0xe6c3c182571266)) (q (w 0x2420afc1770a2a 0x1af40bb815f0f0a 0x57e0a581770e1e 0x8ec031849f075d) (w 0x13fc1f483e50e56 0x13bc04886d708e2 0x19c436c86d10042 0x1b6409f865706fe))) (w 0x52c0af86ad0dbe 0x63818a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581162),(1,442401),(2,118761685729455),(3,132505043869742),(5,868385),(6,127008761372879),(7,12953444458),(8,106112536666145),(11,1761313),(12,7651147830),(13,2332739577933814432211241909231662),(14,1425454),(15,16711688298),(16,136352328269855),(17,111611974123661),(19,927820694249979936),(21,616566985868119766604704079904),(23,1116994970223296625),(24,105560700477504),(25,16644882542),(33,113809185431598),(34,65893319875755051472846870),(35,9187564043225642967215),(36,10779845863449195485012502530667284373798872408093),(37,752148970285228063),(38,247613398103517349159771635746),(39,132503030603822),(40,7449354265),(42,2434168957717602225318902014165024),(43,36225803781355590642779247844702748697),(44,127558852665510),(46,113810124652568),(47,7651278938),(48,131955220668470),(49,4685776422567428391339386223198239),(50,69821922988169415918805017),(53,14362820694),(57,102265722617902),(60,2430996305202698998400265514830485959343284246),(61,106114684649640),(62,9150566958536456036439),(63,64878769872943),(64,119860660584590),(65,113260301828126),(66,1117025211222253623),(67,132504104689710),(68,62567150558339083581136918),(69,13825392694),(70,8523382166934332498065),(71,65591826610408950914990112),(73,1040451374582734990),(74,136355549659251),(77,65893319875755051472863254),(78,132499137585207),(79,1751932692922097691),(80,698121168188039223),(81,9664585761),(83,1085473623672750113),(84,69823804979453879015882808),(85,1941675),(88,9150625505885796638778),(89,752166012715458582),(90,614090802119112952811155300407),(91,15436005430),(92,74961444560395731639435322),(93,132503701938349),(94,15436791918),(95,562999986502238225),(96,711618774809444382),(97,9187564043225642999922),(99,6899870500373311791134),(100,16643940462),(102,15435948086),(104,113262583529536),(105,131951865225244),(106,9150666042125700505687),(107,539759690702924679678257258523),(110,118210050646062),(111,14315123811195034337312),(113,360331405596942367),(114,102262299803706),(115,136346824269854),(116,14563565622),(117,127008022847603),(118,1080977172749492282),(119,74961444137017229189578783),(120,614090803078469767427206799447),(121,136354877866095),(122,126456320417847),(123,105562780958753),(127,106114617417881),(128,1040451374582980753),(129,222109000056931),(130,1080990367291981888),(131,9187564043225643221106),(132,131953878491194),(133,136353804157017),(134,75264524642091272980537458),(135,127008090284239),(136,9150449838553838125086),(137,12081004712),(140,255045873156951779398740230154),(141,16644751470),(142,1819510327638032423),(143,981847946524483638),(144,1040450275071443030),(147,1080966172600033338),(148,62567150603373978463764511),(149,1085494515534733454),(150,1121523862712033394),(151,5313225305311360237616),(152,8892168399927495811102),(153,9150666051479267893455),(155,99516406693921),(156,113262583472192),(157,131956831281206),(161,103915929821352),(162,37783396384886303666470943),(163,131956025974874),(166,4612230989720387518496),(168,517972787127312463),(169,131953878548538),(170,966766),(171,927847081589350431),(172,16107143279),(173,117660227321911),(174,981863888972939280),(176,1121523315238363340),(179,4612167953620597694493),(181,37782879758955350617096239),(182,4058549434985549742094),(183,119860592762970),(184,4058495388490882342926),(185,7382687799),(187,562999986569347103),(188,119860660330638),(189,477898054357111743575000277018),(190,981886983817388059),(192,113812004266154),(195,4612167953620597694495),(199,136903627808882),(202,9664643105),(203,1040445325859299417),(205,58337164568266199873568790),(206,16107094070),(208,1040427732532715665),(209,75260244371409191861444640),(216,1085481321395101841),(217,981902929555538035),(219,136347361517656),(220,4685749181839315270998600419049504),(221,117655126597665),(222,4612231018861204013112),(227,1753174),(228,981886976972283931),(229,8006603065755599036448),(230,72544072554543833966756015),(232,126456320344119),(234,15435980910),(236,2535598340524258100406781188079688),(237,508966136822898705),(239,74960484901809700695621664),(240,136904768463029),(241,1121528813870309583),(242,869296994476482717),(243,7121294485151041167390),(245,512541936239165140412072722463),(247,1121528813870129333),(250,1080969474289303585),(251,531455546046595094),(252,531454995955236886),(259,563016479981961241),(260,7932744016474566778911),(262,337596331984054433121214907532991357255711),(272,10671497302),(273,563014831788744783),(274,4612230989720387510304),(276,32438948806682),(282,66526628208672),(292,7919747131),(296,1080977168656080974),(300,35738154827808),(301,616566985867709920896671506464),(303,105561036013615),(304,1085497817961980074),(305,75263233117767146488512593),(306,1116994969887686710),(309,37783027522077269000945690),(310,7718420567),(314,1117010361439404064),(315,8486484145496243617872),(316,119857371283510),(326,105563317084184),(338,127007485976691),(342,1765467134794203207),(343,69823841881953629843873951),(344,8523382166934332252302),(345,9187564043225575850098),(353,127007486197935),(354,8892371099301170503857),(355,14026473504),(359,716137765653635104),(361,7084234334675854352448),(362,1040434328931033134),(363,16108011638),(366,126458199400534),(372,16107815030),(377,113813212414094),(380,126458467901530),(382,9187564043225106227375),(384,16107815023),(385,544971293066715168),(388,936862533759131790),(391,495439944778072078),(394,74960485050447180499214368),(396,102262501130294),(405,594267438519785069531676008473),(412,8855419053358713798687),(413,131956831338555),(414,486447590205251631),(420,8855477601807164031120),(425,36225114144769767848094665902962204719),(426,977397681265098894),(428,1040455773166665935),(430,120410819158130),(431,58337533795945429102469178),(435,1121523315305160857),(438,1121528811319853231),(441,7718420535),(442,126457662595150),(444,15436013674),(446,73752592536779443454320793),(448,37782990556528776617132063),(450,531473140380483606),(451,531473140380385302),(456,136903761952921),(458,118211392954527),(467,9187564043225576104141),(469,292764215570325529),(479,106115557187752),(481,72846488431799445993488416),(484,35667554821614120716255263),(486,136902151184556),(489,132503232192687),(491,1824012830304206920),(504,8892199940522480361629),(505,50582836731921),(506,563016479713525789),(508,132498533605431),(509,47834124779545),(511,4612194960923368480800),(512,62128581632032),(513,1794162),(515,7919722543),(516,396364600662482975),(522,5906235424),(525,66528238821432),(527,15436005423),(528,1859699),(529,14362001441),(534,1769969634775760968),(536,136905372786803),(539,8121114734),(540,14430101663),(541,83567246057496),(542,11677851755),(543,544983387358937113),(545,4058765613814977445902),(547,1824026575273435208),(551,15436726390),(556,117660227362926),(558,9150670557827942441133),(560,15436726383),(561,62264992867892623007203359),(564,1117012560395837527),(565,8855301948773285412896),(569,1085495067505336465),(571,14362239086),(572,68725584248858),(574,15436832878),(575,1080983771161509969),(586,1116998273187266592),(588,4612194986214350618673),(594,7718420513),(595,1532018),(596,15436832887),(600,7718420583),(602,981902930159517811),(604,4353954082180255375410),(607,134705409843314),(610,6174736416),(614,545000433883349080),(615,136905641074802),(616,13825441910),(627,15436791927),(628,13825392687),(630,117572463712091412198244406),(632,563016481593057340),(636,15436054647),(639,6174670880),(640,545000433883217976),(646,50582903848991),(648,292764765326147615),(650,48383880593439),(654,50583642505248),(657,16643973235),(658,1121515067424546930),(662,68725584298016),(667,9187564043224099520687),(670,4611978784840907702289),(673,544971292731113504),(675,508966136822898735),(676,571993284996987914976263331872),(679,14315123789751604543522),(684,127008090284191),(687,1116998273186873401),(688,563016481592795165),(689,62128313196576),(696,62127709175822),(697,68725584363552),(701,13825335350),(704,1121528812594897041),(705,72846304009446391815987376),(706,127008761307311),(715,562985691509030944),(716,36574359866792833389576223),(719,72542633564358456723636254),(720,127007485976746),(726,8855419042361449373723),(732,1080983771161788430),(735,981898529965686943),(737,113262180819002),(753,127558852501670),(756,105563720744993),(767,105563720646689),(793,127005405601951),(794,1067455378080784550),(798,102266326794382),(799,16107036726),(802,127005405601937),(827,126456320417850),(866,14630600797),(887,1116998271307816990),(894,106114617548942),(907,1080969473349263407),(911,1117019161626460249),(912,711647914283884559),(914,981898531509231775),(915,65891770394284454406512656),(920,118761685909711),(925,72543592885122282973421600),(926,4464621008333423632416),(932,16108011631),(933,10671571087),(935,16644751479),(936,15436030071),(937,16644882551),(941,120410416210079),(946,1121528814205984944),(949,118208171557017),(951,562999987106209809),(957,1040449725382910154),(958,136353267245134),(959,117660630048832),(960,106114617548957),(963,136353803870262),(968,102266997956777),(976,98967590600758),(978,932341340804694166),(981,1085473625686343855),(983,136902151110825),(986,131951999442974),(987,113260301770782),(993,481918149437308975),(998,981890277789138976),(1000,16107552879),(1003,127007553347726),(1009,4353683833214512390166),(1010,851282596570955932),(1014,66526292607008),(1015,1116979576859156510),(1017,1116998267818156087),(1023,562982392705753130),(1025,1116976274834137143),(1030,106114483200145),(1034,119860592615502),(1035,86871888756769),(1037,842269348727054478),(1038,119305400967200),(1040,8043645175991202480160),(1046,103915594293390),(1049,7600896314770914394139),(1051,1080943079768596527),(1057,1080977173152145472),(1064,12953493680),(1067,113811266068646),(1071,4611978784842115702810),(1074,1085473625552126127),(1077,6457063067064403083292),(1079,563012083009732682),(1087,981890277923102751),(1089,136347428249630),(1090,864770300876505137),(1092,936862535235395729),(1094,8892168412026620747834),(1107,869298643206905910),(1111,13960339658),(1115,851282595967000742),(1116,14429708433),(1117,4612194984014454841361),(1121,50583642456138),(1125,127008761372847),(1126,981898531912073358),(1128,914281307998478367),(1129,1121530463808970968),(1130,391843957598208031),(1135,1121530461929537689),(1141,1121528814205984976),(1143,837768498281513018),(1144,50583642456090),(1152,11745353881),(1159,13892837530),(1163,136905372336297),(1164,11812593834),(1166,136905372786914),(1167,131955220938833),(1170,127008090284182),(1171,14631010397),(1173,11208482958),(1174,972895731106177177),(1180,7600554004360494235662),(1190,119857371389982),(1199,136349643120727),(1200,136353804386393),(1210,131955220422710),(1213,126457662529583),(1215,927828388281180175),(1231,1116961434917298230),(1233,136353267253359),(1236,98967590600810),(1238,32989308600346),(1239,15435948079),(1240,13825441903),(1242,3948017612972643278879),(1248,102258205646891),(1251,837766299459616910),(1256,3947868970543292342289),(1261,1121523315305357481),(1263,136902151151773),(1266,13825335343),(1267,106115489980561),(1277,562985691509096480),(1285,1121528813870317752),(1299,132506721984685),(1300,111608819572762),(1301,15436013683),(1303,136354072551514),(1306,16644014199),(1308,136351925067834),(1311,1080969473886650401),(1314,136355548946544),(1317,1080962878159519856),(1318,1117005967486820430),(1319,9150566947541339070491),(1320,981883686357368922),(1333,563012083009314833),(1334,563012081935835168),(1336,136905372475561),(1345,132506654875817),(1346,72845824349060080711811248),(1351,15436054639),(1354,126456320352314),(1355,126454307086364),(1356,126458467835994),(1357,981863891188031569),(1360,981871590654828571),(1362,864793393237540897),(1365,4612194984015260295227),(1366,927847086958428193),(1367,1035933478015516705),(1368,126456723005504),(1370,126454441304094),(1375,13892837529),(1377,6862837375893064073265),(1380,9150287690829337698363),(1383,8892267494516890919078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x552048c67702a9 0x61c27c40c585f2 0x244124837906ea 0x199a031c063018a) (w 0xdcc015c0e90056 0x18c23e80e50042 0xffc075801c818b 0x31432686670cc2)) (q (w 0x18c23e845906e6 0x18e2018062818b 0x6a408640e5818a 0x4fe493850c81d7) (w 0x15c416f878114a1 0xa439387208297 0x247c19c813f0296 0x11fa014c00f019e))) (q (q (w 0x2034493813f136a 0x3e00780290226 0x57400f88bb0671 0x33c39d4029923e) (w 0x26a41a98a4a827f 0x16e4014813f101a 0x1494007801d005a 0x35a007c9db013a)) (q (w 0x8a43e187ff047e 0x3f40f881170b72 0x274016814102e2 0x10542b9847e8053) (w 0x7420a856304c6 0x274219801f0052 0x762007c00f0736 0xcb419884c504a2)))) (q (q (q (w 0x1af435b817707be 0x13bc00786ad0d5e 0x3b427f400f813a 0x276c47781ab0566) (w 0xfcc2d2881d0a4a 0x1a0433883df0cda 0xa400781548053 0x3bc522400f82b6)) (q (w 0x3c04284df0efa 0xe6c083400f82aa 0x9e42b9832112ea 0xa606786570cce) (w 0x26d406bc3df1469 0x194c32b80290002 0x1934124800f0c9a 0xa61b9800f801e))) (q (q (w 0xca422884730b45 0x3b6329832112ea 0x24e2077c9e708c5 0x229c077801d005a) (w 0x3b428683e10bca 0x194c074826513b6 0x3e00780290cae 0x994014c3730806)) (q (w 0x160748004805b 0xb04175842d0559 0x10541b480e3061e 0x1400e897f09fe) (w 0x194c21980cf06fe 0xa401680ed0cb2 0x16007840308b2 0x3e074810f08b1))))) (q (q (q (q (w 0x1312014c00506e6 0xb6087839b01ae 0x46c20186570492 0x35e3268029000a) (w 0x100a071c4cf11bd 0xe0433340ed8052 0x3b432b806b0c9a 0x13b419880de81df)) (q (w 0xe9c12486610a2a 0x100c0b0839b0cae 0x13bc077837f021e 0x10cc32c864d01ae) (w 0x28ba06bc029000a 0x3b408d8155005a 0x56c06b402d800a 0x21bc223810281af))) (q (q (w 0x1b4436c86df0662 0x1dec16d801f0412 0x10cc20a84c50642 0x43c1cd80ed0052) (w 0xb40b082f3074e 0xa600280d7056e 0xa433885730d01 0x3b406b810f0736)) (q (w 0x267c3334005800a 0xc842578445099a 0x18fc21e81a7082a 0x199400285290cbe) (w 0xf5c08e40298f0e 0x13141a782bf05da 0xe140db8387082a 0x69c45b87aa805b)))) (q (q (q (w 0x123421e802d01aa 0x45403585290002 0x23540fd83c9024a 0x1bc00285290866) (w 0x100c01481c500d6 0x7e425984cc8053 0x2b3c2578115088a 0x1bc1c287ed0642)) (q (w 0x1934016c5290742 0x19e421e8109034e 0x19fc201806b000a 0x108400640298052) (w 0x268a014c4030052 0x279400e81a7005a 0xa400283010af6 0xa4180402d80d6))) (q (q (w 0x49c33640d7800a 0x279407f801c81bf 0x173435e85610bd6 0x3b632986bb00d2) (w 0x14077c9e50039 0x3fc41940fd8052 0x69c032819b0b9a 0x1420180ed01fa)) (q (w 0x1aec32980d7019e 0x19c49240658052 0x3fc419819a81db 0x293407680fd034e) (w 0xb432980650736 0x35c06780290806 0x1962458000805b 0xa4032802d0cd9)))))) (q (q (q (q (q (w 0x3542b94029800a 0xa4035814702b2 0x7343e8402d800a 0x14016810f056e) (w 0x7ac32b402d8052 0x196035864d0f0e 0x3fc2e882050089 0x293c0be80a50742)) (q (w 0x11603781a70336 0x11406ac43d0001 0x14014802d00ca 0x2c404d404580d6) (w 0x1ac032806f008a 0xb1c2c140458052 0xe6c21082c500cb 0x1140168029021e))) (q (q (w 0x26e06a8004808b 0x35e01482750cad 0xaa41908a85062d 0x69c01484090a2a) (w 0x2b22076c02d0136 0x257c085820d01fe 0x407684690742 0x1ac01480d70136)) (q (w 0x171c03c80568137 0x1bc33c843d01fe 0x19c432680b10172 0x33c035809b0cfe) (w 0x11401480050a52 0x3540d38064808b 0xb4022810f0736 0x1732016c029000a)))) (q (q (q (w 0x9041354045840e 0xf7c02280ff0bd6 0x44d880a50916 0x740b789a30b86) (w 0xa4002802d13ca 0x1415287d08053 0xa421880050602 0x15e3e88004805b)) (q (w 0x100c0a3803f0251 0xb402b81590212 0x15e0028301000a 0x9e200fc43d003d) (w 0x1d9419086350096 0x69c17e840303f6 0x78c035801f0a6e 0x15c0168005019e))) (q (q (w 0x5dc0b7401f8052 0xbf420183211362 0xb402b801f01de 0x6ea002c0050052) (w 0xa6001801f802e 0x4dc089402d800a 0xa2c0cf81a50332 0x15e21e800a8097)) (q (w 0x1912014c0050052 0xb43e88011034a 0x21ac4164011800a 0x1f9440b80e10916) (w 0x12c14481e50016 0x440168029034e 0x752002c005019e 0x1d2423e40118e92))))) (q (q (q (q (w 0x1419d4029800a 0xcb40ec8572805b 0xf7c23882790662 0x196400080cf0cce) (w 0x138401486570cc2 0x1401687510cba 0xa6002874903a2 0x1d2401480170179)) (q (w 0x140ea4029800a 0x19600281d0805b 0x1a43f181fb10c9 0x3fc2ea81c51456) (w 0x12240028099152e 0x5ec0148001005a 0x145158029034e 0x1a60028a2b016e))) (q (q (w 0x12b425780ab04c1 0x122420182770642 0x400280cf00ca 0x1a60348029034e) (w 0x3340aa836d0ea5 0xa40d3800500d2 0x2a5c0d8846080d3 0x5ec0028099005a)) (q (w 0xb60028a2b034e 0x1e606684b10cb9 0xc22016c005005a 0xf3204cc33f0072) (w 0x139c0c788650b02 0x26423081550ea6 0x140d38069005a 0x10f4032402d8052)))) (q (q (q (w 0x1423e81c880cb 0x132034c065087a 0xd9411e832f0666 0x26b429681850312) (w 0x168c4e8876f11e2 0x187432c801d0282 0x28a418d404d87be 0x96012897f067e)) (q (w 0x110c02d82e10231 0x53c11e822908f2 0x940b688f1135a 0x195c33383df009a) (w 0x196403481550952 0x10f40a080650cba 0x33c000802d003a 0x2462012c029000a))) (q (q (w 0xa2442887910286 0xb606781a70096 0xa4016805702a9 0x9400b800509ce) (w 0x9454a8090804b 0x4ec0aa4005800a 0xa63d5801c804b 0x271a016c46103a1)) (q (w 0x7401c81a50dfa 0x104495863c8073 0x14060860c8097 0x100c21c810f0736) (w 0x3d427584e500d6 0x16e02580d4809b 0x2a42f083f500d5 0x10c40fd81e70c32))))))) (q (q (q (q (q (q (w 0x100c14582890842 0x1ed421e8a83034e 0x1340aa8001156a 0x55402d80050c36) (w 0xe8428e4065809a 0xf84135861a80d3 0x8cc0f38aa10bc2 0x69c14582890f22)) (q (w 0x55400087b5087a 0x1943068603009a 0x4ac03d4065800a 0x1ee02081a70dfa) (w 0x194026805b02a9 0x3a42718120809b 0x16c0aa84a90806 0x16e02680050c02))) (q (q (w 0x14300843909cd 0x14025860080cb 0x168c01b80928123 0x199c048801d14d6) (w 0x19840ce80650cbe 0x2da048c0050c02 0x1e82032c04d00ca 0x1d3c0f78451144e)) (q (w 0x2a0c32f843d02aa 0x244032807b0872 0x14026860100b6 0x16e0d38632809b) (w 0x1ab435d881500d1 0x83c0f0828680cb 0x29c42288a270226 0x139402682e880d3)))) (q (q (q (w 0x246272844e80f7 0x20e27280050105 0x20c1b9805b0879 0x1ec000804d0122) (w 0x1ee00280e680b7 0x16c20140838602 0x18544a6840080b7 0x1562048c0050c12)) (q (w 0x13ac03580f5011e 0x1dc0e58924811f 0x1ac07a86810127 0x29ac2d2409989d6) (w 0x1ac07a80930137 0xb3c1af409389d6 0x24e04c8093003a 0x72c00e809b0d01))) (q (q (w 0x24c3d789db033e 0x1ac45c89df01ea 0x2fc2db409389d6 0x22e4049870f0db2) (w 0x1002049c4eb00d6 0x59c2fb4099924e 0x26433d870f0db2 0x244174808f0126)) (q (w 0x4026805b0106 0x143db81308107 0xfc4057876a811f 0x26c40b781a7008a) (w 0x1ec245843d1346 0x122c0324045811e 0x220c022806b02aa 0xb2022c001000a))))) (q (q (q (q (w 0x20c02d804500d2 0x29b432b402d809a 0x138c2ac806a808b 0x1430081551456) (w 0xb4074804d0af6 0x199c201804480b7 0x22a032c6530cc2 0x9a035c02d009a)) (q (w 0x1430080279172 0x1ee32b83df0e9e 0x1ec034802709cd 0x1ac201865707be) (w 0x180402d80650cce 0x9e002804d005a 0xb61cd810f0e3d 0x1407a8ab502a9))) (q (q (w 0xb60168960809b 0x7202dc1a50039 0x48c00e403f807e 0x1a60d3801c80cb) (w 0x7201ac0350039 0x5d400e40418082 0x1ee0b287d080d7 0x72041c3950039)) (q (w 0x117400e408b8e4a 0x246480801c811f 0x72049c81b0039 0x1e9400e40999232) (w 0x2a6465801c8137 0x72057c5a10039 0x31c00e40b98dfa 0x2fe3ad801c817b)))) (q (q (q (w 0x72060c3d30039 0x215c00e40c78b7e 0x33e0c0801c819b 0x72023c0470039) (w 0x68400e40d58b0a 0x2ee05d801c81af 0x72070c5490039 0x59402b403b8076)) (q (w 0x3b6080801c80af 0x72025c04b0039 0x3ac00e40ef8586 0x3f60d8801c81d7) (w 0x108a00ec08d0039 0xe4053408d802e 0x2600480528073 0x13402584eb089d))) (q (q (w 0x42038027011a 0x12e013808d09d6 0xd442880b90225 0x1eda01ac0d700b6) (w 0x5cc00287b50072 0x652002c027011a 0x2342758005006a 0x7a002c04b004e)) (q (w 0x16013800500ae 0x160028003004d 0x412013c6ef13f5 0x10ea01ac00501ea) (w 0x8d201cc0f90122 0x177c03683fb0112 0x12642cb404b957e 0xf7c0d18572809b)))))) (q (q (q (q (q (w 0x16e55f82d280a7 0x27ea00dc01b0b2d 0x2fc302406d8402 0x29e2a3866c8113) (w 0x96a05cc0050b3d 0x84408940bf87be 0x35e1c88a0b06ce 0x1433480df01c9)) (q (w 0x3fe27282d681bf 0x352018c0310d21 0xc0407f81018842 0x2afc0fa40ff86e6) (w 0xc040058481147e 0x41603d81548207 0x169207fc4e501fe 0x2b0c1d5410783b6))) (q (q (w 0xec41aa85c70086 0x37c08782b70772 0x28e433d80050cd2 0x54c33b84eb038e) (w 0xadc17981608213 0x100c338410b8082 0x19b445c81068227 0x19a408486030216)) (q (w 0x19ec3408471000a 0x13ac0e38a390cf2 0x1fa083c1530cee 0x426002866901ea) (w 0x100c1cd85730ce1 0x13ac0e3810f0217 0x3fc08480df00fe 0x19a433d81070d02)))) (q (q (q (w 0xabc1ac40df800a 0x4260b0810f0542 0x13ac33b81c7014e 0x19fc06f860300fe) (w 0x19e4340873d08e2 0x41c33d80050cd2 0x19c059807280ff 0x234275815280cf)) (q (w 0x84073407f80fe 0x2ce3a480a7800a 0x37e002830101c9 0x7a073c3b9021d) (w 0x65c3e6401f8206 0x84083c6950112 0x6e40174117800a 0xbe00280211106))) (q (q (w 0x65c2018573028d 0xbc387870d014e 0x220c07f8117016a 0xbe05980050042) (w 0xbe0178301014d 0x1401088830209 0x19c06d402f805e 0x40c0aa403b8076)) (q (w 0xbc00280211106 0x5c3bf8154805f 0xeec1ae837c802f 0x7600e84cf07de) (w 0x43c201839b1041 0x100c296868880cf 0x5543bf80671086 0x3fc0188697006a))))) (q (q (q (q (w 0x140188017000a 0xc607a82d6802f 0x175a01ac15902a9 0x27ec01a406780da) (w 0xac2036c07f002e 0x165a021c04301c6 0x1b40fd8043110a 0x5542408301000a)) (q (w 0xbc00b8031006a 0x132021c0ff00fe 0x136240823b0d8a 0x1204026804300cd) (w 0x1fc00b803502aa 0x7417283488087 0x34c07780650fae 0x189c1e38049007e))) (q (q (w 0x39c0e387030dd2 0xf7c135401d8602 0x3fc00e81470b5a 0xd411d8031005e) (w 0x1c0c0aa801700fe 0xcac2ec401d8086 0xd400b801d0093 0x194039401d8086)) (q (w 0x10c00e86150082 0x7601881550602 0x2a6c3bd88d10b5d 0xe6c20a8321066a) (w 0x394087840301da 0xc400b80ff000a 0x7427581c70a52 0x3b405c403580fe)))) (q (q (q (w 0xb3c01880ff0806 0x2532021c07f003a 0x10c30484010806 0x1fc16780ff006a) (w 0x39c0244035803a 0xd4387861501ca 0x14a416784eb038e 0x1fc0028031003a)) (q (w 0x74200ec017005e 0x72018c01d00f6 0xeac30d4035820a 0x10e07381090bbe) (w 0x18b402180550d79 0x10cc01784ef00fe 0x7400b818d0062 0x165c01a84eb038e))) (q (q (w 0x7400b807f031a 0x17641958614806b 0x5c01780e70212 0x22e430a402f8e1e) (w 0x13ac0e3802f01be 0x1c0c0b5883704be 0x1401880350e1e 0x7403d801700fe)) (q (w 0x5c002801e802f 0x760208072802f 0xdc19f80091111 0x2ac44fd8a8e8013) (w 0x6a00fca95000a 0x165a00dc9af0dca 0x27c42f402f8322 0x1b842d9802f0a9e)))))))) (q (q (q (q (q (q (q (w 0x71400d84890c46 0x17200dc1ff03fa 0x7c00d8ab50402 0x2ac454a8017000e) (w 0x11844d78a8f000a 0x1c4050809a805f 0x2ad401784890baa 0x1c00f82010036)) (q (w 0x26bc54a84610476 0x140e88a8f1562 0x2442ea401b802e 0x2ac424480f9155e) (w 0x6c00581d100ae 0x244401401b800a 0x6c201401f8076 0x165c0c18098805f))) (q (q (w 0x2a6405289ad027a 0x2a54547823b005e 0x7444d780051562 0x25c009809a805f) (w 0x2a54547823b135a 0x20409e80051562 0x100c2308041018e 0x2ad400d81d1135e)) (q (w 0x1c05181d1005e 0x5c0e889af08c2 0x5c042801e8037 0x141fc8668803f) (w 0x15cc089402f802e 0xacc08580468063 0x13ac04e81c70d02 0x5c053801b02aa)))) (q (q (q (w 0xe42ff403586e6 0x141b9803501d6 0xbc05380170036 0x12fc496821a806b) (w 0x282c46980c3026a 0x394301810b0566 0x2740e3868103c6 0xbc002815509d6)) (q (w 0x6c00b891d0842 0x22340864037814e 0x2a9407d812d0b4a 0x10840178451000a) (w 0x29c00d8017123a 0x35c146403b806e 0x3dc07c81af0682 0x23ac3b2818302d6))) (q (q (w 0x2c01d833d08de 0xd448e8419006e 0x29c00d8017000a 0x16c0e3402f805e) (w 0x123404480e10d12 0x6c34781390c0a 0xd60028021005e 0x19fc2af80b10379)) (q (w 0x14a400d85c30d02 0x71a01bc005005e 0x186c05480410096 0xee21089b10e2a) (w 0x27ec10181011345 0x84017801b0076 0xee01b8035000a 0x1c2438387f30299))))) (q (q (q (q (w 0xd401b803b091a 0x172201ac02f000a 0xde30280510122 0x17fc2f480fd0f6d) (w 0x15c01b801f00ae 0xbc00b8035003f 0x4e201ac0050042 0x84017801b020e)) (q (w 0xc43404037800a 0xbc00d85c30162 0x45400e4031806a 0x71c04885df087e) (w 0x26c438a861b0106 0x760028021005e 0x740028021004d 0x268a013c0370062))) (q (q (w 0x2afc18a4035844a 0x1401b8031003a 0xc400e8035004e 0x125200ec02f006e) (w 0x14017801d091a 0x840178017003e 0x19402c401d800a 0x5c00d801d08a2)) (q (w 0x6c218801c803f 0x2fc0b78403002e 0x7c4d881390b86 0xbc00d8017000a) (w 0xe45564021803a 0x2c245801f0272 0x7e01780050042 0x1c2405f842100bd)))) (q (q (q (w 0x15c48e868f0cf2 0xbc002801f091a 0x5e00d8017003a 0x199a00dca2b004a) (w 0x100c32b865f1556 0x193c3268661003b 0x6c00fc017000a 0x43c31f84768037)) (q (w 0x6e00b801b01d2 0x11aa010c0530ccd 0x7a012c017000a 0x5c03c401b8036) (w 0x14f420181c8803f 0x1c2d1801f0cce 0x1934002864f0036 0x23c0a44027802e))) (q (q (w 0x199c0298656805f 0xbc002864f0c9a 0x7c20180c70156 0x6c00b80270c02) (w 0xbe21080d5004f 0x6633380bf0031 0x199433381970ae5 0x195c33380bf002e)) (q (w 0x1934013802f0806 0x6c00b80050c9e 0xca013c0170006 0x9c00b865d0922) (w 0xc600b8318805f 0x123400b800f005d 0x101c013400f804e 0x100c0ef8656805f)))))) (q (q (q (q (q (w 0x197c007802f0067 0xc00b80050c9a 0x12340ea400f802e 0x8ec0e489ac805f) (w 0x193c01786670806 0x9c4e0864d000a 0x62017c0170cbe 0x14327802f0862)) (q (w 0x3c00b80030c9a 0x3e00b86010036 0x60c0c580090b45 0x193c32686670b2e) (w 0x3c0138017000a 0x2600b80030036 0x193c300806100c5 0x180403080c4801f))) (q (q (w 0x2400b80050c9e 0x5c002800e8033 0x193a007c0190012 0x9200cc017000a) (w 0x18422c800f1172 0x1932007c009002e 0x640078017003a 0x5c00180170cc2)) (q (w 0x6e00b8002801f 0x6200ec0170c99 0x3c00b801d0056 0x19942bd8436801f) (w 0x7600480170033 0x7a012c4930191 0x3e00e801b001e 0x100a00dc97b03a9)))) (q (q (q (w 0x242bd401d801e 0x19340198031002e 0xc0078017000a 0x143278021002e) (w 0x7432b80030c9a 0x162898003802e 0xa004c0ad0005 0x8c4001400f845e)) (q (w 0x762538002802f 0xa00fc0930005 0xefc00140218bc6 0xae05e8002804f) (w 0xa017c0870005 0x2ec0014031819e 0xd606e80028067 0x332001c2d50005))) (q (q (w 0x7201bc03f02f2 0x122401640118022 0x1d425a402d8bae 0x140416e83ad005a) (w 0x132455882030836 0x1d4c0798a8f005e 0x1d4c002801102aa 0xb600e8753016e)) (q (w 0x245c1e680270051 0xae416e402780d2 0xc6c16d88c306a2 0x2a641ef806b0102) (w 0x32c0ee80c08053 0x23c417a8097002e 0x22bc1a882e70046 0x91c54b8731038e))))) (q (q (q (q (w 0xc8401482590466 0xe6c01b818309fe 0x9c558801d000e 0x2a6454783df0066) (w 0x75454c8a8f0ae6 0x14008802d003a 0x8c01785fe8047 0x72008c011000e)) (q (w 0x46008846103aa 0x54009801f0135 0x4400280410116 0x4401a84e7089e) (w 0x1a2411186968023 0x199a009c68f0d0a 0x195c32f86530446 0x148c0788154802b))) (q (q (w 0x142108133038e 0x7e04a801d0022 0x9e0178023803a 0x552014c1010021) (w 0x47c329402d9346 0x1a5c27886888067 0x195a01bc303006b 0xd401b8667028a)) (q (w 0xde29184d0806b 0xc84064852d02dd 0x34410180370786 0xa401180050156) (w 0x640168523004e 0x1b7200cc0290a46 0x1c5438386bb0446 0x1a240a886848053)))) (q (q (q (w 0x54443f40378d1e 0xac0038157000a 0x234017800b0bfe 0x2e0118019000f) (w 0x44401682330069 0xbc11985230062 0x2c0118017000a 0x10840548010802f)) (q (w 0xae2cc80328033 0xac30687ef0971 0x71c018807d006e 0x6fc01380050032) (w 0x1c0058523002e 0x1e007801d0046 0x262005c011015e 0x150c014400f800e))) (q (q (w 0x1a429180150026 0x2c002800f0306 0x13c04c400b803e 0x2c00f802f0bfe) (w 0x9b2003c01d000e 0x35405481c70602 0x199a005c4210022 0x3e330865f025e)) (q (w 0x82005c00b0039 0x1c005845100ca 0x7400880030022 0x1e515841f0007) (w 0x2e288816903ed 0x4627284e90005 0x123434787f30015 0x3fc48e84e502aa))))))) (q (q (q (q (w 0x108400681c700de 0x2e00180070022 0x1394008c4070001 0xdca005c00b0006) (w 0xc0058613091a 0x198400280448017 0x92002c6530cce 0x194c2108005123a)) (q (w 0x1600580070006 0x71c27184070cbd 0x2c0748005021e 0x1292002c003000e) (w 0x16002800300ae 0x6ca003c74b01b1 0x884002400b857a 0x1394007401384da))) (q (q (w 0x4c001871702aa 0x752007c00300f6 0x3240078421123a 0x1dc004800a8027) (w 0xaec19b88cc8017 0x279400940158fae 0x243c00240178006 0x544d74019802e)) (q (w 0x5c00c8009007a 0x3c00280030026 0x1e00380048013 0x1c001800b0035) (w 0x138c2744005800a 0x160018005038e 0x1234210800d03a9 0x1400480030002)))) (w 0x138c00880028003 0x740048001038e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h67 h80 h91 h95 h112 h117 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1400,(R u63 Z2394 63),(R Z3964 u91 91)⟩,⟨Z594,Z1643,(R u63 Z2808 63),(R Z4064 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R Z3094 u188 188),(R Z4157 u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2173,Z3726,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1447,(R (R (R Z2539 u81 81) u97 97) u117 117),Z3989⟩,⟨Z632,(R u98 Z1739 98),(R Z2883 u184 184),(R Z4093 u117 117)⟩,⟨Z950,Z2011,(R u63 Z3233 63),Z950⟩,⟨Z1214,(R u48 Z2229 48),Z3900,Z1214⟩⟩,⟨⟨Z346,Z1510,(R (R Z2645 u119 119) u123 123),Z4028⟩,⟨Z714,(R u34 Z1801 34),(R u125 Z2955 125),Z4116⟩,⟨Z1038,Z2053,(R u63 (R u48 Z3270 48) 63),Z1038⟩,⟨Z1236,(R Z2271 u112 112),Z3919,Z1236⟩⟩,⟨⟨Z498,(R u63 Z1563 63),Z2699,(R Z4046 u91 91)⟩,⟨(R u48 Z781 48),Z1872,(R u63 Z3029 63),Z4141⟩,⟨(R u82 Z1119 82),(R (R Z2112 u73 73) u97 97),Z3505,(R u82 Z1119 82)⟩,⟨(R u82 Z1325 82),(R u48 Z2333 48),Z3940,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1414,(R u63 Z2401 63),Z3969⟩,⟨Z607,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2817 63),Z4069⟩,⟨(R u82 Z907 82),Z1959,(R (R Z3119 u123 123) u128 128),(R (R Z4161 u117 117) u126 126)⟩,⟨Z1188,(R Z2196 u171 171),Z3799,Z1188⟩⟩,⟨⟨Z309,(R (R Z1473 u61 61) u157 157),(R u34 (R u18 Z2561 18) 34),Z4011⟩,⟨Z648,Z1746,(R (R Z2906 u119 119) u128 128),(R Z4101 u126 126)⟩,⟨(R u18 Z981 18),(R u48 Z2020 48),(R u63 Z3241 63),(R u18 Z981 18)⟩,⟨Z1218,(R u48 Z2240 48),Z3904,Z1218⟩⟩,⟨⟨Z391,Z1527,Z2653,Z4032⟩,⟨(R Z721 u80 80),(R u34 Z1812 34),Z2966,Z4120⟩,⟨(R (R (R Z1074 u69 69) u81 81) u117 117),(R Z2063 u112 112),(R u63 (R u48 Z3274 48) 63),(R (R (R Z1074 u69 69) u81 81) u117 117)⟩,⟨Z1268,(R (R Z2297 u61 61) u173 173),Z3925,Z1268⟩⟩,⟨⟨Z518,(R u63 Z1571 63),(R (R Z2722 u61 61) u181 181),Z4050⟩,⟨Z785,Z1905,(R u63 Z3036 63),Z4145⟩,⟨Z1136,(R u34 Z2128 34),Z3585,Z1136⟩,⟨(R u82 Z1332 82),(R u48 Z2343 48),Z3946,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1436,(R (R u48 Z2456 48) u176 176),Z3975⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z4075⟩,⟨(R u82 Z914 82),(R Z1983 u167 167),(R u127 (R u125 Z3163 125) 127),Z4165⟩,⟨Z1196,Z2211,Z3848,Z1196⟩⟩,⟨⟨(R u67 Z332 67),(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z4018⟩,⟨(R (R Z670 u69 69) u73 73),Z1778,Z2912,Z4107⟩,⟨(R u82 Z998 82),(R u48 Z2028 48),(R u63 Z3245 63),(R u82 Z998 82)⟩,⟨Z1225,Z2252,Z3911,Z1225⟩⟩,⟨⟨(R Z403 u80 80),Z1534,Z2678,(R Z4036 u91 91)⟩,⟨Z761,(R u98 Z1828 98),Z2995,Z4125⟩,⟨(R u18 Z1088 18),Z2076,Z3328,(R u18 Z1088 18)⟩,⟨(R u18 Z1297 18),Z2309,Z3930,(R u18 Z1297 18)⟩⟩,⟨⟨(R u67 Z543 67),Z1617,Z2755,Z4055⟩,⟨(R u48 Z790 48),(R u34 Z1918 34),Z3074,Z4149⟩,⟨(R Z1155 u151 151),(R u34 Z2137 34),Z3637,(R Z1155 u151 151)⟩,⟨Z1356,Z2364,Z3954,Z1356⟩⟩⟩,⟨⟨⟨Z184,Z1440,Z2488,Z3979⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),Z2863,Z4079⟩,⟨Z924,(R Z2006 u111 111),(R (R Z3198 u61 61) u190 190),Z924⟩,⟨Z1210,(R (R Z2222 u111 111) u123 123),Z3868,Z1210⟩⟩,⟨⟨Z336,Z1503,(R Z2620 u179 179),Z4023⟩,⟨Z702,(R u67 Z1790 67),(R (R Z2935 u61 61) u185 185),Z4111⟩,⟨(R u82 Z1009 82),Z2041,(R u63 Z3266 63),(R u82 Z1009 82)⟩,⟨Z1229,Z2259,Z3915,Z1229⟩⟩,⟨⟨(R u1 Z424 1),(R Z1551 u126 126),Z2690,(R Z4042 u91 91)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1850,(R u63 Z3019 63),Z4129⟩,⟨(R u82 Z1109 82),Z2091,Z3489,(R u82 Z1109 82)⟩,⟨(R u18 Z1306 18),Z2329,Z3936,(R u18 Z1306 18)⟩⟩,⟨⟨Z565,(R Z1628 u160 160),Z2776,(R Z4060 u117 117)⟩,⟨(R u48 Z796 48),(R u98 Z1938 98),Z3087,(R Z4153 u117 117)⟩,⟨Z1167,(R u98 Z2157 98),Z3661,Z1167⟩,⟨(R Z1367 u155 155),(R u63 (R u48 Z2385 48) 63),Z3958,(R Z1367 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1401,(R u63 Z2396 63),Z3965⟩,⟨Z600,(R (R Z1653 u80 80) u95 95),(R u63 Z2811 63),Z4065⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R Z3096 u188 188),(R Z4158 u117 117)⟩,⟨Z1182,(R Z2191 u171 171),Z3756,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1469 u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z4005⟩,⟨Z633,(R u98 Z1740 98),(R Z2884 u184 184),Z4095⟩,⟨(R u67 Z962 67),(R u48 Z2013 48),(R u63 Z3234 63),(R u67 Z962 67)⟩,⟨Z1215,(R u48 Z2230 48),(R Z3901 u91 91),Z1215⟩⟩,⟨⟨Z353,Z1513,(R (R Z2646 u119 119) u123 123),(R Z4029 u117 117)⟩,⟨Z716,(R u34 Z1802 34),(R u125 Z2956 125),Z4117⟩,⟨Z1046,Z2056,(R u63 Z3271 63),Z1046⟩,⟨Z1247,(R Z2274 u112 112),Z3922,Z1247⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 Z1566 63),Z2703,(R Z4047 u91 91)⟩,⟨Z782,Z1874,(R u63 Z3030 63),Z4142⟩,⟨(R u82 Z1120 82),(R (R Z2115 u73 73) u97 97),Z3521,(R u82 Z1120 82)⟩,⟨(R u82 Z1328 82),Z2339,Z3943,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1420,(R u63 Z2402 63),Z3970⟩,⟨Z611,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2820 63),Z4072⟩,⟨(R u82 Z909 82),Z1961,(R (R Z3120 u123 123) u128 128),Z4162⟩,⟨Z1190,Z2198,Z3800,Z1190⟩⟩,⟨⟨Z310,(R u125 Z1480 125),(R u98 (R u82 Z2577 82) 98),Z4013⟩,⟨Z654,Z1763,(R (R Z2907 u119 119) u128 128),Z4103⟩,⟨(R u18 Z983 18),Z2021,(R u63 Z3242 63),(R u18 Z983 18)⟩,⟨Z1222,(R u48 Z2241 48),Z3906,Z1222⟩⟩,⟨⟨Z395,Z1528,Z2670,(R Z4033 u126 126)⟩,⟨Z722,(R u34 Z1813 34),Z2989,Z4121⟩,⟨Z1076,Z2064,Z3317,Z1076⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),(R (R Z2299 u61 61) u173 173),Z3926,(R (R (R Z1282 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z519,(R u63 Z1572 63),(R (R Z2724 u61 61) u181 181),Z4051⟩,⟨(R u48 Z786 48),(R u34 Z1910 34),(R u63 Z3037 63),Z4146⟩,⟨(R Z1151 u151 151),(R u34 Z2131 34),Z3613,(R Z1151 u151 151)⟩,⟨Z1337,(R u48 Z2344 48),Z3949,Z1337⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1437,(R (R u48 Z2458 48) u176 176),(R Z3976 u117 117)⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),Z4076⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1984 u167 167),(R u127 (R u125 Z3166 125) 127),(R Z4166 u126 126)⟩,⟨Z1197,(R (R Z2217 u111 111) u123 123),Z3850,Z1197⟩⟩,⟨⟨(R u67 Z333 67),Z1500,Z2594,Z4019⟩,⟨Z671,Z1780,Z2922,Z4108⟩,⟨(R u82 Z1000 82),(R u48 Z2029 48),(R u63 Z3246 63),(R u82 Z1000 82)⟩,⟨Z1226,Z2253,Z3912,Z1226⟩⟩,⟨⟨(R Z404 u80 80),Z1538,Z2679,(R Z4038 u91 91)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1836 98),Z3007,Z4126⟩,⟨(R u18 Z1094 18),Z2086,Z3412,(R u18 Z1094 18)⟩,⟨(R u18 Z1299 18),(R u125 Z2319 125),Z3933,(R u18 Z1299 18)⟩⟩,⟨⟨Z545,Z1618,Z2761,Z4057⟩,⟨(R u48 Z792 48),(R u98 Z1932 98),Z3075,Z4150⟩,⟨Z1156,(R u98 Z2145 98),Z3639,Z1156⟩,⟨(R Z1363 u155 155),(R (R Z2376 u112 112) u126 126),Z3955,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1441 u91 91),Z2499,(R Z3980 u126 126)⟩,⟨Z622,(R u98 Z1735 98),Z2865,Z4081⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u190 190),Z935⟩,⟨Z1211,Z2223,Z3895,Z1211⟩⟩,⟨⟨(R u67 Z343 67),Z1504,Z2630,Z4024⟩,⟨Z703,(R u67 Z1791 67),(R u125 Z2943 125),Z4112⟩,⟨(R u82 Z1011 82),Z2043,(R u63 (R u48 Z3267 48) 63),(R u82 Z1011 82)⟩,⟨Z1230,Z2265,Z3916,Z1230⟩⟩,⟨⟨(R u1 Z426 1),(R u63 Z1557 63),Z2691,(R Z4043 u91 91)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1852,(R u63 Z3023 63),Z4130⟩,⟨(R u82 Z1113 82),Z2093,Z3491,(R u82 Z1113 82)⟩,⟨(R u82 Z1316 82),(R u48 Z2330 48),Z3937,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z588 u140 140),(R Z1629 u160 160),Z2795,Z4061⟩,⟨(R u48 Z797 48),(R u98 Z1942 98),Z3091,Z4154⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3697,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1394,(R u63 (R u48 Z2388 48) 63),Z3959,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1404,(R u63 Z2398 63),Z3966⟩,⟨Z601,(R (R Z1654 u95 95) u128 128),(R u63 Z2814 63),Z4067⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),Z3117,(R Z4159 u117 117)⟩,⟨Z1185,(R Z2193 u171 171),Z3773,Z1185⟩⟩,⟨⟨Z300,(R (R Z1470 u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),(R Z4007 u117 117)⟩,⟨Z634,(R u98 Z1742 98),Z2898,Z4097⟩,⟨(R u18 Z972 18),(R u48 Z2016 48),(R u63 Z3235 63),(R u18 Z972 18)⟩,⟨Z1216,Z2233,Z3902,Z1216⟩⟩,⟨⟨Z382,Z1515,Z2647,Z4030⟩,⟨(R Z718 u80 80),(R u34 Z1810 34),(R Z2962 u123 123),Z4118⟩,⟨Z1051,(R Z2058 u112 112),(R u63 (R u48 Z3272 48) 63),Z1051⟩,⟨Z1248,(R Z2275 u112 112),(R Z3923 u91 91),Z1248⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1568 63),Z2716,(R Z4048 u91 91)⟩,⟨Z783,Z1880,(R u63 Z3031 63),(R Z4143 u117 117)⟩,⟨Z1129,(R u34 Z2119 34),Z3553,Z1129⟩,⟨(R u82 Z1329 82),(R u48 Z2341 48),(R Z3944 u91 91),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1432,(R u48 Z2446 48),Z3971⟩,⟨(R Z612 u80 80),(R (R Z1658 u80 80) u128 128),(R u63 Z2821 63),Z4073⟩,⟨(R u82 Z910 82),(R Z1979 u167 167),(R (R Z3122 u123 123) u128 128),Z4163⟩,⟨Z1191,Z2200,Z3816,Z1191⟩⟩,⟨⟨Z320,(R u125 Z1482 125),(R u98 (R u82 Z2583 82) 98),(R Z4015 u126 126)⟩,⟨Z660,(R Z1770 u3 3),(R (R Z2909 u119 119) u128 128),Z4104⟩,⟨(R u18 Z985 18),(R u48 Z2025 48),(R u63 Z3243 63),(R u18 Z985 18)⟩,⟨Z1223,(R u48 Z2242 48),Z3907,Z1223⟩⟩,⟨⟨(R Z400 u80 80),Z1529,Z2671,(R Z4034 u91 91)⟩,⟨(R Z723 u80 80),(R u34 Z1815 34),Z2990,Z4122⟩,⟨(R u18 Z1077 18),Z2065,Z3318,(R u18 Z1077 18)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u91 91),(R (R Z2300 u61 61) u173 173),Z3928,(R (R (R Z1285 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z522,(R u63 Z1573 63),(R (R Z2726 u61 61) u181 181),Z4053⟩,⟨(R u48 Z787 48),(R u34 Z1916 34),Z3042,Z4147⟩,⟨(R Z1153 u151 151),(R u34 Z2132 34),Z3632,(R Z1153 u151 151)⟩,⟨Z1345,(R u48 Z2345 48),Z3950,Z1345⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1438,(R (R u48 Z2459 48) u176 176),Z3977⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1669 1) 34),Z2859,Z4077⟩,⟨Z917,Z1985,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R Z4167 u126 126)⟩,⟨Z1200,(R (R Z2219 u111 111) u123 123),Z3854,Z1200⟩⟩,⟨⟨Z334,Z1501,Z2600,Z4020⟩,⟨(R Z694 u142 142),(R u67 Z1781 67),(R (R Z2933 u61 61) u185 185),(R Z4109 u117 117)⟩,⟨(R u82 Z1007 82),(R u48 Z2031 48),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 Z1007 82)⟩,⟨Z1227,Z2257,(R Z3913 u117 117),Z1227⟩⟩,⟨⟨(R Z405 u80 80),Z1540,Z2680,(R Z4039 u91 91)⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1837 98),(R Z3012 u126 126),Z4127⟩,⟨(R u82 Z1103 82),Z2088,Z3417,(R u82 Z1103 82)⟩,⟨(R u18 Z1302 18),(R u125 Z2321 125),Z3934,(R u18 Z1302 18)⟩⟩,⟨⟨(R u67 Z547 67),Z1620,Z2762,Z4058⟩,⟨(R u48 Z793 48),(R u98 Z1936 98),Z3081,(R Z4151 u126 126)⟩,⟨Z1158,(R u98 Z2148 98),Z3641,Z1158⟩,⟨(R Z1364 u155 155),(R (R Z2378 u112 112) u126 126),(R Z3956 u117 117),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z1442 u91 91),Z2512,(R Z3983 u91 91)⟩,⟨Z628,(R u98 Z1736 98),Z2869,Z4083⟩,⟨(R Z940 u3 3),(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u190 190),(R Z940 u3 3)⟩,⟨Z1212,(R u48 Z2224 48),Z3896,Z1212⟩⟩,⟨⟨(R u67 Z344 67),Z1507,(R (R Z2641 u119 119) u123 123),Z4026⟩,⟨Z705,(R u67 Z1792 67),(R u125 Z2944 125),(R Z4113 u126 126)⟩,⟨Z1023,Z2044,(R u63 Z3268 63),Z1023⟩,⟨Z1231,Z2269,(R Z3917 u126 126),Z1231⟩⟩,⟨⟨(R Z484 u2 2),(R u63 Z1560 63),Z2696,(R Z4044 u91 91)⟩,⟨(R (R Z776 u95 95) u111 111),Z1860,(R u63 Z3024 63),Z4131⟩,⟨(R u82 Z1114 82),Z2096,Z3495,(R u82 Z1114 82)⟩,⟨(R u82 Z1322 82),(R u48 Z2331 48),Z3938,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z590 u140 140),(R Z1630 u160 160),(R (R Z2801 u117 117) u126 126),Z4062⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R Z3092 u188 188),Z4155⟩,⟨(R (R Z1179 u95 95) u119 119),Z2166,Z3703,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1395,(R u63 (R u48 Z2390 48) 63),(R Z3960 u126 126),Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1413,(R u63 Z2399 63),Z3967⟩,⟨Z605,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2815 63),Z4068⟩,⟨(R u82 Z906 82),Z1958,(R (R Z3118 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨Z1187,(R Z2195 u171 171),Z3794,Z1187⟩⟩,⟨⟨Z308,(R (R Z1471 u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z4009⟩,⟨Z647,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2904,Z4099⟩,⟨(R u18 Z974 18),(R u48 Z2019 48),(R u63 Z3236 63),(R u18 Z974 18)⟩,⟨Z1217,(R u48 Z2235 48),Z3903,Z1217⟩⟩,⟨⟨Z389,Z1516,Z2652,Z4031⟩,⟨(R Z720 u80 80),(R u34 Z1811 34),Z2965,(R Z4119 u117 117)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R Z2059 u112 112),(R u63 Z3273 63),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩,⟨Z1260,Z2276,Z3924,Z1260⟩⟩,⟨⟨Z512,(R u63 Z1569 63),(R (R Z2721 u61 61) u181 181),(R (R Z4049 u91 91) u126 126)⟩,⟨(R u48 Z784 48),(R (R (R Z1903 u69 69) u97 97) u117 117),(R u63 Z3035 63),(R Z4144 u117 117)⟩,⟨Z1133,(R u34 Z2125 34),Z3582,Z1133⟩,⟨(R u82 Z1331 82),(R u48 Z2342 48),Z3945,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1433,(R u48 Z2450 48),Z3974⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1663 1) 34),(R u63 Z2823 63),(R Z4074 u117 117)⟩,⟨(R u82 Z912 82),(R Z1982 u167 167),(R u127 (R u125 Z3162 125) 127),(R Z4164 u126 126)⟩,⟨Z1192,Z2205,Z3823,Z1192⟩⟩,⟨⟨(R u67 Z331 67),(R u125 Z1493 125),(R u98 (R u82 Z2586 82) 98),(R Z4017 u91 91)⟩,⟨(R (R Z669 u69 69) u73 73),Z1777,(R (R Z2910 u119 119) u128 128),Z4106⟩,⟨(R u18 Z986 18),(R u48 Z2026 48),(R u63 Z3244 63),(R u18 Z986 18)⟩,⟨Z1224,Z2247,Z3908,Z1224⟩⟩,⟨⟨(R Z401 u80 80),Z1532,Z2673,(R Z4035 u91 91)⟩,⟨Z724,(R u98 Z1826 98),Z2994,(R Z4123 u126 126)⟩,⟨(R u18 Z1087 18),Z2067,Z3327,(R u18 Z1087 18)⟩,⟨(R (R (R Z1287 u73 73) u81 81) u91 91),(R (R Z2302 u61 61) u173 173),Z3929,(R (R (R Z1287 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z531,Z1606,Z2753,Z4054⟩,⟨Z788,(R u34 Z1917 34),Z3071,Z4148⟩,⟨(R Z1154 u151 151),(R u34 Z2134 34),Z3633,(R Z1154 u151 151)⟩,⟨Z1350,Z2362,Z3951,Z1350⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1439,(R (R u48 Z2460 48) u176 176),Z3978⟩,⟨Z618,(R u34 Z1714 34),Z2862,(R Z4078 u126 126)⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),Z3194,Z922⟩,⟨Z1202,(R (R Z2221 u111 111) u123 123),Z3866,Z1202⟩⟩,⟨⟨Z335,Z1502,(R Z2615 u179 179),Z4022⟩,⟨(R Z695 u142 142),Z1789,(R (R Z2934 u61 61) u185 185),Z4110⟩,⟨(R u82 Z1008 82),Z2040,(R u63 Z3265 63),(R u82 Z1008 82)⟩,⟨Z1228,Z2258,Z3914,Z1228⟩⟩,⟨⟨(R u1 Z414 1),(R Z1548 u126 126),Z2682,(R Z4040 u91 91)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1839 98),(R Z3016 u126 126),(R Z4128 u117 117)⟩,⟨(R u82 Z1107 82),Z2089,Z3488,(R u82 Z1107 82)⟩,⟨(R u18 Z1303 18),(R u125 Z2322 125),(R Z3935 u117 117),(R u18 Z1303 18)⟩⟩,⟨⟨(R u67 Z556 67),Z1623,Z2773,Z4059⟩,⟨(R u48 Z795 48),(R u98 Z1937 98),Z3085,(R Z4152 u126 126)⟩,⟨Z1161,(R u98 Z2154 98),Z3644,Z1161⟩,⟨(R Z1366 u155 155),(R (R Z2379 u112 112) u126 126),Z3957,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨Z287,(R Z1444 u91 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3985⟩,⟨Z630,(R u98 Z1737 98),(R Z2880 u184 184),Z4091⟩,⟨(R u67 Z949 67),(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u190 190),(R u67 Z949 67)⟩,⟨Z1213,(R u48 Z2228 48),Z3897,Z1213⟩⟩,⟨⟨(R u67 Z345 67),Z1509,(R (R Z2642 u119 119) u123 123),Z4027⟩,⟨Z707,(R u34 Z1800 34),Z2946,Z4114⟩,⟨Z1032,Z2047,(R u63 Z3269 63),Z1032⟩,⟨Z1235,(R Z2270 u112 112),Z3918,Z1235⟩⟩,⟨⟨Z497,(R u63 Z1562 63),Z2697,(R (R Z4045 u91 91) u117 117)⟩,⟨Z780,Z1866,(R u63 Z3025 63),(R Z4132 u126 126)⟩,⟨(R u82 Z1115 82),Z2102,Z3496,(R u82 Z1115 82)⟩,⟨(R u82 Z1323 82),(R u48 Z2332 48),(R Z3939 u126 126),(R u82 Z1323 82)⟩⟩,⟨⟨Z593,(R Z1631 u160 160),(R (R Z2804 u117 117) u126 126),Z4063⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R Z3093 u188 188),Z4156⟩,⟨(R (R Z1180 u95 95) u119 119),Z2170,Z3704,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1399,(R u63 (R u48 Z2392 48) 63),Z3963,Z1399⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
