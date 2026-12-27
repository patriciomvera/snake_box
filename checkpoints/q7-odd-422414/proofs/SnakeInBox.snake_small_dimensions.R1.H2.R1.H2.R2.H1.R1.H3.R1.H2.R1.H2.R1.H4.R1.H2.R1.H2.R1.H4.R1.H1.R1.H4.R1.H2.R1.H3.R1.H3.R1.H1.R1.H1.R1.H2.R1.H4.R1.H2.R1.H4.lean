import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 12765570287955625001034) (lf 3506535)) (node (lf 43433863536647) (lf 12685058197) (lf 1908841) (lf 113259898847256)) (node (lf 32437539397651) (lf 56630151028807) (lf 16980549813) (lf 11677646894)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3244331) (lf 16108003440))) (node (node (lf 11208302727) (lf 1360112928808026126) (lf 51133398229021) (lf 3482023)) (node (lf 10035244958226898321416) (lf 11584825526706189451290) (lf 129758144512170) (lf 10469687324)) (node (lf 102815008776339) (lf 14564335817) (lf 139104664527069) (lf 835638)) (node (lf 56628003266567) (lf 14027448465) (lf 3309881) (lf 56628003266567))) (node (node (lf 1812062219) (lf 3288670225) (lf 139103053717661) (lf 3391869)) (node (lf 14161207443) (lf 8389107771) (lf 139104127393965) (lf 10604027934)) (node (lf 12684861595) (lf 120410282221707) (lf 3227907) (lf 16107044931)) (node (lf 15637815465) (lf 63228026183699) (lf 3293509) (lf 15637815465))) (node (node (lf 15944059559947) (lf 63225878454323) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 47832446984211) (lf 1056817) (lf 132506990739664) (lf 1335382)) (node (lf 10671562897) (lf 15906480331) (lf 3522845) (lf 15704342614)) (node (lf 102816082649227) (lf 14832803989) (lf 3424599) (lf 102816082649227)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 121510733439179) (lf 3342697)) (node (lf 113810124972175) (lf 3691307031) (lf 13282160193960214593576) (lf 15369175064)) (node (lf 50029859659795) (lf 98530627489893313900199942) (lf 2007273) (lf 11677777966)) (node (lf 1482921) (lf 113813011087502) (lf 3408175) (lf 15704342630))) (node (node (lf 13355835527) (lf 96768768688294) (lf 16980353243) (lf 3424627)) (node (lf 11879456909) (lf 1414162721943142426) (lf 68727060930667) (lf 128653330300956)) (node (lf 120409073901723) (lf 8560262142083443769480) (lf 139104597410012) (lf 16912449590)) (node (lf 96218610196615) (lf 132505178579089) (lf 3473723) (lf 96218610196615))) (node (node (lf 5033385995) (lf 132503030849709) (lf 6376087631) (lf 3383707)) (node (lf 15944596496403) (lf 8389107757) (lf 9298240007367613317292) (lf 131951999451166)) (node (lf 17044242358287) (lf 129207314768011) (lf 3350935) (lf 119860592590926)) (node (lf 32438747504683) (lf 14228807826) (lf 3342667) (lf 32438747504683))) (node (node (lf 918828892453707914) (lf 63225610002451) (lf 893029) (lf 9664512016)) (node (lf 86871620378770) (lf 680003) (lf 1085497268139327664) (lf 1335398)) (node (lf 1286297) (lf 15906611405) (lf 3473695) (lf 14630559834)) (node (lf 6862972516324592599178) (lf 12617996333166656897046) (lf 3359067) (lf 6862972516324592599178)))) (node (node (node (lf 1105927) (lf 1433647) (lf 990912328639266970) (lf 3506539)) (node (lf 113811198697611) (lf 450601) (lf 1080992018976014504) (lf 10201481240)) (node (lf 50031738707987) (lf 13826056326) (lf 16376463576) (lf 138550143057966)) (node (lf 1876149) (lf 62127843434513) (lf 3522863) (lf 131957099724906))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 139103053766861) (lf 3277173)) (node (lf 1812127763) (lf 103366643826842) (lf 139104396091627) (lf 10603487262)) (node (lf 8043492070650799079562) (lf 58829979639883) (lf 1056863) (lf 12483076154)) (node (lf 335911) (lf 16174948497) (lf 3375425) (lf 335911))) (node (node (lf 11476770955) (lf 132503030800529) (lf 6375989279) (lf 3506559)) (node (lf 17044108140563) (lf 139100906021045) (lf 13577380161132188991568) (lf 11678277678)) (node (lf 1288081172555022350) (lf 1679437) (lf 3547567) (lf 128656685744206)) (node (lf 58827831894059) (lf 7852433491) (lf 3490127) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 102266662445218) (lf 1941733) (lf 138548129792016)) (node (lf 1677910037) (lf 1745097) (lf 1666395641519816754) (lf 16107462768)) (node (lf 319523) (lf 44535523139655) (lf 3195173) (lf 131956025983066)) (node (lf 1417261) (lf 48934106603545) (lf 3539291) (lf 1417261)))) (node (node (node (lf 2617434119) (lf 25841409253391) (lf 1810525) (lf 3285391)) (node (lf 113811198828687) (lf 1405152774043533336) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 87421711769739) (lf 14027399367) (lf 14020102025498824900700) (lf 704566)) (node (lf 56628003282983) (lf 114912858316945) (lf 3424567) (lf 138554572243056))) (node (node (lf 84122371432583) (lf 7583703087) (lf 14832803997) (lf 3449251)) (node (lf 5570256915) (lf 1548349) (lf 139104127639725) (lf 102265185058846)) (node (lf 10478020865789331144716) (lf 99739700883462732043010058) (lf 1056881) (lf 12483182650)) (node (lf 860201) (lf 63228026200147) (lf 3547567) (lf 860201))) (node (node (lf 13624270987) (lf 1080961228892078224) (lf 1777873) (lf 86871082516496)) (node (lf 47830433718279) (lf 851282596235411612) (lf 132507057856721) (lf 12483584058)) (node (lf 10671546511) (lf 6241787981) (lf 3522833) (lf 14630469718)) (node (lf 90068884532266470469812234) (lf 14295916693) (lf 3293523) (lf 90068884532266470469812234))) (node (node (lf 43432789794827) (lf 499765) (lf 1612345848116297798) (lf 10939990040)) (node (lf 17044376608787) (lf 1876181) (lf 68727329415253) (lf 16912769148)) (node (lf 1368227) (lf 12322848423588720590862) (lf 3326245) (lf 1876070)) (node (lf 3288702989) (lf 1777865) (lf 3359079) (lf 3288702989))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 12765570287955625000986) (lf 3178857)) (node (lf 43433863667727) (lf 16443220149) (lf 62129454243913) (lf 10201251864)) (node (lf 50029725442059) (lf 56630687948871) (lf 16443416757) (lf 119858445107246)) (node (lf 1384611) (lf 936862535504150670) (lf 3309867) (lf 933989))) (node (node (lf 13355786375) (lf 97318524510375) (lf 68725718605853) (lf 3539313)) (node (lf 10035389073414974177288) (lf 1414163272303001642) (lf 129758144315562) (lf 119857237147676)) (node (lf 120407194820755) (lf 15638077641) (lf 139104664527037) (lf 15704342582)) (node (lf 56628540137479) (lf 132505178595473) (lf 3359035) (lf 56628540137479))) (node (node (lf 2885804043) (lf 7583703081) (lf 139103053652125) (lf 3416479)) (node (lf 12013756563) (lf 68723570860061) (lf 9298240007368016167116) (lf 15369224222)) (node (lf 14832345243) (lf 129207314800843) (lf 3260675) (lf 933955)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 3342661) (lf 15637749897))) (node (node (lf 24740957921293) (lf 63225475784723) (lf 15302680738) (lf 113259361976336)) (node (lf 30238650327047) (lf 175930450870320) (lf 132506990739632) (lf 14630469667)) (node (lf 1302681) (lf 13758980237) (lf 3359007) (lf 16107044950)) (node (lf 129205167055019) (lf 9003002018649834406036) (lf 3473751) (lf 129205167055019)))) (node (node (node (lf 1335435) (lf 15906349229) (lf 121510733373595) (lf 3359083)) (node (lf 113811198713999) (lf 30239992635415) (lf 16175145161) (lf 10201382936)) (node (lf 32437673615371) (lf 113812943986823) (lf 2007257) (lf 128654538260526)) (node (lf 1876137) (lf 1712209) (lf 3440943) (lf 16107044966))) (node (node (lf 11208417415) (lf 96768768688270) (lf 14832853149) (lf 3473779)) (node (lf 14027202705) (lf 103916399648939) (lf 68726792478797) (lf 131951865233436)) (node (lf 120409073868947) (lf 1663051) (lf 139104597409980) (lf 113262180548666)) (node (lf 95668787273890) (lf 16174948553) (lf 3506491) (lf 95668787273890))) (node (node (lf 5033517067) (lf 132503030849705) (lf 6376087583) (lf 3408255)) (node (lf 29139004497941) (lf 8389107741) (lf 1974385) (lf 10604134430)) (node (lf 52228882915343) (lf 981897982156300426) (lf 3449251) (lf 13825253454)) (node (lf 58827026571307) (lf 14631461010) (lf 3408207) (lf 58827026571307))) (node (node (lf 1171471) (lf 63225878437907) (lf 958565) (lf 128652524994576)) (node (lf 83573018345606) (lf 811075) (lf 64329148424243) (lf 15704342563)) (node (lf 1286289) (lf 15906480269) (lf 3490079) (lf 15369715802)) (node (lf 8633859947400709554314) (lf 12617996333166656798742) (lf 3391835) (lf 8633859947400709554314)))) (node (node (node (lf 1543626759) (lf 26941189349415) (lf 120960977617050) (lf 3178861)) (node (lf 96217938911367) (lf 450585) (lf 1925227) (lf 138548666662936)) (node (lf 50031738707979) (lf 1646665) (lf 2072701) (lf 12482723894)) (node (lf 1026919682631073954) (lf 12396716465226540220488) (lf 3211569) (lf 15704408170))) (node (node (lf 13745036271623) (lf 3288719405) (lf 121510733389981) (lf 3309941)) (node (lf 3422740499) (lf 103366643761306) (lf 132507057873101) (lf 10940039198)) (node (lf 8043618171440365453450) (lf 50033081278475) (lf 25636634718) (lf 12483084346)) (node (lf 7046766631) (lf 8855378520966094717072) (lf 3408193) (lf 7046766631))) (node (node (lf 13624254603) (lf 797232803100295312) (lf 14832836817) (lf 3539327)) (node (lf 47830433718291) (lf 139100906021037) (lf 13577380161132188991536) (lf 442403)) (node (lf 10551960965571011592206) (lf 5436448843) (lf 3383707) (lf 131955220676686)) (node (lf 58827026554891) (lf 14564368595) (lf 3539279) (lf 58827026554891))) (node (node (lf 43432789811215) (lf 98968060313746) (lf 2007269) (lf 85772107743256)) (node (lf 1677910025) (lf 1876169) (lf 1666395641519685682) (lf 933923)) (node (lf 352291) (lf 43435743043599) (lf 3227941) (lf 14630666330)) (node (lf 3288703019) (lf 48934106505241) (lf 3318163) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 68725718605909) (lf 3375473)) (node (lf 6420178585566483398790) (lf 1531963) (lf 1630361895557480490) (lf 10469425180)) (node (lf 102815008792731) (lf 14564270279) (lf 14020102025498824900668) (lf 14630469686)) (node (lf 56628540153895) (lf 14027448521) (lf 3473719) (lf 16912449650))) (node (node (lf 756688309946753158) (lf 62125695688721) (lf 16980353229) (lf 3187075)) (node (lf 10134659219) (lf 4094124085) (lf 139104396091597) (lf 113260301500446)) (node (lf 10478164998020038606868) (lf 120410416455883) (lf 3162371) (lf 138550948364346)) (node (lf 11879653543) (lf 63227623530515) (lf 3178821) (lf 11879653543))) (node (node (lf 11476885643) (lf 1466419) (lf 14765719760) (lf 9663963152)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 132507057856689) (lf 13825064995)) (node (lf 87421510402190) (lf 7315628109) (lf 3244315) (lf 827478)) (node (lf 102816082665643) (lf 14832836821) (lf 3342675) (lf 102816082665643))) (node (node (lf 43433863536651) (lf 958517) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 17044376608779) (lf 125358554317000) (lf 68727329415221) (lf 11677384750)) (node (lf 1400995) (lf 12322848423038629232654) (lf 3162407) (lf 15704342629)) (node (lf 7315267629) (lf 14564270233) (lf 3408231) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 12765570287955624935450) (lf 3211625)) (node (lf 96216999387271) (lf 3691405351) (lf 62129454243881) (lf 119856968712216)) (node (lf 50031738724379) (lf 47834057990151) (lf 139104664330421) (lf 11677769774)) (node (lf 1482915) (lf 114363102478478) (lf 3326251) (lf 1876082))) (node (node (lf 10134610055) (lf 97318524510351) (lf 14832853205) (lf 3359091)) (node (lf 10035389090457605734408) (lf 1414163272303001626) (lf 129207784521898) (lf 10469810204)) (node (lf 102815008776331) (lf 15638143177) (lf 139104664395965) (lf 16107044918)) (node (lf 88858040197222780681601030) (lf 16174948557) (lf 3391803) (lf 88858040197222780681601030))) (node (node (lf 5033287691) (lf 7583703057) (lf 9298154428528259072156) (lf 3539325)) (node (lf 14161240211) (lf 8389107765) (lf 8855504637150434525356) (lf 10604036126)) (node (lf 14832607389) (lf 120410416439435) (lf 3293443) (lf 16912449603)) (node (lf 1044931881915957384) (lf 102158438020455122562727954) (lf 3211591) (lf 1044931881915957384))) (node (node (lf 774704907479523466) (lf 32439284424723) (lf 827491) (lf 9664380944)) (node (lf 47832447049751) (lf 581699) (lf 132506990543024) (lf 14631067738)) (node (lf 1302673) (lf 14832771277) (lf 3408159) (lf 933974)) (node (lf 129204361715851) (lf 47834326425623) (lf 3490135) (lf 129204361715851)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 120410684874907) (lf 3391851)) (node (lf 96217938911371) (lf 1396146124410372118) (lf 16175145129) (lf 128653061865496)) (node (lf 50029859659787) (lf 13826064583) (lf 1908953) (lf 131953073193006)) (node (lf 1482925) (lf 44535523155985) (lf 3457327) (lf 933990))) (node (node (lf 13355901063) (lf 96768768655502) (lf 139103053766869) (lf 3506547)) (node (lf 7674638247921714299016) (lf 103916399583387) (lf 68726792478765) (lf 10469916700)) (node (lf 120409073868939) (lf 50033081294923) (lf 139104597278908) (lf 12482953274)) (node (lf 92370185240710) (lf 14027399313) (lf 3522875) (lf 92370185240710))) (node (node (lf 9597722763) (lf 132503030849681) (lf 6376054863) (lf 3441023)) (node (lf 810733705035423890) (lf 68723570810909) (lf 62129722695729) (lf 138549069316126)) (node (lf 1288081172555055126) (lf 1053955576194228362) (lf 3482023) (lf 15369617486)) (node (lf 58827831877675) (lf 1744981) (lf 3440975) (lf 58827831877675))) (node (node (lf 17043571204107) (lf 92484965266054652776169490) (lf 1876195) (lf 131951059927056)) (node (lf 86871620378758) (lf 11953940565911115726914) (lf 63228563054643) (lf 15704809578)) (node (lf 1253521) (lf 8707854109071898132620) (lf 3522847) (lf 14630568026)) (node (lf 8633913990596238000266) (lf 12617996332616565440534) (lf 3473755) (lf 8633913990596238000266)))) (node (node (node (lf 2617368583) (lf 26941189349391) (lf 120960977551514) (lf 3244397)) (node (lf 113810124955783) (lf 434201) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 85232590957988797898440714) (lf 7047028807) (lf 68727329366109) (lf 548918)) (node (lf 1368103) (lf 14027448525) (lf 3277107) (lf 138554169589866))) (node (node (lf 40133852274697) (lf 3288719401) (lf 139103053766813) (lf 3342709)) (node (lf 5570224147) (lf 846779546229620890) (lf 132507057873069) (lf 95668115193886)) (node (lf 33537051025421) (lf 58829174300683) (lf 8658067569) (lf 128655343566906)) (node (lf 401449) (lf 1728595) (lf 3473729) (lf 401449))) (node (node (lf 10403045515) (lf 1080961229026328720) (lf 1810649) (lf 83572547584016)) (node (lf 30238650343447) (lf 139100906021021) (lf 13577380161132188794928) (lf 1335350)) (node (lf 10671579287) (lf 6241755211) (lf 3293449) (lf 13825359950)) (node (lf 90067113590792198824411146) (lf 14832804051) (lf 3211601) (lf 90067113590792198824411146))) (node (node (lf 43433863553039) (lf 1482805) (lf 57731273482279) (lf 86871619387416)) (node (lf 972861642219094152) (lf 1745101) (lf 1666395090623021106) (lf 1335410)) (node (lf 417827) (lf 12322848423588720623686) (lf 3260709) (lf 138553095848026)) (node (lf 4094009387) (lf 1777877) (lf 3514795) (lf 4094009387)))) (node (node (node (lf 4765048839) (lf 1360113478899417102) (lf 51133398294557) (lf 3408241)) (node (lf 7600770206283894702214) (lf 33539064487979) (lf 130307900137643) (lf 102265050841116)) (node (lf 120407194837147) (lf 15638012103) (lf 14020102025498824769596) (lf 827446)) (node (lf 30239724199943) (lf 132505178595529) (lf 3506487) (lf 30239724199943))) (node (node (lf 900812294652502150) (lf 3288702993) (lf 14832738461) (lf 3219847)) (node (lf 10403111059) (lf 4094124077) (lf 139104396091565) (lf 10603905054)) (node (lf 10478164998020038606860) (lf 129206509478091) (lf 3187075) (lf 704579)) (node (lf 15637749927) (lf 63228026216531) (lf 3195205) (lf 15637749927))) (node (node (lf 13624369291) (lf 32439284441139) (lf 1859683) (lf 95667175669776)) (node (lf 30238650327059) (lf 499761) (lf 132507057660081) (lf 13825761358)) (node (lf 10671595673) (lf 14027432139) (lf 3375389) (lf 1876054)) (node (lf 129204361732267) (lf 16443449557) (lf 3359063) (lf 129204361732267))) (node (node (lf 25840603750407) (lf 12685058227) (lf 1612345848116068390) (lf 10200989720)) (node (lf 32437673631771) (lf 1630279) (lf 13724936101521842143284) (lf 11677491246)) (node (lf 1466531) (lf 114912858300559) (lf 3309863) (lf 15705350250)) (node (lf 7315365933) (lf 1777817) (lf 3424615) (lf 7315365933))))) (node (node (node (node (lf 1335431) (lf 11879686285) (lf 12765570287405265141786) (lf 3309929)) (node (lf 96217938927759) (lf 3691405335) (lf 13282128667113555558440) (lf 10201374744)) (node (lf 32437673615379) (lf 56630151012359) (lf 1135041811574325428) (lf 15369355310)) (node (lf 1417385) (lf 114363102445710) (lf 3359023) (lf 16913309820))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 14832853197) (lf 3391859)) (node (lf 11879456911) (lf 1414163272302936090) (lf 1941613) (lf 10469818396)) (node (lf 120407194820747) (lf 15638012041) (lf 139104127525053) (lf 933942)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 3440955) (lf 88859811084653856798556166))) (node (node (lf 2885902347) (lf 91882494582086001678942224) (lf 6376087639) (lf 3359103)) (node (lf 14161436819) (lf 4094009373) (lf 9298226494919463764140) (lf 128653464518686)) (node (lf 1302559) (lf 129206509461643) (lf 3326211) (lf 13825130574)) (node (lf 1400875) (lf 120410819158163) (lf 3244363) (lf 1400875))) (node (node (lf 918820095555379338) (lf 63225878470707) (lf 860261) (lf 119856431841296)) (node (lf 47832446984199) (lf 614467) (lf 132506722107568) (lf 835619)) (node (lf 10537345169) (lf 15906513101) (lf 3440927) (lf 16912449622)) (node (lf 129205167022219) (lf 12617996333166656897094) (lf 3539287) (lf 129205167022219)))) (node (node (node (lf 89070240874630) (lf 8707709976289488486540) (lf 120960977617098) (lf 3457387)) (node (lf 113810124955787) (lf 450613) (lf 15638012073) (lf 131951596797976)) (node (lf 50031738740763) (lf 13423403142) (lf 16443580633) (lf 11677876270)) (node (lf 1876141) (lf 44535523123217) (lf 3506479) (lf 16912449638))) (node (node (lf 13356032135) (lf 96218677297294) (lf 121510733455517) (lf 3178869)) (node (lf 1204243) (lf 103366643826858) (lf 110016824881924623227781164) (lf 138548935098396)) (node (lf 6862900449933387776138) (lf 58829174317131) (lf 139104060407996) (lf 119859250413626)) (node (lf 1384489) (lf 132505178546321) (lf 3350935) (lf 1384489))) (node (node (lf 10403029131) (lf 132503030833297) (lf 6376054815) (lf 3473791)) (node (lf 1237015) (lf 68723570745373) (lf 62129722499121) (lf 11677319203)) (node (lf 1288081172555055118) (lf 1053962173263995018) (lf 3514795) (lf 13825261646)) (node (lf 32438747488267) (lf 5973385299) (lf 3457359) (lf 32438747488267))) (node (node (lf 43431850270727) (lf 102816485367955) (lf 1908965) (lf 9664610320)) (node (lf 86871553228934) (lf 1679561) (lf 1666395641519816786) (lf 16107044899)) (node (lf 86871888822416) (lf 1695823) (lf 3178789) (lf 128657491050586)) (node (lf 8633913991695749628042) (lf 1777753) (lf 3490139) (lf 8633913991695749628042)))) (node (node (node (lf 4764852231) (lf 26941189316623) (lf 120410617757850) (lf 3342701)) (node (lf 113811198697607) (lf 335897) (lf 1630362445917470762) (lf 10469269532)) (node (lf 87421711769747) (lf 7047094345) (lf 68727329366077) (lf 13825065014)) (node (lf 30239724216359) (lf 132505178595533) (lf 3309875) (lf 16107061360))) (node (node (lf 9740205152083657170950) (lf 3288719377) (lf 16980353237) (lf 3252619)) (node (lf 3422773267) (lf 102816283967642) (lf 139104127639757) (lf 10603642910)) (node (lf 51129237069837) (lf 58829979607051) (lf 1056893) (lf 131953878499386)) (node (lf 7046832169) (lf 63227757764691) (lf 3522881) (lf 7046832169))) (node (node (lf 11476787339) (lf 1080961229026295952) (lf 1810641) (lf 85771570872336)) (node (lf 47830836387863) (lf 139100905906333) (lf 13577380161131920359472) (lf 12482723875)) (node (lf 10671579279) (lf 7315497035) (lf 3375377) (lf 138552290541646)) (node (lf 90068884478223274941366282) (lf 16443416787) (lf 3277139) (lf 90068884478223274941366282))) (node (node (lf 25840603750411) (lf 434227) (lf 57731273252903) (lf 10200834072)) (node (lf 1269787) (lf 1876173) (lf 2007157) (lf 16912449571)) (node (lf 811043) (lf 12322848423588720623630) (lf 3309861) (lf 835685)) (node (lf 7315234859) (lf 14564368537) (lf 3162467) (lf 7315234859)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 68725718605901) (lf 3457393)) (node (lf 7600842263877932630150) (lf 32439015923739) (lf 129758144512202) (lf 113260167282716)) (node (lf 120409073885339) (lf 13490512009) (lf 14020102025498287898684) (lf 1876022)) (node (lf 56628540203047) (lf 16174948559) (lf 3522871) (lf 56628540203047))) (node (node (lf 1006739467) (lf 7583703085) (lf 16980353181) (lf 3375485)) (node (lf 12013723795) (lf 4094124061) (lf 132507057627309) (lf 119857371365406)) (node (lf 10537361549) (lf 129207314784459) (lf 3195139) (lf 835651)) (node (lf 11879653513) (lf 63227757748243) (lf 3227973) (lf 11879653513))) (node (node (lf 13624500363) (lf 63225610018867) (lf 63229100089443) (lf 9664118800)) (node (lf 47830836371475) (lf 1056829) (lf 132506789224625) (lf 704547)) (node (lf 1302685) (lf 14832738507) (lf 3490077) (lf 835670)) (node (lf 129205167038635) (lf 16443482325) (lf 3408215) (lf 129205167038635))) (node (node (lf 43432789794823) (lf 16443154611) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 50029859676187) (lf 47834058006599) (lf 16980549845) (lf 113261375242286)) (node (lf 1859747) (lf 113813078204559) (lf 3162411) (lf 16107044965)) (node (lf 11879686315) (lf 1794139) (lf 3457383) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7612282390cb9 0xe123cfc32105f5 0x11e23d0c3890632 0x19242fc47a385fa) (w 0x158e32485628bf3 0x19242d847a58b62 0x1e963d282e28f4f 0xe123d4c10f0299)) (q (w 0x15442db43998732 0x1eae32485868b6f 0x14ca3d6c24509ad 0x15ac2a787af8ca2) (w 0x14ca3d9c1510f63 0x168a2a9c5530c8e 0x17cc2bb45a38c92 0x1ed617681810b82))) (q (q (w 0x11fc2ffc54d0bfd 0x161e3d385868f6f 0x1e7a3dcc343081d 0x1ef61c387bb86ba) (w 0x8ba2b6c5510ad9 0x67c10d47bf83c6 0x163431085688f83 0x1f1615f86aa8f87)) (q (w 0x53a3e3c2fd070d 0x1ef41c447c9821e 0x1f2e0e8821c8f7b 0x14aa3e6c3a1070d) (w 0x16c23e7c2010406 0x12c427047d18b46 0x1a7c1a186a88fa7 0x12c424f47d58d46)))) (q (q (q (w 0x1f6604c87468faf 0x173a3edc6e1001d 0x14dc36645cf8c42 0x1f7e1fe85108fbb) (w 0x16622e8c5f50ba1 0x190c2d9454b8a96 0x1f8617185998c82 0x17a23f1c4470d7d)) (q (w 0x153c2d545e98c92 0x1f9e32185a48fcb 0x1f942f747e98aca 0x1b96372800e8fcb) (w 0x3a3f5c5e90c7d 0xe6c17d46d98db2 0x193429947ed884e 0x10ec21b82fa8c9b))) (q (q (w 0x10c419d84148fdf 0x1fce2a6858c8fe3 0xbea3fac5b5043e 0x113c3b347f7872a) (w 0x113c3a347f98d9a 0x113435e47fb8d76 0x1c6a3fdc7fb08a2 0x14a23fec719088e)) (q (w 0x17823ffc47108e6 0x20062b385e18c72 0x19242ee480387d6 0x1b5636a800e8bbb) (w 0x14cc2c686210c9d 0x1642402c21f0b1b 0x17842e645918aa2 0x10c621882fa900f))))) (q (q (q (q (w 0x15aa404c6430c81 0x2640ad454f8a9e 0x202e04c822a8ad7 0x1b863ae86e10325) (w 0x14aa406c5bb05d9 0x64a407c47108e6 0x15e237cc7870df2 0x10522a4c1810a92)) (q (w 0x3042094579868a 0x204e094815a9023 0x2056092808d02b5 0xb8a40bc1e30945) (w 0xeac3f747f58fea 0x206e32185ea9033 0x2064364481d8bbe 0x15a240cc6c30d9a))) (q (q (w 0x207e1bc85698b9e 0x11f4410c5ff0bc5 0x1bfc40f81509047 0x113c380481f8d6a) (w 0x113c3ae48258d6a 0x200c0a848278d86 0x20a635a87011007 0x1af2415c6390b99)) (q (w 0x112c3ac47e38fc6 0x1db23f1c7e3089e 0x1e363c6882d877a 0x20be16082bf0d5d) (w 0x14cc17187a70c8d 0x1a9a3d3c2cb0c8f 0x1ce2418c733057e 0x1c42419c6ad057e)))) (q (q (q (w 0x3a41ac6990596 0x1b7400746d18da2 0x20de22f86c68dbb 0x1f0e10f87c302a1) (w 0x1ccc36280fd0d4d 0x19462fa86509073 0x20ee190832509cd 0x20f6100820b0945)) (q (w 0x18a2305c6490c15 0x169e2d386298c72 0x20fe1c4835d069d 0x19243124841870e) (w 0x105c1af834c8c4b 0x67c3b646498826 0x182c31f48438e36 0x11c42634845892a))) (q (q (w 0x21263e882a4908f 0xac415b820103d5 0x213631d853a9097 0x213e0c080010ade) (w 0x189a428c1cb03a6 0x161c17146278c86 0x14ec0004587843a 0xc64187453b8a7a)) (q (w 0xc00480ea8a7b 0x1876404861c90a7 0xe1a42ac85302b5 0x20440ad4857805a) (w 0x49c42a48118246 0xe2429e838490b3 0x8b40ff81ec8a7b 0x5ec117485b845e)))))) (q (q (q (q (q (w 0x216e42d885d82f2 0x6aa3e8c7d1054d 0x4a420941ab82f2 0x21861ce82fa90bf) (w 0x11fa2a8c5510b59 0x11b423145ad833e 0x174252486382fe 0xd0c1c4486580b6)) (q (w 0x15c02c84a490cf 0x21ae25884a090d3 0x14a22a6c54d0b69 0xbc11645b589ee) (w 0x21be0f1822a90db 0x14a22a6c54d0c3d 0x10b4218461f8962 0x13bc25385b48863))) (q (q (w 0x106427b852c90e3 0x21d6095841290e7 0x14a243bc6210c1d 0x8aa43cc52f0506) (w 0x8aa43dc2030412 0x14bc43ec201040a 0x6ec115487b90f6 0x6ec01581ac90ff)) (q (w 0x8ba440c22b045e 0xa92441c85b00b6 0x2174368488584ce 0x190c3064887801e) (w 0x22261eb83c88c1b 0x1312445c39d070d 0x117c3b2488d89ba 0x129c297488f8ebe)))) (q (q (q (w 0xa8a449c2b91123 0x120423c48958aa2 0x1fb621287ec912f 0x10a444cc39f08b5) (w 0x22761a184169137 0x212e15b817b1095 0x227e38682370cd9 0x227a450c2110472)) (q (w 0x12a428f489f8f3a 0x254015815a9147 0x229e25484d4914b 0xe1231cc6390bf9) (w 0x109c17d48a980aa 0x22b61ed82fa9157 0x103a457c0990709 0x63412c48b1884e))) (q (q (w 0x22d61fc82fa9167 0x22aa45bc31b05f5 0x61c12a48b9884a 0x21c424a425584ae) (w 0x14c4422851e84af 0x21c643b8498908b 0x8723fbc39b0fed 0x2641c448bb8fe6)) (q (w 0x22fe1cf8380917b 0x16ea33cc679001d 0x16ee1768001109a 0x213a019c0350066) (w 0x3a01ac25d04ca 0xeac17d41838306 0x213611884e884bb 0x1c0a1eec3dd0a51))))) (q (q (q (q (w 0x1a12460c701088e 0x19ea461c683088e 0x231e37d88c58526 0x14b2464c3430701) (w 0x1c432f48cb8852 0x104a467c6fb119b 0x532468c41706be 0x1592469c44f01ae)) (q (w 0x206c32548d58c86 0x2366299840111af 0xcb619683330b75 0xd3246dc20b0a51) (w 0x2376209840f00ba 0x13d2263c369098d 0x125214fc49b053e 0x23542f548df8952))) (q (q (w 0xfec1fb82fa8bd7 0xfee1fa88b487ef 0x101212ec3a504b9 0x131a45ac33101fe) (w 0x235627384e10412 0x100430786210bd9 0xa0c157460f8936 0x3f40a6462184fe)) (q (w 0x21fe43f822e91c3 0x14ca454c05d1151 0x12dc24f48e38c96 0x193c29948e5867a) (w 0x239e3d8814c8c9f 0x23a61f4880102a1 0x194629986510bc9 0x238a3d8c7b10f51)))) (q (q (q (w 0x190c32548eb8c86 0x170c17646418c82 0x190e047815a8b87 0x1792325c5990a3d) (w 0x190428f45e58bea 0x58c07546418a66 0x1cc072881e91db 0x58c1c5865d0d6a)) (q (w 0x207e37f845b02da 0x14cc15485510ca5 0x167e2dc859e91df 0x23c61c280290701) (w 0x23c2479c2c30549 0x58c35a48f5873e 0x23e604486b491ef 0x23ee1c088f1061d))) (q (q (w 0x116a47ec0e50299 0xbec47fc36906ce 0x240e32883e69203 0xbb247bc8f70cf5) (w 0x23ac2d245bf8b7e 0x23ea475c2a70b4b 0xcf447d49058656 0x242617d87f7120f)) (q (w 0x19ea458c33f1161 0xfbc1fe83eb01ae 0x17062e082ec9217 0x11e423f81b30911) (w 0x17be2fa85ee921b 0xa92487c12d082d 0x17c1a545a58b4a 0x17f2488c4a1093e))))))) (q (q (q (q (q (q (w 0x10dc29445fd9056 0x14cc46b84029057 0x244e3f7852891af 0x53a48ac30306e9) (w 0x11cc283491780e6 0x9ce0be82728a0f 0x7b20f4c17b03d1 0x5ec0f541ed82f6)) (q (w 0x6b60bc81ac83d7 0x7ba138c17d04e1 0x11c426241ef82f6 0x12462378490898b) (w 0x130a264c4710991 0x5fc23144c388e2 0x75e0b981d682ff 0x76219cc2e70671))) (q (q (w 0x119c24341d982e6 0x121e233848888c7 0x9b2244c46b09f9 0x5c40d2426d82ea) (w 0x12be23484ae834b 0xf0a1e2c2e90789 0x5cc0ea43c385d2 0x69e0b881a683ab)) (q (w 0x1182184c2e50611 0x11c4446446182ee 0x1ea622587a889fb 0x216242ec85d1101) (w 0x5cc4284859811e 0xcb6173832c90a3 0x242a3d3c5370f4d 0x20944144881889e)))) (q (q (q (w 0x15162a280009053 0x22a3c5470001 0x1504000453f8a7e 0x62a180008a83) (w 0x6022a1c56f0301 0x15cc0c0456f8ae2 0x15ce2ba81808ae3 0xbb20c0c5770301)) (q (w 0x194c29942ed8b7a 0x157e2fa855e8a67 0x15822acc5b90ab1 0x18ec2fb45618b72) (w 0x15de31d857a8aeb 0x14fa2bdc63b0afd 0x18f42b7453f8c7a 0xbb631e82ec8adf))) (q (q (w 0x15c22a0c6370a81 0x18dc2df45718c6e 0x630c80008aff 0x15522b9c6190ae5) (w 0x17cc2ec45558be6 0x15162f985448b73 0x16122dec5f30b81 0x16bc2a345858b5e)) (q (w 0x5e60bc800e8a8f 0x3a0c2c185001d 0x5f4007417b82f6 0x16be359800e82fb) (w 0x3a2dfc6e9001d 0x1bc400745c18dea 0x3e376800e8bb3 0x64a003c0070325))))) (q (q (q (q (w 0x340c9400b8016 0x11941758460801b 0x11861b384fc8327 0x11e227ec44f11f9) (w 0x14dc38845f39042 0x17de17e83808beb 0x101c1f6814906f5 0x193c40d85e10b9e)) (q (w 0x5e230cc8e30c9a 0xcc448a4637805e 0x18f640d85ca8c77 0x23ca329c7e70549) (w 0x1c0be46b3820a 0xda427246e98016 0x1bc611882e28ddb 0x212a37ac20105b5))) (q (q (w 0x23ea410c009018a 0x194c2b2488d8676 0x201e403837a8ca7 0x101a479c0ff09f9) (w 0x1641a748fd903a 0x211a485c3870702 0x245627084e70412 0x1c3446f88770c9d)) (q (w 0x82c26249198e16 0x1e7426a491b8a5a 0x152248ec38b0742 0x20d4171491f8592) (w 0x1012491c79d1243 0x108c082851f0fd6 0x108c45a47eb8586 0x192e32582e2916b)))) (q (q (q (w 0x1b422edc5470bb5 0x1b46005800d000e 0x234a492c0050265 0x12a4320492781fe) (w 0x20a2320c70b0e1a 0x227c323492981ae 0x24860b489209257 0x5940af88351255)) (q (w 0x1bc1838378925b 0xcb61e0832c80df 0x1ad41e0c1631189 0x238c40d840301fe) (w 0x231637d8701077a 0x1c0c21c86990832 0x1c3c38382fb084a 0x1c1c17d84251182))) (q (q (w 0x10042f786009183 0x24be198830308f2 0x147c498c4a709c9 0x238c3d388090462) (w 0xb2c3204933906a 0xc1878386926b 0x24e61a7893780b2 0x13ac201493b91f6)) (q (w 0x127a275c51d0d66 0xb5429646b3894e 0x24fe10184c8927b 0x24724a0c49f094a) (w 0x16c430d82e31126 0x224e1d0879d0aa6 0x18224a1c02702f1 0x12c448849458a8e)))))) (q (q (q (q (q (w 0x252643b85e2928f 0xc0c22f83e7092a 0x10524a5c3bd0662 0x4a420a494d8686) (w 0x254606b87b2929f 0x19ec2f080db07d9 0xc0c40f83bd0c9a 0x1bfc38486fb0e02)) (q (w 0x1c1c17d83f51182 0x14a24a9c70f0e06 0x255627f891b9236 0x1e744498921118d) (w 0x1c341d085530b62 0x23044a9889908b6 0x1e7638382fb07ea 0x103a449c4ff0a51))) (q (q (w 0xdd4490c3b50656 0x1ebc2f085d107da 0x207c33d80db0c9a 0x116c1c586ff0606) (w 0x1c0437d870907ea 0x254e1a18940903f 0x254c38584a91239 0x1c3428985530c36)) (q (w 0x219415681e8923b 0x13141a18415094a 0x13fc29685290416 0x207c44c891d0e22) (w 0x23043ce845b02fe 0x5fe38382fb07ea 0x13aa3cec2c10c8d 0x135a275c423020a)))) (q (q (q (w 0x209240fc2e30a9a 0x5fe0bf86fb0782 0xf0607f84230805 0x2362412c2830a5d) (w 0xd7c24f48c18662 0x1b4638386d091b3 0x1c2c198845f0929 0xbea48ec4a70962)) (q (w 0x185a220c4410886 0xf6c1ee44438a92 0xc7418c84e087bb 0x139419184e292af) (w 0xfac009837a92b3 0x12ec46e495b860a 0xd841a6495d8962 0x2586143826c92bf))) (q (q (w 0x258e259833f093d 0x25961ad83550929 0x9ca4b3c5490c11 0xadc4b4c2b304fa) (w 0xc8419287d292d7 0x105406283c892db 0x109c19f88b112df 0xc0c1f348b185ea)) (q (w 0x2086063882092e3 0x116c1d583a502fd 0x25d6195841492e7 0x3144bbc34d0829) (w 0x25e646e83c90012 0xbea3d6c3910f59 0x24fa217c433085e 0x10ce24f84a506d2))))) (q (q (q (q (w 0x24fe2b8858103ad 0x24ce34c89330e21 0x95a4bdc4bb0a51 0x104c20a83b50656) (w 0xefc06f83ec84af 0x25fe259849e92fb 0x1e7a4c0c48b05f5 0x13823cfc3db06ca)) (q (w 0x25bc20749838966 0x12e441e852e92df 0x261616082e2907b 0x75427d826109e1) (w 0x1b3c38285850a92 0x12e4169852e8b0b 0x1404168852c930f 0xacc06182729313))) (q (q (w 0xcac4b7498b855e 0xc0c0bf837505e2 0x1ebc2e887011162 0x263622d838b0e12) (w 0x13e4277498f8e06 0x7cc2c283b50b86 0x125c2078483090a 0xcd419784d509a2)) (q (w 0x186c314860d0656 0x154c32688e31232 0x1bf4382870908be 0x12a422d838b0e1e) (w 0x1c34388898f0e16 0x231a268c70312e6 0x133c28f458582c6 0x154c31f82cb0f4e)))) (q (q (q (w 0x1c1c12e8932899f 0xcac26783749267 0xc0c499870d0866 0x1a6420c87110e02) (w 0x1ebc2e888630856 0x1c0c26884250e12 0x150c2bd81d4899f 0xb3c19787b492e7)) (q (w 0x190448c83b7059a 0x1bec072893307da 0xc0c23c847f0366 0x1c4436786fd0e0a) (w 0xc4c21586990832 0x193431c87af0bca 0x1c24387870b08be 0x1344212842702fe))) (q (q (w 0x1c042c286b50e06 0x10a44c641b3899e 0x25ba166c7030366 0x116c17a82cf86ba) (w 0xcbe38181b30852 0xede326862909dd 0xcbc0bf82f112f1 0xdbc0d98429059a)) (q (w 0x117c44b41b38e06 0x8c438484e90606 0x57c34c892d0f4e 0x1c44385864d0c72) (w 0x3dc1da88d0859b 0x1ad406b814d07d2 0x1eec1b082cd065f 0x109c1fa83ef12de)))))))) (q (q (q (q (q (q (q (w 0x17942a783fd0cf6 0x1c1c1fd88b10f5e 0x1c3c0d987010e06 0x24ac42682e2859b) (w 0x143c15c832f02ca 0x1eec1b085290a5e 0x153c2f282cd12de 0x19ec2a987af0b62)) (q (w 0xfd41fe84270e02 0x1c0c0d983ef07f6 0x120423e41b38e0e 0xa0e1418506859b) (w 0x5fa197c1ff04a5 0x23da267c2f105ea 0x17941f680e501b6 0x1c2437d83030f5e))) (q (q (w 0x1c0438781b3077a 0x134612e87d28367 0x25c2196c3b90659 0x9744c143b9877a) (w 0x40c20e85ba8b0b 0x1b3e06a814c8c83 0x1bf61b48361081d 0x17da382c36505f5)) (q (w 0xb0c27545f78656 0xf9c2fb840089d7 0x25ba2eec5dd0bd2 0x10ce4a9843305ea) (w 0x17de1c0831b11f5 0x25ba3dac3d30f71 0x80c0f447bb8676 0x91c2b78592909b)))) (q (q (q (w 0xf7c1eb87b8848f 0x225e4aa82fa8b27 0xbea47bc2f50f75 0x10ca449c4311126) (w 0x20d432544338686 0xb401180f49233 0x97c278492b861e 0x15c1c2492d89f6)) (q (w 0x25561a384a51267 0x25fa3dac3db0f69 0x3940a84971867a 0x22b61af88ac92ff) (w 0xe02481c2fd1205 0xcf41cc4983863a 0x26361b084e08733 0x2452430c39710c1))) (q (q (w 0xbec1ce898f8916 0x241e17789069323 0x12c44b683dd05f5 0x25b607287a887bb) (w 0x9b24c9c98d1229 0x1794316426d8b2a 0x265e27b84f2932b 0xfa24ccc30b070d)) (q (w 0xef4481499b877a 0xef41f34903870e 0x1c043288880933b 0x133c3fb838705fa) (w 0x194638381b30dfe 0x220606b83bd11d1 0x1c02474c3ef0e02 0x23a4387495192a2))))) (q (q (q (q (w 0x19ec381865100d6 0x35c17e882891d3 0xfec19d87010702 0x20a635a83ef0e0e) (w 0x5a433d815f08b6 0x1ac38384cf0fee 0x5a435a88e90ca2 0x133c3fb845b02be)) (q (w 0x194638381b30dfe 0x267e200881d07d9 0x35c4cf83bd0e1d 0xe1c19582fd0e02) (w 0x1bfc26787f7070a 0x268633d87070366 0x268403589510d69 0x57c0b486b50cf6))) (q (q (w 0x194420c842b0e06 0x240c47488f88ca3 0x129c27283fd113e 0x20d4171851f0462) (w 0xef42ee85b10c7e 0x133c3fb83ef0e02 0x108c38381b30dfe 0x194434c87110e06)) (q (w 0x1f963f282a68bbb 0x1114177835f11f5 0x133c3fb85dd08b6 0x194438381b30dfe) (w 0x16dc0b289228bbb 0xe1403585331052 0xfec1fe833b0cf6 0x6cc37f84cf0fee)))) (q (q (q (w 0x177438686510e0e 0xc6c46489149053 0x133c3fb817f064a 0x109c3dd43258e0e) (w 0x1bfc2678829064a 0x24d2192c5dd0366 0x194434c88630866 0x133c3fb845b0832)) (q (w 0xc940d986ff0e0e 0x2462414c7110bba 0x138427384a70462 0x5fc41487110916) (w 0xc9422d8419084e 0x1bfc26787f70bba 0x1c3c32887070366 0xfec213896e82ff))) (q (q (w 0x17761fe88c6864b 0x1c3c20c88c50e05 0x177422d843f0d32 0x1bfc38384cf0fee) (w 0x14422eec17f0366 0x1a6627086518a42 0x116c3f788298916 0x116c3dd83fa906b)) (q (w 0x1fdc0bf85dd0852 0x6cc37f8707099e 0x6ce280851082ff 0x14a2267c5f502fd) (w 0xfec2878455096e 0x1eee29c870c8bbb 0x117c2f948c582fe 0x1c2438583030772)))))) (q (q (q (q (q (w 0x1c3c27084810bba 0xfbc1fd84bb0e02 0x1c0c38388350e0e 0x177646284cf0dfe) (w 0x184241ac4d90a51 0x2474385863b0ba2 0x1c24294861f0e02 0x10dc1c586ff09fe)) (q (w 0x1774387870704ba 0x177638184cf118a 0x18ee17d836909c1 0x12ec270850f0a51) (w 0xe5429c870d0e07 0x1c1c1fc83fb0fde 0x1c2e26785dd02fe 0x1fbc29c88290e19))) (q (q (w 0x5fc385845b0e0e 0xe7c3dd470b899e 0x17762ee817f0e16 0x1c0435a80731251) (w 0xadc06383c88d6b 0x57c16c81290826 0x1b44128865d0d6a 0x1c24102830303d6)) (q (w 0x143c29c870d09d2 0xd0429785290a02 0x22c44b7867b06c2 0xfec1fe83f50e02) (w 0x1c4421483ef0e0e 0x5fc2ee86ff0a6e 0xfec1fa82ce8683 0x14dc38884290682)))) (q (q (q (w 0xb3e2ee817f0e0e 0x1c1c1fc888d07f5 0xfea1a0c2cf0bba 0xb3c3838341072a) (w 0x116c21485f4859f 0x5fe16785dd02fe 0x224c1a0c4d90a21 0x9741d283ab09fe)) (q (w 0x177438384cf118a 0x100a0bfc17f059e 0x15ec0ec42cf820a 0x45c36a44cf8a86) (w 0x13a615f8646822f 0x45a2eec1e3056d 0x79c15b41178232 0x15362a688a68233))) (q (q (w 0x1476162827b0a39 0x17d611982350a85 0x1976084810d0a89 0x10e621e843905f5) (w 0x8d40c046b588b6 0x4a420b46d18466 0xacc13e82b68dff 0x3400586d48e0f)) (q (w 0xaca384c0070e3e 0x1374115470b83c6 0x8ba386c1e3102e 0x14b2388c87f035a) (w 0xf6c45547bb84fa 0x1054062840e902f 0x200e06b8802818b 0x16161fa858507f5))))) (q (q (q (q (w 0xf4e1ed83d30825 0x20fc455c099070d 0xc0c40383b8907f 0xef447e83b8900f) (w 0x101c40e83e6918b 0x49409086d4918f 0x12841b0834a91d3 0x1c7c38448f9894a)) (q (w 0xe1c1af88b68e13 0xb407548b7870a 0x240e0de81ac91fb 0x246615980c3055d) (w 0x53a48ec20509c9 0x1a52491c0ff0896 0x9fc13949298596 0x15c62b885c6926b))) (q (q (w 0xb8a2e3c5910439 0x9f416d49518fa2 0x5f24d0c20504fb 0xf54382417d817e) (w 0x213a382c417082a 0x7844b549a383ea 0x9142a68984934b 0x5ec0bc822e8a9b)) (q (w 0x26a615f82e2934f 0x127a4d5c19f043d 0x11fa426c4a5109a 0xc6438249ad85fa) (w 0x129218cc389070a 0x66442747058686 0x1f8445141998342 0x99c27947e18596)))) (q (q (q (w 0x26c62bd8542935f 0x13ca4d9c48108f5 0x164410d49b58c4e 0xbac232884e936f) (w 0x11c427087809373 0x149414149bb88de 0x149610584c88507 0x26f609180c102b5)) (q (w 0x26fe1e483d50829 0xc2c445490f921e 0x245418e83869117 0xa4c46149c1873a) (w 0xe4a4e1c7e302c6 0x14ba176c2ed0baa 0x270c3fe43938982 0xc1a3853c8983))) (q (q (w 0x1ff622f876e8bab 0xc3a4e1c31d061d 0x18c42749c58636 0x117c278406180c2) (w 0x271e24584e080c7 0x272625083610949 0x272e03a80830cb1 0x272c35d80710cc5)) (q (w 0x273618183788cc7 0x1eca2c6c58d0441 0x3941f449cf8106 0x1aec07e869e93a3) (w 0x3f435549d38e56 0x12824eac7370d92 0x14e43cc49d7896a 0x116c0a1844493b3))))))) (q (q (q (q (q (q (w 0x1e2c181837a8287 0x149415949db8ea6 0x14ca292c9c90942 0x27761608895912a) (w 0x7560ea85450b05 0x1e1400580070b81 0x277e27287248b83 0xdda4f0c38b0722)) (q (w 0x5e4114463d8c7a 0x5e6005800702f6 0x8ac11480551285 0x108c29787289287) (w 0x24644a149e38832 0x5e6006817893cb 0x16ba4f2c9e50565 0x3436180070016))) (q (q (w 0xd9c42349e78d86 0x105a1b3c4e309ce 0xb4c4c549e9818e 0x27b625c84a093d7) (w 0x21f415949ef83ba 0x97427349f183b6 0x27d6198837493e7 0x1c5a4fbc33106ed)) (q (w 0x117c39049f98606 0x27f61b484c493f7 0x12924ffc1e311f1 0xbc42224a0183c6) (w 0x27f4296444585de 0xeb417d49fd8a56 0xac11643a7874e 0x7744eb43ad804a)))) (q (q (q (w 0x93c12889e683bb 0x9dc05989609407 0x12c4412861e92c3 0x28163f7852e904b) (w 0x281e28082d10a55 0x20641fc848d0d31 0x132c28986c30fde 0x206627f85108d33)) (q (w 0x13fc504c25d08b5 0x123436185111417 0x12ec1fd4a0d8d32 0x14aa508c529141f) (w 0x20d422d4a138962 0x14040d9848b0fde 0x20d63618a0d13ce 0x149c2704a0d8a1a))) (q (q (w 0x1404507852a942b 0x283e361879f142a 0x20d4507869913cd 0x1b0c5084699941a) (w 0x1a6634c88350a16 0x1012361c5910bcd 0xebc17d48358662 0x283608f8412875f)) (q (w 0xe122fec5fd08f1 0x22c1c24a0f8686 0x1edc3274a118742 0xef44cf47b788be) (w 0xbc417a83b2933f 0x285e1ae8978942b 0x286611680570451 0x286e1cf83b10cc5))))) (q (q (q (q (w 0xef44cd899509e9 0x7040de822c932b 0x270617789c0837b 0x1e86177834f0f41) (w 0x5f250ec48d06cd 0x287e15882b303c2 0x1c5a510c05300d1 0x8242304a238106)) (q (w 0xa0e1ef828288c3 0x6b2263c471098d 0x14dc4c24a25805e 0x229e29a88a6930b) (w 0x271a374c00d0dd1 0x14d4451439d873a 0x274622789d09147 0xf024cdc4471335))) (q (q (w 0x114448b43c18896 0x22d622488b4922f 0xee2513c44b0f91 0x113c4be43b98892) (w 0x25fe227897e92fb 0x15324dcc1771371 0xf6c45b454d8a72 0x7560b981d4916f)) (q (w 0x256a50ec1871439 0xbbc446495b889a 0x231622488c4911b 0x1472463c447118d) (w 0x112c440451d8a6e 0x6660b881989103 0xc92401c44f1005 0x1134497432587ea)))) (q (q (q (w 0x18662288618925f 0x3a6074800501d9 0x22da076c4471339 0x244d2499d8f3e) (w 0x230622488c0934b 0x20fa403c44d100d 0x14dc3ce483f8132 0x277629b89dc8f3b)) (q (w 0x252a4cfc447133d 0x80c262494b889a 0x28ae22f847a9453 0xc62492c0031249) (w 0xbc4814a2d8686 0x1ac0ca822c945f 0x11bc23884e29463 0x1d5c181878e9467))) (q (q (w 0x28de3d0830e946b 0x17c0f44a39907e 0x118a51dc4a1093e 0x254445446392ce) (w 0x28fe04b8856947b 0x132625089c90991 0x126a520c00d134d 0x78c4f24a438662)) (q (w 0xf6193803c948b 0x2b2034c36b00d1 0x2f415843278116 0xdae1de84ee817b) (w 0x83a523c4290a5d 0x7d44b9406780ce 0x292e0b9804b1493 0xe22526c4810a21)))))) (q (q (q (q (q (w 0x4c2436c09710da 0x293e48c82b300ba 0x260e24883231305 0xac2528c4590bed) (w 0x1824f4c12b13d2 0x4f409d80c90196 0x32e16588a28193 0x4ee451861d114d)) (q (w 0x1efa30ec40b149d 0x8242504a4f90d2 0xcac20b4a538992 0x295e095894294ab) (w 0x23ea52cc3030d75 0x11542884a5b8686 0xb4415842838506 0x67c16587f494bb))) (q (q (w 0x2644347867d0476 0x1ac34985310d12 0x22432a80990cf6 0x1a0c22786750d16) (w 0xb2c122864a8477 0x59434786550952 0xd0c346823b1382 0x10ac33985310832)) (q (w 0x109c344842505f6 0x113c33a84290d26 0x12a4346423b8d06 0x129c27084a30d1e) (w 0x71c2d988090a3e 0xb2c11b858705c6 0xc7403580890caa 0x22bc1c083850cf6)))) (q (q (q (w 0x19cc29884190476 0x1a2421282fb0856 0x19d42148693084e 0x8ee4618683089e) (w 0x14c41658245103d 0x8ec3f688c28b67 0x1134341423b8d12 0x8ee11d864b8d02)) (q (w 0x1a24005800d0cf1 0x14b233dc689000e 0x1c00747f591b6 0x3e3be800d0016) (w 0x5ea40fc1db1231 0x1b72461c00d000e 0x1d34006800b000e 0x1d3c0cf87168dbb))) (q (q (w 0x43c07e86a291b7 0x19e0f780669383 0x7be07280d50d05 0x297e38981d10e45) (w 0xc01381ed0455 0x414087869494c3 0x299607f869c94c7 0x7bc33e80d70e31)) (q (w 0x1c8c4fb871694cf 0x3400385be93ef 0x17022dfc7790016 0x26dc29945c1801a) (w 0x29a61d184e6936f 0x268a29ac5350c9d 0x29ae10f821b0086 0x27b2367c0fd0d9d))))) (q (q (q (q (w 0x8e417149ed83be 0x996132828c94db 0x11ac0d8827b0301 0x29be04187c284f7) (w 0x16924d7c3bd135d 0x29c635e87fb01fa 0xddc18183310f11 0x67c3c44a7386f2)) (q (w 0x1f2e10f87cb0e46 0x8b23f2c7e50809 0x8c44c24a758352 0x29de45f831d09ce) (w 0x1af43f185630f91 0x29dc0af87590b62 0x158e1c2806b0856 0x26123e4c5370a3d))) (q (q (w 0xb0c3e486450b6e 0x255c25385630d42 0xc6c50484190462 0x22fc17d831d09ce) (w 0x1af22b1c75d04ba 0xb1448f464580e2 0x1f8c21987fa923f 0x29e610589e494ef)) (q (w 0x86c10f804303b1 0x253608f894c94f7 0x125a53ec06b070d 0x42c29d4a7f90ee) (w 0x21b612c886c9503 0xd0c44c84250ac5 0x1fec3f18a771162 0x144c43183fd0a66)))) (q (q (q (w 0x1c6429b82930d06 0x1d9413382a30aa2 0x71c16087190ec2 0x12a453f85348ac7) (w 0x29de0b486a08a6b 0x2a0e12582490dc1 0x3140b4805b025d 0x10643f1832b082a)) (q (w 0x12a445189dd0932 0x168c31f85a910ee 0x1cb40e382c10546 0xe7c1ce88fa950b) (w 0x125c3fd832b094e 0x1d8c44789dd0936 0x21dc1498683150a 0x1d9413382a30b52))) (q (q (w 0xb0438c81c70ac6 0xec427345638e5a 0x12cc19f84a2950b 0x1fec1a187e2867f) (w 0x2a2607e8a76950f 0xa4c3418a870b4a 0xb0429b8863094a 0x1d9413387610d7a)) (q (w 0x9143324a8b8e32 0xe842a68664951b 0x175c1e14a8f8716 0x13c427a857309f2) (w 0x189c0e68107021e 0x14dc47189dd0b4a 0x10944c845d78582 0xe7c44c888d1523))))))))) (q (q (q (q (q (q (q (q (w 0x16644d44a938eba 0x199435088a3048a 0x116c0b681690832 0xff45498763151e) (w 0x1a0c2eb87fb0fc6 0x117c148828f0526 0x144c36f875b0ebe 0x124c35e82c10a6e)) (q (w 0x2a2c38c876504ce 0x15aa2b1c72d0ac6 0x3dc0ad459981ee 0x71c118822a8baf) (w 0xa4c0b186829147 0x158c547c7191517 0x2a561ca888c8ac7 0x1a0a54bc195044d))) (q (q (w 0x2a6e38c8a998526 0x10c254ec0e30a75 0x9c481443192b2 0x2a7e3fb845a9207) (w 0x1442244c3d10911 0x2a343b14aa1891a 0xb8c1fe889902da 0xa942d185b114e2)) (q (w 0x1d9413386bd01fa 0x1992538c2bf0e32 0x1d1c48b8a8d82da 0x14e43b183fd1132) (w 0xa942d5854f14e2 0x5a435082bf01fa 0x1c643b282670d7a 0x99c3b24aa38e5a)))) (q (q (q (w 0x1b3a552c7190e5a 0x2a62329c0fd0ca6 0x2122367c7191546 0x6cc370484981fa) (w 0xff4124824b0916 0xb8c29c87630fde 0x14ea0d9c75d0462 0x53c06e80e3007e)) (q (w 0x1f8a01fc0fd11c2 0xfc2a14a998852 0x157c2a7813d03f2 0xa4414782a50b56) (w 0x1b7c3ad873d05c6 0xfe07e84190e32 0x10dc09ec48b13e5 0xfc29c87630fde))) (q (q (w 0x10fc35088490366 0xfe54c86bd0eba 0xfc15f843f0d41 0x1a8415f8652807f) (w 0x2a6401f8683087e 0x1c643968aa50d9e 0x58c35e85630ece 0x99c2d2403f9536)) (q (w 0x7e644287648367 0x2a322afc2390f39 0x1d9c3ce8a9b046e 0x158e01f872d0e02) (w 0x52e10f814b03f1 0x168c0a5819f0ebd 0xb044c285b10f56 0x22341fd8a928297))))) (q (q (q (q (w 0xec4534848b14b6 0x8e411b87630cca 0x1fec3f1814b0462 0x1cb43ae86bd0ac6) (w 0x1d9c01f87010e32 0x7e617e82cc8297 0x11ec23f8315090d 0x20ec1b482fa859b)) (q (w 0x2a3c0a5456389ca 0x168e0838a808297 0x37454e46538a86 0x1eae0e888948d9f) (w 0x1226278848909e9 0x15242ba86350326 0x1dc2a2483b8a86 0x72410d484980fa))) (q (q (w 0x27ce25884e4912b 0x1af2540c43f0a5d 0xf6c2b14a8f94ce 0x2a4e1cf84e68ac7) (w 0xafc5388a990b49 0x1d9413381690d42 0x29c635e8a890e32 0x86c42481c90301)) (q (w 0x5340a7828901ba 0x16a42d587f30a9e 0x14c416f82e1110a 0xa4c3418a8914e2) (w 0x1af43b28291051e 0x1cb436f875b0e7a 0x52c01f87010e32 0xc6201fc7191516)))) (q (q (q (w 0x52e252886900b6 0x128a0e4c48d0dc1 0x260216fc1ff0412 0xb8627284e7097e) (w 0xb8617083a9075d 0xea6128824f0dc1 0x8a21d7c45f09e9 0x12ba25fca1903da)) (q (w 0xd5c25744438886 0x260619583828b53 0x117c471860d0935 0x2a2630482cc94e3) (w 0x5a43414a998a92 0x2a760b686829537 0x1a82551c3f708b5 0x1cc4bf4a9b9536))) (q (q (w 0x2a9e0ed8366954b 0xada554c06d109d 0x45237ac2b10dea 0x8b208ac5410ab6) (w 0x1234392455b812e 0xba41f64aab8e12 0x8b40bf42e985ca 0x8c40358195042e)) (q (w 0x2abe17e8382955b 0x150a558c3030b59 0x1fc08a4ab3851e 0x25c1174ab580f2) (w 0x2ae603e865c956f 0x2aee32f82930ca9 0xe8c246825109cd 0x288e51186b684a3)))))) (q (q (q (q (q (w 0x2af653380db0ce9 0x230a55fc2390c8d 0x67c40248c38016 0x17063c285c0900b) (w 0x161e11b80750b0d 0x257e02f849d12bd 0x2b0635580ff0ee1 0x762561c53b0c25)) (q (w 0x169c4d74ac5808e 0x39438d4ac7910a 0x4242dd4ac98eb2 0xc00281308b77) (w 0x2b3608787129597 0x2afa567c2370cbd 0xcb42014abf8a72 0xc0c23f432d880a))) (q (q (w 0x1d44254875295a3 0x10d621a852e95a7 0x2c003800d0bb1 0x138c105836695ab) (w 0x444089854495af 0x2b6603583828223 0x4360868337080d 0x70456dc1ff1185)) (q (w 0x2b7e0cf8a2a95bb 0x2b8639b81d10f21 0x2b8e39d8a270d99 0x195a572c0750cc9) (w 0x1b92573c66101fa 0x1b96006800b000e 0x1e2a56ac78115a9 0x1dac3724ae98606)))) (q (q (q (w 0x1d5c04189228dcb 0x2b4c3ab4aeb8d5e 0x2bb61a1884c95a7 0x175251dc4b11475) (w 0x2b8c3ba45d590d2 0x1cec087877495c7 0x199c087866095df 0x2bc60a8814d00e2)) (q (w 0x1292579c3df0a0d 0x1ea43514af583ce 0x70c01e4af791c2 0x1a61068068807b) (w 0x2732106c17104f5 0x11244fa427b889a 0x1eb629c87ac939b 0x2f2086c44b0219))) (q (q (w 0x114453740bd817e 0x118e23384628897 0x29224b9c17312e5 0xbc409e49f582e6) (w 0x110e2348442827b 0xd2524c44714e5 0x63c170403582ea 0x114622889ce85c3)) (q (w 0x20d230ec61d0565 0x111c4ca48358892 0x158e5198562888f 0xcb2170c24f05c1) (w 0xbd44bb432d8892 0x112632483c907aa 0x1b12101c2031185 0x35c470497794b2))))) (q (q (q (q (w 0x273e08286ae932b 0x266c52cc3030ed9 0xe4413d4a6f87d6 0xba6174873c94e7) (w 0x1db257cc20b0991 0x9b257dc6a7020a 0x1cc401426d8002 0x19c43498757146a)) (q (w 0x25ca57ec7670d9a 0x8941c24aff8096 0xa92251c4a31603 0x2c161618b0381fa) (w 0x2c1e53189c10d7d 0x1a3a584c2390435 0x5dc27a4b0b82c2 0x17c4994b0d82ea))) (q (q (w 0xebe1de83ae9267 0x2c3e43582011475 0x10c651985270861 0x14f213fc27f0f75) (w 0x104202ac05d00aa 0x117c521405d8676 0x1f1e1d187c68f77 0x2c46363844f0ec1)) (q (w 0x26a2589c33b07f5 0x218c4264b158fa2 0x232a58bc0030686 0x232a58cc5930282) (w 0xd0c2528953055a 0x2c763fb88f09637 0x116a58fc099134d 0x113c2d74b218fde)))) (q (q (q (w 0x113c36245af8fb6 0x113c3644b238ebe 0x4b44874b258ec6 0x26fc20b490f8012) (w 0xee01d8328937f 0x25ba593c1270af1 0x94a594c2f506c2 0x11c42704b2b83c6)) (q (w 0x131c2724b2d88de 0x1cb422786b8965f 0x1adc22787188e5b 0x2cce22786ca9663) (w 0x1fec54a882707f5 0xd144874b3588b6 0x19942278658921f 0x2ce62a6872c966f))) (q (q (w 0x182c30d8245114d 0x1d9259dc45f11be 0xcac59d8b339666 0xe7c592838b081e) (w 0x2cd43fc83a1166e 0x2cee5918b110ff6 0x172409d89650671 0x9a415785470572)) (q (w 0x5cc0e3804b04b6 0x237c24b84f505ce 0x229c30d860b0c4a 0x16bc00882450952) (w 0x2ccc22f8b39121e 0x2c8c59d83b5078e 0xe2c1b783ff1622 0x1fdc1cf8b251662))))))) (q (q (q (q (q (q (w 0x2cd43fc83a1166e 0x10ca173c8270ff6 0x2cd41cf82e710c6 0xa4c33a42e78ff6) (w 0x22142d384f48b5f 0x2194365845d04ce 0xfc396812f089e 0x2c6a22ec0f71662)) (q (w 0xae40a0845d10c6 0x14b40628415076a 0x225c27f8a870f72 0xe5441387f705ce) (w 0x1fec59a839f0736 0x2af454742e78fc6 0x1a84227869488bb 0x26a227c2e70856))) (q (q (w 0x255425280a7044a 0x4f41a18a0f163a 0xbec3f684291322 0xb9c2138863084a) (w 0xe0204dc8270ff6 0x13c41958285135a 0x17e4305862511be 0x117c29885190c7e)) (q (w 0xb2c42245198952 0x144418e83810656 0x12a422f851909ee 0x2c9443184331622) (w 0x113c5998b230136 0x2cc421487f90fda 0x109417d84190ff6 0x209c173842707f6)))) (q (q (q (w 0x13c032409b8fc6 0xdfc4548854809f 0x4ea173c90b069e 0x5f40ad413b848a) (w 0x1c64226871686ff 0x1134149864a889b 0x113e04d8163089b 0x13840e081ff1655)) (q (w 0x264228cc4e50942 0x61c51245a7965a 0xac22e4c85b03da 0x15ac05f85c90506) (w 0xc742058711134e 0x26445588af0616 0x26c0b184c110b2 0x1f8439240bf889e))) (q (q (w 0xa4c39487230d36 0x5940af8531113e 0x26c0b1823b0832 0x10a421384250b4e) (w 0x15aa11dc44f0982 0x2fc187840b005a 0x26c11d88ab115e 0x27a205fc4c1089e)) (q (w 0x213418e817b0506 0x296c45788f5094a 0x2fc1a188c912a6 0x10a4213885910c6) (w 0x113c04d81630982 0x1c7c1498688817f 0x58c260896f1626 0x116c1fa844f0136))))) (q (q (q (q (w 0x8ee22b80bf817e 0xb8c14982cb0ce5 0x14c445386230b6e 0x14c612280bf0716) (w 0x26a2d3c1e10e21 0xd741a645f982be 0x4ee165813a8c47 0x56a312c78105f5)) (q (w 0x14c432a405980b2 0x192e149868e8a63 0x14c4346472d8e4a 0x26c0af85318526) (w 0x197c2a687128fc3 0x2fc1c587e10e46 0x1f8e14986928fc3 0x1cb43f087f98e52))) (q (q (w 0x113405f83a1073e 0xd3442980588fc3 0x2fc22b841506ba 0x166260809b0252) (w 0x16405f839f0e59 0xe84298434d8fc2 0x1f8402c80bf02be 0x16ca298c34d0136)) (q (w 0x14c432f869b149a 0x11640af83a10716 0x10541be89bd1112 0x16411d8413017e) (w 0x26c26087e10252 0x225a02cc7f9069a 0x2fc1ca839f0736 0x113426084290ffe)))) (q (q (q (w 0x16604d816300b2 0x19e211dc09502b5 0x218c4a9434d8526 0xe7c1ca80590982) (w 0x26c0b180bf089a 0x9641168b16889b 0x219c0c48185005e 0x164c465815705b2)) (q (w 0x2c9c3ff81290fee 0x17e40628415107a 0xe8426083430852 0x164226844f073e) (w 0x154c02cc09b017e 0x2fe4e787748137 0x61602c810f0805 0x19fa226c0730ce1))) (q (q (w 0x13060b4844f8526 0x6163d485eb0309 0x1f92298c0590f39 0xb0e02c81050586) (w 0x154e02c819f0b19 0x139424684b513cd 0xd94376458d89ce 0x20d216fc35f05be)) (q (w 0x1644ee43659036 0x16ce126822c8b27 0xa922f5c4b112b1 0x16432345f994c6) (w 0x1bb649486cc8c8f 0x1aea3cec5370ee9 0x4ea1e0c69f0782 0x67c32f469f8722)))))) (q (q (q (q (q (w 0x92c53a47e18cd2 0x1fee29b89d88ff3 0x1c920f0c1e102f5 0x1932413c78b033e) (w 0x16446b464d80b2 0x203c2588a04907b 0xcc431e8400908b 0x1640a6463d80b2)) (q (w 0x54602c8150829b 0x53a1f3c05907cd 0x1640a9414f80b2 0x101602c840482a7) (w 0x1002201c0590805 0x1641f5440180b2 0xfb602c83ec87d7 0x101a1f4c05907d1))) (q (q (w 0x1641bb440780b2 0xde602c837886ef 0xdea1bac05906e9 0x1643d9437b80b2) (w 0x1f0e02c87c28f67 0x23823d3c0590f4d 0x164299485580b2 0x216602c88e28a67)) (q (w 0x193a3d7c0590f5d 0x164477464f80b2 0x238602c88e691af 0x1faa275c05909d5) (w 0x16403747eb80b2 0x5fe02c817e80df 0x276a307c0590c1d 0x16416748e380b2)))) (q (q (q (w 0x1ede02c87b6859f 0x13a21dbc059076d 0x1644fb44e980b2 0x169602c85a491cf) (w 0x14d23f2c0590fc9 0x1643d5453580b2 0x157e02c855e8f57 0x26da477c05914e1)) (q (w 0x164402490f80b2 0x24a602c8aac900b 0x2afa475c05911d5 0x1640d9495580b2) (w 0x259602c8a6e8367 0x2bc24c8c05915ed 0x1644ca49a780b2 0xba602c82e8932b))) (q (q (w 0x20a202cc0590f61 0xd8449c47b18756 0x20a61cf84e511f6 0x19424d6c70307f5) (w 0x1f0a4dbc48b07f2 0x14dc3cd47c3833e 0xfec286898c939f 0x26dc22d498d873e)) (q (w 0x2c824dbc3f9138e 0x26dc3f789ad0f0a 0x14a24dbc9cf0f0a 0xeac3f784ff0682) (w 0x26dc3c2825d07ea 0x17941f549b7939e 0x299c22e86b6939f 0x276629b876688bb))))) (q (q (q (q (w 0x28d43c785f307cd 0x17dc5968b128be7 0x4fc02749db873e 0x13941b680a9040e) (w 0x4fe29b8728809f 0x1e3a4eec5370d25 0x208c1f349e98a6e 0x1e1e29b87869047)) (q (w 0x19c2161c4230585 0x27de29b875700ea 0x17f618185fd06f5 0x1e52526c5370ead) (w 0x20041f64a5b8a6e 0x29be18183ec9003 0x19c201dc3110075 0x7c19443118a6e))) (q (q (w 0x9c0d6401f8052 0x22e422d40278456 0x286404e822c8053 0x13644884a19835a) (w 0x206c2014a71874a 0x16142884a758aca 0x8a4481822a8b0b 0x1d241de83c09207)) (q (w 0x1d821e0c7470eae 0x2992524c3311492 0x1d7a532c14d0f52 0x1f0e35e87190f86) (w 0x542322c6450cc9 0xb2c3564a8780e6 0x15a41bc4a8f8f36 0x2afe07e814e955b)))) (q (q (q (w 0x11c00c81b11345 0x53c10f821d0162 0x9e42b6859102a2 0x247625e891c9347) (w 0x1e6a231c1b908c5 0x268c1714af18a5e 0x15b429949a38b6e 0x466092811895ef)) (q (w 0x235a588c1c711d5 0xb2c5364b1783a2 0xc8418d88c8963b 0xc8617e88408637) (w 0xe1a591c1e30e21 0x12d42924b2588ae 0xef441e45258942 0x20064008152907b))) (q (q (w 0x2c9e25885eb1409 0x24ba595c3bd080d 0x5b4336492f88be 0x249e49389170d1e) (w 0x2bf61fe83ef15f9 0xe1417e806b1005 0x17fc3d148bf917e 0x117c03585e30f7a)) (q (w 0x12043c788811336 0x2c4c3ca89930f3a 0x35c57e88bf067a 0x26dc0b5815f0d9a) (w 0x27744ec83f507de 0x1e1c1fd83a507fa 0x1e1c4c647bd8ff6 0xe941fc88fb0ff6)))))))) (q (q (q (q (q (q (q (w 0x22fe3fd878707f6 0x17cc22f849f0f29 0xef43c788630902 0x205c1b4879d09c2) (w 0x27641fc83ef136e 0x1fec3c383fb074a 0xef44114817917e 0x8bc20881950f3a)) (q (w 0x2404680510792 0x2a4032825302de 0xdb4240848d040e 0x26dc270804f09ca) (w 0x27641fa83fd07de 0x1fec3c383fb074a 0x252c192879c809f 0x13c25384b30f2a))) (q (q (w 0xfbc4db878f146a 0x22fc52687bd13b2 0x1fec3c383fb102e 0x14656184ae809f) (w 0x125424d81f70086 0x17442f2860d12b6 0x17f41df86010bf6 0x138424085f308f2)) (q (w 0x132c4db879508be 0x1d1437b835107de 0x28d43c7832b149a 0xfec1d2804f06c2) (w 0x22fc4ec87fb0f0e 0x1cec0b2851880cb 0x231407f80bf0fba 0x218c03288b10f3a)))) (q (q (q (w 0x13c19583610f1e 0x1ef435788bf149a 0xe944ec83ef136e 0x14dc3fd878707f6) (w 0x1962868992809f 0x2a60c48af30b09 0x12940538225065d 0xd461a18a0f040f)) (q (w 0x1f72103c2070709 0x29c4bf82530132 0x4fc270820900d6 0xcac20085f10ada) (w 0x1e741de8419040e 0x2a4c46a80a906a2 0x26dc3c3889910c6 0xdb63fd804f073e))) (q (q (w 0x39412981650fb9 0xbf4512899f045e 0xcac24e836d070e 0x2a41a8879d040e) (w 0x138446a8209027e 0x218c20c839f1526 0x26dc02787871132 0x35c4cf42078ff6)) (q (w 0x1f741c389dd05fa 0x26dc0b280a702da 0x22e43ce8419073e 0x22643c382070916) (w 0x5ba1b6c04f0ff6 0xbec1f086b51256 0x81c24588fb06be 0x1e1c44c839f13b2))))) (q (q (q (q (w 0x4fa208c7fb009e 0x10440b189dd01b6 0x1e7420c82fd133e 0x226447d88b90656) (w 0xe7c02789b70f0e 0x1fec4ec82070916 0x94c19789d68823 0xcbe3fd88630132)) (q (w 0x1f7428cc97f027d 0x10441c3806b065e 0x24dc1a7848d06da 0x10042f8856d06be) (w 0x10641cf88fb0656 0x22e43ce89b7077a 0x1e1c4ec82070916 0xcbe02787fb1132))) (q (q (w 0x58c4ee8293027d 0xdb603585190fba 0x270c20880230159 0x1394034836d070e) (w 0x10042f8856d065e 0x1e741958937077a 0x122c35a88b911f6 0xe7c44c8419040e)) (q (w 0x13c3fd89b70f0e 0xd7c1a5406993b2 0x27740b187dc840f 0x1cea197c0db01ca) (w 0x221409f434b8a6e 0x2fc16785f10aa2 0xef429b882f0d5e 0x2fe3fd89b70f3a)))) (q (q (q (w 0x8dc10e86c307d9 0x19c44fb813f01b6 0x1f740b1816513ba 0x27a4181853715d6) (w 0x27641de8069149a 0x179c2b687fb136e 0x71c09f832f07da 0xd2c4ff84a502fe)) (q (w 0x218c20c8207017e 0x1a452689e90606 0x1e741de804f08b6 0xb3e3fd89b713b2) (w 0xcac57a80bf0695 0x26dc3ce832f133e 0x1064167813f0ff6 0x116c4f4830310c6))) (q (q (w 0x27640348a4d009e 0x189c4cb8584817f 0xc0c1da83ed0bbe 0x122c0348a4d13d2) (w 0x1e1c45c813f065e 0x13c3fd89b708b6 0xa4c4ee42cf93b2 0x153c27e87dd02c6)) (q (w 0x105c07b82a90b56 0x218c25281c7059e 0x4fc1a5826713b2 0xaa63fd89b7017e) (w 0x6b40108a250651 0x59422587dc8043 0x27a40bf8253033e 0x127415442cf8462)))))) (q (q (q (q (q (w 0x84167822f0f7e 0x12d4054813f065e 0x22e424589c7027a 0x1a452689d9017e) (w 0x1fec027878708b6 0x6143df834a8553 0x299c1de82530042 0x1f743ce84b50152)) (q (w 0x5a424589c7027a 0x10e40af842b02d6 0x116c20c89d90552 0x1fec02789b70f0e) (w 0xef44978a5a8553 0x120424588b90f3a 0x1a452689d911aa 0x1e1c22d89e90832))) (q (q (w 0xb3e3fd804f136e 0x122c00f80a90075 0xca621c816b02d2 0x29c01d81630139) (w 0x122c09e801f0152 0xca405f88b910d2 0x116c43182cf0552 0x1a402787fb0f0e)) (q (w 0xfb4197813e803f 0x9ec01dc5cd0bc2 0x29344ec89e90606 0x7c035838b00d2) (w 0x174c2b6814e813b 0x3dc0ab83770fba 0x1e7420784130656 0x115c04e83b5077a)))) (q (q (q (w 0x29344ec87fb136e 0x1ac00f838b00d2 0x2a622b801e813b 0x189c4d784f70b09) (w 0x29c41de83ed0bbe 0x7c03487870f3a 0xcbc3fd89b710c6 0xfb205fc9d9027e)) (q (w 0x173c2f283751242 0x1612154c59b0b3a 0x92c26f88c30a06 0x5fc11681dd045e) (w 0xaa41468195033e 0x1a45268267017e 0x1e1c00f825d0716 0x26dc43189e9013a))) (q (q (w 0x2a409f832f0ff6 0x15a427e40bf93b2 0x104c19580f706ea 0x27dc13d41dd881e) (w 0x21bc2f1817f0b9e 0x24441de84dd07da 0xe2c0348a4d0f3a 0x27400f83a50762)) (q (w 0x1fec4db886313d2 0xd2c4ec813f065e 0x1c340bf42a9817e 0x9ec1ba89f70656) (w 0xe2c0348a4d13b2 0x1f72167c7fb0762 0xfb41da885f03ba 0xaa416785cd0bc2))))) (q (q (q (q (w 0x4fc19780bf0696 0x1a452689d913d2 0x2a404e801f0716 0x2a618189e8813b) (w 0x1a452689d9013a 0x2c0038a40813b 0x13d4133813e817f 0x1f744a783b50696)) (q (w 0x1cc19588b911ba 0x27341bc83750f3a 0x18042fd85d10c4e 0x27a4181845f08f2) (w 0x27644db87870902 0xe941c58069149a 0x7c1d883110756 0x4fe04e8a5b0ff6))) (q (q (w 0x22e446e83d70a21 0xeac1d28069009e 0x1fec00f878704ba 0x2732027c13f013a) (w 0x13c3ce83bd0076 0x29344ec87fb136e 0x296c00f838b00d2 0x29344ec80a9013a)) (q (w 0x2ab4543401f80d2 0x2c040f5403b80e6 0x13e0ff8933069e 0xe6c034c5390c49) (w 0x10dc21d804f073e 0x13fc034409d803e 0xe5411281bd0a22 0xe7c12a82590736)))) (q (q (q (w 0x7c0ff809d08b6 0xbe421b88968153 0x7c1cd839500d2 0xd3c47d413f873e) (w 0x139c49984bb0916 0x14e43cb41dd89ca 0x3941de88008553 0x1b243b889d50e4a)) (q (w 0x1d8c1de8770859f 0x644a242f98a72 0x179423f890d07da 0x18ac31683370bfe) (w 0x1e2c22f84ef0c1e 0x1d043bf87710f22 0xbe429c87630dde 0x2bc154851109ee))) (q (q (w 0x23ec4e1817b0626 0x242c1a782fd11e2 0x10ec20c81c71266 0x2a409f81dd08b6) (w 0xafc3f24019803e 0x14e43b886ab0e6e 0x1aac08287368153 0xcac29c80a90ee2)) (q (w 0x7c21f8419115e 0x1c9407281848153 0x14e43b886c90e6e 0x71c0f1803f0152) (w 0x36c1f640a98832 0xe040b182fd0d1e 0x1004479832b0d92 0x163c40d85e10a9e))))))) (q (q (q (q (q (q (w 0x67c10d85890b16 0x1dc4355878b0e4a 0x5fc45085390ec6 0x10fc15482f90152) (w 0x71c00f845b0832 0x58c34740a98032 0x23cc364813f8526 0x67c10d858f0a9e)) (q (w 0x61629c817f113e 0xb640c489830a21 0x1c943c5818503c6 0x1d8c00f87cf038e) (w 0x192a0c2c5390d56 0x6140eec72502d2 0x14a424e85390ee2 0x13fc00c84370a5a))) (q (q (w 0xe6c1ca8069003e 0x62443640a98152 0x218448382fa830b 0x1fbc30f4311873a) (w 0xe7418884ff0653 0x6400f80a90962 0xcbe1cf8b2c8033 0x8a200cc0a90032)) (q (w 0x122c49d4027804e 0x27cc27284e70976 0x1444290845a8153 0x116a1a5c01f09b6) (w 0x24dc435834f06be 0xd2c1ce88fb10c6 0x6400f839f0152 0x13402983848697)))) (q (q (q (w 0xa0c290820f00ce 0x242c3f7831d0a22 0x63c22d843f0876 0xd2c00c825513d6) (w 0x14e4167404d803e 0x1c4401f806b0132 0x1fbc17e830b13d6 0x10ec00c804d1216)) (q (w 0xd2c22d82a9087e 0x1282026c01f031e 0x13425c806790c6 0x2b52026c01f0032) (w 0xafc563420f8a72 0x262c3928737020a 0x123c288828309ee 0x1d8c3b886250d56))) (q (q (w 0x64026820f0a72 0xaa421f843b086e 0x1361a5845b003e 0x202c0bf889f1355) (w 0x16442b688f30d92 0x1c943c584010be2 0x14e43b187710d56 0xcac18e838700d6)) (q (w 0x96428889830922 0x1340c4818d0a02 0x106400c82a905f2 0xd2c00f845b087e) (w 0x83e09f8724809b 0xc2e1a582cf8a72 0x2caa1b6c2670e6d 0x246c25282a90656))))) (q (q (q (q (w 0x23cc2b2881b10c6 0x1c9418586c91582 0x10dc27f80190d56 0xe6c1ca8069003e) (w 0x14e43b88763009a 0xa4c39240198696 0x640b4868f0a72 0xb6200cc34b0a72)) (q (w 0x5040bd81e9030a 0x105406284a51636 0x17541a184b90a5a 0x1a444b889309fe) (w 0x116c54a87ff0736 0x64431801f0852 0x33606683e2809b 0x7c00c889b0099))) (q (q (w 0x5fa026c3f90033 0x1ffc1fd4141845e 0x7c00c833b0852 0x10a41fa896e830b) (w 0x6160c2801f0032 0x7a6026839f11f5 0x17dc185c39500d1 0x7a400c804d07ea)) (q (w 0xd2e2da84ee83d3 0x74c069801b00a1 0x3b4200835b0396 0x17bc24a849b1336) (w 0x18ac31688770bca 0xfd40344051877a 0x6400f833d07ba 0x16621adc1e9009a)))) (q (q (q (w 0xbf44e288c7005a 0x621d5c3ef1156 0xd2a208c1e9131a 0x1bbc289817f00a2) (w 0x1461de87910e82 0x1cdc27b82d50a55 0x15b431387a909de 0x35c4cd85e70bbe)) (q (w 0x1441d586c902de 0x1e4415483bd08be 0x1d8c3b8878b0d1e 0xd6c1fd83610822) (w 0x1341f7801f115a 0x14e40f4832b030a 0x14e44dd801907fa 0x1441cf830a80a3))) (q (q (w 0x66026801907ea 0x1dc2026c5390d55 0x14e436440518a72 0x7a629c868e830b) (w 0x3dc07f87f100a1 0x14e43b1430b803e 0x1441de82a88697 0x159c2f083e9152a)) (q (w 0x5ac026830b11a6 0x35c1fc83f500d2 0x5940c2816d03d2 0x26b41f7834b0032) (w 0xc2e00f87ff08b6 0xe1a1adc3a10031 0xeae2728957014e 0x104634282930e35)))))) (q (q (q (q (q (w 0x26dc34c8a67133e 0x5940b68419007e 0x29c1c2832b05fa 0x12c4485831d1526) (w 0x10a41d584bd0876 0xd6c185832f0fde 0xe1430e801f0032 0xc74549809d014e)) (q (w 0xeac25885271216 0x6419787ef02ca 0xc2c21f843b0852 0xaa204ec01f06b6) (w 0x159440d840305f2 0x10641a588d3014f 0x61407f81e900a2 0x134028816d02ca))) (q (q (w 0xc2c214843f013a 0x661ad8019003e 0x20d204ec31d1215 0x184c25742f98bde) (w 0xd6e28585288617 0xee21d5c42912f1 0xef43bc8401103a 0x1df43b584190662)) (q (w 0xfec3a687ff0eba 0xfbc00c801f0756 0x1c0a1d5c9b707ea 0x116400f83ab0876) (w 0x11bc28783288757 0x116400f83ab0fa6 0x1484270432987f2 0xee629c878a8757)))) (q (q (q (w 0x7dc00a80b703a9 0x104223849b053e 0x117c181894b08fe 0x173c3a0878b11c6) (w 0x189c2f188770bfe 0xfa42ef881b080e 0x6429c8331077a 0xd2c154821107de)) (q (w 0x1ac2eb41d58652 0x6141dc8807118a 0xaa40ea80cf01ae 0xff40f4834b07de) (w 0x200a0eac3310652 0x201c15441f78106 0x6140b2866d00ea 0xee4181853903ee))) (q (q (w 0xfbc19881d502fe 0xca41fe81e90696 0x10ec1b0835a83ab 0x7c1fa83f900d2) (w 0x1a421d896f0652 0x75402883f907ea 0x1d4a0eac01f0652 0xd6a0fbc0190a72)) (q (w 0x10ec29c8791096e 0x7c1fc83f500d2 0x1a619481f703aa 0x5b40eac29303d1) (w 0x1a422d8019142a 0xea0f4c5390e4a 0x58c0ea403b81ca 0xe9c336803b030a))))) (q (q (q (q (w 0xee41a5830303d2 0x1a422d838b0e4a 0x249a01dc5390f02 0xb3c0c28ac1014e) (w 0x14429c84190696 0xec21f804d0852 0xeac504403b803e 0x13627f850904ba)) (q (w 0x2c82028c48b0a21 0x29e238848b09b2 0x11c405386511411 0x206400f80690076) (w 0x7c034803b014e 0x61627f882a814f 0xec026c4730099 0x1a4288801f00d2))) (q (q (w 0x122c237891283ab 0xec05381d50a12 0x122c273403b803e 0x1d345058528814f) (w 0x7dc00c8069003e 0x282427f83410076 0x7dc00c874d08b6 0x75600f80690076)) (q (w 0x1a40ea87b10fdd 0x7dc00c801f0e9a 0x1c40a740198076 0x1ccc4028712803f) (w 0x1ac3d9403b8f96 0x1ce44cf872e80d3 0x7a63f482a683ab 0x11740ea89c11322)))) (q (q (q (w 0x24ac492856b0d32 0xe1c17e89c3005a 0x281c01f8b0f044a 0x21ac1f081c71186) (w 0xae448e834f05f6 0x24dc1af84190882 0x23ec294852b0656 0x122c246850909b6)) (q (w 0x7560548863165a 0x14420fbc0190f65 0xea14fc50103aa 0x193c29189190fe6) (w 0x5fc12985110306 0x26404780950112 0x23e118801900d6 0x13c04782e70709))) (q (q (w 0x5fc57b89a6811f 0x1c441398251056e 0xc004800b1152 0xfb20c1c385069e) (w 0x1a40c142a9877a 0x64047869908ba 0x2a402784bd165a 0x7543e984e10976)) (w 0x69853e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(12,129),(15,1288055334031802385),(16,8560262142083443523751),(19,96768768688296),(20,1026941126060933320),(25,16617053857904989653505839888341221385),(26,2028404386284037923462673126735878),(29,91282533294870901417173006),(30,128103306305670),(31,1523798),(38,139104664559832),(39,70730204164734479723012267),(40,134156593594569),(42,113809856487558),(44,576510784042164246),(46,8117553796213210980506),(48,16616688715103144019930474951534026758),(49,13651113095330943262770),(50,9298244509317235081419),(51,15839617194),(52,76473450403172303286952088),(55,12322888955985366491143),(77,3383424),(78,70730757612093237240627401),(83,132505111437488),(84,9335137988667957174448),(94,103366643605651),(95,8412526041763293757582),(98,120960977551507),(100,3166841946425577600608726120151796729356886022),(101,14020088508102268911645),(102,4949452702198146668784348896100498),(116,10604445847),(118,12618090910408166268998),(134,12765628834200420605963),(136,122407096840672632358789126),(138,1825580289944514897476308764278790),(139,716158662817660982),(140,1058448728715944075),(157,37783101309053563100700689),(158,132506453614768),(159,131952066560055),(160,93469629595694),(161,76170370389031857075880091),(165,71032804635591001771688075),(166,157232243359766),(167,157232243359758),(168,157232243326990),(169,1288046537603203086),(188,8412526042313250930856),(189,94018043199622),(190,98416425255046),(191,1425454),(192,14905419600110310195234),(193,180358987037562450758740758574130643780343496582619158),(194,16980476117),(201,194620672491619),(204,2089335797133173826439968242941962),(210,10846928735012546469894),(211,10847144907794660253702),(213,11678318759),(214,11275657350),(217,4722884429816101527578),(222,128104850071694),(228,1085495615381930070),(234,76473450470727397746016463),(235,10994736874783114616842),(236,10994736881380184383498),(238,16107413616),(240,842269349062525062),(244,1292566082363932698),(245,1053937981860438154),(246,1053944578930204810),(247,83566574952471),(251,2080555022),(252,1612416773058781222),(257,1067478468093370536),(259,995415378242396298),(262,222109200908327),(263,16107430000),(285,932332544376094855),(291,2271877479334687806636249575604240),(296,132505044066449),(298,131953275027600),(299,7505387898412236316570225952514146),(302,132506453704913),(306,11437247068317056942099),(310,1338782651207984607975840436797446),(312,12483723443),(313,12081062034),(317,12322888959833724805134),(318,1135011021960085660),(319,139102986346675),(321,15571067069),(335,76473450403172303286952117),(340,12618090910408099020822),(353,4612095886679368613917),(358,108816532138533191453835302),(367,1085496717645291693),(368,132505379643537),(372,22951780374),(374,277328795044833386145847509058),(380,15827788350986566361114),(388,12027664488512367419398),(389,14315231909132372639788),(392,8892393622247982137551),(396,8412701699742960402574),(397,1058466323519627465),(400,8634058125023820988487),(402,125359024185546),(403,62871780364736984255660168),(406,57491443542417847953778846112267059206),(407,16175112399),(412,12175256455500821782538),(415,1085496717511073962),(422,684627416971264055),(424,71032730817083462227730600),(429,139104060408025),(434,15385066493217537122330),(435,9298244509318241452204),(437,13651113095330339184727),(438,8855274888140710928435),(442,1504246261309063238),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(447,6604650535400697315462),(457,1139531665762648237),(460,1058459725644046478),(462,132506990534857),(467,125358554357905),(468,1085466478122246230),(470,96768768532615),(471,111829881547431942942285874),(475,576524531696156754),(480,856730677555827116400691798094),(481,12470404365078758055954),(482,12470512453668838203410),(489,120411087610010),(494,9335137998015148269772),(499,1540279456911474758),(500,1540279456911474710),(501,1540279456911376406),(502,1540278906820018198),(507,125358889861273),(509,15302598860),(512,1558296054712647754),(513,1558296054712647706),(514,1558296054712582170),(515,1558295504352788506),(520,14630977626),(535,1026942225773822109),(536,9335137990317962666160),(537,9298240006267967594703),(538,1139540462795194525),(540,125359158263965),(545,307042983687456028022492430370),(546,1135028616763613340),(548,8634062628074497917066),(550,9297807599670978142223),(551,102264782405687),(552,576504186167091222),(558,10604445719),(560,130307833077937),(561,3874275662226906251298),(579,1621357445551554600),(580,112443752373284640605503538),(584,131957033337000),(593,71335294263840300300902575),(599,13429788193594314162220),(607,8633913992795529773222),(608,102265117950007),(609,1135039063399416012),(610,1080994218401956012),(611,1135037413930541228),(612,9298240006267967209642),(615,2150183023526277184971203076702218),(616,9335137998015416795348),(628,70372703993885),(629,7708172398800220013494626989596701),(638,1288077325875011610),(643,138554908508340),(654,208915598639157),(658,76170997623352613229904026),(664,8389091376),(665,3539072),(666,563012083009732650),(669,14351864145614343323654),(670,113813010628742),(671,14499438098204019736582),(672,14647012050793696149510),(673,14315123789751604543522),(674,14942159955973048975366),(675,15089733908562725388294),(676,15089887040847405711394),(677,3449143),(678,4612194984014522048529),(679,3514655),(680,3547451),(681,4722830383870988599310),(682,3318025),(684,3547409),(685,932341891634348167),(687,68727060521007),(688,3547421),(689,1085489020795486384),(693,932341340804694166),(694,3547423),(695,14499591230488700059682),(696,12212194965348715659298),(697,14794739135668052885538),(698,3187043),(699,3186983),(700,990912328437547147),(701,3186987),(703,14647165200672710262850),(706,1099010816002031844),(707,4722722300228710776849),(710,72846451538343741617324062),(712,3547439),(713,68723436568618),(719,3547447),(721,117570471193471488694116358),(722,576493741612089370),(723,842269347116310662),(724,13429788193594314154028),(726,13208332681418425950255),(727,86871619592222),(729,1085463728604979342),(731,3547457),(732,3318099),(733,136128068440738034159215693611858126782470),(734,14942313105852063088706),(735,98967590600806),(736,98967590600818),(737,15052993570294320398402),(739,1950085030084952078),(740,70729503089362892556976266),(743,3481935),(744,3514703),(748,1080944184179867760),(749,12507189738243388162054),(750,1058448728716075162),(752,3449175),(754,3514711),(756,3383643),(757,1139543212648112304),(759,3514715),(762,14315123789751940145186),(763,119310971953354),(764,94906506713487256108621874),(767,3481959),(773,3383659),(774,3416427),(780,316940156329556390618482655263),(783,1139544862318485724),(784,134702725243050),(785,1053957225595887754),(787,3416435),(788,3449203),(795,109412615340170),(796,3449191),(797,72846340947973834312122568),(798,32342160285473544417697806),(800,136128400889713847613745612530154444308486),(801,932332544376094859),(802,711647911733485583),(803,8590426160),(804,8634062630277010899082),(805,131951596798007),(806,3440768),(807,3473536),(809,16616688732437931716369072554770653190),(814,122407096840658888262115334),(817,927828394320977935),(828,684627416971264024),(829,810742502202212376),(844,1139543208419901470),(847,37783101309053563033591825),(857,129207784521837),(858,1026939476256555165),(871,117570471175457090184601610),(872,14905419600110645796898),(874,80273610948662),(876,837749804301860922),(878,927840490828922958),(880,98967590600790),(882,981883686357368922),(884,1026919683100868776),(886,1134993977985441822),(888,175933739761724),(890,9298001285247925452954),(892,1135006073687965820),(894,130306826453197),(895,986403780672577695),(898,1058470171944542378),(899,102816485294234),(900,98967590600758),(901,1058449279075868826),(904,96218677100678),(918,16107372656),(966,119853613244499),(975,125359158403281),(976,8634058125027780444298),(977,1612398074985767010),(978,157788509012016),(979,8389001245),(981,4722848401019082522671),(982,1657386792259280913),(983,3506304),(985,70370824732686),(986,1058466323519676623),(987,4722884455657577693222),(988,1058466873409683663),(989,109412029908202684592807978),(991,1058448728514674830),(992,11142297321521979711530),(993,5829558463251605536782),(994,1080949679992578107),(995,1085481319381712967),(996,1711436585126035516),(998,113812742217870),(1000,1445688469694529562),(1001,1139543212648366288),(1002,7490080713748104462364),(1003,1139543212648317130),(1004,788217355561517134),(1005,80273610948694),(1007,16376463513),(1008,79167991635984),(1009,138548666662967),(1011,3416379),(1012,2580767),(1013,38690238400125353480118301),(1014,1026942225773895887),(1015,139103523545288),(1016,1139531116141191322),(1017,3481903),(1018,139104597278893),(1019,125358554357967),(1020,1085463728806281351),(1022,8634058074443668545626),(1023,16980418780),(1026,4722830383871055749134),(1028,3416445),(1030,14315123807345938333762),(1031,16980418748),(1032,990912325216264334),(1033,986391133402873998),(1034,842269348257251467),(1037,3416411),(1039,846779546028318867),(1040,1053958323832209555),(1042,1139543212648267957),(1043,131948911910951),(1044,8892384605701469175984),(1046,981847947531182163),(1047,138548934582331),(1048,102265051201597),(1049,102265051299901),(1050,12765628834750780792858),(1051,8633787858466026315806),(1052,837756402579324955),(1053,503638508409663170661393010583121042931746),(1054,4722884447410435317786),(1055,70730204160225930347012234),(1056,8634058125027579117706),(1057,119852807610407),(1058,1139543212648104124),(1059,1135037413930401964),(1060,122406174417886809864421391),(1061,8633918497494601515146),(1062,8670987639222433071242),(1063,2028404384168011861222355525255174),(1064,2170465435547780508135207559380998),(1065,10201784459),(1066,1288061931101593622),(1067,936862532081139847),(1068,3408000),(1069,8633913992245169733770),(1070,96218677174414),(1071,990912328639144095),(1072,1085492868750647503),(1073,227),(1074,129207784136843),(1075,1058466322848465038),(1076,129207784038539),(1077,1139543212648317098),(1079,1058448728581857422),(1080,1914089222441615402),(1081,139100838338653),(1082,990912328639144083),(1083,3481963),(1084,139104060407989),(1085,1139531663749259406),(1086,103915594293390),(1087,96218677321870),(1088,34759975017706601956188174),(1089,8633913992245169840270),(1090,11585073225236054728730),(1091,657603620183785518),(1092,16443400338),(1093,1085481323139809415),(1094,120410483581133),(1095,7181459542),(1096,139102986403949),(1097,9335115476168116633800),(1098,11142099159290017587238),(1099,76473413581748347780825288),(1100,132505916866767),(1101,1139543211574493391),(1102,1058466323049865370),(1103,131953073455153),(1104,131951059410991),(1105,96216797290539),(1106,932336942758183047),(1107,13577366650333239574576),(1108,114363102093451),(1109,936862535235526815),(1111,936862535503962271),(1112,15772377293),(1113,1080963428250878096),(1114,104576695564619044209549341),(1115,8412710712440176369806),(1116,125359158419656),(1117,1914056233065988110),(1118,932356186829086879),(1120,4722848418613416312911),(1124,1058466322915647686),(1125,139104597270716),(1126,648548036309671951),(1127,783705503623798799),(1128,120410617782426),(1129,1288077324264357913),(1130,76171219020335037466517712),(1131,576493191252230170),(1132,1062978719844114637),(1133,113254932537383),(1135,13356005721448725102666),(1136,70370824765462),(1138,1139539913509298381),(1139,100953939941839588544659470),(1140,842260551895662646),(1141,576493741612023834),(1142,87421309042822),(1143,4722884455657577725994),(1145,10551947485560401289245),(1146,132505044336775),(1147,120960977592525),(1148,8670987648019868237962),(1149,114363102478536),(1150,109411608748178),(1151,15906570445),(1152,1067478470509625544),(1153,128104917229738),(1154,114363102462027),(1156,1058471270986408136),(1157,8634058125577939419334),(1158,891425031278863905493223014470),(1159,576487143736950822),(1160,8707921672962785788108),(1162,9298244509318241714380),(1163,1288072926217846801),(1164,103366643761299),(1165,9335151511563212128460),(1167,15089999657227509891106),(1169,1288079523287638030),(1170,981886983818403975),(1172,3288653839),(1174,13651153627726985224245),(1176,132505111232621),(1178,16443138194),(1180,70730204164734479723225288),(1182,1139544860908806301),(1183,2150183021712667094620374800023562),(1184,9298240006267967471818),(1185,792729753094414482),(1187,76473450479738995181469900),(1188,2974039),(1190,8670960626971927077021),(1191,990912328102273183),(1192,4722636731286102032410),(1193,76171182131347190535807180),(1194,7583793199),(1195,132506990485703),(1196,132506990485680),(1197,103375480398456633684475911),(1198,76473450488742895968469198),(1199,130305953980587),(1200,168229171781655),(1201,1085496717980950733),(1202,103371200875429273300230166),(1203,13318999609771288756258),(1204,842271548018737298),(1205,102815746965650),(1206,10551947485560669921311),(1208,1085496717980852429),(1209,247605539200129040543652315146),(1210,120960977158219),(1211,927828390495969310),(1212,8634067138824843673804),(1213,1139544862318362829),(1214,12618090908207934595091),(1215,1288077325875011598),(1216,936862535235256395),(1218,175930249535536),(1219,1139539913106481325),(1220,139102986395829),(1221,103366643843242),(1223,9298244509316631068873),(1224,10552519480646496935958),(1225,9298244509318241714379),(1226,10551929455767118389273),(1228,936862535436583047),(1229,12618090910408166268950),(1230,1026942225639661710),(1232,1135011021960126620),(1233,8782600301256811027701615930105870),(1234,102816082509963),(1236,1441222253462552605),(1240,11031603344631304355874),(1241,1612416766616289318),(1242,1878064824006098994),(1244,29922832695026112912244742),(1246,986404327542382734),(1247,120410080493714),(1248,981870484633411611),(1250,14564253830),(1251,132506990543049),(1252,129207784546474),(1253,711647911263723535),(1254,12322906976431257542726),(1255,1932092624492609558),(1256,12617969311018801094687),(1257,7600896314770914394139),(1259,1085496717980573866),(1261,132505849766095),(1263,1062963873080803382),(1264,8707655880860848537617),(1265,8707709930654252056605),(1266,846779546095444138),(1267,810742502202261534),(1269,1139513522142945450),(1270,1139539913509134509),(1271,1139539913509036205),(1272,842269349196808334),(1273,1139543212648169648),(1274,247606446115881703097323814922),(1276,927798153926205494),(1277,63229100056630),(1278,9335151511563211866284),(1279,71032730812578761746538634),(1280,1058470170803527855),(1281,8892141388778314014750),(1282,1139540463399272636),(1283,139104060137653),(1284,1085492869287575764),(1285,9335156015712192659672),(1286,990912328639144093),(1287,1058466322915647630),(1288,113813010899089),(1289,1139544862318485692),(1291,70730278001253119577145547),(1292,62266173752289652630487174),(1293,1085482419764977679),(1294,1135039612953428137),(1295,6936818041062713122950),(1296,918845935957803149),(1297,927828388281180175),(1299,1288079525166702606),(1300,1080994218401956011),(1301,13208386729564038815782),(1302,8670996655768945770638),(1303,15637995687),(1304,96768767614991),(1305,16175112368),(1306,1135020364117237831),(1307,70730204160226477888061574),(1308,579421832480467229814060826758),(1309,76473450479738993033724076),(1310,1085481323139948679),(1311,936862533691826311),(1313,13355924648408021327914),(1314,1058449279075877039),(1315,139104060399804),(1316,100953939423919584016162830),(1317,247610677466957843638193053736),(1319,8670987630975357599883),(1320,14564319434),(1321,9298240006267967250602),(1322,120410617364555),(1323,8080516174183870578843),(1324,981834202629136455),(1326,1139513522210095258),(1327,1053944571010342955),(1328,70729023428980979902242951),(1329,711654509138894875),(1330,10552375365460568563734),(1331,10200801303),(1332,1085495067438088337),(1333,3367548648892260790728930442054176270729756678),(1334,1441222257086529583),(1335,12618036865013211848726),(1337,100949475365900790123339790),(1338,1292583676697788442),(1339,10268360732),(1340,8744598960837414461610),(1341,747805852612901954708832616486),(1342,114363102445583),(1343,1914089222441812010),(1344,139104060145821),(1345,1085466478122491990),(1346,132506721845393),(1347,1288072926217814033),(1348,123323641973908741550309414),(1349,10671013943),(1350,10268360720),(1351,138548935016509),(1352,623994626214566608678778691788),(1353,132506722099376),(1354,14698537165),(1355,792729753094307879),(1356,59485224696296469153607600217912557602),(1357,5771591704),(1358,9731489816),(1359,1026941675816779983),(1360,134156593594537),(1361,1026941675279843481),(1362,10551929466763845296145),(1363,623994626214584604382704558251),(1364,136123913954134861145157989255191977910278),(1365,1049437680767467574),(1367,936862535503691847),(1368,108202661326189092844003375),(1369,14315123791400871985186),(1370,14955417426364607916704153666395979791),(1371,932341341542989959),(1372,1002758937318736161087940681743),(1373,10201726992),(1374,711652309847171095),(1375,1288061931101593614),(1376,8855419025868774957083),(1378,10994736881380184383515),(1380,119852807479319),(1381,981871590655615111),(1382,837719562094108699),(1383,79168461479983),(1384,13208332681419566997542),(1385,9298240005716868702286),(1386,1080962878159519856),(1387,9298244509318241558704),(1388,936862535504150543),(1389,1026919682966642856),(1390,1049464069583937707),(1391,108203104088588605979025455),(1392,8855491099955487432747),(1393,86447494243346119557873678),(1394,648565630643331087),(1395,6862891436128740794384),(1396,1080925489059192903),(1398,71032730817082911062605962),(1399,9298140900131283918875),(1400,1062970470955974770),(1403,2351232),(1404,76171182140359338062487722),(1405,981870487519322139),(1407,247610677356250354299502420008),(1409,11584825526706189361181),(1410,11585118260681968443421),(1411,981871590654828571),(1412,1360149213027319846),(1413,1080951331475030040),(1414,203417369329699),(1415,76473450479738993235148974),(1416,770185909051547674),(1418,38687840102695747849527322),(1419,4722848400468722704410),(1420,76473229046745369064743067),(1422,11806492736653476880413),(1423,7637740263871517638790),(1425,1058448728514478214),(1426,121509928026254),(1427,9335137998015148032176),(1428,130306893635789),(1429,12765664862997775466522),(1430,16175112400),(1431,76171219020328988810018988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8437280e50551 0xea047c5c10e12 0x92c291817f1316 0x17843f9808f1542) (w 0x8c4035864d0c9e 0xbf4054804f097a 0xea047c4bb1216 0x60c3f980e5119e)) (q (w 0xadc0bf803f0c9e 0x22a4388827304a2 0xd3c00180090016 0x6434c808f070a) (w 0x13c25e8231165a 0x1a40b180a90976 0x7543e984e1053e 0xee03581f68017))) (q (q (w 0x26a005c89b0015 0x299439740698032 0xe7c005408f9322 0x127c1ae89108153) (w 0xb7c100852e8307 0x14a20eac4bd10d6 0xef43a4842912ba 0x13dc1da8747053f)) (q (w 0x18a413384f109ea 0x6405487170c9a 0x1d541da829e859f 0xa7e27b80a90e8e) (w 0x3dc09484fd0d75 0x1934314842904ae 0x1ebc2a788590c1a 0xb3c39587170032)))) (q (q (q (w 0x95e05487470eaa 0xb7e1698aa10db9 0xb7a173c52d1312 0x20f407b82b114ba) (w 0x95c3a482e70832 0x13dc14f84f504b6 0x1cac00c864d0c52 0x2a43a38755059e)) (q (w 0xef412b8748853f 0x643a3829f076e 0x1d5422f80a90eaa 0x81a12bc0a90e9e) (w 0x17c30f829f8852 0x1d4443584b1093e 0x1342167c0a904ae 0x14bc10086dd091a))) (q (q (w 0xb3c28084ff053e 0x1d34435849f00be 0x2a412b87510962 0x1b3c0a6425790c6) (w 0x6442c429f80ee 0xb7e00c87ae859f 0xeda173c5e507d9 0x179416f43298032)) (q (w 0xd2e52483768683 0x16ea1d5c9b510b1 0x107c20d8407021a 0x230418282ff1036) (w 0x436198861910b2 0xc162358465076d 0xee60b981770935 0x186418282e50219))))) (q (q (q (q (w 0x216430683b9077a 0x64323410d8662 0xee62e7864e860b 0xe8c27243e186ee) (w 0x107e12286468837 0x110635e8645029d 0xb7a223c8710c9d 0x1a0a225c14d0a9e)) (q (w 0x21dc327448f82ce 0x237c57f8496893f 0x82c1048a4489a3 0x13be2ff864e89b3) (w 0x2a7228cca8b0c89 0x1c6428c85218526 0x3ec36745198e02 0x6411c88048acf))) (q (q (w 0x146628c87010e32 0x1d7a2b4c0191009 0xa4c24745198a32 0x123e38c87a70d42) (w 0x13222c4c0c704e5 0x814013458b90c6 0x6340c3898b0b1f 0x146426581e30b16)) (q (w 0x223c4d9458b807e 0x29da2ccc5110ebe 0x166427b851b0596 0x1d84254864d0c72) (w 0xa4c34180190b16 0x1d9c034863f0e32 0x1c64149868307fa 0xb1c55489228b17)))) (q (q (q (w 0x191c07180dd0ada 0x3fc12288e10a66 0x58c0b686bd0cca 0x166639e86df0eb6) (w 0xcb401b81350149 0x10642aa806f0906 0xae429781810ebe 0x135432384a703fa)) (q (w 0x173c1c887ad048a 0xde42c881b0c9e 0x1d6426a84291121 0x1b7c3ad80370722) (w 0x13fc3fb4037848a 0x1d62037c45b0a5a 0x1d1c03784290b32 0x91417182b9006e))) (q (q (w 0x1d74350816d0cca 0x155c2d8828f0522 0x1a42c583fd0c36 0x1c6414986830eca) (w 0xa4c34181690032 0x13b420340378e32 0x1a0a052c3311486 0xb8c1498245151a)) (q (w 0x642d887190572 0x27f40f88572826b 0x13c424484f70c62 0x14044fe432d8a26) (w 0x148438c4555831a 0xa4c1658a9a8a43 0x1484332824505c6 0x16c400c87190ece)))))) (q (q (q (q (q (w 0x1d94447832c8a43 0x1d6c148828f050a 0xdc26587190dbe 0x6432686290926) (w 0x6404d8521026a 0xcb615c8304826b 0x8a411889891316 0xdc0ca803f03c6)) (q (w 0x148628c81350ec2 0x8a4265886314a5 0x4d43b0819503c6 0x8a601f8519006e) (w 0x102c3ed809713fd 0x293c293870b1232 0x1efc0f184a1094a 0x1464114852110c6))) (q (q (w 0x1d8401b8195007e 0x18842954037826a 0x78c435413585a2 0x281c0e484e28453) (w 0x71c0ed8497094e 0x14661fb85108393 0x12ec29185218d06 0x279448184e30526)) (q (w 0xfc3ae87190392 0x1d8c00c864f10ee 0x136c29041c9806e 0x140450382930976) (w 0x1d7c22f81c91506 0x1d843ae8719007e 0x1d9411480370ec6 0x72601b8763007e)))) (q (q (q (w 0x8a62718a7906cd 0x128431084db0b09 0xb32290ca830eba 0x13c43048585850a) (w 0x17fc3148291123e 0x117c327864d0c8e 0x1d7c36f875b0ec2 0x162c0f185208b17)) (q (w 0x1d1a2ccc7630462 0xe2c1be832b07c2 0x2874273806b094a 0x1d8c01389030456) (w 0xcd43ec43e1806e 0x6040a885450d7a 0x12b41458269045a 0x740ca819b1252))) (q (q (w 0x9d423d849709e2 0x17fc43b862908f2 0x193424086e10ada 0x117c47785330c9e) (w 0x1d841b3858b143a 0xf840e381e303b6 0x1b7c3ad80190b32 0xfc3b287190e7a)) (q (w 0x7243b380370ec6 0xe7c3a3401d8ebe 0x13942a485c30602 0x66c25384ad0956) (w 0x21dc23c847b092e 0x117c32784810bfe 0x78c0ed876106ce 0x1d6c01f83e1038e))))) (q (q (q (q (w 0x1d8c38c873d0dbe 0x13e427d875f006e 0x125a0cdc7670032 0x193c32388770a2e) (w 0x71c0f1876108be 0x292c24b43358ebe 0x21dc1488517092a 0x1d8422f864f0c8e)) (q (w 0x66c11883350a42 0x1d7c00e84fb0032 0x1c643ad81c90ece 0xdc3b1803f0536) (w 0x7643182110eca 0x12c429585010dc1 0x1b8416880370ec6 0x3dc220419b807e))) (q (q (w 0xdc1d887628393 0x10544a781c8866b 0x71c2a9875e8393 0x1d641988761094a) (w 0x199403a84570392 0x1d41bb832b0e8e 0x15b42e883350cca 0xfc3a385330f5e)) (q (w 0x218c00e87010e32 0xdc3b1839f0716 0xcd6217894c8393 0x1f4c0ef81c10335) (w 0x1d8c01f886b13e6 0x8720cdc863006e 0xe401843e195ca 0xa3414980cf0d06)))) (q (q (q (w 0x26e405782690fb6 0x1d411a82330cca 0x11ec035807b0102 0xc340d582750436) (w 0x122c370819f0aa6 0x1c64240848d0ebe 0x16443b280370ec6 0x193c2ff85330b3e)) (q (w 0xe600e87010e8e 0x8c40d5c48f07c1 0x79c0ef803909ce 0xdc3b1803f038e) (w 0x14cc2c8819b0ece 0x7243a3801d0e02 0x740d587008437 0x2b40b6803c8357))) (q (q (w 0xe4001886900a6 0x8c411b84e70cca 0x16440cd87670356 0x1d1c00e87010a66) (w 0xdc3b189d70392 0xe6431821b094a 0x16f41ac82dd0a3d 0x18fc10a86d106ee)) (q (w 0xf63d785d10136 0xf42478ae51009 0x9d423e83cd0602 0x122c370819f05f6) (w 0x1d6c240848d0ebe 0x1d7438c873d0dbe 0x193c2ff80370ec6 0xf63b3801d0e02))))))) (q (q (q (q (q (q (w 0x1a0c4d1815d0d79 0x1994350829300ea 0x139c118848f0f4e 0x1d6c01c803d00a7) (w 0x1d9c38c873d0dbe 0x7438085330336 0x1d8c4eb81c90e8e 0x129419589c9006e)) (q (w 0x218c10d84a1094e 0xda426d85188073 0xf64c48501140e 0x199403a88050ebd) (w 0xa4c341803d0752 0xf63b1875d0462 0x2b62408adf0ebd 0x1c6401f803d09ce))) (q (q (w 0x7243b280370ec6 0xe432785ff0ec2 0xf600e87010e8e 0x1c043b280ad0e31) (w 0x14c00e864f0bfe 0x1d84299803d0ece 0x1b7c3ad87470072 0xdc3b187190e7a)) (q (w 0xe60e4801d0e02 0x62428385f71541 0xe400e848f04a6 0x139c11884e10412) (w 0x1d9c0e480370ec6 0x1d8c48a899305ea 0xf624981c9006e 0xa4c00583f70d05)))) (q (q (q (w 0x1d7438c803d0976 0xdc3b184e10072 0xa243e1400b8392 0x15ec0ae8a7b0c8a) (w 0xa4435085430d06 0x1e9c16482c50526 0x1b7c3ad8647091e 0x8c4380829b0e32)) (q (w 0x1f4c3b3803f09ce 0x14cc2c880370ec6 0x740e4800b0ec2 0x1d842778ade8017) (w 0x29f4402403d8eca 0xe1a029c7010e32 0x2b140a740ad8112 0x3740a6419b8aa6))) (q (q (w 0x66c03e88490cba 0x17d42bd80ad0d7a 0x12d437082750da2 0x8dc11984e50cca) (w 0x1d6c24680530462 0xfc14d873d0dbe 0x23243ac856d0926 0x193c2ff847d05fa)) (q (w 0x120401e85330072 0x1d7c38c819f0016 0x1d8c00e87010392 0x111a005c019006e) (w 0x2bdc0a7401d8662 0xe600c8532806f 0x101a01ecaa70451 0x1c8c029c3bd0662))))) (q (q (q (q (w 0x1c9c056c71b0e2e 0x1b1c02986ca8337 0x1c4a029c6bb0d7e 0xbbc04e41ab89d2) (w 0x23ec1af8938813b 0x4c0e6884e8393 0x23840a782a70086 0x21643f387af0a9e)) (q (w 0x7444a186fa8413 0x13a41538231038e 0x1c4c2998551057e 0x112210dc0f70e46) (w 0x5f2114c0050006 0x94e3df85dd0056 0xa9e38f80a91521 0x1c9406584290e51))) (q (q (w 0x182c34d863f054e 0x126c20c899d028a 0x117c468885f0656 0x1c7c3908a390a7a) (w 0x30439382b7038e 0x1c8c50f817d0daa 0x15ac04c89a504a6 0xe6c44942a791d2)) (q (w 0x229c1cf87248603 0x182c30d83010e52 0x1c7c393845f0936 0x210423087210716) (w 0x8c42b582530e46 0x2641c4832b06ba 0x61416187288603 0x1c7c0af87f70d36)))) (q (q (q (w 0x216c433849d0e36 0x71c19583010e26 0xeb451f8ab70712 0x2642b588a5005a) (w 0x57c09942c38006 0xb0c00280030603 0x2c52186c0990f7e 0x1a6c00c8359857e)) (q (w 0x8c4389830d023a 0x2adc11687bf038e 0xc3604c82c301ee 0xea60c6887d1315) (w 0x21bc055839f04b2 0xbc45581a903c6 0x219c1808099061a 0x14001830d005e))) (q (q (w 0x21e2180c0990586 0x21ec3848a6108c2 0xc36001885b0352 0xe7c32f854d0e49) (w 0xe2c186872902ca 0xe2445588410816 0xc389885b005e 0xc0439180990586)) (q (w 0xe7c09d8724861b 0x28144f187290716 0x1c7c05584610cbe 0x1c6c08d869b0f42) (w 0xab43918099045a 0x4a441f802f156e 0xb0c18683010006 0x126c22f87268277)))))) (q (q (q (q (q (w 0x10142f6887707c3 0xe141b0832b13c6 0x71c156813b009e 0xbc3908ab7045a) (w 0x46c38d883f0d36 0xc04391830d0252 0x26400182c301ee 0x4ee04c8710809f)) (q (w 0x16c321816311f9 0x26409d85c90012 0x6b202dc04f054e 0x17c0f6885b030e) (w 0xa9c04c805b0712 0x13c04c8711009e 0x4ee027813a80b7 0x1c9400c824506b1))) (q (q (w 0x1a6c0b2839f0cbe 0xa9c38980f7022e 0x45e027813b038e 0xafc4d481050fa1) (w 0x1c9400c871b048a 0xe7c32f869b0f72 0x1c4c0b2815f08ae 0xa9c08b856b0182)) (q (w 0x4ec0f286d5038e 0x23aa08bc04f00b6 0x57c34d8105057e 0x45c507871b0032) (w 0x1c4c02d813b038e 0x13e04c804f054e 0x16e0828b110e21 0x1c6c00c8713057e)))) (q (q (q (w 0xfb44a48a42822f 0x4ee39383bd08be 0x1c8c0e387210606 0x5f412982b70016) (w 0x45c474815b019e 0x2402787170e36 0x8c44f08374822f 0xc0c24e85310772)) (q (w 0x197c389872110ba 0xcac0b2872904a6 0x56c214800b0c92 0x48c40889bd082e) (w 0x1c5c0048019022e 0x58c4294117809e 0x1c6a0d6c12702b6 0x45c36a81ad00b6))) (q (q (w 0x16e38982bf0032 0x1b5402d88e91349 0x4ec38d405b822e 0x1c8c39083030452) (w 0x33c001871704a6 0x8c40e381ab0016 0xac1d68019045e 0x45e02d804f02b6)) (q (w 0x3dc34d83590e25 0x1ebc4f182f88277 0x1c8c38d801d094e 0x4ec3df8129055a) (w 0x3dc02787170032 0x71c1d68231022e 0x1a6c02d802b045e 0x4ee00c841e803b))))) (q (q (q (q (w 0x14ba0d5c713057e 0x1c94258882505b2 0x1a6c214887b0356 0x14c445188ea8357) (w 0xafc10d81ab0e52 0x1400187130266 0x1a6c08b80f700b6 0x4ce00c81650cbe)) (q (w 0x1584064c2970191 0x108c16588350be2 0x129c4f141ab8e52 0x17a430588350932) (w 0x10644c441ad8662 0xcc424f83e083db 0x21bc1158723038e 0x1154010421b8e42))) (q (q (w 0x14b423084db0fde 0x96431082d1026a 0x88c1d4871f0e12 0x1c5438e87230356) (w 0x27fa010c65f0da6 0x86c010813590c6 0x4400187170352 0x1c6c33e801901ee)) (q (w 0x18440f682f88043 0x3220d5c33107c2 0xd92064c4230596 0x273425385cb13c6) (w 0xc41c884d505fa 0x2b6c12581bf0e4a 0x32439487210356 0x1c8c0d6855d0c36)))) (q (q (q (w 0x1efc0e382ad0462 0x1c6c010822f045a 0x6433e81330252 0x740b281630cbe) (w 0x16c008811701ee 0x1b4c38a871d0e3e 0x7634d804f0e2e 0x72010c2bf0609)) (q (w 0x273c3d7403182ae 0xf34480405b8606 0x4f427385c30a1a 0xe2c4f0838d071e) (w 0xa5413d87250a92 0x8c4122823d0482 0x1c7c3d780210ba2 0x2c36987150e3a))) (q (q (w 0x640b1867d0e42 0x277a064c06b0e2e 0x109c39488470d3e 0x1c8c20c84570852) (w 0x253c50b845a822f 0xadc0ed8225022e 0x1c5c32483c7018e 0x1c4c049808d0daa)) (q (w 0x21c32f80310192 0x45e027869b003a 0x40c09b80330145 0x10842ac881b080e) (w 0x18f42e985cb083a 0x2302019c33106ee 0xcc1c5845b0832 0x1c8c08b871b077a)))))))) (q (q (q (q (q (q (q (w 0x1c5c36987150e3a 0x58c33e80af00d6 0x21c32f800b0032 0x23404986d50d36) (w 0x4d2019c04f003a 0x218c29240a387fe 0x1c6c209842905b6 0x177413780c70146)) (q (w 0x1c4c01981e30e16 0x1a6c043865f0192 0x23404986d50062 0x1902019c04f003a) (w 0x23044ad82ff071a 0xcc407688e70336 0x1c5438e83ff077a 0x174439387170da6))) (q (q (w 0x1c8c3d785ef0bca 0xddc11289e0822f 0x25e419582b706c2 0x19241e9894f018e) (w 0x13c38b81170e36 0x2bc043865f00d6 0x2c049808d0daa 0x45e3d785d107de)) (q (w 0x31c051885f0e35 0xcc22a81170bba 0x6406487130e4e 0x21c36a865f0062) (w 0x1a6c00e808d0126 0x914298401d809e 0xce00c864c8063 0x1aa200ec15f0039)))) (q (q (q (w 0x126a027c7950846 0x2b2435f4087893e 0x1b2a051c0ed07d6 0x25a2064c72712fe) (w 0x21a08bc11903ce 0x71c2c941198032 0x4d600c87aa8267 0x95a09bc26711ad)) (q (w 0x64487419b87ba 0x6b625983108357 0x53a0dfcaf7144d 0xa3c14882bd0ca6) (w 0x1ecc323856d01c6 0x150a0f6c0190a66 0x52436782a50576 0x23842d18ab28437))) (q (q (w 0x14cc2a880350436 0x1e403f80358032 0xb8c0f682bd0522 0x7b600c809b0b62) (w 0x1f4a0a5c3430295 0x1efa0e0c9f30382 0x6ee0f1822b0376 0x281c28084b70a31)) (q (w 0x9143d289168437 0x8a63cf85628447 0x1d1a115c2490dd1 0x1d543a8874f075e) (w 0x6402d42538e92 0x9ee00c845080b7 0xaa2153c239114d 0xd8c51042a98606))))) (q (q (q (q (w 0x10ec16983928587 0x1dcc031876e85b3 0x18e03186a885f3 0xbe627983bd05f1) (w 0x191a17fc9650e91 0x1b12180c019113e 0x78c250430d8106 0x6411c84d68623)) (q (w 0xc5e18b846286b3 0xd8e3fb89991211 0x1521b2c02f1081 0xd741c340558006) (w 0x6344f5435d8712 0xe3651484c506eb 0x56a1c7c48d09cd 0x11c410140bd817a))) (q (q (w 0xe4e11c8ae08407 0x4f20efc1df13ad 0x14e4536413d85e6 0x276191809c8753) (w 0x2c721b4c3691651 0x136418843ad8a72 0x8a65198228879b 0x28121eecb2d11a9)) (q (w 0x5cc49f43e1901e 0x86e0c8821a87d7 0x45a1c6c38d0985 0x6417141178012) (w 0x107e0f18524883b 0x1c411b87a5029d 0xa7e14f814e8843 0x45608a804112fd)))) (q (q (q (w 0x89e04981a9044d 0x11ea217c0e514dd 0x29643ac444188ce 0x1db21a5c34b06f2) (w 0x1d64333877114e6 0x111e22686cc86f3 0x1e32226c0750cd9 0xbe61d5862705f2)) (q (w 0x60c2728add09c1 0x1a6a0c1c9c90966 0x60c4a343ab81fe 0x1b24122865888a3) (w 0x1b24041875288ab 0x1a74165873a88c7 0x92c1154471905e 0x11f618183e68457))) (q (q (w 0x18da09bc019026d 0x1d4a247c7bf0242 0x394362449f95d2 0x1e7c31d44bb8e42) (w 0x36c34543db87b6 0x11f623e83e90e42 0x12ea1c7c24b071d 0xfa41f389d113f2)) (q (w 0x150a1f3c3e712ee 0x6d428f851d03f6 0x7cc1f542e385c6 0x130e15282a3008e) (w 0x135e34a82bf0bf1 0xa226cc3411335 0x1154323402993b6 0x26c31f80ca89c3)))))) (q (q (q (q (q (w 0x13be001884089d3 0x20f2279c0191181 0x6432744f98032 0x1aa228bc5ff0a0f) (w 0x298c34e4519857e 0x14864e0872f01fe 0x197a292ca750299 0x3942a78717122e)) (q (w 0x1a12296c8e10f5e 0x2b3438d45398526 0x138600c84e08a9b 0x1dc43c883af0f15) (w 0x150a2acc7630f2e 0xa3c14885f5112a 0x73c03d85528ac3 0x99607082648ac7))) (q (q (w 0xfd61fa83f91211 0xfe60dc81b108f5 0x29a0d6c2f50359 0x60a053c2fb10c2) (w 0x117c399418392c6 0x27ec391458b8e6a 0x1c4401784ee8b33 0x1f02117c099045e)) (q (w 0xc6c17d44ef83a2 0x1824243431b8f6a 0xee600c83b88b37 0x251a2cec58303b1) (w 0x22822d5c4b111b2 0x1e9a2dac3a1073e 0x12043d145bb8462 0x170603889a28b7b)))) (q (q (q (w 0x170e3a186cb0cde 0x1d6a2e0c2370b81 0x11943b4878306d6 0xbe442c436b88d6) (w 0x19a41d7866a85f3 0x1afc1d786c68b93 0xe7c1c345cb8d8a 0x173e2e486668b9b)) (q (w 0x215a2e9c5c10a65 0x2442d345d5804a 0x62445945a78006 0x177e57c84a08baf) (w 0x8221e6c3cd0991 0x2cc143871d0e2a 0x2384120827702e6 0xb0429888eb0b4a))) (q (q (w 0x91433544c98a6e 0x1a4414987268a6f 0xf360f183cc8bc7 0x2bb22f3ca2d0ea9) (w 0x5b4337414b8296 0x17a62f1870f046e 0x1bcc0b681630b85 0x178c00c870f0f06)) (q (w 0x5a435645c38bd2 0x170c29945e38596 0x3e429d45c38032 0x3e61488543053e) (w 0x42447080b5080d 0x1a4214fc7af0bde 0x104a203c29302d2 0x1fa455f45e98852))))) (q (q (q (q (w 0x25641f045ed960a 0x17de00c88ea8be7 0xf8a1bac1db06e9 0x17c42045f98a06) (w 0x17c3d045fb8712 0x9a02fc30f0a7a 0x131451485fd830e 0x8b45178386898b)) (q (w 0x10e4547460189ce 0x2bc2305c7850fde 0x182c0b486ad0596 0x191c15c82930d22) (w 0x8c4230860f8032 0x19bc122860e8c23 0x1e1417d83a711fe 0x914262860e874f))) (q (q (w 0xbd430885c30cde 0xe9e22c8797074e 0x5b422cc2930d21 0x3dc4ba8772898b) (w 0x1cc48b892306ee 0x5a40b186ad0d96 0xe9c1cf875508b2 0x174422b84c50cde)) (q (w 0x6429987af0ada 0x1bc449843a78716 0x1fbc305879b0a3e 0x147e00c87850832) (w 0x170e14983fd0d21 0x16c431f851f08b6 0x26e1d380190136 0x1ab43cd801909d1)))) (q (q (q (w 0x116c35a84190fde 0x1e5c1d387930f0a 0x1b2a04dc5c30136 0x10a43b988f302c6) (w 0x20cc1c6852f0eca 0x178c3cd81690d5a 0x191c15c82930d22 0x132c262866f048a)) (q (w 0x14cc2b6809b05de 0x1dcc4798764874f 0x58c50486cb0852 0x1e1417882ef07ee) (w 0x14cc2b686ad08b2 0x101c04d83a70f2e 0xe9c3cb825d131e 0x26c17882ef0f0a))) (q (q (w 0x179c3b9409b8032 0x23cc035807301ee 0x19bc36580c909fa 0x5a40b681630d5a) (w 0xa4c34887650f0a 0x64299856d0136 0x32626d89028137 0x13d204dc09b0e4d)) (q (w 0x14ec2bf82630776 0x12bc22186130c2a 0x5c0fd81b7099a 0x8844878315008a) (w 0x17fc29985911456 0xd5c42c86270c9e 0x532043c45f010e 0x16dc3784115822a))))))) (q (q (q (q (q (q (w 0x101425385f109ca 0xb0421187eb020a 0xe9e0af867284c7 0x1c5a1ddc2450ca9) (w 0x24d2202c65f00e6 0xbf44c040c38186 0x110e1cf8384880f 0x2a22cc4ed0135)) (q (w 0x14541db44af81ca 0x193c43b84951182 0x7da1dbc0190662 0x1f1432344c581ca) (w 0xda26dc0190e6e 0x1cba01bc0190106 0xa3c26144e98062 0x236a261c1b504ce))) (q (q (w 0x1d4a28ac7e100ea 0x6426a444d889a 0x134e00c84d289ab 0x13aa28dc0190a35) (w 0x643db44eb8032 0x14ce00c85a48a3f 0x161a2bfc01911dd 0x640d945878032)) (q (w 0x16600c80588367 0x268a2a9c0190aa5 0x6410445a58032 0x43600c810c8413) (w 0x1082111c0190445 0x6429644218032 0x170e00c8b168a5b 0xb8a0dfc019037d)))) (q (q (q (w 0x642b142e38032 0x174e00c85d28ac7 0x170217cc01905f1 0x6414f45c18032) (w 0x178e00c8950853f 0x98a043c019010d 0x7cc20e40198032 0xa1c2a182bd0542)) (q (w 0x15442db8291051e 0x2340f2871084c7 0x117c53f408d8006 0x1d3c3a881e58a0e) (w 0x135418b84d28543 0x1ccc56f8712862f 0x18c424445e78e6a 0x170e13385c28be3))) (q (q (w 0xca2305c1c70231 0x25ec2cc860f89ee 0x70621d83a50382 0x11418b857f0e45) (w 0x151425384b7038e 0x604050852f1316 0x3cc15c82c700c2 0x1c941228305052a)) (q (w 0x262438481af0382 0x1c741fd843b05b2 0xef438f87150da6 0x6c034861b0aae) (w 0x19f4069869b01da 0xb7c2f2899b07fa 0x28600583ef0e36 0xa5c07880610271))))) (q (q (q (q (w 0x1c4c15f8105052a 0x1c54369871d0142 0x3b400d80690aba 0xff433e80d30d36) (w 0x1c6c16f85e51336 0x197a030c00b07de 0xff422e806102ca 0xfbc16f85e51336)) (q (w 0xd6a030c71b0016 0x10a438f83fb06d2 0x16c390406180c2 0xfec21388f70e2e) (w 0x17944cd871b0e3e 0x28600583ef05be 0x1c842cc81a50599 0x150c2b785770c0a))) (q (q (w 0x90411b823d052a 0x59432f87a7048a 0x1a6c369871d1162 0xb8a076c0330c72) (w 0x13e4081853b0596 0x364076871b0846 0xff433e845d01a6 0x1b4c38e80a107f6)) (q (w 0x16c434d871f0e2a 0x18439480690c7e 0x17438b40618016 0x197c4698a8701ee) (w 0xfa438d83b502d6 0xb7c2a785e51336 0x2c533843d0cfa 0xfbc38f83fb07fa)))) (q (q (q (w 0x1840af86b700c2 0x1adc22e805880bb 0xee22e803a80b3 0x18637d801d0d6d) (w 0x1c8c2cc84a909a1 0x107438982c9079a 0xc414b82950df6 0x19f432f85d3048a)) (q (w 0x16c443b816902d6 0x1c7439480690a0e 0x57c35b87150da6 0x1352050c72510c6) (w 0xc1430d82b91122 0x197c1c5824500d2 0x28421f816b08b6 0x7da050c05d0e4a))) (q (q (w 0x1adc44c840508ba 0x366500871281a7 0xdbc03988e7037e 0x1c5c01d844281db) (w 0xb7c2e886b701da 0x10041de800a8077 0x3c638d832b01db 0x3b616f85ef01d9)) (q (w 0xcc40df80d90e45 0x220206cc717080a 0xbb4005806b07e2 0xd4c06c836f0886) (w 0x1bec078803b01da 0x1c7416f85d30bde 0x218c35b87150da6 0xc4c33e865f0996)))))) (q (q (q (q (q (w 0x106421c842b0e36 0x57c38f816901a6 0x26c050816b00ba 0x5fc03a85688077) (w 0x282a03ac2310492 0x10a43fa850f031e 0x10a4297820509c6 0x12f454040a1897a)) (q (w 0xafc0d940d385ae 0x18242c2848881b3 0xa442b985490c62 0x1cc436b80ed851e) (w 0x18e40f885130996 0x9a078c0330c52 0x1102079c18703b6 0x13c40ba80ed050a))) (q (q (w 0x3c4169852b09ee 0x12f40f885130996 0x3c601986290c72 0x7544a3836f0335) (w 0xe741ed4103831e 0x95c3a881398a1e 0x19aa0d2c4bd031e 0x12f42f982e100ea)) (q (w 0x14bc29584ff034a 0x3c422f858b05a6 0x2844318103097a 0x13cc416875e80eb) (w 0x4e43a740f18eda 0x14ac20c80f104ae 0x1ccc3c482d30a5e 0x12f40c7810300ea)))) (q (q (q (w 0x1a9a03ac8630142 0x3b206ccafb01b2 0x71c3b4886b0ffa 0x2214151810502e6) (w 0x7c428984cb057e 0xe42a8826710c6 0x36401986290c72 0x3c605080d300ea)) (q (w 0x18a082c45f0d51 0x12f429584f70206 0x21ac08280ec80c7 0x1a5c35280630402) (w 0x18e431480d901e2 0x218c03a82670066 0x34c0f885130996 0xc12031c09b0142))) (q (q (w 0x67442840758462 0x34e29388748143 0xb7a06cc113026d 0x16dc20e40f185ce) (w 0x48c09386d88207 0x11bc2398510820b 0x4e626c876a8227 0x23ea0d2c4290ffd)) (q (w 0x1254195840f08a6 0x1e043be84a908be 0xfa41978953076a 0x16c2f0860d0e9a) (w 0x69437c8033059e 0xff434480db0272 0x2c38f811307de 0x11b40c8809b0b7e))))) (q (q (q (q (w 0xbdc0c7818b05e6 0x4e625481e48227 0x10720c5c42b1419 0xcec551418f913e) (w 0x64608983830812 0xd6437a88a109b5 0x6f430d827302fe 0x124420680690312)) (q (w 0x144424088970712 0xe7c1ca83d702d2 0xe2c1cd87ed0fee 0x3a41fe816d0322) (w 0x3bc012802d10ce 0x9ca012c1130182 0x25ac42581eb031a 0x9406083ca81d3))) (q (q (w 0x14a413986f4804b 0x156c42d84610bae 0x3ac4298a2d0056 0xe840b1815f02aa) (w 0x1fdc1ea83d7073e 0x3041e580250132 0x304075402b8226 0x3bc00180e881df)) (q (w 0x28b41e540e98182 0x5640aa80e901df 0xac01280c102c6 0x30407740e98226) (w 0x44c012815502b2 0x246c238830081df 0xe7c1d0815f01de 0x1fdc1ea83d7072a)))) (q (q (q (w 0x44c074802b004a 0x3a606088ec8057 0x94074809510ad 0x44c0c140258056) (w 0x14542e3402b92e2 0xbea074c1ab0072 0x44c3f740ef8226 0x56608987f682ab)) (q (w 0xfea0c1c11304b9 0x44c1fb41898226 0x36089800c8323 0x224a003c113000d) (w 0x44c44b41a58226 0x6fe08986b4837b 0xc620e0c1130649 0x44c37441d58226))) (q (q (w 0x8160898a088403 0x2182120c1130fd9 0x44c0bc425d8226 0xa1608988b882f3) (w 0x2c9a05fc113017d 0x44c19a42978226 0xb8608988b685af 0x2b6a037c11300dd)) (q (w 0x44c0cd42e78226 0xbb608983628337 0x29a014c1130051 0x44c1ed40a78226) (w 0xbde08983f485e7 0x6b2115c1130455 0x44c51641ad8226 0xc06089845085f7))))))))) (q (q (q (q (q (q (q (q (w 0x52a189c113153d 0x44c18d414b8226 0x2e42ed83c48227 0xc0c02d80f1079e) (w 0x7dc225804100fe 0x2e622a841c80b7 0xc6616084c31309 0xba218dc3b906f5)) (q (w 0xcc31c847f0512 0xd0439f82eb05ca 0xba60fa84ce85cb 0x6f2172c2e50e29) (w 0xafc58142eb885a 0x1054062812e864b 0xc3618688da825f 0x2fa13fc27f04e5))) (q (q (w 0x78c0dd89f10e0e 0xcd60f4814c865f 0xa1412080971331 0xa2438e85a48677) (w 0x9ec041821f02e2 0xb9428387f30072 0x20403d853a86a7 0x2ae40a6407b85ca)) (q (w 0x2092040c2e502a2 0x79c43543598b56 0x5dc56886e683cf 0xd64180435b82e2) (w 0xd6612584e68603 0x26c48c845f0c15 0x113444f821c86c7 0x13f43b1436982fe)))) (q (q (q (w 0x1b2407b82df0a9e 0x14ca1bdc7250246 0x1e621cac44b050e 0x1b2403985ed0bd2) (w 0x1d4c39b86ab02c6 0x5b41bd81690cda 0x1ce39680c704b6 0x54c1fc81a30ca5)) (q (w 0x39413a806b051a 0x1bbc39282710e22 0x117c3b1825b0efe 0x153c39b81cd038e) (w 0x152c28385ff05be 0x15fc570817f0066 0x1e4420b832b0f16 0x15120a9c2e5113a))) (q (q (w 0x394146820d0346 0x54c36441a385ca 0x15fc570817f0ad6 0x14004817d0f16) (w 0xcac04d889d0f22 0x1cc1bd80c7082e 0x54e1b1878a80e7 0x262c0a285e905b5)) (q (w 0x8341558152841b 0x9bc20b832b10ea 0x1cc1bd889d0f22 0x76c2c74153818e) (w 0x1cc0a98187103e 0x7dc2b386aa82a7 0x1b444248145029e 0x2bc15c830505c6))))) (q (q (q (q (w 0x18fc28e877f0dde 0xb9420c80690b62 0x3e40fe8304830f 0x85c08a8499051e) (w 0xa3403e80770432 0x141c43b80e512fe 0x3e617280330a96 0x87410f828f0141)) (q (w 0x1ac04488a10522 0x1bbc07c86c91026 0x153c14d83ff0efe 0xb9428387f305be) (w 0x1e440a9817f0ec6 0x5f412d80af113a 0xcac39280050012 0xdec0638073082e))) (q (q (w 0xb6c4d085fc8113 0x2c2a050c70b0316 0x61c0c786c90526 0x5fc392898b0572) (w 0x131207cc0690b62 0x3e20a9c6c908c6 0x21d405082df0a9e 0x2243cc864904de)) (q (w 0xdec00480c700e6 0xda40b281528143 0x78c0bf85070fe6 0x192439280a1038e) (w 0xdec06380090112 0x31c2f4876300e6 0x594226407386f6 0x154c03582fb08c6)))) (q (q (q (w 0x17740bf878b0e4a 0xdec03982b7038e 0x147c14583ec8113 0x127c0ac83808143) (w 0xf1c27a80a105fa 0xcac20b8763076a 0xb3c08c85e50c4e 0x1c943c5845f05be)) (q (w 0x71c04d80890f22 0x1ce1bd8073056e 0xc92044c45f0f21 0x1aac42a85650fce) (w 0x1cc39b81690d92 0x1c9413380e50c96 0x1b2404d80730e6e 0x28639681630ec6))) (q (q (w 0x1b240ee8ac10895 0x7ba050c0a1041e 0x3943b140f982da 0x28610786c90142) (w 0xb9442841538e4a 0x61e172854082fb 0x1512000c2e50001 0xb942a3418b85ca)) (q (w 0x76e172880c831f 0x14fa0eec2e50a75 0xb9432e420d85ca 0x6661728198841f) (w 0x2122138c2e514d5 0xb9436742ab85ca 0xda617285a286c7 0x4421bdc2e51569)))))) (q (q (q (q (q (w 0xb942d2411185ca 0x82617282088703 0x7b201ac2e50069 0xb942e941ed85ca) (w 0xe7617285c08737 0x21a136c2e504d9 0xb9408a408785ca 0x16e172805a822b)) (q (w 0xb8a172c0690b61 0x51c29042e38572 0xee653084be874b 0xcba1e2c9ef083d) (w 0x3f42fb43cf891e 0xc048853c87ab 0x10941e44091868a 0xd1420b80090af2))) (q (q (w 0x9a4146405580aa 0x76e0ee81da868b 0xe21e4c5171455 0x11d426943d78702) (w 0xf6e03481ab0c36 0xdea042c0850b65 0xfa6154830312fa 0xa9615180470549)) (q (w 0xaf42ff862901d9 0xc14283803308be 0x1bbc3bf87910a62 0xfae02183ea87eb) (w 0x7921fbc1dd0a85 0x65428f4087810e 0xc6e181831a87f7 0x54c048833b0bb1)))) (q (q (q (w 0xcee1b687248123 0xa32106c20d0b89 0x216c0bf436d832a 0x101623881b28803) (w 0x102611884e51141 0x1762206cb070365 0x22c0bf40a18142 0x936126817e881f)) (q (w 0x112a1ebc23907ad 0x5c28f41098212 0x12408c4017802a 0x99c146441f808e) (w 0x109e4f8817e8847 0xa320ddc1bb02fd 0x10ae0cf8ab108b2 0x112a197c32f02fd))) (q (q (w 0xeae01d871b0756 0xbfa216c41f029d 0xe3c0bf42ff89b2 0x10e6500817e871f) (w 0x69e0d3818b0af9 0x108a21dc2dd0985 0x2a94334442381ca 0x10ec0f6443d8e42)) (q (w 0x3ce12480f28883 0x92627b825b05f1 0xb3c313833b0ab1 0x110e0ee86028677) (w 0x11363ba84e90ccd 0x1b3436383bd076d 0xede35e88370d7e 0x1f9c03485b10631))))) (q (q (q (q (w 0x5c41104319859e 0xec34d445182e6 0x8841c9821e88a7 0x11660b686608727) (w 0x11b6330816d0cfd 0x134a237c3630a85 0x160a239c46708d2 0x1d5a0ebc1d70316)) (q (w 0x1fc01a44758632 0x7dc11f824300f2 0x20c1eb407983da 0x127e0b68656891f) (w 0xc4c20a8b19025d 0x4be02a83430852 0xe5225bc1cd0545 0x5421cac0fd057e))) (q (q (w 0x2c2437744bd81c6 0xafc1ea44c382e2 0x131615c807487ab 0x150a267ca9702fd) (w 0x12b424b44d186d2 0x16a408c44d5839a 0x18d4244829d092e 0xaec15e85490c2e)) (q (w 0x125a26cc0330c52 0x1a2a0e6c1cd03f6 0x19c20fdc6a702d2 0xed42f4449782d6) (w 0x1166122845889b7 0x153c1ea83eb157d 0x91424f43eb85be 0x9ac0eb449f8d56)))) (q (q (q (w 0x8540f980430026 0x215455f832502e6 0x154416f854f07aa 0x44c097426b8072) (w 0x2cc13082088227 0x5fa097c44b0a66 0x9741c34209845a 0xc962c38670845b)) (q (w 0xe4036836304c5 0x5b433442638896 0x3e433644e78d16 0x98c27340f98e4a) (w 0x1ddc373872101aa 0xb7c2a7814f0896 0x44e54a811284c7 0x11a623584690a35))) (q (q (w 0x25fc07b806b05f5 0x11441c044e989fa 0x1fc25e44f38b22 0x28ec0ff829680ff) (w 0x53a0ffcb0f10d6 0x73407641e983d2 0xc643ca41cd88be 0x164c3c744bd8ef6)) (q (w 0x7360e683f48a1f 0xed448d86fd0a51 0x145627884f509ee 0x14d437b451788be) (w 0x146e0b981770dd6 0xa4414781f309a1 0x7b416085930366 0x1fc377877f0f32))))))) (q (q (q (q (q (q (w 0x1fe13382df0a9e 0xa340d88171034d 0xf0a083c267020e 0x69e27a84f107a2) (w 0x75a0d8c32b0afd 0x3740b9804303ea 0x75e00981b3026e 0xf0e13d88db0519)) (q (w 0x22e1d1808b0c01 0x152c0fb8a310519 0x52c42143d18066 0x14760bf83c3051a) (w 0x38c06e820d0611 0x97c0be420d81ca 0x7dc146807d04d2 0x1672184c0330a96))) (q (q (w 0x15a402381f30316 0x37407181490aa6 0x1cbc154872a8a43 0x2b9a1a0c3410e66) (w 0x51c22589d3150e 0x26fa0a3c2df0a9e 0x49e00481270692 0x1a121a4c8af02fd)) (q (w 0x462275c67309d6 0x18a427a83b514aa 0x122c1ee45298066 0xe7c4ed802908b6) (w 0x78e0f1817e8a6b 0x5fa04bc09702fd 0x24c0bf41a98352 0x27e108809e8127)))) (q (q (q (w 0x7aa125c24b02fd 0x2640bf41eb8422 0x896112817e8133 0x5fa12ac21104a9) (w 0x21ec0bf453b9106 0x14fe45e817e8a7b 0x20822a0c87f02fd 0x1c440bf45458422)) (q (w 0x1526108884c8a8f 0x5fa2abc83f02fd 0x250c0bf4559934a 0x15964ff817e8abb) (w 0x5fa0bcc17902fd 0x287c0bf45679422 0x15ae2b5817e8adf 0x5fa2bbc8ab02fd))) (q (q (w 0x28fc0bf4327864e 0xee61dc817e8af3 0x5fa2bec81f02fd 0x128c0bf458394ae) (w 0x52e108814a8947 0x5fa0ffc21103fd 0x8444254585902a 0x163e481817e8b0f)) (q (w 0x5fa2ceca1902fd 0x1c2c0bf40bf817e 0x16962ee817e8b47 0x5fa1e2c3c502fd) (w 0xc440bf401d803a 0x9e013817e8623 0x5fa01ec03d02fd 0x89c0bf45a98ff2))))) (q (q (q (q (w 0x16ae437817e844f 0x5fa115c22b02fd 0x8bc0bf43cf879e 0x169e2d3817e845f) (w 0x5fa1e6c3cd02fd 0xdd40bf455b8ab6 0x326064817e86eb 0x5fa0f0c1e102fd)) (q (w 0x2340bf40f381e6 0x16ce58f817e811b 0x5fa25fc4bf02fd 0xd640bf45c19646) (w 0x246048817e86b3 0x5fa042c08502fd 0xf440bf408b8116 0x846108851c82ff))) (q (q (w 0x9c21e8c0e70315 0xa34132817301ce 0xa7428ec19f0f82 0x1f0402182e8853b) (w 0xba636b87330ad2 0xaf428e86e71075 0xa4413c82e904ce 0x167c2c8823912aa)) (q (w 0x147601986290072 0x11ae235846509e1 0x171613280e703b9 0x44c35c80e5011d) (w 0xa4c33f816302d2 0x23e00580390ada 0x1a8c0b1896d09ad 0x1bc21f84290ce6)))) (q (q (q (w 0x10ec18282b9057e 0x15b4133846b0526 0xcc31480390aa2 0x2394005808f0312) (w 0x136a037c8630926 0x13f41a080f101ee 0xc0c01c856d01ca 0x19fa047c7330e56)) (q (w 0x1ae4089c29302c6 0x2c037808f0683 0x135e0b68abc80df 0x13f400a817109a1) (w 0x19d226dc97f0846 0xafc26d869502d2 0xa3c21d8305057a 0x15442cf856d0526))) (q (q (w 0x18a4133846b0072 0x58c1d345c78066 0xa4c21d8305057e 0x154424982910b8e) (w 0x18a4133846b0072 0xa442e343a78066 0x2c1d3806e8b8f 0xe6c236406f8136)) (q (w 0x1b5c39886b90526 0x147628e800a874f 0x18a423585130926 0xe6c07c45d38066) (w 0x1bbc41386c9051a 0xe9c133846b0ba6 0xcc31480390b3e 0xa3c17440f980de)))))) (q (q (q (q (q (w 0x1cdc11c89550522 0xba601c85910e62 0xcc314846b0a39 0x3e41748267027e) (w 0x26c03785130926 0x11ac2af851c80df 0x3e613380330c52 0xa4c18284590cfd)) (q (w 0x1bc39b84c108e2 0x2bbc0eb844a88b3 0x11ac18c86cd15c6 0xe4019856d0c52) (w 0x124c21981d784ce 0x157e22c886300de 0x7b43578245092d 0x1bdc3cc8757072a))) (q (q (w 0x18a423583190d9a 0x1164133855f0066 0x44c22cc06f0926 0xa4c0b18692892f) (w 0x18a423583190abf 0x116424b82670066 0x77222cc06f0926 0xa3413280e7054a)) (q (w 0x209c00582c10ac2 0x164407c87990dde 0x11ac01c85510b3e 0xcc31482e904ce) (w 0x1be22c806f0926 0x15b436684e90015 0x1bc04d42e98072 0xdbc472819a80df)))) (q (q (q (w 0x258c0cd82e888b3 0x124c0eb831906de 0x11ac037886308b2 0x75e019862904ce) (w 0x39c0ee81cf01b1 0xa342b0800b04ca 0x1bdc3c78775033e 0x11ac01c859f0b22)) (q (w 0x366019862904ce 0x1f0413c82910539 0xe42cf8591060a 0xcf425184e4853b) (w 0x22a174c4b3072e 0xd4409e408b849a 0xa61cf838f0052 0x149419ec4c10749))) (q (q (w 0x1ae439780e5077a 0x75c1a8c00b0832 0xa417481891132 0x8ea0ebc06f10c6) (w 0x111418785d5124a 0xa40eb815f0aee 0x22640cd839f10c6 0x1bc1b782e90312)) (q (w 0x5b422741d78136 0x5ac32c430f8cc2 0x1584146840d06c6 0x5cc0e7821308d2) (w 0x16442cf82c1046e 0xe429885930c7e 0xe9c13380d900d2 0x218c0a5806f08b2))))) (q (q (q (q (w 0x8dc236439783ae 0x1cec34e87a70526 0x17bc14984ea874b 0xe416f863f0aa2) (w 0xe9406c816300d2 0x11640a5839702be 0x26c03781d710c6 0xae42808a128297)) (q (w 0x17ac151824b05ce 0x12c443581a5038e 0x11ac23a41d792c6 0xb9e13380330c52) (w 0xe5e2b085c50519 0x1b1435d819f0ac6 0xe42cf85910d62 0xe940728210874b))) (q (q (w 0xe42cf83ff0016 0x1ec2b042118296 0x1e3c0cf831b04ca 0xa321d2c7570dee) (w 0x84c368826507a2 0x14c41478173039e 0x99c23583a50b26 0x18a401c859f0b22)) (q (w 0x75c18041cf8066 0x394543830e83af 0x2c1a080390ada 0x1102187c14b0e56) (w 0x99c23580390aa2 0x1b321d2c0330c52 0xb9c37b83a50abe 0x99c23581d70632)))) (q (q (q (w 0xcc2a88629061e 0x218c0a584930072 0x49c2a441d780de 0xcc314846b0422) (w 0x99c00581cf0656 0xc3c431806f03fe 0xe5a0a5c14b03ae 0x164c15281730426)) (q (w 0x52c06c82c10a62 0xc3c133846b0016 0x16442cf85510c52 0x75c0ff80390066) (w 0x1be04d806f10c6 0x15aa06cc23909a5 0xbc417541238246 0x117c26a84888297))) (q (q (w 0x41c147862f006a 0x25fc27e83690216 0xe42cf856d01ca 0x99c23582cf0c1a) (w 0x1f5201ac0330c52 0x20c415f840b0a2e 0x47401781b30a7e 0x48c2b585b301ee)) (q (w 0x10040ca828d019e 0xe42cf83ff00aa 0x99c03780330c52 0x17a091c09906de) (w 0x4dc07b856b005a 0x48c11781c70bf6 0x1e2a02fc06f0132 0x183431c86ef039a)))))))) (q (q (q (q (q (q (w 0x18a4133846b059e 0xebc00541238066 0x3dc08e8404826f 0x1004067836c823b) (w 0x1bc04c80550ad6 0xed4307891a839b 0x73e21485e90fe2 0xe42b684fd0015)) (q (w 0x14f412c83b883af 0x264082853b0352 0x3dc0eb86b902ca 0x10a4037858b039e) (w 0x1ae4047800a820b 0x27d2047c1050226 0x8fc4b94105858a 0x12c0828305051e))) (q (q (w 0x23c39d813911be 0x162c39a87370522 0xb3c30687310e66 0x171c005408f80de) (w 0x5a441c410580be 0x1b14149868b04c6 0x17c08281a988be 0x14dc0b381ee839f)) (q (w 0xe540f680790d52 0x6a40f6c6c70ea2 0xcc314826708d6 0x1e2a0d4c06f02ee) (w 0xa4c34640898112 0x117c149868a83ff 0x2240d4816303fe 0x18a42148515039e)))) (q (q (q (w 0x23c133806f0066 0xa4c1ca81fa8353 0x136c00541cf8d8a 0x135427d86750423) (w 0x167c2b687e30526 0x11ac167860d0072 0x99c019862909e2 0xa3c11f821084c7)) (q (w 0x5b4238830509c2 0xe42cf856d02d2 0xcc314826708d6 0x117c14882630522) (w 0x4426881b28423 0xb0426a84fb036a 0x1e6436483f50142 0x117c27882110dde))) (q (q (w 0x11ac167860d039e 0x154019862904ce 0x23c03781a9097a 0x15408e81cc80ab) (w 0x23c13380390b3e 0x12bc03c40558352 0x22422f86c50e9e 0x18a4133846b02ee)) (q (w 0x5c01a40a18066 0x47601c856d12fe 0x2e636682c10171 0x25fc21180150069) (w 0x98c0b6800b0172 0x1a42d8851b0522 0x28401c859f0ada 0x1fc3a94035897a))))) (q (q (q (q (w 0x23c03780350d92 0x19a201ac0550352 0x14c2018c78f0062 0x58c3f182930776) (w 0x23c0d4803502ca 0x75a01ac035027e 0x15601a8341067a 0x474005407f820a)) (q (w 0x4dc37186bf0522 0x18a402f81cf00fe 0x15413380350066 0xe540b586a280bf) (w 0x4dc35f8771089a 0x12f40198629039e 0x1bc02f803504ce 0x4cc2af407f80aa))) (q (q (w 0x1bc02f807f045e 0x17e02a8267006a 0x1fe37581ed0f21 0x172c072835b00f1) (w 0x11ac31c800b04a6 0x1e6019862904ce 0x99c235807f0246 0x17c28980330c52)) (q (w 0x1fe037803500aa 0xaa406d81630d19 0x1d443c4876f0016 0x23e03782df0bca) (w 0x11e429c84810fbd 0x2c12983af0606 0x18e422f84f109ee 0x28613380330c52)))) (q (q (q (w 0x28414981630d15 0xd402a805f011e 0x1e203fc07f00de 0x154037803500be) (w 0x2840b2803080f3 0xd402f84bd00f2 0xcec02a806f00fe 0x1722018c06f006a)) (q (w 0xd61a583790722 0x5f42b982690be1 0x2c240fa801700ab 0x12141d4828f0726) (w 0x179c39a8737033e 0x1b5c39887330b16 0xe42c880690b62 0x1bc01986290c72))) (q (q (w 0x14743c8405f8062 0x17c314826708d6 0x1e603780330062 0x99c09a82dd09dd) (w 0x44421a884280ff 0xc5c0c0819d094e 0x20c411c82911612 0xaec15e807f0f16)) (q (w 0x170c09a84c30572 0x99c235807903a2 0x1644034861b00be 0xc401986290072) (w 0xe0c395405f8a26 0xcac1b9838b00d6 0x237c153839305fa 0x1cdc39d819f0b5a)))))) (q (q (q (q (q (w 0x186c399858b0e6a 0x18e401c859100d2 0x1bc167860d0066 0x1e4203cc05f0062) (w 0x1e4018806f01f2 0x74403f850e811f 0x1e404780a184ce 0xe42c8803100be)) (q (w 0x42c00a81068063 0x108c072897f09fa 0x17e0b984c2802b 0x1e625482c9062d) (w 0x121a018c0310135 0x8cc3e0408f92ce 0x12dc07640b98396 0xe42a8845f09b2))) (q (q (w 0x11ac167860d0c72 0xa44019862904ce 0x1d7c073828c81f3 0x12fc2a1819503ba) (w 0xa94118823d0202 0x1a9c4188021110a 0x1a2c0b0866902ba 0x144c265806f01f2)) (q (w 0xe42a8859f00c6 0xcc314826708d6 0xa44149828f0062 0x77416e82a48203) (w 0x2c0738265053a 0x1fc14686eb0ac2 0x15442cf8591033e 0x18a4133846b0072)))) (q (q (q (w 0xb1c34e407f8066 0x19fc11e8169060a 0x1ccc14980ed08da 0x1bc36b87310b16) (w 0x18e428980310996 0xc12073c0330c52 0x5c407c82bd0876 0x15b4211801509b6)) (q (w 0x11ac01c85510b3e 0xa3c019862904ce 0x5a428c40158522 0x154421d868d060a) (w 0x18a4133846b0072 0xa32082c2930066 0x2c34373851f07ca 0x1a64082810102e2))) (q (q (w 0x18c265800b002a 0x18a401c859f0062 0x144c07382670066 0xafc09a401580de) (w 0x5403f878903f6 0x1bc07382670526 0xbcc4bd40158136 0x1b421640e785de)) (q (w 0x1e9a036c0390ada 0x5c08a81a3047a 0xebc072897f077e 0x15b427884f50016) (w 0xcc31480390b3e 0x3e43c7410180da 0x287401340f98dee 0x14c42c98231038e))))) (q (q (q (w 0xa4454c40f981f2 0x1fe03f8788820b 0xff429a83511131 0x1bc00a82930cfe) (w 0xa1c08041078062 0x41c0b68661028e 0x1ae4149867f02d2 0x1bc2c587350dae)) (q (w 0x44c00a873b0e66 0xc426580f88203 0x540808267097a 0x28403f403180de) (w 0x5401c85910202 0x5604d803100de 0xfe40974031803a 0x1fe17a814a80df))) (q (q (w 0x1c4c15f826b0609 0x9dc1f540a1802a 0xc1429981f30486 0x3e607e82bf07aa) (w 0x1c9438e87130926 0x18400a803b0d36 0x133423c4101802a 0x1f3419582fd092a)) (q (w 0x91432f8567081e 0xb3c01086390c1a 0x1a6c390845f0066 0x1c94391809b0076) (w 0x8600a81010e26 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,86),(6,98967590600851),(7,1053941280395296874),(10,1523767),(11,517972787932028935),(12,72845455040316057116434461),(14,10670751790),(15,1288055334031802385),(16,131955288391726),(18,14161666199),(19,96768433127470),(20,8892389113699948421166),(21,1085496717980836020),(24,12483551278),(25,420),(26,4126092518851958152151408328100909237603287054),(27,43433863667738),(28,432),(29,1286198),(30,76171219020335034714685486),(31,1523798),(38,139104664559832),(39,9298212941231439978587),(40,134156593594569),(41,856725237389638850564774412314),(42,276878198096094069708012885209620697684364234598924294),(44,711652310115639350),(45,282281462117727569246540783638),(46,14563565622),(47,166042362306595),(48,3624255518),(49,139104395567159),(50,9298244509317235081419),(51,15839617194),(52,413),(54,481939038278918155),(55,487303459253696161310808276220360672927770),(57,1080984319642722416),(58,1450044),(60,7464236253309738527827061870297122),(61,14351922699557398528015),(63,1139542662825337045),(64,122414291183444772698447894),(66,1085458779393286190),(67,20605366676720917908702815054700265506),(68,1080992561147805795),(69,132505043869742),(70,129203287711790),(71,277330306792363168098576302114),(72,8855432571308649349166),(73,87420772081710),(75,113809051148334),(76,113810124955694),(77,114),(78,1053970420540760265),(79,7600707155339020124207),(80,837732759723302941),(81,103371201069098900751310918),(82,7343088965789655503642497999257626),(83,1085484072322039984),(84,139104395919567),(86,856725237389638826925274611738),(92,11142315362309238022189),(94,6936818032266620067982),(95,810742502202130478),(97,16443138203),(98,120960977551507),(100,1085497817961938990),(101,14020088508102268911645),(102,4949452702198146668784348896100498),(105,76473302833720013427794067),(108,1657386792527921199),(115,9335151512112833700045),(116,927820691297132586),(118,503677388511103851826673063300294013976610),(119,14228750536),(120,47834259308566),(121,132503701921838),(124,34156065564249302027722781),(129,29058629680),(130,59485224696296469153621115415109615650),(132,50029859618835),(134,37783175096029308653264927),(139,1058448727440834699),(140,58830449360938),(147,129207314407563),(156,4612203994514123972650),(157,7583793169),(158,16174882992),(160,93469629595694),(161,76170370389031857075880091),(166,157232243359766),(167,157232243359758),(168,157232243326990),(169,16107331696),(170,16980353224),(172,14228791503),(188,810744701494034478),(189,94018043199622),(190,264949393471234821048244518918),(191,6493501639416145502230),(192,14905419600110310195234),(193,16174973137),(194,16980476117),(195,1787947744971800582),(196,1777868),(197,1823976541990764550),(199,1841990940500246534),(200,14564294809),(201,194620672491619),(204,255045873156951779398740230154),(205,1139543212648136782),(210,1139540462795325640),(211,916177787546131378791088799762),(213,26391433527334),(214,132506923425997),(216,914293953456300074),(221,1058448728111824942),(222,9335133493865228107976),(223,118761216082077),(224,14698619082),(228,8634071641874446803144),(234,986402131404865678),(235,3691241498),(236,10994736881380184383498),(237,247613398103517339262421909510),(238,1751918947952836614),(239,1085496717980688557),(240,842267148361449518),(241,129205167022126),(242,517973337956999210),(243,9335137998015013806219),(244,2213875024314985824270),(245,1053936882281431087),(247,83566574952471),(251,2080555022),(252,1612416773058781222),(255,128653061865527),(256,98968060395688),(257,130304208887976),(258,132505916866772),(259,995415378242396298),(260,96768164479022),(262,193140409412957761349448032266),(263,14942272545964605792262),(269,9335110974765364846745),(273,4169319978016350355473),(274,97318255845422),(275,6494019618801819115566),(276,132505983983792),(277,1085466478256726062),(278,1085484072321990798),(279,8634058125025700208686),(285,932332544376094855),(288,121510733422799),(291,2271877479334687806636249575604240),(292,9039958558289265844311),(293,132503030800430),(294,132503030603822),(296,132505044066449),(297,13651644576718465384498),(298,131953274781743),(299,139104395919438),(302,132505379938511),(310,143617366974359995321851920390),(312,411077715827796721407849408258558233034758),(313,12081062034),(317,43433863667734),(318,1135011021960085660),(319,139102986330258),(321,15571067069),(322,14832853192),(331,1139543212648005808),(335,50032745373715),(336,8634004031248475471914),(339,13577366650333239574575),(340,103367400792108542871592982),(341,14942074387581001416719),(353,111611974221965),(358,108816532138533191453835302),(359,416),(363,8670956116774760177821),(364,139101979762861),(367,428),(368,995414828620832910),(369,960756330245085939323191918626),(370,321),(372,1085496716705767470),(374,1058462474557309063),(379,15772360911),(380,8634058074994229567538),(381,1058466322848104590),(383,103371201285271682865094678),(384,9335137998015014060238),(386,491568),(388,19109822904840388723010964683852341270),(389,14315231909132372639788),(390,7600770183187707256847),(392,1062978719843835950),(393,120960776306895),(397,463918595677175822),(400,8634058125023820988487),(402,76167639856504654887510058),(403,62871780364720491245666350),(404,63779392733266),(406,1548336),(407,1058448727105191982),(410,2213875024314985824278),(412,12175256455500821782538),(415,1085496717511073962),(418,11437499269896189689875),(420,936862535503831086),(421,12323479003402921959438),(422,684627416971264055),(425,43433930907679),(428,1085495067505139758),(429,196818420490275),(430,113813212414094),(433,14351814606019314769930),(434,70730204160208885702017159),(435,9298244509318241452204),(437,24832065637),(442,139100771688494),(443,1504246261309063182),(445,1825612476385536330874805383479311),(447,6604650535400697315462),(448,130869909538296972991258638),(454,1080994218401956027),(455,132505111175214),(460,1058459725644046478),(461,450385803542257681),(462,15975330753636013957137),(468,175929444237359),(469,119850391560214),(470,1441220607818981405),(475,623992510003771162463199420446),(477,684626315781218328),(480,856730677555827116400691798094),(481,93699351326417599825436694),(482,8670987630975223283758),(484,517972787999858726),(486,9298240006267967332398),(487,71031734548761351438811182),(489,120411087610010),(490,32438411845661),(491,4169414546461900922894),(493,34156139364758386114945066),(494,9298244509318241820880),(496,139104060244156),(499,12618500774807896514642),(500,3813583975953095399874167421898407295639011343),(502,1540278906820018198),(507,247603725516224686323537100806),(508,196819494387753),(509,752164366870962246),(513,1558296054712647706),(515,936862531476611143),(516,1062963870932803631),(519,113809185431598),(520,14630977626),(525,1085497266461343889),(526,21475328048),(527,58830448975883),(528,270241818246070289),(531,842268248410013742),(533,7261870192064704909931283600498710),(535,103366957998188231465033759),(536,9335137990317962666160),(537,9298240006267967594703),(540,1058470170803527726),(542,10552186184589137010719),(545,1625818158386462726),(546,1135028616763613340),(547,9297870661063897899023),(548,8634062628074497917066),(549,2080587798),(552,166029410197518),(553,442396),(554,1080950781651591198),(556,1139543212648317135),(558,10604445719),(560,130307833077937),(561,8855364983772758269967),(567,2028377149487147582856308617043978),(569,202317723639856),(574,12618257541945044385871),(580,112443752373284640605503538),(583,4169414564054959407135),(584,131957033337000),(591,1080949682743943196),(599,3691241495),(605,86868264411159),(610,1548465),(611,1135037413930541228),(612,4612167936025190154257),(615,792727002435403815),(617,1657386792527921200),(618,13356005718149585920045),(619,711648461556473879),(624,1080950781651681310),(627,6845300752),(633,15975330754186642186254),(636,517964540790104090),(638,1288077325875011610),(643,424),(655,517972787932479526),(656,2150190451166623591223145204506647),(660,66194370739048437453832234),(662,927820693914247194),(665,32989308665882),(666,1135039612953780431),(667,1053921485226065969),(668,119856968712247),(672,93469830922286),(673,14315123789751604543522),(674,1053958323831988271),(675,93468018917422),(677,3449143),(678,981886976972283931),(679,3514655),(680,3547451),(681,463901001343385614),(682,1139542662825083061),(683,70730204160225929273098286),(684,102814673100846),(685,932341891030114350),(686,792727003308638254),(690,71032730812578761746235438),(692,463901001410535438),(693,932332544376094766),(694,3547423),(695,6936818029517639565358),(696,12212194965348715659298),(698,3187043),(699,936862535235395630),(700,936862532081082414),(701,3186987),(702,846779545893888046),(703,517972787932512298),(705,8080516174183534911534),(706,842260551560159278),(707,8633918497493259206703),(708,14161445043),(710,72846451538343741617324062),(711,128104917188654),(712,3547439),(716,128650578780214),(717,1837530227665338408),(718,62266173720758956741148718),(719,3547447),(721,1058449279075696686),(722,1058448728715903022),(723,113812003971118),(724,1085460428459401262),(725,1058448728581586990),(726,13208332681418425950255),(727,86871619592222),(730,114912857038895),(731,3547457),(732,3318099),(733,11879292957),(734,1612416773058781282),(735,98967590600806),(736,1058448726299820078),(741,916146359275120907338318757918),(742,132505044304014),(743,916146359275057856943535570960),(744,3514703),(746,114363102060679),(751,9298240006267967348906),(753,270248416456818714),(754,3514711),(756,139102919475354),(757,1139543212648112304),(759,3514715),(762,14315123789751940145186),(764,8117540287063797440660),(767,3481959),(774,3416427),(785,1053957225595887754),(787,3416435),(788,3449203),(796,3449191),(804,8634062630277010899082),(817,927828394320977935),(828,684627416971264024),(829,810742502202212376),(844,1139543208419901470),(857,129207784521837),(872,14905419600110645796898),(874,80273610948662),(886,1134993977985441822),(890,9298001285247925452954),(895,986403780672577695),(898,1058470171944542378),(899,102816485294234),(900,98967590600758),(976,8634058125027780444298),(979,8389001245),(989,109412029908202684592807978),(992,11142297321521979711530),(995,1085481319381712967),(996,1711436585126035516),(998,113812742217870),(1003,1139543212648317130),(1016,1139531116141191322),(1017,3481903),(1028,3416445),(1037,3416411),(1043,131948911910951),(1044,8892384605701469175984),(1051,8633787858466026315806),(1056,8634058125027579117706),(1058,1139543212648104124),(1065,10201784459),(1071,990912328639144095),(1073,227),(1074,129207784136843),(1077,1139543212648317098),(1081,139100838338653),(1082,990912328639144083),(1083,3481963),(1091,657603620183785518),(1092,16443400338),(1093,1085481323139809415),(1094,120410483581133),(1100,132505916866767),(1101,1139543211574493391),(1104,131951059410991),(1114,104576695564619044209549341),(1117,1914056233065988110),(1125,139104597270716),(1126,648548036309671951),(1135,13356005721448725102666),(1140,842260551895662646),(1145,10551947485560401289245),(1146,132505044336775),(1148,8670987648019868237962),(1149,114363102478536),(1151,15906570445),(1154,114363102462027),(1158,891425031278863905493223014470),(1163,1288072926217846801),(1164,103366643761299),(1174,13651153627726985224245),(1178,16443138194),(1182,1139544860908806301),(1184,9298240006267967471818),(1194,7583793199),(1195,132506990485703),(1199,130305953980587),(1200,168229171781655),(1201,1085496717980950733),(1205,102815746965650),(1209,247605539200129040543652315146),(1211,927828390495969310),(1212,8634067138824843673804),(1214,12618090908207934595091),(1215,1288077325875011598),(1218,175930249535536),(1219,1139539913106481325),(1220,139102986395829),(1221,103366643843242),(1225,9298244509318241714379),(1226,10551929455767118389273),(1228,936862535436583047),(1240,11031603344631304355874),(1244,29922832695026112912244742),(1246,986404327542382734),(1247,120410080493714),(1250,14564253830),(1251,132506990543049),(1252,129207784546474),(1253,711647911263723535),(1261,132505849766095),(1267,810742502202261534),(1270,1139539913509134509),(1274,247606446115881703097323814922),(1278,9335151511563211866284),(1281,8892141388778314014750),(1283,139104060137653),(1287,1058466322915647630),(1289,1139544862318485692),(1293,1085482419764977679),(1294,1135039612953428137),(1297,927828388281180175),(1306,1135020364117237831),(1307,70730204160226477888061574),(1310,1085481323139948679),(1315,139104060399804),(1320,14564319434),(1326,1139513522210095258),(1327,1053944571010342955),(1331,10200801303),(1332,1085495067438088337),(1341,747805852612901954708832616486),(1346,132506721845393),(1348,123323641973908741550309414),(1353,132506722099376),(1354,14698537165),(1356,59485224696296469153607600217912557602),(1360,134156593594537),(1365,1049437680767467574),(1367,936862535503691847),(1373,10201726992),(1376,8855419025868774957083),(1380,119852807479319),(1381,981871590655615111),(1383,79168461479983),(1385,9298240005716868702286),(1386,1080962878159519856),(1387,9298244509318241558704),(1388,936862535504150543),(1391,108203104088588605979025455),(1412,1360149213027319846),(1414,203417369329699),(1426,121509928026254),(1429,12765664862997775466522),(1431,76171219020328988810018988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62080ca371081 0xa438d8445120a 0xdbc0cd87290e26 0x6241cf869b08b6) (w 0x5401d802105d2 0x9842b8401990c6 0x126c15184ab0672 0x9a014c4d503ca)) (q (w 0x43c50e8029038e 0xb0426481b50462 0x1ca42a8860d130a 0xe4167806d0b62) (w 0x1742cc806904ae 0x1c8c38e86d30e26 0x197c04d80150e42 0x54010836f0116))) (q (q (w 0x6600a80610032 0x2552010c38b080d 0x9e01d869b057e 0x1a6c24980a10135) (w 0xfda014c0150076 0x1f403b80d1052a 0x7a419a8233046a 0x19f40148a5f0bc6)) (q (w 0x3f4210865f02da 0x1adc01d869b057e 0x5438986d30e3a 0x18cc24440298032) (w 0x1f403b82ab04da 0x1b613c807880c3 0x1e61b781ad0335 0x1c92045c9930709)))) (q (q (q (w 0x9e00a8713004e 0xafc1828165159d 0x28600a87130d36 0x66014815f0032) (w 0xafc2ff845f00dd 0x1a6c28380f901fa 0x1c7435b803b0e42 0x1c9400a87130da6)) (q (w 0x299a014c031002a 0x3f402d852d02da 0xec38b869b007e 0x5438986d30d6e) (w 0x1c8401483ff0032 0x5b402c4029802a 0x1a6c15f82230cbe 0xec38b871b0a9a))) (q (q (w 0x5438986b70e4a 0x9c01880290032 0x9dc48b8246804f 0x14cc2b681f3036a) (w 0xafc01c83d5060a 0x1c7438b869b01fa 0x6400a87130da6 0x9e0b480270996)) (q (w 0x1c5c34d80fd006d 0x5a400c80150e26 0x265433e4019804e 0x54389803b0d36) (w 0xfc00c80390ada 0x57c00ac0150d6e 0x1a14154868a8033 0x179417f40278d02))))) (q (q (q (q (w 0xc400a402985be 0x6405080148063 0x28d428f40158062 0x5200cc78f0f2a) (w 0x102c13f40318536 0xd0c4318438807f 0xfc4b54059802a 0x31c069403f802a)) (q (w 0xfe00a803f1232 0x25fc07b806b03a9 0x4e4195872909fa 0x192202dc00b0afe) (w 0x1c1c15b85590b12 0xcac0ea406f802a 0x25fc254806b0932 0x15b402d87210f1e))) (q (q (w 0x2c28388770072 0x1e2c0d889be80b7 0x1b32039c01500e6 0x16c36280a18272) (w 0x540e3811f00e6 0x346137801480e7 0x52069c2d10029 0x4b400a40f983c6)) (q (w 0x41e095801481fb 0x52085c11f0029 0x49400a410f8252 0x44e08d80148223) (w 0x5208ac1210029 0xacc00a411b855e 0x47e15a8014823b 0x52090c2b10029)))) (q (q (q (w 0xadc00a412385aa 0x4a601881d8824b 0x52095c2d30029 0x151400a412d855a) (w 0x4ce4c38014825f 0x5209ac9890029 0x21d400a413791d2 0x51e48c8014827f)) (q (w 0x520a5c5590029 0xc44b0415d8aca 0x5c6213801482c3 0x520bbca070029) (w 0xc44b941a38ade 0x6b601889f48353 0x520d8c03114f5 0x15f400a41b394ba))) (q (q (w 0x7362c18014836b 0x520e7c03106f5 0x1bd400a41d18b0a 0x78e2c3801483b3) (w 0x520f4c98b0029 0x169400a41ed8b46 0x7ee42f801483e7 0x52108c3c50029)) (q (w 0xc4400a422385ae 0xf601e8014847b 0x520ddc1bb0029 0xe3400a4117822e) (w 0x91e16c80148487 0x52130c6ff0029 0x16ac00a426393da 0x2f605e801484cb)))))) (q (q (q (q (q (w 0x52133c96b0029 0x86c00a41df83be 0x9ae1e780148437 0x52136c93d0029) (w 0xf3400a426f8b4e 0xa1e1ba801484ff 0x5214ac7070029 0x3cc00a41e183c2)) (q (w 0xa6e2e0801481e7 0x5214ec32f0029 0xc41f4401583ce 0xa8e018852083cf) (w 0x2fa018c03100c1 0x4ec32f40618a82 0x166427a413b8e4a 0x2ce06e80b3016a))) (q (q (w 0xa9614a817100c1 0x13f44bf80f700d6 0xa3403584ce855b 0x167c2b680e512fe) (w 0x222c44680ee855f 0xb6a158c09704ba 0xa54063813f028a 0xd6209fc1ed04ce)) (q (w 0x18420b858f06fa 0x494063822b001a 0x3cc133806f052a 0x51626281cc80c3) (w 0x97411289c5070d 0x2a41e980a70562 0xd844bc42b18fe2 0x123421884e3018a)))) (q (q (q (w 0x4840d9800d0496 0xc0c1fd8084818b 0x12ec39187170daa 0x15b4296844b09fa) (w 0xd942ad40858072 0x24d44fe4097812e 0x1c8409c87288567 0x1c6c3dd8716856b)) (q (w 0x21940ae42b78e42 0x51c159811a8577 0xaf60fa841c8567 0x112c2f78b2b1591) (w 0x57215fc00b05be 0x24320aec2bb0296 0xb061b1820d0c06 0x572150cad30541))) (q (q (w 0x25fc005415d90c6 0xb4612d8120858f 0x117c04585bd070d 0x3409581b48117) (w 0xd3c1b0852e801b 0x2643d083490392 0x4ac23083e08257 0x26408080970f42)) (q (w 0x155c0168100812f 0x264137856b053a 0x3ba0dac15d0257 0x116a0acc1591332) (w 0x812169c4150c46 0x2a4a16ac183165e 0x28436342d78b1e 0x4e43b740a18d8a))))) (q (q (q (q (w 0xb663b8876d0eea 0x1b1c35d87bb0d7d 0xb2c20e42db8d8a 0xb2e01d869b0e52) (w 0x25fc56480ff08a5 0x153c00581f7029e 0x22d438b40ff85be 0xec391869b0e52)) (q (w 0xad439242dd8e36 0x28436442b58e46 0x19ac09c86688143 0x7bc0b684470cda) (w 0x153c0a7844b122e 0xad415080a105be 0xade15b87228273 0x994565816b04b1))) (q (q (w 0x50214dc29b0a82 0x9bc2a38841005e 0x30c21f826c8283 0x4c60a3811b0262) (w 0x1ac01d8acb0201 0x9bc07b814f09fa 0x5b422e403b8016 0x406005852d0896)) (q (w 0x30e08d80c31195 0x5ba08dc2e50595 0x102c26e845b0322 0xcfc08584a5047a) (w 0x51e07c81cd049a 0x112c2db80e50595 0xc841f641918072 0x436086878e839b)))) (q (q (q (w 0x9b636283b70d75 0x129411e803f04fd 0xc4a172c0f903e6 0x124203fc07f0852) (w 0xf6428880f50386 0x109420980251112 0x6240f0815905e2 0x14dc3d340f5952a)) (q (w 0x54c02d86a90f2a 0xad44bf806b01ea 0x2c16f854f038e 0xb9454a818900fe) (w 0x3d60b6816910c6 0x47415682b90275 0x2c16f854f01ea 0x1bb427040f582da))) (q (q (w 0x1fc0b4816d01ea 0x218c1728a950312 0x1aa42dd879481eb 0x24418f805b064e) (w 0x1f3422d82c3050a 0x62403f83a102d6 0x75443182e5152a 0x16e15281c702e2)) (q (w 0x16c0b7807303fd 0x1ac15281c7056a 0x1fc16f854f02a2 0x218c1728a950312) (w 0x1ada02dc0f508ba 0x16e07a805b0b5e 0xa84005842f0879 0x5b41698429056a))))))) (q (q (q (q (q (q (w 0xb7c2f2854f07fa 0x71c0a58649076a 0x1ce43182e500de 0x2461f783e70015) (w 0xc0c0e780cb0f11 0xfb40578153146a 0x112c0a8800b0892 0x20241ff807303de)) (q (w 0xb3c3138b0d0a9e 0x10a415082b50832 0x244169806f038e 0xb7c2f28649076a) (w 0x16c43182e50296 0x24416984290142 0x192403783b5038e 0xb9416f85e500b6))) (q (q (w 0x18202dc14b10c6 0x1be02c85350562 0x3e40f9886b027d 0xa12039c0f310c6) (w 0x48410282830916 0xf1c06385e50122 0x192422482df076a 0x52c02d806f00e6)) (q (w 0x2840eb82b480b7 0x1fc02d80f7038e 0x1be02c8a950312 0x8c40c886ed0205) (w 0x62403f806f0aba 0x1640058a950072 0x16c083810b01ee 0xecc191851080b3)))) (q (q (q (w 0x30c22d85230156 0x9fc2ae840b0312 0x3e425289c9047a 0x70447f406f820e) (w 0x4e2039c24312be 0x71c0968073148e 0x16c02c806f01ee 0x514159407390c6)) (q (w 0x16c02c806f050e 0x402039c07310c6 0x12c0d4407f81ee 0x1e9c46f828f047e) (w 0x1b3434a88370522 0x1adc36380a10d92 0x1cc03f86c10d8a 0x16403782cf0c1a))) (q (q (w 0x12e02d810b10c6 0x16629a89db1135 0x11e411884810079 0x25dc2ff88370f4e) (w 0x1b1434c86cd0d2a 0x2c02c80850a0e 0x3f402580f3028e 0x16c07b810b020e)) (q (w 0x149c22d404b90c6 0xa740f6805b86fa 0xa6c02d813080df 0xd1c0c484b900de) (w 0x272411e815d04fe 0x16e43180f9094a 0x6f41f782f50625 0x1e8417e81550146))))) (q (q (q (q (w 0xb42037c00b1082 0x3fc27085cb0572 0x2c037806b081e 0xb7c2f282cf0c4e) (w 0x1ce137804b00b6 0x3fc072806b0399 0xb6405082b5077a 0x2c13782df0bca)) (q (w 0x1ac07f85ca80ff 0x71c09282a504b6 0x189c039800b00fe 0x1ce025805b059e) (w 0x216090824913f9 0x9140b688f30ccd 0xc145608027093e 0x21415c81230526))) (q (q (w 0xb6c005810101ca 0xb3c30681c7056e 0x16c16f85e50a9e 0x21614380730096) (w 0x8c40a482af0755 0x172c182810101fe 0x47412d82b90016 0x189c01c8085024a)) (q (w 0x1cc025805b059e 0xaa40868788810b 0xaba048c2d90542 0x47412d82b900ea) (w 0x2440e38039024a 0x179440d82dd01ca 0x1cc042800b05be 0x9b4025805b059e)))) (q (q (q (w 0x12c02d8073010a 0xcb4439832880e7 0x115441b83bd0806 0x2c01d86c50d7e) (w 0x206c137806f081e 0xb7c2f2854f059e 0x1cc07b804b00b6 0x2c080805280df)) (q (w 0xb3c40d806f00a7 0x1cc07b804b00b6 0xcdc0d684e080df 0x2cac148825f081e) (w 0x1b1c35f85cb0282 0x1fc01d81c70d6e 0x189c40d800b06d6 0x3dc16f854f059e))) (q (q (w 0x1cc07b806f00a6 0x12c02d82cf1036 0x143428580e68077 0x2a8405f40538312) (w 0x1440aa405b826a 0x13407f806b00b6 0x3cc025869900a6 0xa54115404d8076)) (q (w 0x14607c81f305ae 0x16e0e4809d07b9 0x16c44c806514a1 0x134025805b873e) (w 0xf7c28840658076 0x1440a180c91132 0x3e44e4823d05ee 0x12c431839f00ca)))))) (q (q (q (q (q (w 0xf8a028c04d0076 0x96c1e581210502 0x5e40bf8509000a 0x3cc01e8a1d0b3a) (w 0x206c16e83b10306 0x3fc0808149059e 0xec026805102ba 0x140c288403d8096)) (q (w 0x19612584df017e 0x4840ee82e30031 0x96c13481950832 0x82401e801102ea) (w 0x19450e859d02fe 0xb74020814900d6 0x206c079810101fe 0x2c01c85b71012))) (q (q (w 0xb3c313804d06d6 0x60c025805102ba 0x79a00cc03b0762 0x111c21e835b0f4e) (w 0x6fc118824d0782 0x116c26389c709ca 0xb3c40d80f30032 0x17fc16f85e50a9e)) (q (w 0x52401483ef0a0e 0x57413680ff0202 0x12c01d804d0016 0x9b408080f700a2) (w 0x12c026805102ba 0xee0e3811c8033 0x9fa00cc0190135 0xe7c12c813310c6)))) (q (q (q (w 0x6ec1328577164a 0xf60b2809904d6 0x9f2020c1630031 0x7cc0f6815f007e) (w 0x129403381b50422 0xfe07c801910c6 0xfc087803d0575 0xf600c808d10c6)) (q (w 0x15e418e82830345 0x7ec12082850aee 0x64095856b004a 0x107414983ba804b) (w 0x54c09082b9007f 0x1924224801d018e 0xe42db81650296 0x13642981d08097))) (q (q (w 0xf401280410095 0x143416a404b8032 0xf1c062822506ce 0x18422480c7137a) (w 0x104026864901e6 0x12c012803d0032 0x33c14980268083 0xadc049804b82b6)) (q (w 0x2c13381c703c2 0x141c43b82df0bca 0x6401e80250082 0x9c149813a809b) (w 0x56c05e80cf0572 0xada028c2df0bca 0x4840e382b9007e 0x21dc01c85b7024a))))) (q (q (q (q (w 0xd4129403f8a0e 0x144035803f04b6 0x17440b2804d02a6 0x58c019862905be) (w 0x2c012803d0082 0x12a01ac09b0032 0x6ca01fc2df0bca 0xe2c1c7800d01a2)) (q (w 0x174402982570696 0xf22006c03d05be 0x9c345868d0512 0x89456b82930902) (w 0xb7c2f281250242 0x8041158a1c804f 0x1ac006802701a2 0x2c026801d007e))) (q (q (w 0x58c04d8041004a 0x6401a80f3007a 0x961498680801b 0x36c144851f0d15) (w 0xef427c80f1009e 0x4b404b805b05b2 0x58c00e82fd038e 0x2c2ab822f0136)) (q (w 0x43c088811301ee 0x76006803d0032 0x1d4422f83bd0651 0x76a013c74f0e92) (w 0xccc34683f307e2 0x2cac052847d06aa 0x9c29c83bd09f2 0x13dc17c817504d2)))) (q (q (q (w 0x4b40f089fd0022 0x21dc2f28115038e 0xb7c2f780ad0a0e 0xcc314836b01ee) (w 0xf400e8163021e 0xa1c00c800b001a 0x19e411882268023 0x34c149841d0cf6)) (q (w 0xe42db82b30572 0x45408882870022 0x3dc16f85ef015a 0xf400e8163021e) (w 0x4600c800b001a 0x13e45958331009d 0xb7c2f780250a72 0x106427c8538804b))) (q (q (w 0x221c2d48007026a 0x94143801102ae 0x3dc00580ad02c6 0x17bc08a81110226) (w 0x34087801d05be 0x3604d8019007a 0x112a008c2b90075 0xb7c2a7814f0026)) (q (w 0x6615c841c8027 0x2c2410e87c10619 0xa8c0a7401d8472 0x1f04273402783ee) (w 0xa4c01d800d0472 0x17c1cd89550572 0x8e423985070fe6 0xd600680690c36)))))))) (q (q (q (q (q (q (q (w 0xf6c23b897d0061 0x8e4034861b01b2 0xf628387f31612 0x6040cc80df0101) (w 0x1fcc584803d03fa 0x1dc4aa82790a0e 0x8e423980390702 0x6bc01d80690c36)) (q (w 0x98c38d87090016 0xd4390871705f6 0x218c1a9838100d6 0x17942a780390a26) (w 0x17c167862705be 0x255415c85070fe6 0x1a430d823908e6 0x26c40d8403d801a))) (q (q (w 0xa44020c1f5007f 0x1b1435b819f0f82 0x1fcc02f8493007a 0x11cc4aa82790a0e) (w 0x34034861b0472 0x71c05b8528807b 0x42408e844b0e36 0x166439180310166)) (q (w 0xe42898381006a 0x1fcc02f82cf0c4e 0x255413c82b90a0e 0x1a430d823908e6) (w 0x1f02018c03d001a 0x1b1435b80358076 0x255411c82b90062 0xc600685070fe6)))) (q (q (q (w 0x1b4401ec2710609 0x3940408109051e 0x1dc456a800b035e 0x118c03e82fb04c6) (w 0x153c3f9802700d6 0x1bbc43182df0a0e 0x1e2c39286c90efe 0x124c018800d104e)) (q (w 0x17fc05c80ec8097 0xb3c28386270fe6 0x1e2c02580890f22 0xc4377877f0e4a) (w 0x602018c00d0a26 0xb24025c76d041e 0xa243c784330896 0x25540d587c1003a))) (q (q (w 0xf5c03e828f0522 0x1a430d823908e6 0x7628387f300be 0x218c4aa82b90076) (w 0x13611c82ca8077 0xee03485b10076 0x10c027c57b0251 0x87c16482c50a86)) (q (w 0x8e44aa82911612 0x1b1435b86cd033e 0x1fcc01d86b10d82 0x1e3a01dc4930a0e) (w 0xd4028c78900da 0x8e44aa805f0572 0x141c3f980690c36 0x1ac0108a22806b))))) (q (q (q (q (w 0xa9c46f82190a3e 0x166415a872307ae 0x1b4c38e87210e52 0x186c167860d006a) (w 0x2b6435d402180d2 0xdc410f832b006b 0x8e446f82fd0716 0x67c41b851f054e)) (q (w 0x1b1435b86c70d9a 0x183430d87f30042 0xec16780690a0e 0xc1416481b08043) (w 0x61c15585810da2 0x1dc44a0832b053e 0x1f403b84330732 0x124c013806b08c6))) (q (q (w 0x1bbc1cd866d0f32 0x141c3f9877f0d92 0x1e4405c81048077 0xa3c01d805b8112) (w 0x141c2a787f30bfe 0x1c943c5882705be 0xc401086ef0efe 0x5f2010c00d10c6)) (q (w 0x38c11a83c908ce 0x7dc2b480270166 0xa3c31482df0a9e 0x13ca018c1730066) (w 0x17aa030c2190426 0x66c0d283530462 0xac25883010d32 0xae006845903be)))) (q (q (q (w 0x19ac00782510ea1 0x1b6c20d865a801f 0x7942338087094e 0x8c40078adf0a3e) (w 0x154c3e0808300e2 0x119c0764065833e 0x3c22f8adf0172 0x5cc018808300e2)) (q (w 0x1fcc265819f00ca 0xcc31485070bfe 0x1d3c257827a801f 0x16fc1ce866904a2) (w 0x18c00786e70eee 0xc2a007c0390a26 0x4640d0835703ba 0x141c3f9822103ca))) (q (q (w 0xb34183844280cb 0x8cc03282130a3e 0xd4c058841f046a 0x95c01b827b0106) (w 0x1c8402e85990e46 0x144c265800f0da6 0x1a62007c5070bfe 0xac00786b700c6)) (q (w 0xae0108863001a 0xb7c2a78451004d 0x4a2013c5070fe6 0x2a22023c221008e) (w 0x38c0db81d3031e 0x7dc2b485530166 0x67c23d80330c52 0xfda031c5070bfe)))))) (q (q (q (q (q (w 0x46400b84ad008a 0xa32022c55303ca 0xcc2a5819f095e 0x6e41664065801a) (w 0x2a033c19f08f6 0x286c1c3406d81e2 0xf2037c06b001a 0x19c23282910bea)) (q (w 0x132c15581dd0c0e 0x9c3f9807700fa 0x19412f82690926 0x340cf85070bfe) (w 0xb1a01ec06502ea 0x19a2039c2df0a9e 0x20c038874f04a2 0xf42df807300eb))) (q (q (w 0x218c01081df001a 0xddc54986ba807b 0x1634252838b0656 0x15a42a98231038e) (w 0x77c4f3848d0d8a 0x107400881aa80e7 0x196403485b1046e 0x286c2c6401184a2)) (q (w 0x279c00886631406 0x1744039819f03be 0x8401e86c505be 0x18a008c00d10c6) (w 0x1fcc228802708be 0x1f1c036403d8a0e 0x19c22f84ed0cd6 0x5d413482ab0c0e)))) (q (q (q (w 0x17fc26584af00ca 0x34038806b0a0e 0xfe40be804480c7 0x112c14680b704ee) (w 0x2b7c28f83150582 0x1d5c3a586db08be 0x20c03b80630ea2 0x132c0cf803d00fa)) (q (w 0xcc2a585070bfe 0x25fc3af4045801a 0x18e02282df0a9e 0x1394105820303d1) (w 0x19a42df83a3049e 0x20c03880750e9e 0x18e006804500c6 0x154c0db81cb011d))) (q (q (w 0x286c045406d8ad2 0x1b1c00685070bfe 0x2a039c06b0d8a 0x1ce039807592ee) (w 0x16b418a892d00da 0x1b1c366883715be 0x18c35886c10d8a 0x141c01985ff0c52)) (q (w 0xac265800d0022 0x8c454240118042 0xe6c32f803909e6 0x94451186d30e3a) (w 0x1c24555839b0cbe 0x1c7436984cb03be 0x58427840638d6e 0x1c740f8819909f6))))) (q (q (q (q (w 0x42ca80330c52 0xe02000c6d30342 0x1b4c3848a1d0462 0x63c2cd407f8e3a) (w 0x87c00d8315036e 0x1fa040c51f0792 0x2cc20f80810002 0x1b4c26581f7029e)) (q (w 0xb7c2a780390e52 0xcc31485070fe6 0x639185990e42 0x233403fc3a30115) (w 0x4042c06b1446 0x141c2ff80630e46 0xac00887210d6e 0x60108863001a))) (q (q (w 0x6ca008c1c70529 0x86a010c06504b6 0xa4c06c868b0902 0x5dc25380210f16) (w 0x34034861b0002 0x76431801c8043 0xb7c2a7819f0075 0xa540e3801d0f16)) (q (w 0x413a88630042 0x13c2a1401d801a 0xa440208b088043 0x67c015c23912aa) (w 0x1ac436086c50d92 0x1fcc0008275003a 0x76249800d0a0e 0x129c288848109a5)))) (q (q (q (w 0x66201dc1770a02 0x71c1958b09053e 0x1ca414a89410592 0xbec1cc871b0076) (w 0x1ac03b8a23119a 0x1c9411c895507ae 0x1c7439086b700ba 0x9d4431801d0da6)) (q (w 0x1fcc034861b0002 0x83200ec00d0a0e 0x34c2aa4041862a 0x123c1068308809f) (w 0x119c0e98173090a 0x141c2ff8adf062a 0x82031c19f0a3e 0x11cc0fa806300ee))) (q (q (w 0x17c1488b090062 0x1a430d823912aa 0x860cf85070fe6 0x84377877f00b5) (w 0x17fc3f98275033e 0x155402840318a0e 0x1e2c11c89550572 0x1a430d80310dce)) (q (w 0xa3405a84f48063 0x15a400b817d04d2 0x2b7c24282391612 0x1b243638837033e) (w 0x9d401886c10d8a 0x152c28385ff0fe6 0x147a018c0330c52 0x1841c5832b155e))))))) (q (q (q (q (q (q (w 0x1ca415a82a711be 0xae40358a230aaa 0x1664391895507ae 0x1c7439086b70e4a) (w 0x21dc00e80310da6 0x1a428380390c36 0x6aa00ec001001a 0x22ec2834031833e)) (q (w 0x53417d804a80a3 0xa2403582c90e9e 0xd4c2a7819d032e 0xb7c0d58051060a) (w 0x1b9c0008275001a 0x12e3c786c50eee 0x374145820f034d 0x85c0fb897f029e))) (q (q (w 0xb7c2a785b9033a 0xd1202dc0330c52 0x88403b82ab06c6 0xcc3f9854b00b6) (w 0x17d42ba81930a0e 0x9d4006804b0da2 0x1ddc37384930002 0x12e00080110d8a)) (q (w 0x402584b102ed 0x6408f404b803a 0xc40e3806504b6 0x6600680690b62) (w 0x16e53481f900dd 0xbf413489b90b59 0x413a806f00ca 0x8cc11a807700fa)))) (q (q (q (w 0x141c2ff8493004e 0x3400e804b0032 0xd8c13483c280c7 0x1d2c36885f50556) (w 0x9d400c80630db6 0x20c019854b0002 0x124c025802700ee 0x3741a24019801a)) (q (w 0x340088030804f 0xe8c24e83848023 0x38400540638836 0x1aec03d8269051a) (w 0x71c2a9806b00c6 0x8dc2fa8659052a 0x413a80110462 0xcc2a5819f003a))) (q (q (w 0x1b04358800d0096 0xbc411140118032 0xc6c0054019814e 0x258c00c87170097) (w 0x3ec024871b0d36 0x340d08199041e 0x1c8438e86d310c6 0x7dc0a780b1008e)) (q (w 0x1fcc16f854f0926 0x16a00cc00d0a0e 0x15ec00c8a23042e 0x1b442fa82330cbe) (w 0x9d408d82310736 0x1c74369801d0002 0x1c8428385ff0d6e 0x8b200cc00d0022))))) (q (q (q (q (w 0x21140358a2312ae 0x71c1188505043a 0x21ac25882971426 0x141c3f9801901a6) (w 0x4431800d0022 0x65c2374011803a 0x87c0fb81cb03a6 0x6628387f300a2)) (q (w 0x604155897d0ebd 0xbf418282910592 0x1d3c33483a3070e 0x64035808300e2) (w 0xb7c2f28275001a 0x11e3c787770dce 0x1a2c07d81670d4d 0x7dc0a780d506c6))) (q (q (w 0x12637382df0a9e 0x12410b80270555 0xe6c36885f50cd2 0x413a80470093) (w 0x34019854b003a 0x1e2436287770dce 0xb8412b40478022 0x19a41d1805b826a)) (q (w 0x1ac04180710e9e 0x1ddc37382750032 0x1b143c480470092 0x413a86e70eee) (w 0x44019854b003a 0xaf40944019801a 0x1604304806708be 0x9c03e8187031e)))) (q (q (q (w 0x10c0b9819f0996 0x1b1c039851e8087 0x16c401885690086 0x152c28385ff00d2) (w 0x3400c819f0066 0xd9a023c01d0022 0x8cc4dc847b0902 0xf403e8077046a)) (q (w 0x132c13a818d004e 0xcc2a585070bfe 0x2a62013c231033e 0x1b0441b82350466) (w 0x9d402380270d62 0x17fc00e84cb0002 0x640cf80110a0e 0x10c34c4027801a))) (q (q (w 0x16c40188569031a 0x152c28385ff00d2 0x8a412b40438066 0x1a6409a803d0106) (w 0x8c4265818d001a 0x400c80270086 0x660068011003a 0x74c0e580b30331)) (q (w 0x1fcc028821f03ee 0x9e01986290a0e 0x1adc28385ff0109 0x8cc0cc403d8e46) (w 0x1b4c26582750102 0x9c059841f0e3a 0x9d401e81f7029e 0x141c3f982df0a9e)))))) (q (q (q (q (q (w 0x1c8438e80330c52 0xf639185990d6e 0xbf424d80610a3d 0xe8c1c283870656) (w 0x9c0358a23119a 0x141c43b803904ea 0x166435b87210e3a 0x6c23f40278e46)) (q (w 0x2cc20f818b0332 0xb7c2a781f7029e 0xcc31485070bfe 0x854043847e8037) (w 0x8cc368801b042e 0x1c8c01e8513004e 0x1c7439086b70b32 0x141c2ff80190da6))) (q (q (w 0x9d4006801d0022 0x177c0f440018002 0x407b81d68023 0x1afc595800a8033) (w 0x3dc25287050656 0x196200dc8630002 0x8c411b806b00c6 0x6c0e380310aa6)) (q (w 0x12a00dc6c5001a 0x154c0e384a50656 0x17bc00d86bb10c6 0x6400686c505be) (w 0x135c21583ec803b 0x2c35d86c512ee 0x6c35d801d1396 0x17942f785ff0a96)))) (q (q (q (w 0x6416f85070066 0xcac15f401b801a 0x53c0358a0f070a 0x1c5c32f854f0746) (w 0x1adc01b839b05be 0x3400d86d30e3a 0xfa00dc00101ee 0xea411c82910592)) (q (w 0x1b34364819f051e 0x6435886c10d8a 0x1fcc03485b10926 0x76006801b0a0e) (w 0x16c400e804d0e49 0x6e006801b00d2 0xe1c00ec06b00a1 0x8c4077825d12ae))) (q (q (w 0x102c1af820707be 0x4b4297852b052e 0x12c400a87d7038e 0x56431800d10d6) (w 0xac36481df0d31 0x124c28387f3051e 0x1b140cf86c10d62 0x6c431800d0032)) (q (w 0x62c2d082988033 0x6bc00580df01ae 0x255413c803b0e12 0x53c13180770472) (w 0x112c009854f0c36 0x3dc43182df00d2 0x3402e86b70da6 0x400d80150e4a))))) (q (q (q (q (w 0x120c10640158032 0x11ea00ccadf0a3e 0x1bbc04485ad0082 0x6e0cf85070bfe) (w 0x1b6c56f80410a3d 0x13f43af40278ea2 0xc607b82df0a9e 0xee0008015008a)) (q (w 0xec00d828f0041 0x112c0a780770062 0x153c00080f7006e 0x86006801505be) (w 0x24b436086b100d9 0x147c18a80330c52 0x141c2ff8adf033e 0x1ac2e680748063))) (q (q (w 0x1b3441b84cb0062 0x67c363851f05fa 0xe2c01a40318d8a 0xa9c2b4832b06e6) (w 0xc4364823911be 0x1b340cf851f05fa 0x8436286c7106e 0x141c43b80690c36)) (q (w 0x147a010c00d002a 0x16c0074031810e 0x196a007c66b0746 0xc541c3820d0746) (w 0x3c56f851f05fa 0x3e0cf85070bfe 0x62013c19f004d 0xa3c0154019833e)))) (q (q (q (w 0x6c02f80190ef6 0x139c0cf8027001e 0x53c06a806b00ee 0x3dc225801f006e) (w 0x18e401c856d0b22 0x152007c00d0066 0x2b7c31480170372 0xc40e580330c72)) (q (w 0x1b200bc19f051e 0xa3c00b821f0472 0x2b7c18a80390b22 0x67c28f80330c72) (w 0x1b043638837002f 0x144c00786c50d62 0x5400680010042 0x58413c8488801f))) (q (q (w 0x66019862912aa 0x166400c80a90e49 0x165c01b871700ba 0x112c05982ab0c66) (w 0x3dc0a780330c52 0x3401c856d0002 0x3c35b86d3002a 0x9e413840198a26)) (q (w 0x255411c821907f2 0xe42c88725056a 0x1b4c2cc80330c72 0x18e403f87210e3a) (w 0x1ac39187210066 0x2cc32f87170032 0x7c01b8013029e 0x18a400786b70896))))))))) (q (q (q (q (q (w 0x3dc01c80330ada 0x60068001002a 0x4da007c17b04cd 0x4e08a8111069a) (w 0x56006809f06fd 0x47405e81c70039 0x9cc0c681ea8033 0x78a00dc1e304ce)) (q (w 0x19ca00ec00d002a 0xa4c349868f075a 0x408b800e803f 0x661968018801f) (w 0x6412d82370b9d 0x86019862903c6 0x1a2c33b845f002d 0x99a00bc6870d1a))) (q (q (w 0x27a013c01b00ae 0x2015c9bd02ca 0xc943ab403182ca 0x127420480188067) (w 0xc400a812508ae 0x3c015826103f6 0xae0008127001a 0x218c07483011141)) (q (w 0x17e41024035801a 0x81c35987c8806f 0xfbc45080370832 0x18fc431802901d2) (w 0x2ec06080cf00d2 0xd40ec800d0066 0x2f409282b9038e 0xc404f801502b6)))) (q (q (q (w 0x3400781170016 0x40af802b0002 0xa64508018802b 0x128400884b504f9) (w 0x4614a812503d2 0x59400680790051 0x127447d40298002 0x22841188409027a)) (q (w 0x4400c800d0b6a 0x594006802910c6 0x57c00a800f0002 0x7c165400f8002) (w 0x9c0ad40119142 0x34007800101d6 0x24018801c802b 0x660078001002a))) (q (q (w 0x2400581650041 0x4006812f0bd2 0x8200ec015001e 0x340af801100b2) (w 0x24000801902ca 0xe42db801d002a 0x2aea004c00b001e 0x34007c0e9046e)) (q (w 0x1413381c702ca 0x4200ac0010012 0x127401c85b7030a 0xb42ea8389073e) (w 0x25411d815f05da 0x140068267002a 0x6c000800902ca 0x240028003001a))))) (q (q (q (q (w 0xc0b180008007 0x23e40e3800e8007 0x43c088800d10c6 0x1601880010006) (w 0x2c0568293002d 0x1416f85ef0a26 0xc07b8001021e 0x940054009801a)) (q (w 0x2455d82370236 0x34002810f01ee 0x400181130062 0x332002c00102c6) (w 0xbb421b84ff026a 0xbdc0ab83cb0026 0xc08781150226 0x712004c001000a))) (q (q (w 0x1c011802f0a1a 0xbd4123835d0626 0x9543d08155037a 0x4c0ab8111009e) (w 0x43c004800502ca 0x1e00680010006 0x141b7805304ad 0x16dc0084007800e)) (q (w 0x44c006803902ca 0x2600380010006 0x226420c84f90821 0x43c07b82f70016) (w 0x1400480010006 0x46c5958538801b 0x2c16f82310bde 0x28f447a88290656)))) (q (w 0x43c00380f70026 0x1400480010006 0x26c0008163001a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h61 h80 h95 h96 h97 h112 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),(R Z2297 u61 61),Z3791⟩,⟨Z319,(R u82 Z1331 82),Z2647,Z3928⟩,⟨Z624,Z1752,(R u124 Z3004 124),(R Z4023 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3521,Z4146⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1155 u31 31) u55 55),Z2338,Z3830⟩,⟨(R Z374 u16 16),(R Z1468 u31 31),(R (R Z2748 u119 119) u125 125),(R Z3950 u107 107)⟩,⟨Z656,(R u98 Z1836 98),Z3220,(R (R Z4044 u91 91) u115 115)⟩,⟨Z936,(R u112 Z2046 112),Z3586,Z936⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1199 32),Z2374,Z3874⟩,⟨(R u65 Z447 65),(R u32 Z1504 32),Z2799,Z3973⟩,⟨(R u80 Z700 80),Z1887,Z3321,Z4095⟩,⟨(R u82 Z1009 82),Z2083,Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨Z249,Z1242,Z2511,Z3902⟩,⟨Z528,(R u32 (R u28 Z1624 28) 32),(R (R Z2906 u119 119) u128 128),(R Z3996 u107 107)⟩,⟨(R u80 Z808 80),(R u98 Z1937 98),Z3458,(R Z4119 u107 107)⟩,⟨Z1063,(R u98 Z2161 98),Z3719,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),Z2307,Z3800⟩,⟨Z335,(R u28 Z1349 28),(R Z2673 u60 60),Z3933⟩,⟨Z631,Z1768,(R u124 (R u123 Z3099 123) 124),(R Z4028 u115 115)⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3538,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1177 u95 95) u119 119),(R u112 Z2358 112),Z3837⟩,⟨(R u80 Z393 80),(R (R Z1473 u31 31) u61 61),Z2755,Z3956⟩,⟨Z660,Z1850,(R (R Z3224 u125 125) u128 128),(R Z4049 u91 91)⟩,⟨Z949,Z2053,Z3594,Z949⟩⟩,⟨⟨(R u1 Z212 1),Z1212,(R u63 Z2396 63),Z3881⟩,⟨Z460,(R u32 Z1515 32),Z2805,Z3977⟩,⟨Z735,Z1898,Z3328,Z4104⟩,⟨Z1025,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3670,Z1025⟩⟩,⟨⟨(R Z298 u66 66),Z1251,(R u34 (R u18 Z2560 18) 34),(R Z3912 u115 115)⟩,⟨(R (R Z561 u91 91) u107 107),(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),(R Z4006 u115 115)⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1948 98),Z3464,Z4125⟩,⟨Z1070,(R Z2193 u59 59),Z3733,Z1070⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R Z2324 u111 111),Z3808⟩,⟨Z342,(R u32 (R u28 Z1399 28) 32),(R Z2696 u115 115),(R Z3937 u121 121)⟩,⟨Z637,(R (R (R Z1798 u97 97) u107 107) u115 115),(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4033⟩,⟨(R u82 Z914 82),Z2021,Z3543,Z4158⟩⟩,⟨⟨Z139,Z1182,Z2363,Z3847⟩,⟨(R u1 Z417 1),(R (R Z1496 u95 95) u125 125),Z2781,Z3961⟩,⟨Z666,Z1866,(R u63 Z3235 63),Z4057⟩,⟨(R u28 (R u18 Z972 18) 28),(R u112 Z2057 112),Z3614,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨(R u65 Z226 65),Z1227,(R u63 Z2402 63),Z3885⟩,⟨Z513,Z1533,(R Z2880 u55 55),Z3982⟩,⟨(R (R Z749 u16 16) u31 31),Z1905,Z3339,Z4109⟩,⟨Z1038,(R u34 Z2125 34),Z3686,Z1038⟩⟩,⟨⟨Z308,(R (R Z1283 u91 91) u121 121),(R u98 (R u82 Z2586 82) 98),Z3917⟩,⟨(R u28 Z568 28),(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,Z3489,Z4129⟩,⟨Z1076,Z2227,Z3741,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1141,Z2329,Z3823⟩,⟨Z346,(R (R u28 Z1418 28) u60 60),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨Z646,(R u98 Z1826 98),(R Z3198 u61 61),(R (R Z4039 u91 91) u107 107)⟩,⟨Z924,Z2041,Z3575,Z4164⟩⟩,⟨⟨Z172,(R u32 Z1191 32),(R u112 Z2368 112),Z3861⟩,⟨(R u1 Z424 1),Z1500,Z2788,Z3965⟩,⟨(R Z692 u16 16),Z1874,(R u63 (R u32 Z3273 32) 63),(R Z4062 u121 121)⟩,⟨(R u28 (R u18 Z985 18) 28),Z2070,Z3620,(R u28 (R u18 Z985 18) 28)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u96 96),(R u112 (R u80 Z2479 80) 112),Z3897⟩,⟨Z521,(R Z1547 u96 96),Z2897,Z3986⟩,⟨(R u80 Z755 80),(R u34 Z1916 34),Z3399,(R Z4114 u107 107)⟩,⟨Z1048,(R u98 Z2152 98),Z3704,Z1048⟩⟩,⟨⟨Z315,(R u28 (R u18 Z1299 18) 28),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨Z619,(R u98 Z1742 98),Z2971,Z4016⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),Z3496,(R Z4142 u115 115)⟩,⟨(R u18 Z1088 18),(R u124 (R u112 Z2266 112) 124),Z3784,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),(R Z2299 u61 61),Z3793⟩,⟨Z320,(R u82 Z1332 82),Z2653,(R Z3929 u107 107)⟩,⟨Z627,Z1763,(R u124 Z3007 124),Z4024⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),Z3524,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1156,Z2339,Z3832⟩,⟨(R Z375 u16 16),(R (R Z1469 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨Z657,(R u98 Z1837 98),Z3221,(R Z4045 u91 91)⟩,⟨Z937,Z2047,Z3589,Z937⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1200 32),Z2375,Z3875⟩,⟨(R u65 Z449 65),Z1510,Z2800,Z3974⟩,⟨(R u80 Z701 80),Z1892,Z3323,(R Z4097 u121 121)⟩,⟨(R u82 Z1012 82),Z2086,Z3641,(R u82 Z1012 82)⟩⟩,⟨⟨Z261,Z1245,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3906⟩,⟨Z529,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2907 u119 119) u128 128),Z3997⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1938 98),Z3460,(R Z4120 u107 107)⟩,⟨Z1064,Z2166,Z3721,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1120 82),Z2311,Z3801⟩,⟨Z336,Z1355,(R u124 Z2690 124),(R Z3934 u115 115)⟩,⟨Z632,Z1779,(R u124 (R u123 Z3100 123) 124),Z4029⟩,⟨(R u82 Z909 82),Z2011,Z3539,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1179 u95 95) u119 119),(R u112 Z2359 112),Z3839⟩,⟨(R u80 Z399 80),Z1478,Z2761,Z3957⟩,⟨Z663,Z1852,(R (R Z3225 u125 125) u128 128),Z4053⟩,⟨(R (R Z965 u91 91) u115 115),(R u112 Z2054 112),Z3595,(R (R Z965 u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z1215,(R u63 Z2398 63),Z3882⟩,⟨Z471,(R u32 Z1516 32),Z2859,(R Z3978 u121 121)⟩,⟨Z739,(R Z1900 u97 97),Z3333,Z4106⟩,⟨Z1027,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3682,Z1027⟩⟩,⟨⟨Z300,Z1254,(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨(R (R Z562 u91 91) u107 107),(R u34 (R u1 Z1669 1) 34),Z2922,Z4007⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1950 98),Z3465,Z4126⟩,⟨Z1072,(R Z2195 u59 59),Z3735,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1130,(R (R Z2325 u111 111) u125 125),Z3810⟩,⟨Z343,(R u32 (R u28 Z1400 28) 32),Z2700,Z3939⟩,⟨Z638,Z1799,Z3177,(R Z4034 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2032 u48 48),Z3546,(R Z4159 u121 121)⟩⟩,⟨⟨Z146,(R u32 Z1184 32),Z2364,Z3848⟩,⟨(R u1 Z420 1),(R (R Z1497 u95 95) u125 125),Z2782,Z3962⟩,⟨Z669,Z1867,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4059 u115 115)⟩,⟨(R u18 Z974 18),Z2060,Z3615,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1229 u96 96),(R u112 Z2472 112),Z3886⟩,⟨Z516,Z1535,(R Z2881 u55 55),(R Z3983 u91 91)⟩,⟨(R Z750 u31 31),(R u34 Z1906 34),Z3341,Z4110⟩,⟨Z1039,(R u98 Z2145 98),Z3688,Z1039⟩⟩,⟨⟨Z309,(R (R Z1285 u91 91) u121 121),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨(R u28 Z573 28),(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,Z3491,(R Z4130 u121 121)⟩,⟨(R u18 Z1077 18),Z2232,Z3756,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),Z2335,Z3826⟩,⟨Z347,Z1447,(R (R Z2726 u55 55) u61 61),(R Z3944 u91 91)⟩,⟨Z647,(R u98 Z1827 98),(R Z3199 u61 61),(R Z4040 u91 91)⟩,⟨Z926,(R u112 Z2042 112),Z3577,(R Z4166 u121 121)⟩⟩,⟨⟨(R Z188 u66 66),Z1192,(R u112 Z2369 112),Z3866⟩,⟨(R u65 Z434 65),(R u32 Z1501 32),Z2793,Z3969⟩,⟨(R Z694 u16 16),Z1880,Z3317,Z4064⟩,⟨(R u82 Z997 82),Z2074,Z3632,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3898⟩,⟨Z522,(R Z1552 u96 96),Z2898,Z3993⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1922 34),Z3445,(R Z4116 u107 107)⟩,⟨Z1051,(R u98 Z2154 98),Z3706,Z1051⟩⟩,⟨⟨Z316,(R u28 (R u18 Z1303 18) 28),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨Z620,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2972,(R Z4017 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),Z3498,Z4143⟩,⟨(R u18 Z1089 18),(R u112 Z2267 112),Z3786,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),(R Z2300 u61 61),Z3794⟩,⟨Z332,(R u28 Z1343 28),Z2654,Z3930⟩,⟨Z628,Z1764,Z3010,Z4026⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),Z3525,(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1158,(R u112 Z2356 112),Z3833⟩,⟨(R Z379 u16 16),(R (R Z1470 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3953⟩,⟨Z658,(R u98 Z1839 98),Z3222,(R Z4046 u91 91)⟩,⟨Z938,(R u112 Z2051 112),Z3591,Z938⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1202 32),Z2380,Z3879⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),Z2802,(R Z3975 u115 115)⟩,⟨(R u80 Z713 80),Z1893,Z3325,Z4101⟩,⟨(R Z1021 u92 92),Z2089,Z3644,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z294 u66 66),Z1247,(R u34 (R u18 Z2551 18) 34),(R Z3907 u107 107)⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),Z3998⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 Z1942 98),Z3462,(R (R Z4121 u107 107) u121 121)⟩,⟨Z1065,Z2185,Z3722,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1121 82),Z2320,Z3803⟩,⟨Z340,(R (R Z1367 u31 31) u59 59),(R u124 Z2691 124),Z3935⟩,⟨Z633,(R (R (R Z1793 u97 97) u107 107) u115 115),(R u124 (R u123 Z3105 123) 124),Z4030⟩,⟨(R u82 Z910 82),Z2015,Z3540,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1180 u95 95) u119 119),Z2361,Z3840⟩,⟨Z402,Z1481,Z2762,(R Z3958 u121 121)⟩,⟨Z664,Z1854,(R (R Z3226 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨(R (R Z967 u91 91) u115 115),(R u112 Z2055 112),Z3596,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z221 65),Z1218,(R u63 Z2399 63),Z3883⟩,⟨(R Z506 u66 66),Z1519,Z2872,Z3980⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1901 u97 97),Z3335,Z4107⟩,⟨Z1032,Z2117,Z3683,Z1032⟩⟩,⟨⟨Z302,Z1256,(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨(R (R Z563 u91 91) u107 107),(R u34 (R Z1729 u2 2) 34),Z2932,Z4008⟩,⟨(R u112 (R u80 Z821 80) 112),Z1955,Z3467,(R Z4127 u115 115)⟩,⟨Z1074,(R Z2196 u59 59),Z3738,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1132,(R (R Z2326 u111 111) u125 125),Z3813⟩,⟨Z344,(R u32 (R u28 Z1406 28) 32),(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨Z643,(R u34 Z1802 34),Z3194,(R Z4036 u91 91)⟩,⟨Z917,(R u112 Z2039 112),Z3559,Z4161⟩⟩,⟨⟨Z159,(R u32 Z1187 32),Z2365,Z3849⟩,⟨(R u1 Z421 1),(R Z1498 u125 125),Z2783,Z3963⟩,⟨Z679,Z1868,(R u63 Z3266 63),Z4060⟩,⟨(R u28 (R u18 Z981 18) 28),Z2064,Z3617,(R u28 (R u18 Z981 18) 28)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1232 u96 96),(R u112 (R u80 Z2474 80) 112),Z3895⟩,⟨Z518,Z1536,(R Z2883 u55 55),(R Z3984 u91 91)⟩,⟨(R u80 Z751 80),(R u34 Z1910 34),Z3357,(R Z4111 u121 121)⟩,⟨Z1044,(R u98 Z2148 98),Z3690,Z1044⟩⟩,⟨⟨Z310,Z1288,Z2598,Z3919⟩,⟨(R Z615 u92 92),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),Z3493,Z4132⟩,⟨(R u18 Z1081 18),(R u124 (R u112 Z2261 112) 124),Z3763,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1153 u31 31) u55 55),Z2336,Z3827⟩,⟨Z348,Z1452,Z2736,Z3945⟩,⟨Z648,(R u98 Z1828 98),(R Z3200 u61 61),(R Z4042 u91 91)⟩,⟨Z934,Z2043,Z3578,Z934⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1196 32),(R u112 Z2370 112),Z3868⟩,⟨(R u65 Z443 65),(R u32 Z1502 32),Z2794,(R Z3970 u107 107)⟩,⟨(R Z695 u16 16),Z1881,Z3318,(R Z4081 u107 107)⟩,⟨(R u82 Z1000 82),Z2076,Z3633,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2488,Z3900⟩,⟨Z524,(R u32 (R u28 Z1617 28) 32),Z2901,Z3994⟩,⟨(R u80 Z804 80),(R u98 Z1932 98),Z3451,(R Z4117 u107 107)⟩,⟨Z1053,(R u98 Z2157 98),Z3716,Z1053⟩⟩,⟨⟨Z317,(R u82 Z1319 82),(R (R Z2619 u55 55) u59 59),(R Z3923 u91 91)⟩,⟨Z621,Z1746,(R Z2991 u60 60),Z4020⟩,⟨(R u82 (R u65 Z864 65) 82),Z1988,Z3505,Z4144⟩,⟨(R u18 Z1094 18),(R u124 (R u112 Z2268 112) 124),Z3787,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1114 82),(R Z2302 u61 61),Z3799⟩,⟨Z334,(R u28 Z1344 28),(R Z2671 u60 60),Z3932⟩,⟨Z630,Z1765,(R Z3016 u121 121),Z4027⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3536,Z4152⟩⟩,⟨⟨(R u65 Z126 65),(R Z1176 u95 95),(R u112 Z2357 112),Z3835⟩,⟨(R u80 Z387 80),(R (R Z1471 u31 31) u61 61),Z2753,(R Z3955 u115 115)⟩,⟨Z659,(R u98 Z1841 98),Z3223,(R (R Z4047 u91 91) u121 121)⟩,⟨Z940,(R u112 Z2052 112),Z3593,Z940⟩⟩,⟨⟨(R u1 Z211 1),Z1205,(R u63 Z2394 63),Z3880⟩,⟨(R u65 Z452 65),(R u32 Z1514 32),Z2804,Z3976⟩,⟨Z724,Z1894,Z3327,(R Z4103 u107 107)⟩,⟨Z1023,Z2097,Z3665,Z1023⟩⟩,⟨⟨(R Z295 u66 66),Z1248,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z532,(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4005 u115 115)⟩,⟨(R u80 Z814 80),(R u98 Z1943 98),Z3463,(R Z4123 u107 107)⟩,⟨Z1069,(R Z2191 u59 59),Z3724,Z1069⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1126,(R (R Z2323 u111 111) u125 125),Z3806⟩,⟨Z341,(R u32 (R u28 Z1395 28) 32),(R u124 Z2693 124),Z3936⟩,⟨Z634,(R (R (R Z1796 u97 97) u107 107) u115 115),(R u124 Z3111 124),(R Z4031 u121 121)⟩,⟨(R u82 Z912 82),Z2018,Z3542,(R Z4157 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),Z2362,Z3842⟩,⟨Z406,(R (R Z1495 u95 95) u125 125),Z2779,Z3960⟩,⟨Z665,Z1855,(R (R Z3227 u125 125) u128 128),Z4055⟩,⟨Z970,Z2056,Z3613,Z970⟩⟩,⟨⟨(R u65 Z225 65),Z1224,(R u63 Z2401 63),Z3884⟩,⟨Z512,Z1520,Z2875,Z3981⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1903 u97 97),Z3337,(R Z4108 u115 115)⟩,⟨Z1037,(R u34 Z2119 34),Z3684,Z1037⟩⟩,⟨⟨Z307,Z1267,(R u98 (R u82 Z2583 82) 98),(R Z3915 u121 121)⟩,⟨(R (R Z564 u91 91) u107 107),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨(R (R u80 Z824 80) u96 96),Z1958,Z3488,Z4128⟩,⟨Z1075,Z2223,Z3739,Z1075⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1135,(R (R Z2328 u111 111) u125 125),Z3817⟩,⟨Z345,(R u32 (R u28 Z1411 28) 32),(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z645,(R u34 Z1811 34),Z3195,(R Z4038 u91 91)⟩,⟨Z922,Z2040,Z3560,(R Z4162 u121 121)⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1190 32),(R u112 Z2367 112),Z3854⟩,⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),Z2787,(R Z3964 u91 91)⟩,⟨Z680,Z1872,(R u63 (R u32 Z3268 32) 63),Z4061⟩,⟨(R u18 Z983 18),Z2067,Z3619,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1233 u96 96),(R u112 (R u80 Z2476 80) 112),Z3896⟩,⟨Z519,Z1546,(R Z2884 u55 55),Z3985⟩,⟨(R u80 Z752 80),(R u34 Z1911 34),Z3392,Z4113⟩,⟨Z1046,(R u98 Z2151 98),Z3703,Z1046⟩⟩,⟨⟨Z314,(R u28 (R u18 Z1290 18) 28),Z2604,Z3920⟩,⟨Z618,(R u98 Z1740 98),Z2965,Z4015⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),Z3495,(R Z4141 u115 115)⟩,⟨(R u18 Z1083 18),(R u112 Z2262 112),Z3765,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),Z2337,Z3829⟩,⟨Z349,Z1464,(R (R Z2747 u119 119) u125 125),Z3949⟩,⟨Z654,(R u98 Z1829 98),(R Z3201 u61 61),(R Z4043 u91 91)⟩,⟨Z935,(R u112 Z2045 112),Z3579,Z935⟩⟩,⟨⟨(R u1 Z195 1),(R u32 Z1197 32),(R u112 Z2371 112),Z3873⟩,⟨(R u65 Z446 65),(R u32 Z1503 32),Z2795,Z3971⟩,⟨(R u80 Z699 80),Z1886,Z3319,(R Z4091 u115 115)⟩,⟨(R u82 Z1008 82),Z2080,Z3635,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1239,Z2499,(R Z3901 u91 91)⟩,⟨Z525,(R u32 (R u28 Z1619 28) 32),Z2904,(R Z3995 u107 107)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1936 98),Z3456,(R (R Z4118 u107 107) u115 115)⟩,⟨Z1058,(R u98 Z2160 98),Z3718,Z1058⟩⟩,⟨⟨Z318,(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨Z622,Z1751,(R u124 Z3003 124),Z4022⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,Z3517,Z4145⟩,⟨(R u82 Z1103 82),Z2276,Z3789,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
