import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 548871) (lf 103366643826858) (lf 136905574121656) (lf 548871)) (node (lf 86321931657363) (lf 15638077641) (lf 95667712540696) (lf 86321931657363)) (node (lf 88521156264080) (lf 103972048106303450790821912) (lf 126455514972206) (lf 88521156264080)) (node (lf 62126769446957) (lf 130307900334251) (lf 15435874382) (lf 62126769446957))) (node (node (lf 11208417415) (lf 68723839311901) (lf 3187075) (lf 11208417415)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 102265050841116) (lf 7969822190145161576584)) (node (lf 15503515783) (lf 68725987057693) (lf 133053121708086) (lf 15503515783)) (node (lf 102816619585683) (lf 138554573168844) (lf 15704342624) (lf 102816619585683))) (node (node (lf 7453250302387237781643) (lf 106115490054320) (lf 3244363) (lf 7453250302387237781643)) (node (lf 103914654638235) (lf 62127843434513) (lf 12482723870) (lf 103914654638235)) (node (lf 32438747504683) (lf 1859683) (lf 12885450816) (lf 32438747504683)) (node (lf 101717107957911) (lf 133605898215603) (lf 133056611369066) (lf 101717107957911))) (node (node (lf 95667109314694) (lf 1745097) (lf 95667175669776) (lf 95667109314694)) (node (lf 35736342749209) (lf 14564368595) (lf 639011) (lf 35736342749209)) (node (lf 26391433527334) (lf 66528037642343) (lf 786499) (lf 26391433527334)) (node (lf 136902151184567) (lf 991335) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 1597575) (lf 1548349) (lf 68727262249020) (lf 1597575)) (node (lf 100615582834823) (lf 1663051) (lf 13087473688) (lf 100615582834823)) (node (lf 352291) (lf 119311240331416) (lf 136351119769646) (lf 352291)) (node (lf 16174686383) (lf 129758144512170) (lf 16643981390) (lf 16174686383))) (node (node (lf 10268844169) (lf 139100906021021) (lf 3260709) (lf 10268844169)) (node (lf 32437673615379) (lf 8707854109071898132620) (lf 10469687324) (lf 32437673615379)) (node (lf 1450151) (lf 16980353229) (lf 12482797626) (lf 1450151)) (node (lf 102266796662930) (lf 508966138500743216) (lf 16912449632) (lf 102266796662930))) (node (node (lf 112159850864778) (lf 1597507) (lf 3178857) (lf 112159850864778)) (node (lf 121508719763613) (lf 62128917192721) (lf 639006) (lf 121508719763613)) (node (lf 102816082649227) (lf 133056343859394) (lf 12885688384) (lf 102816082649227)) (node (lf 101167352037526) (lf 133605831098546) (lf 136355548954736) (lf 101167352037526))) (node (node (lf 6493974569610265067656) (lf 56630687948871) (lf 13087408144) (lf 6493974569610265067656)) (node (lf 53330676293663) (lf 14564368533) (lf 16107044899) (lf 53330676293663)) (node (lf 97318524510351) (lf 16175145191) (lf 15705071722) (lf 97318524510351)) (node (lf 12953526425) (lf 942167) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 106662426919046) (lf 68723839311931) (lf 139104664527037) (lf 106662426919046)) (node (lf 119307280507029) (lf 15772246155) (lf 126454038577176) (lf 119307280507029)) (node (lf 30239724199943) (lf 1728667) (lf 12214362166) (lf 30239724199943)) (node (lf 16174817457) (lf 68727060930667) (lf 15435874390) (lf 16174817457))) (node (node (lf 9597722763) (lf 138551150198940) (lf 3162411) (lf 9597722763)) (node (lf 102814874558603) (lf 43435675926542) (lf 128653330300956) (lf 102814874558603)) (node (lf 1515697) (lf 139103053652125) (lf 12483035194) (lf 1515697)) (node (lf 3825639475) (lf 132506990739664) (lf 16643981413) (lf 3825639475))) (node (node (lf 43432789811215) (lf 1663171) (lf 3285391) (lf 43432789811215)) (node (lf 8117414155484147122316) (lf 114912656949392) (lf 15435874334) (lf 8117414155484147122316)) (node (lf 102266259726474) (lf 958565) (lf 131954281152576) (lf 102266259726474)) (node (lf 35737953558553) (lf 139104933028083) (lf 138555109113976) (lf 35737953558553))) (node (node (lf 3422773267) (lf 1646665) (lf 126453501706256) (lf 3422773267)) (node (lf 53330676293661) (lf 1777753) (lf 100067235512366) (lf 53330676293661)) (node (lf 96768768655502) (lf 16712081641) (lf 16241942642) (lf 96768768655502)) (node (lf 1531963) (lf 712759) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 35738221977629) (lf 139104597409980) (lf 13355786375)) (node (lf 119309428072601) (lf 6241755149) (lf 138548666662936) (lf 119309428072601)) (node (lf 11745419399) (lf 68725987057749) (lf 12214599734) (lf 11745419399)) (node (lf 32439284441139) (lf 139104127639757) (lf 16643981398) (lf 32439284441139))) (node (node (lf 11476787339) (lf 35738154893344) (lf 3195205) (lf 11476787339)) (node (lf 12550627467) (lf 53331750412361) (lf 138548935098396) (lf 12550627467)) (node (lf 1908921) (lf 53332488683600) (lf 131953878499386) (lf 1908921)) (node (lf 3825655859) (lf 1990771) (lf 133056342933606) (lf 3825655859))) (node (node (lf 96216999387271) (lf 1646787) (lf 3219847) (lf 96216999387271)) (node (lf 18144022470673) (lf 16309182611) (lf 16643981342) (lf 18144022470673)) (node (lf 4094009387) (lf 1044962122311188646) (lf 639043) (lf 4094009387)) (node (lf 66524816023577) (lf 136355885498580) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 14161207443) (lf 14564270279) (lf 136349106503696) (lf 14161207443)) (node (lf 88521223381137) (lf 53332287348761) (lf 13087653934) (lf 88521223381137)) (node (lf 35737416622097) (lf 1925227) (lf 16913031292) (lf 35737416622097)) (node (lf 32438948806682) (lf 136905641238745) (lf 32438948806682) (lf 32438948806682))))) (node (node (node (node (lf 9518817198302440800262) (lf 103366643826842) (lf 136905573990584) (lf 9518817198302440800262)) (node (lf 117108525703317) (lf 15638143177) (lf 100065759117336) (lf 117108525703317)) (node (lf 105563922071704) (lf 136903762026649) (lf 128654538260526) (lf 105563922071704)) (node (lf 62126769446929) (lf 130307900137643) (lf 15704342606) (lf 62126769446929))) (node (node (lf 13355901063) (lf 95509714816837451367415836) (lf 3350935) (lf 13355901063)) (node (lf 7969822190145161560200) (lf 14027432077) (lf 105563585773596) (lf 7969822190145161560200)) (node (lf 100617059360903) (lf 12839492372788570325020) (lf 136351656640566) (lf 100617059360903)) (node (lf 133603213631667) (lf 1974385) (lf 16107044960) (lf 133603213631667))) (node (node (lf 86321394720907) (lf 106115490054304) (lf 3211609) (lf 86321394720907)) (node (lf 121506840682651) (lf 62128917192781) (lf 12885426206) (lf 121506840682651)) (node (lf 32438747488267) (lf 63229100089443) (lf 13087801408) (lf 32438747488267)) (node (lf 100617327796375) (lf 134156727894226) (lf 136355146301546) (lf 100617327796375))) (node (node (lf 44533509398541) (lf 1745101) (lf 100065222246416) (lf 44533509398541)) (node (lf 53328528793625) (lf 16443416787) (lf 704547) (lf 53328528793625)) (node (lf 26391433527310) (lf 13282196222757368004680) (lf 1597536) (lf 26391433527310)) (node (lf 12416639129) (lf 991319) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 1204363) (lf 35738222026805) (lf 68727262117948) (lf 1204363)) (node (lf 83573018345606) (lf 12175328511995280900106) (lf 10201186328) (lf 83573018345606)) (node (lf 417827) (lf 1810643) (lf 138550143057966) (lf 417827)) (node (lf 106114751783057) (lf 129758144315562) (lf 16912449614) (lf 106114751783057))) (node (node (lf 1138699) (lf 139101174472861) (lf 3309861) (lf 1138699)) (node (lf 32437673615371) (lf 43985767317574) (lf 10469769244) (lf 32437673615371)) (node (lf 1515687) (lf 14832738461) (lf 13087752250) (lf 1515687)) (node (lf 133053390700723) (lf 62129655382064) (lf 15435874405) (lf 133053390700723))) (node (node (lf 112160656171146) (lf 581699) (lf 3211625) (lf 112160656171146)) (node (lf 8117288054694580748428) (lf 132505178579089) (lf 704542) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 133056612294850) (lf 12885729344) (lf 129205167055019)) (node (lf 100617260679318) (lf 2007157) (lf 138554572243056) (lf 100617260679318))) (node (node (lf 7674638247921714299016) (lf 127007083520135) (lf 9664315408) (lf 7674638247921714299016)) (node (lf 53328528777241) (lf 16443482325) (lf 16241279011) (lf 53328528777241)) (node (lf 792729753094504590) (lf 136904835915977) (lf 16107044931) (lf 792729753094504590)) (node (lf 16711688377) (lf 942135) (lf 16711688377) (lf 16711688377)))) (node (node (node (lf 2617368583) (lf 68723570860085) (lf 139104664395965) (lf 2617368583)) (node (lf 88520954929289) (lf 1053954476615417994) (lf 131951596797976) (lf 88520954929289)) (node (lf 56628540203047) (lf 1663131) (lf 13087719478) (lf 56628540203047)) (node (lf 16174686353) (lf 110016824881924623227781164) (lf 15704342614) (lf 16174686353))) (node (node (lf 10403029131) (lf 138551351550108) (lf 3162419) (lf 10403029131)) (node (lf 10537361547) (lf 1712209) (lf 131951865233436) (lf 10537361547)) (node (lf 1450121) (lf 1135028616360984732) (lf 12483076154) (lf 1450121)) (node (lf 7852171315) (lf 132506990739632) (lf 16912449637) (lf 7852171315))) (node (node (lf 43433863553039) (lf 1728707) (lf 3309941) (lf 43433863553039)) (node (lf 8117414157133615890572) (lf 131955422757008) (lf 15704342558) (lf 8117414157133615890572)) (node (lf 128654538793098) (lf 1892455) (lf 133053792796736) (lf 128654538793098)) (node (lf 66524816023607) (lf 136905641320661) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 12013707411) (lf 5973286983) (lf 128652524994576) (lf 12013707411)) (node (lf 53328528744465) (lf 53332287348821) (lf 102266258800686) (lf 53328528744465)) (node (lf 96218677297294) (lf 16175145161) (lf 16643981379) (lf 96218677297294)) (node (lf 32989308665898) (lf 2039929) (lf 32989308665898) (lf 32989308665898)))) (node (node (node (lf 10134610055) (lf 68723839311925) (lf 139104597278908) (lf 10134610055)) (node (lf 6789122479188201341064) (lf 14027432139) (lf 10469228572) (lf 6789122479188201341064)) (node (lf 15503581351) (lf 53332555767837) (lf 126456051843126) (lf 15503581351)) (node (lf 32439284424723) (lf 139104396091597) (lf 16912449622) (lf 32439284424723))) (node (node (lf 13624270987) (lf 35738154827808) (lf 3227973) (lf 13624270987)) (node (lf 837755303000948874) (lf 44535523123217) (lf 286750) (lf 837755303000948874)) (node (lf 1908873) (lf 53332488683552) (lf 133053390143546) (lf 1908873)) (node (lf 3825655847) (lf 134706483716307) (lf 136354877866086) (lf 3825655847))) (node (node (lf 79174434898054) (lf 1679555) (lf 83572547584016) (lf 79174434898054)) (node (lf 35736342749213) (lf 1089987672217763986) (lf 16912449566) (lf 35736342749213)) (node (lf 4094009357) (lf 127558852591782) (lf 1597518) (lf 4094009357)) (node (lf 11511308765289750364184) (lf 138554908754132) (lf 11511308765289750364184) (lf 11511308765289750364184))) (node (node (lf 12013756563) (lf 15638012103) (lf 138548129792016) (lf 12013756563)) (node (lf 106113677893785) (lf 66526426882073) (lf 11677581358) (lf 106113677893785)) (node (lf 62126769446959) (lf 59380809351210) (lf 704590) (lf 62126769446959)) (node (lf 103916399648939) (lf 136905641107641) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 103366643761306) (lf 136904768684216) (lf 1138823)) (node (lf 116558702747794) (lf 14564270217) (lf 102264782405656) (lf 116558702747794)) (node (lf 105563922071696) (lf 136903761928345) (lf 131953073193006) (lf 105563922071696)) (node (lf 12953460911) (lf 129207851638955) (lf 16107044942) (lf 12953460911))) (node (node (lf 13356032135) (lf 106115557187741) (lf 3178789) (lf 13356032135)) (node (lf 1269787) (lf 15906611405) (lf 13087506460) (lf 1269787)) (node (lf 127005875364007) (lf 16980353237) (lf 138550679928886) (lf 127005875364007)) (node (lf 133602945163411) (lf 62129655578704) (lf 16241279072) (lf 133602945163411))) (node (node (lf 112710479093899) (lf 106115489988768) (lf 3244381) (lf 112710479093899)) (node (lf 86322065875085) (lf 53331750395921) (lf 548894) (lf 86322065875085)) (node (lf 58827831894059) (lf 133606435250403) (lf 12885540928) (lf 58827831894059)) (node (lf 101167352135846) (lf 134156727894194) (lf 138554169589866) (lf 101167352135846))) (node (node (lf 2951695242168969052172) (lf 116561924391106) (lf 102264245534736) (lf 2951695242168969052172)) (node (lf 35736342749201) (lf 14832836821) (lf 786467) (lf 35736342749201)) (node (lf 26391433494542) (lf 136905372803303) (lf 1597541) (lf 26391433494542)) (node (lf 16711622839) (lf 991287) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 1597579) (lf 35738222026797) (lf 68726725247036) (lf 1597579)) (node (lf 100065692762246) (lf 15772262603) (lf 10201251864) (lf 100065692762246)) (node (lf 1315106070263595042) (lf 1810587) (lf 102266795671606) (lf 1315106070263595042)) (node (lf 132503030849681) (lf 129207784521898) (lf 786518) (lf 132503030849681))) (node (node (lf 2885902347) (lf 105565801365660) (lf 3326245) (lf 2885902347)) (node (lf 102814874558611) (lf 43985767317518) (lf 10469810204) (lf 102814874558611)) (node (lf 1368201) (lf 16980353181) (lf 12482887738) (lf 1368201)) (node (lf 133053122240658) (lf 62129386946608) (lf 16107044965) (lf 133053122240658))) (node (node (lf 1171471) (lf 614467) (lf 3342697) (lf 1171471)) (node (lf 8117414157133615939732) (lf 132505178546321) (lf 786462) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 860261) (lf 126456722931776) (lf 129204361715851)) (node (lf 1515577) (lf 68727597867123) (lf 136355683172466) (lf 1515577))) (node (node (lf 7674638256168252850312) (lf 109964519030918) (lf 9664380944) (lf 7674638256168252850312)) (node (lf 35736342732817) (lf 16443416725) (lf 16643981347) (lf 35736342732817)) (node (lf 96768768688294) (lf 16712016103) (lf 16107724912) (lf 96768768688294)) (node (lf 136902151184537) (lf 843863) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 10134560903) (lf 68723570860077) (lf 139104127525053) (lf 10134560903)) (node (lf 119307817394327) (lf 6241755211) (lf 133051108442136) (lf 119307817394327)) (node (lf 10847144912192639614982) (lf 120960373571738) (lf 12214452278) (lf 10847144912192639614982)) (node (lf 132504104607889) (lf 139104396091627) (lf 16107044950) (lf 132504104607889))) (node (node (lf 11476770955) (lf 1581121) (lf 3211577) (lf 11476770955)) (node (lf 12550643867) (lf 53331750412365) (lf 133051376877596) (lf 12550643867)) (node (lf 1908913) (lf 53332555800657) (lf 126456320278586) (lf 1908913)) (node (lf 4094107701) (lf 132506990543024) (lf 128658296356966) (lf 4094107701))) (node (node (lf 43433863667727) (lf 1859779) (lf 3252619) (lf 43433863667727)) (node (lf 1318945) (lf 131955422724240) (lf 16107044894) (lf 1318945)) (node (lf 128655344099466) (lf 127558852821190) (lf 136352327729216) (lf 128655344099466)) (node (lf 35737953542169) (lf 139104664576213) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 10403111059) (lf 5973286921) (lf 131951059927056) (lf 10403111059)) (node (lf 53330676293657) (lf 53332287348809) (lf 105564793733166) (lf 53330676293657)) (node (lf 1450033) (lf 16712016073) (lf 16644595832) (lf 1450033)) (node (lf 32989308665882) (lf 8120901689) (lf 32989308665882) (lf 32989308665882)))) (node (node (node (lf 11208351879) (lf 35738221912093) (lf 139104060407996) (lf 11208351879)) (node (lf 7969822190145161576596) (lf 15906480331) (lf 95667980976156) (lf 7969822190145161576596)) (node (lf 12282290311) (lf 68725987057741) (lf 128655075131446) (lf 12282290311)) (node (lf 63225878470707) (lf 131957302051020) (lf 827488) (lf 63225878470707))) (node (node (lf 11476885643) (lf 35737886392352) (lf 3293509) (lf 11476885643)) (node (lf 1286173) (lf 62128917192783) (lf 11677319198) (lf 1286173)) (node (lf 1044936280432230536) (lf 53332488618016) (lf 136351925076026) (lf 1044936280432230536)) (node (lf 3691405351) (lf 134706483716275) (lf 138553901154406) (lf 3691405351))) (node (node (lf 95667176464522) (lf 1745091) (lf 85771570872336) (lf 95667176464522)) (node (lf 53328528793629) (lf 1744981) (lf 12482723875) (lf 53328528793629)) (node (lf 7315365933) (lf 127008761233574) (lf 704579) (lf 7315365933)) (node (lf 12953526455) (lf 138555110105300) (lf 12953526455) (lf 12953526455))) (node (node (lf 14161436819) (lf 13490512009) (lf 85772107743256) (lf 14161436819)) (node (lf 106113677893777) (lf 66526963769417) (lf 11677646894) (lf 106113677893777)) (node (lf 62125695688721) (lf 58830449360938) (lf 786510) (lf 62125695688721)) (node (lf 103916399648923) (lf 136904835801273) (lf 103916399648923) (lf 103916399648923))))) (node (node (node (node (lf 1204359) (lf 102816283967642) (lf 2072701) (lf 1204359)) (node (lf 100615582834835) (lf 8560262142083443769480) (lf 105563317338136) (lf 100615582834835)) (node (lf 319523) (lf 136354006204616) (lf 133052584837166) (lf 319523)) (node (lf 11879702673) (lf 129758144512202) (lf 16241279054) (lf 11879702673))) (node (node (lf 84122371432583) (lf 139101174472891) (lf 3195173) (lf 84122371432583)) (node (lf 32437673631771) (lf 15906480269) (lf 10469621788) (lf 32437673631771)) (node (lf 127005875298439) (lf 14832803997) (lf 105565599039546) (lf 127005875298439)) (node (lf 133603213598867) (lf 62129655578672) (lf 16643981408) (lf 133603213598867))) (node (node (lf 112710479126669) (lf 106115221553312) (lf 3318163) (lf 112710479126669)) (node (lf 103914386186389) (lf 53331750363153) (lf 1597470) (lf 103914386186389)) (node (lf 90068884478223274941366282) (lf 128658297348290) (lf 12885606464) (lf 90068884478223274941366282)) (node (lf 101167352135830) (lf 134156727763122) (lf 133057014022256) (lf 101167352135830))) (node (node (lf 2951695242168969052168) (lf 1630279) (lf 105562780467216) (lf 2951695242168969052168)) (node (lf 53328528793617) (lf 16443449557) (lf 15435874339) (lf 53328528793617)) (node (lf 25841342136334) (lf 132506789404873) (lf 15436636262) (lf 25841342136334)) (node (lf 136901614297241) (lf 942183) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1597587) (lf 35738222026781) (lf 139104664527069) (lf 1597587)) (node (lf 1253401) (lf 129206375243915) (lf 10201333784) (lf 1253401)) (node (lf 1368103) (lf 1728715) (lf 105565330604086) (lf 1368103)) (node (lf 12953460881) (lf 1941613) (lf 827478) (lf 12953460881))) (node (node (lf 5033517067) (lf 138551351550138) (lf 3162407) (lf 5033517067)) (node (lf 10537361555) (lf 43985767284750) (lf 126454307012636) (lf 10537361555)) (node (lf 1908903) (lf 139103053717661) (lf 12482953274) (lf 1908903)) (node (lf 133053390676114) (lf 132507057856721) (lf 16241279077) (lf 133053390676114))) (node (node (lf 25840603766799) (lf 1630403) (lf 3342701) (lf 25840603766799)) (node (lf 8117414157133615939724) (lf 131955422757064) (lf 827422) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 893029) (lf 128655746220096) (lf 129205167022219)) (node (lf 35737953558581) (lf 112434528969722038816768052) (lf 138554706460786) (lf 35737953558581))) (node (node (lf 7674638256168252833928) (lf 126457193447558) (lf 9664462864) (lf 7674638256168252833928)) (node (lf 53328528777233) (lf 5973401671) (lf 16912449571) (lf 53328528777233)) (node (lf 96768768688270) (lf 136905372803273) (lf 16241279043) (lf 96768768688270)) (node (lf 16711622809) (lf 843831) (lf 16711622809) (lf 16711622809)))) (node (node (node (lf 11208302727) (lf 68723570860061) (lf 139104597410012) (lf 11208302727)) (node (lf 119307280490633) (lf 7315497035) (lf 136349643374616) (lf 119307280490633)) (node (lf 12282355879) (lf 1810525) (lf 12214517814) (lf 12282355879)) (node (lf 1466419) (lf 132507057873101) (lf 16241279062) (lf 1466419))) (node (node (lf 10403045515) (lf 35738154893360) (lf 3277117) (lf 10403045515)) (node (lf 12550627475) (lf 44535523155985) (lf 136349911810076) (lf 12550627475)) (node (lf 1515657) (lf 53332555735073) (lf 128655343566906) (lf 1515657)) (node (lf 1499191) (lf 132506722107568) (lf 131956831289446) (lf 1499191))) (node (node (lf 96216999387275) (lf 11953940565911115726914) (lf 3187075) (lf 96216999387275)) (node (lf 18144022470681) (lf 16309199059) (lf 16241279006) (lf 18144022470681)) (node (lf 3288703019) (lf 127558852821158) (lf 138551351017536) (lf 3288703019)) (node (lf 66524816023605) (lf 139104933028053) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 12013723795) (lf 14027399367) (lf 133050571571216) (lf 12013723795)) (node (lf 53330676293649) (lf 66526963769431) (lf 11677491246) (lf 53330676293649)) (node (lf 35737416622125) (lf 1117024664621465800) (lf 16912449603) (lf 35737416622125)) (node (lf 32989308600346) (lf 66528305946681) (lf 32989308600346) (lf 32989308600346)))) (node (node (node (lf 13355835527) (lf 68723839311917) (lf 3162371) (lf 13355835527)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 100066027552796) (lf 7969822186296669536392)) (node (lf 15503646887) (lf 53332555702301) (lf 131953610063926) (lf 15503646887)) (node (lf 92487031301390908245950482) (lf 138554371817676) (lf 15435874400) (lf 92487031301390908245950482))) (node (node (lf 13624500363) (lf 106115557171361) (lf 3342661) (lf 13624500363)) (node (lf 2213753419977885646860) (lf 53331750412305) (lf 12214255646) (lf 2213753419977885646860)) (node (lf 1400875) (lf 53332220182560) (lf 138550948364346) (lf 1400875)) (node (lf 101717107957927) (lf 134706483585203) (lf 131957099724906) (lf 101717107957927))) (node (node (lf 95667176464518) (lf 1679561) (lf 9663922192) (lf 95667176464518)) (node (lf 18144022437905) (lf 6241853525) (lf 1597475) (lf 18144022437905)) (node (lf 1433647) (lf 1908841) (lf 1597526) (lf 1433647)) (node (lf 106115288719513) (lf 991347) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 46731190542357) (lf 14564335817) (lf 10200793112) (lf 46731190542357)) (node (lf 106113677861009) (lf 66526963769369) (lf 11677728814) (lf 106113677861009)) (node (lf 35737416605713) (lf 130307900334283) (lf 827470) (lf 35737416605713)) (node (lf 102816351084699) (lf 136905574121688) (lf 102816351084699) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174e237817d09fd 0x17560be818309e9 0x1754230817b08cd 0xaae15e82aa88c3) (w 0x124a2eac27f04c9 0x175e2e485a305fe 0xcfa2ecc34506a9 0x4ac0e345db81d2)) (q (w 0x94412a83868bbb 0x178614d85d48bbf 0x178e04481230391 0x8f22f2c2b3067d) (w 0x83c25945e782f6 0x17ae079833e8bd3 0x17b61f083e30b21 0x17b42dd83ed0b31))) (q (q (w 0x14241f184fc8bdb 0xf8c1f885228bdf 0x16641f285168be3 0xf9428d45f38be2) (w 0xfbc2dd45f587c2 0x58a2fac5f50a46 0x39423745f7828a 0xbdc19f45f981d2)) (q (w 0x14bc298853d0bf7 0x69e0d380108bfb 0x67c21284570865 0xec1c5419f821a) (w 0xe541d8443382de 0x18061e883c68bff 0x42301c36f07fd 0x2cc00846058abe)))) (q (q (q (w 0x15e40084607815e 0x182e2a180108c13 0x42306c5630021 0x108c21f452b8a56) (w 0x1742307c42d04ae 0x232308c59b07c6 0xfc4287408d80ea 0xfc426546138a8e)) (q (w 0x144c0084615897e 0x145c0e985988c2f 0xfc429241d38a8e 0x186e09281ca8c33) (w 0x148a30ec32904c9 0x187e28c851705ee 0x43421a8459084d 0x16341f185a6884f))) (q (q (w 0x14bc1f1853c886b 0x132c1f184d88c43 0x434211842c8c47 0x10b61e884028847) (w 0x802312c12f0809 0x1832313c203007a 0x5b2314c4ff0292 0xfa42a9462b8296)) (q (w 0xf441e2462d8a8e 0x18c61a283888c5f 0x18ce2de83650b95 0x164231ac3d107fd) (w 0xed231bc59506ca 0x4941ad46398736 0x18f609281728c77 0x12e6108820f0971))))) (q (q (q (q (w 0x18fe29a820f095d 0x190625a820f0a75 0x127624e82210a15 0x190e127825506b9) (w 0x16c40edc42703b5 0x191627c8010884f 0x32a323c55b0021 0x5240b746498656)) (q (w 0x19360c281708c97 0xf9c2cb464f822e 0x6840e3465187da 0xa0c1db4653810e) (w 0x88411c465584fe 0x196605a81008caf 0x196e01a803900d1 0xe7a32ec39106f5))) (q (q (w 0x197e1db83b30542 0x4fc0b346618272 0x19960a281668cc7 0xc2128457083d) (w 0x8242044667821a 0x108420f80028cd3 0x10361c8840c8007 0x7ca20fc3cb0811)) (q (w 0x5d411d4421833a 0x19b610482388cd7 0x142629e81450a11 0x1022337c11302cd) (w 0xec1c64671871e 0xe541c446738072 0x19de10782388ceb 0xeaa33cc395082d)))) (q (q (q (w 0xc9430e467b871e 0x19f617182da8c3b 0x8ea33fc38f0839 0xf5c20d46818412) (w 0x1a161db85508d07 0x1a1e282817908e9 0x1a1a344c15f02f6 0xe441d5468788c2)) (q (w 0x1a3610b84a28d17 0x1a3e1d881350769 0x100a1b0c361074d 0xe92348c3ff0272) (w 0x66c33346938722 0x4c412141998332 0x68c0e5419b848a 0x1a560d182068ccf))) (q (q (w 0x105a307c60f0219 0xf4420b469785ce 0x1a6e13c826c8d33 0x8ea34ec2c9067d) (w 0x7f405d469f841e 0x68c1e440bb80f6 0x1a8e05381f68d43 0xeca352c3bf07b1)) (q (w 0xd941db46a78322 0x1aae07d82428d53 0xe92356c2bf067d 0x53c34a46af857a) (w 0x1ace1b483568d63 0xae419f46b5823e 0x1ae60c782468d6f 0x1aee28083ed09f9)))))) (q (q (q (q (q (w 0xd7235ec3210675 0x1b061aa86bf825e 0x474361c1e30391 0x1aae11286aa8d8b) (w 0x1b1221fc43f04ad 0x48435946c58112 0x941ab41218742 0xf0c1ea81208d67)) (q (w 0x1b261de81c48d8f 0x844365c0f50471 0xacc19e46cd89e6 0x1b46073833e8d9f) (w 0xcea369c1e9048d 0x79c20146d581ea 0x1b6615e83aa8daf 0xe9219cc2f10671))) (q (q (w 0xbc419d46db86be 0x1b7e16083a48dbb 0x712370c2d704c9 0x4ac20246e383ba) (w 0x1202372c36d06ae 0x79c0d184f50d9a 0xd5a366c1cd03c2 0x13c4373c36d023e)) (q (w 0x1aec1a284fd07e2 0x10ee21d82568d77 0xd541ab802504d9 0x1aee35d85ee8dd3) (w 0xce2375c36507fd 0x3d419f4339857a 0x187434c46ed89ea 0x10040f383088ddf)))) (q (q (q (w 0x10f621e82568de3 0xab2379c3dd0785 0x14415746f580a2 0xc9619284168def) (w 0xec237cc28d04c9 0x76411c46fb86ca 0x71c01081c48dfb 0x1c060f084028dff)) (q (w 0x2121a4c2550691 0x93c137408580e6 0x9b6127826c84df 0xa4a16dc25305b5) (w 0x9442f0429384a2 0x1a1e11a86868bc3 0x1a6a33ec2530cf9 0x4240a3469b849e))) (q (q (w 0x51e126828a8213 0xf3a145c34d06c5 0xd3c1c9435186a2 0x41e083811486c7) (w 0x109a085c10b033d 0x1094086411589da 0xe4e214810c833f 0x95a086c42b0219)) (q (w 0x115c21742578872 0x109622b8430879f 0x10ea12bc45904ad 0x11441c9442788aa) (w 0x10a6223843c8727 0x1a921a3c255068d 0x954008442b85c6 0x10c626f8010885f))))) (q (q (q (q (w 0x4221cc5650021 0x159c008443b898e 0x111e2b88010887b 0x42228c56d0021) (w 0x15d40084455894a 0x11662b4801088af 0x1ab2234c4690021 0xf40a944df81ce)) (q (w 0x1a96108823a8acb 0xb8e1e282e30791 0x108a1cfc39f0761 0xf4c375421f843e) (w 0x1bd616086f48e07 0x8ea382c1270391 0x19ac1db47078442 0xa24156470986ca))) (q (q (w 0x1c36113841c8e17 0x106a387c38f0749 0x1c3c20b47118452 0x1c561c884088e27) (w 0x105a38bc1cd0cad 0x1c6e1eb8719873a 0x105a38ec3d7082d 0xcc4132471f87b2)) (q (w 0x108c227432f865e 0x1b0e08f86c2889f 0xd5234bc2e50d2d 0x9dc1d8472186ce) (w 0xa041d9472384f6 0x6541db4725876a 0x1ca61a283868e4f 0xc52149c29d0525)))) (q (q (q (w 0x1114191437f86fe 0xa341c34323884e 0x108c2264445872e 0x1cae0748238889b) (w 0x1cb605c82910629 0x9ee1ae827b06ad 0x812397c2bd067d 0x73411c4731844e)) (q (w 0x1cd605a82028e67 0x1cde13f82830bfd 0x81239cc2890555 0x1cf60a7873b8162) (w 0xe1a1fbc3f70815 0xd9c1cf473f8742 0xe6c38f439f84be 0x1d060d181c48e3f))) (q (q (w 0x9923a1c3210679 0x1c223a2c32b064e 0xaf419e47098d9e 0x1d260f082408e8f) (w 0xcfa3a5c39b082d 0xbc4201474d85e2 0x1d4617885da8e9f 0x1d4e1aa82790dd1)) (q (w 0x1d56182830304c9 0x1d5e28383e909f9 0x17523acc1ed048d 0x101214fc2e5053e) (w 0xfe438945d583da 0x1ec0d6471386be 0x10123adc201040a 0x1d7e1b6875d83ca))))))) (q (q (q (q (q (q (w 0xdc41d981310809 0x8c34d4761872a 0x1d9616c83c88ec7 0x1a4a3b3c6bb0ead) (w 0x8443844769857a 0x13d436a84808ed7 0x1db620081e103ce 0x14121cfc27f073d)) (q (w 0x1dbe1af83650ed2 0x127427981a30e69 0x3d438482090422 0x79c0f0848109ea) (w 0x127628587570bde 0x13ce1de811f0389 0x14143a9849d0802 0x13c43ab84f90672))) (q (q (w 0x1404285876f07e2 0x1d9c28184fd07da 0x1c3a19cc5ef09fe 0x141434c849d857a) (w 0xd7c14183650c3a 0xce41e8876d09f2 0xfc41f684f10a02 0x1d5c27f85ef09fa)) (q (w 0xaf436d433985e2 0x1d9c281839109fe 0x100436683c68a07 0x1c12366c5ef0eae) (w 0x13cc3a946db8112 0x13c427c86cd07f6 0x13f41f6850107e2 0x140c27f85ef0eae)))) (q (q (q (w 0x78437684808e0b 0xfc427882f103ce 0x13fc15e85ef09fa 0x10041dd87528903) (w 0x140427c87050902 0x17bc3ab84fd07da 0xfec27944818a06 0x1d4c1f884f10d9a)) (q (w 0x1404240850506ca 0x1d5c27f84fd07da 0xfee28584f90bde 0xfec17083bb0de1) (w 0x14141b28753073e 0xfb427885010902 0x13e428584fd07e2 0xfee3b385ef0eae))) (q (q (w 0xd9428282bd0e25 0x13ce0f284008903 0xfb427885010902 0xfec1e884fd07e2) (w 0x13fc2f78339062e 0x68c10143398eae 0x13c43af850087f7 0x17bc27e83f107da)) (q (w 0x64c1db43398672 0x13c61e886908903 0x1874132839b0d31 0xe5c13244f985ae) (w 0x140638d826489ff 0x140e30e871d04c9 0x102a282c0ef0679 0x6c408543cd879a))))) (q (q (q (q (w 0x1cdc34b82648217 0x98c38f450b872a 0xdb40f784048bdf 0x13ce1b684f28d2f) (w 0x80a366c2630739 0x65c0e246ed834e 0xce619c84fa8de3 0x7ac20084110481)) (q (w 0xa7c1ff44fb8322 0x9a437b4705882e 0x1c4e0f584048e1f 0xe6c20b83f90761) (w 0xdc427d86a68e37 0x1a9e0ba824089f7 0x100438ec2e707b5 0x8403c80108e3f))) (q (q (w 0x1d5e0a4820480f3 0xcfa3b3c13f02c5 0xcfa3b6c2af05de 0x52c103476f85f2) (w 0x1dce0c1823a8ee3 0x8ea0b7c66b02dd 0x86c11c477582f6 0x75411c477783ae)) (q (w 0xb2c31c47798416 0x1dee0bb810c8c73 0xf0a3bec0b50409 0x5c23bfc2e705c2) (w 0xd143bf405980b2 0x1e0e00f869a8f03 0x3323c2c18f0da5 0x9923c3c229015a)))) (q (q (q (w 0xd143c087530506 0x1e2608d816c8f03 0x1e2e102807b0401 0xdea3c6c0ef0935) (w 0x43c0b2437b828a 0xa6e14d82d08f1f 0xf223c8c0770021 0x60c35247938352)) (q (w 0x1e5e09281c88f2b 0x82410882030a5d 0x3b6076869e8f33 0xd6a3cdc1510719) (w 0xcb4254479d8506 0x1e861af83a68f3f 0xbc41ff47a3880a 0x104c1ed47a58796))) (q (q (w 0x1e9e0a281f28827 0x1ea600e801f06b9 0x12a23d5c17b02c5 0x43c37847ad8d3e) (w 0x1ebe1b283568de3 0x13fa3d8c19703e5 0xc2c20d44ff8caa 0x6a4187838d03f6)) (q (w 0xf441e283c300fa 0xe2414e838c8f67 0x152435785448f6b 0x19bc2db47ab8f56) (w 0x1ac02687ab0a3e 0x16541f685b68cdf 0x14c02a845e8f6f 0x1324027846a8f73)))))) (q (q (q (q (q (w 0x1edc3d587b98f72 0xe3c15386bb0cde 0x1dfc132835f070e 0x4d409d83c304a6) (w 0xb041d6466f8506 0x904146866e8d77 0xff409f814b03f6 0x4d4129877f04ca)) (q (w 0xf0c03e82830352 0x91c119428d878a 0x39c23343fd8196 0x1ed2337c5490986) (w 0x94c1418265051a 0xc22146c77f0786 0x1cfa3d5c25f03de 0x1dfc3d987ab061e))) (q (q (w 0xa361e1828d0802 0x14b426480a7094d 0x135405384b28f57 0x1af425347bb8a72) (w 0xdb43a947bd8b16 0xb3a3dfc3c304a6 0xf0c18783870542 0xa363df828d04fe)) (q (w 0x1954187c1310801 0xa34222826506ea 0x1a441e182530efe 0x1ed41d08388851b) (w 0x151402a84c28f7f 0x1ce639c838c8f83 0x107420c82eb07b1 0x48c04481ca8f87)))) (q (q (q (w 0xf1417183dc8397 0x1f1615f833c87bb 0x9ec13647c78642 0x1f2e1a283568f93) (w 0x1f36098812b02d9 0x16123e7c2bf0bf5 0xaba3e8c2bf0592 0xe541d947d38582)) (q (w 0x1f5e1e884188fab 0x12a3ecc053055d 0x1f6e034806d0546 0x91a3eec2a50739) (w 0x1f7420d47df83d6 0xc8424d47dd8832 0x16608c80588fc3 0xb3a08cc2330409))) (q (q (w 0xb3e1508281075e 0xebe00d802102e1 0x7240e287e38f22 0x1f9e30e841c8fcb) (w 0x18923f4c12f0801 0x1fae3f483db05ce 0xb4e169825f05a9 0xeca16ac26305a1)) (q (w 0x79c25f47ed8262 0x1fbe265862307e2 0x1fc60b8803902a9 0x1f36098812b0f9a) (w 0x1df21b0c17b06c1 0x89c120477d8452 0x1fd61b283b28fe7 0x130a3fbc32d0201))))) (q (q (q (q (w 0x1fb236ac47f0daa 0xdc43488405081e 0x7ac0f786d48fdb 0x1b5617884cd062e) (w 0x1b54200840f0761 0xdc426387ed053e 0xec60f587f2853f 0x82426186cb08fd)) (q (w 0x106c0e681eb03de 0x132a36ac3710802 0x6443f947ed87d2 0xf443f684d68ff3) (w 0xa7e266829f0daa 0x134236ac1eb0801 0x132c31183ed06ca 0xa0c13c85d88fdb))) (q (q (w 0x1ff61b683568ff7 0x1ffe1ab813502e1 0xd140a8811b0f91 0x722400c007007e) (w 0x8c37481a90272 0x200421d826b004a 0x9601f8345098e 0x9601281a30c29)) (q (w 0x1be413582d90875 0xfc01283c905c6 0x10ea012c345098e 0x1332171c2d90522) (w 0x1bcc1ca84d50e72 0x99c130826b05c6 0xd1401283890992 0x1be6003826c85c7)))) (q (q (q (w 0xf5437c81210875 0xe2414882d70786 0x943da82e304ca 0x1b1a012c345098e) (w 0x117a090c26305ae 0x135409a806b0dbe 0x99422282a70542 0xd7c3d480190242)) (q (w 0x132426386e904da 0xd140128729071e 0x1ee40ba806a8033 0xd425e816702c2) (w 0xe3409f8673029a 0x43c13e8277004a 0x4861a2801904f6 0x1bcc03d840f0629))) (q (q (w 0x10ec16c83c30792 0x64130826b0242 0x661a280250e52 0x641a282790dc9) (w 0x941b686e8804b 0x6600c8345098e 0x642ec83450d7d 0xbdc20284d88033)) (q (w 0x7840e2402585e2 0x9ae0f084048243 0x9f617b82fb091d 0x9f424b82f90b4d) (w 0x163417f848c84fb 0xbee0ee824685c7 0x1f40d742ff830a 0xb8c2cc43bf877e)))))))) (q (q (q (q (q (q (q (w 0xbe42bd427d84fa 0xbe42d242e38916 0xe40b6440f892a 0x71403b81ae892b) (w 0x53421946738392 0x125624a81708867 0x13fa363c2a70091 0x101432f840105ce)) (q (w 0x1b7e1b8865e89ff 0x1ba6178840504f9 0x1e4237cc11b068d 0x1ce610182050292) (w 0xf3c12b8001020d 0xd3414584490896 0x7b411282428003 0x117c07b84cc8893))) (q (q (w 0x19fc1d540f78bf2 0x29c0fa444b862e 0x8ea33fc2170bf3 0xc22400c20f01e2) (w 0xd2a401c25f04c6 0x94c03c434b84aa 0x104e175841280f3 0x1e12337c0f70cdd)) (q (w 0x3ec224480581fe 0xc961ea83248893 0x1af227cc25309f1 0x1402f480781e2) (w 0x3d437e405d80ba 0x9a415f87d880bf 0xd14359826c8dfb 0xa8416845d98bb2)))) (q (q (q (w 0x162c15f847a8d67 0x117415f84a68fb3 0x202e3f8816c9013 0xe1c406c03f02a1) (w 0x1ca2407c389070f 0x183a318c631101a 0x1134145407f80fe 0x113609486728517)) (q (w 0x15f2394c3650801 0xd72160c46f0582 0xa441c5435d8f92 0x2036196841a8f93) (w 0x12a408c1170929 0x3c2954813854e 0x205e38f826a902b 0x80a40cc6550611))) (q (q (w 0x1594101481b80ea 0xf7408f83468acb 0x4240ec1a30e82 0x1e84200481f8172) (w 0x208608b816c8f43 0x9021c9c393086d 0x208e0f58437830a 0x954128825b0e7d)) (q (w 0x209619087468e7f 0x117a413c0b9040d 0x130c06a80ef0d72 0x1d1c26440ef81e2) (w 0x20ae0c488209053 0x68c3a08021038d 0x20b61af86ba8043 0xf62417c2090401))))) (q (q (q (q (w 0x1b363ee87c30d9a 0x402418c089013d 0xdd41324833831e 0x90c4198748906b) (w 0xa0413f8404906f 0xa0609a816c84ff 0x5aa41cc1a307b5 0x1d4103416b826a)) (q (w 0x20f60d081c71077 0x72241fc1250389 0x47c1ae4841823e 0x72404a808a9087) (w 0x90c09a812904d6 0x7a423f47498e92 0x89424d80eb01de 0x136c19086ce81df))) (q (q (w 0x3bc112849b044e 0xbdc19d46cf899a 0xedc1b884d90996 0x89c26d83210d9e) (w 0x3bc0c882250936 0x3bc41446cf899a 0x89c26d84cd0642 0x1b3c26a82250936)) (q (w 0x1b3e36e840481df 0x1b76200871d0809 0xcf414c815b0c1d 0xbd417980650476) (w 0x20a602882bf09be 0x56c13a82f30c1d 0x8ec2ed833d0532 0x722032c06500ce)))) (q (q (q (w 0x56e0f18067822e 0xecc1db839b05a1 0x1604089851484eb 0x183e1e884008533) (w 0x37e06f80e308dd 0x148e29181130b75 0x168a422c0550561 0x38411c48478eea)) (q (w 0x4740e4484983a2 0x7d401681089097 0xa9c1d0402d83e6 0x1c4e1b687128213) (w 0x592426c0550af9 0xd9427f484f80aa 0x5e411e48518fea 0xfac1f8859690a7))) (q (q (w 0xcec1e5874e90ab 0x11842a848578816 0x97437944618d12 0xaba344c25504a6) (w 0x75c11b426984d2 0x195c25446f38416 0x216e18c842890b3 0x10fa10fc21b043d)) (q (w 0x1ada42ec31d0632 0xc7442d42fd85fa 0x1ade0e98238863b 0x181242dc08305b5) (w 0x4c083485f8172 0x992009c16102c6 0xf3c009410784f6 0xaf42bd4013833e)))))) (q (q (q (q (q (w 0x21541a2859082c3 0x15c32543cf87de 0x1ea63d4835c8c97 0x12a2430c35f0759) (w 0xfdc19d48638642 0xbf4211885d07ef 0x8e23bbc7770472 0xc8420643f787ee)) (q (w 0xe055800290cb 0x165a055c1750d49 0x58419f44218842 0x3a410886b690cf) (w 0x46c3fe48698a8e 0x1642435c3450ffb 0x21a4435886d87de 0x145c21085930a2e))) (q (q (w 0x21be09f85470422 0x21c628b88490919 0xf761a2886b07b9 0x21be265886f0b19) (w 0xd4c2ca86370cbd 0x1974439c5950312 0xde409f840710d2 0xd1c1a084cb0b1a)) (q (w 0x14bc43783c506f2 0x197632e859490d3 0xfbc2c8871510e5 0x145c43483cb0be6) (w 0xde42a38211080e 0x4fc210852f10de 0x14bc2a382110a2e 0x21a6395858c8843)))) (q (q (q (w 0x21a2437c2110996 0xdc420248698422 0xe241e5867090e7 0x145c2f983cf051a) (w 0xe262c985470422 0xe24338c8550a2d 0x21b643685168713 0xf2c15f87510dd5)) (q (w 0xe3c0c6840908da 0x21d61b286fb076e 0x10241c781890fe9 0x176c17886eb0796) (w 0x176a43ac8750566 0xaf4204835f0f4a 0x21d42ca83910ed2 0x21d607287948f4b))) (q (q (w 0x21de1b28189076d 0xd9420282f10bca 0x1abc2bd487981d2 0xe4420f840106be) (w 0x8442c688790b2a 0x21b443781d3039a 0x10841c484cb0a8e 0x3ec36943898a5e)) (q (w 0x10863f88788883f 0x164420383dd0236 0xe2428b818507de 0xf760c2841e8713) (w 0x12321c4c3890ce1 0x37407184a907ba 0x1fc6074858c883f 0x21be10881750476))))) (q (q (q (q (w 0x9dc1ff83bd06a9 0xd9415082d10eaa 0x16521ffc6a90fea 0xfbc2c883ff0ee6) (w 0x11b4108855f0be6 0x84443843ff8a2e 0x21ee055852e90f3 0xb343aa870304c9)) (q (w 0xb2381c6a90596 0x1094108815f0f4a 0x60411c81cf033e 0x15ec38185950d4a) (w 0xffc2f983ef0b22 0x145c2af84e30b1e 0xe242658211032e 0x16342a3852f10f6))) (q (q (w 0x21e426585470fe2 0x215426585470a5e 0x21ac2c9402d8a2e 0x73e03e81a88303) (w 0x2941448317062a 0xafc0fa82ad067a 0x132c20f857b00a2 0x14bc1c48197005a)) (q (w 0x107e0f585f287ff 0x10960c580fd048e 0xffc10488230be5 0x19fc254842508da) (w 0xb42978389032e 0x1652016c58d0996 0x5d4340438986e2 0x106c152875487ff)))) (q (q (q (w 0x74c1e884030fae 0x5d41ff823d039a 0x151c016859b0abe 0x106c1e885f2854b) (w 0xcb401683ff8b36 0x166c34c86b6884b 0x202a3d2c547005a 0x183c3aa812f0732)) (q (w 0x104435b81ef0d22 0x166c104855f0f4a 0xcb42a382a5005a 0x166c212802d0b36) (w 0x74c39542a5805a 0x58419e442587a2 0x1d3e3a7833a8f4b 0x151c2c684250835))) (q (q (w 0x208e18583c6884b 0x151c254820f084a 0x10941e886b6884b 0x10962a384a9041e) (w 0xa9421282a50459 0x132c016859b0a5e 0x10963368546854b 0x145c1e883e50b31)) (q (w 0xb42cd8425101a 0x145c2a3848d03a2 0x83c42441d1854a 0xa9424681d10952) (w 0x132c2a385170a5e 0xa961cc834683a3 0x11b41f2c2f10d39 0x20361788696884b))))))) (q (q (q (q (q (q (w 0x1012424c3950fe9 0xe6c43cc3710eaa 0x744338487b83de 0x1ade35b854690fb) (w 0x1d541e1836d0549 0x7bc348807d0c1e 0x1adc1e886990352 0x21f42cd855f0ce2)) (q (w 0x3e436342a5805a 0x1ec03980cd01a2 0xef41df87930016 0x12a40d5841b083a) (w 0x21f41528209041e 0x151c016859b0a5e 0x6740e8859680e7 0x1ee28b852f032e))) (q (q (w 0xffa0d5c8710995 0x1cc2a381ab0412 0x1ce28b8855005a 0x132c19685f90951) (w 0x6ac107879e8357 0x14bc03d80730a8e 0x132c3f8802d0b36 0xf4420d40738a8e)) (q (w 0x4e43ea87cc80f7 0x7461b6860e8357 0x7ac1f788550b22 0xb42cd85f30a2e) (w 0x6f40f9402d80e6 0x2ae055859a80e7 0x1fd2152c2110e65 0x157c2ca863709fe)))) (q (q (q (w 0xd041bd43ff8b22 0x18de0bd85948bf3 0x15ea039c07302cd 0x13f4039867180aa) (w 0x1ce28b852f005a 0x67c0fc80a90005 0x15740b38111037a 0x145c27e84e30b1e)) (q (w 0x1cc3388213042a 0x14bc2cd802d09fa 0x9943fd86e48007 0x164414683d30f6a) (w 0x5142c983ef079e 0x14bc2af8003027e 0x215401684fd0a2e 0xe26585170be6))) (q (q (w 0x662039c68b0b25 0x2a60a081430222 0x16340e9872b0995 0xfbc28b41118a8e) (w 0x50e07484ca8283 0x1954170839b04c9 0x5ec2ca86eb0fea 0x6e41e3823702ea)) (q (w 0x6661e8855f032e 0x67e28b83cf0f65 0x6640cf87a70b25 0x13f400185910a2e) (w 0x145c42a852f005a 0x6661a287b2805b 0x151c0a0802d0221 0x446196807a805b))))) (q (q (q (q (w 0x83c254820910aa 0x14bc2a3802d0be6 0x1b52016c0030a2e 0x5041e8859106da) (w 0x21542f98003005a 0xe541da40038a2e 0xd141ea8106805b 0x166c434852e820f)) (q (w 0xd720cfc4cb0283 0xec31e41b9868a 0x2cc1e08315007e 0x20fc044879106ba) (w 0x12a42f681250f2e 0x157c1fb83170642 0x12340e6852f0422 0x3a4001859903b2))) (q (q (w 0x1dda0dec58d0996 0x15ec10886a502ee 0x132c07481bd09fa 0x1634271858f0aba) (w 0x16640cf852f0b36 0x165c1ef8598833f 0x1f920cfc19f037b 0x157c21981e50c4a)) (q (w 0x8561b883b68427 0x854159874d10e5 0x1a940ba8141039a 0x14bc2c680e90b36) (w 0x110c1804237833e 0xe3c109425784ae 0xbc4202835f074a 0x5040e68003067e)))) (q (q (q (w 0x166c0cf86a502ea 0x165415e852f01d2 0x84e2bd858d046e 0xe941af874d0809) (w 0xaf410985930722 0x5040e682370b2a 0x3a40cf859b0af6 0x132a0a0c58d0996)) (q (w 0x84e297859b10de 0x100a11bc2110ee9 0x1dd42ca428d8e9a 0x14bc152859a85c3) (w 0xe962c680e90603 0xb2c13283d30519 0x9fc11d817908da 0x157c10a82b3074a))) (q (q (w 0x132c074814109fa 0x16342cd8211033e 0x13f417082130a5e 0x163426580e90282) (w 0x506297859b0422 0x58c029819308d9 0x1c4085421382ea 0x14ba038c1f703e6)) (q (w 0x19441ff40ab8156 0x164409286728217 0x13f40a083010ca2 0x12543f1428d8006) (w 0xb860928797038a 0x42a055c0ab0a8d 0x5040cf80ab0602 0x166c10887750a8e)))))) (q (q (q (q (q (w 0x50c2a3828d0a5e 0x6aa055c58d0a8e 0x12543f2410b8312 0x6240cfc1170283) (w 0xc085855f0357 0xa085c0ab0b2a 0x195427c428d83ca 0xc061e8842d0786)) (q (w 0x165a1d2c1170ce5 0x9f443343cf87be 0x42c001858d03c6 0xfd434e43f789fa) (w 0x5d40c3846d047a 0xc2cc855f05c2 0x16342a383f70bda 0x183a1fac4fd0216))) (q (q (w 0x164432883f7826a 0x1ec141832e8867 0x5c2221c42d0c1e 0x1fa40a044f9822e) (w 0xe94001467187a2 0xc2af84330ce2 0x10b40c384248867 0x10cc09282e10ce6)) (q (w 0x13f408583f5051a 0x2ac2c680030abe 0xd241c386748217 0xe1e3408546851b) (w 0xfd620e88010f3d 0x151c2c6852f070e 0x10960ba80ab072a 0xb2c2368179070d)))) (q (q (q (w 0xcbc33c83d504ca 0xb439287e7045a 0xe542a3855f084a 0x57c146810b0156) (w 0xa3605583950216 0xe1e2af832f0f59 0xa341e783950c61 0x2ac085859902be)) (q (w 0x10960bd8680851b 0x1632219c10b0a8e 0xe3c1b043f587ea 0x14bc0bd843307ea) (w 0x2ac2ca85990b22 0xd86146810b0a8e 0x107420d8399020d 0x82410784a9065e))) (q (q (w 0x157c08f827b0476 0xc1a2817b0a5e 0xa341b083cf0b2a 0x166408580ab0a8e) (w 0x9ee2278362820f 0x1bcc11d820d0025 0x16640db84e30b1e 0xc1a9852f028a)) (q (w 0xd5c1c785f8851b 0xd861b4811f0766 0xb361b382cd076d 0x5d400183610a5d) (w 0xa362f68593051a 0x8340bd81450025 0x16541a987750416 0x138c2978003036e))))) (q (q (q (q (w 0x164c2f6828d0b1e 0x4e0858547020e 0x19441ca86810fad 0xb2c28141078b22) (w 0x5e4016872508da 0x157c1ca810702ea 0x157c0f28442820f 0xdf414b827a851b)) (q (w 0xa342cb834306f6 0x9ee107820b0952 0x163c11d8209041a 0xe8c203800309c6) (w 0xc02146c52f028a 0xa340ba86510e66 0xa5c104827a852f 0xd1c0a2828d02ee))) (q (q (w 0x163c2c881070b26 0x101c001852f09c6 0x17841c541078746 0x84c0f2813f080a) (w 0x1f5438283d70af6 0xd942af83950bfe 0xd82109c003020e 0xc297823b02ea)) (q (w 0xd2c373427b8b26 0x83c2548111051b 0x84c13d8209052f 0x41e001852f020e) (w 0x4c08384250b29 0x84e055810b0a8e 0x203c1c781610755 0x83c25484430692)))) (q (q (q (w 0x14bc2af81e50476 0x5ec0af80030b1a 0xd6a0b0c1070b2a 0x47c3af827b84f2) (w 0xc20e838706d6 0x9ec18443018a5e 0x10141eb8755023e 0x9ee0f2855f0802)) (q (w 0xdac132832f0d05 0x12a4180839904f6 0x14bc2af823b041e 0x5ec10981610006) (w 0x2ac00981070b2a 0x19420b0c10b0a8e 0x8ec10784a90222 0x4462ca817b0b22))) (q (q (w 0x109408882970ee9 0x14bc00181070b2a 0x151c085801302c2 0xc1420240138156) (w 0x4a055c1e706d6 0x4e2a3858d0286 0xeca083c1a50ec9 0x774009410b89fe)) (q (w 0x44600986b90006 0xcec17b87c50b11 0xf8c1f485cc82c3 0x9ee35685888427) (w 0x9ea14bc0510b11 0x48c0a0427b87c6 0x52439d43018012 0x16221a1c681065f))))))))) (q (q (q (q (q (q (q (q (w 0x15d40cf435387c6 0xafc17782ae86c3 0xd8419c804f0b12 0x115a1b0c2f709b2) (w 0x5d432985e30686 0x16ec133835a8687 0x4a415f8269055e 0xce40278589026a)) (q (w 0x155426c83610686 0x4142f8827b05ee 0xf8c23c434381aa 0x17c21a1c34306c3) (w 0x80a1a1c34303c6 0xbdc35e43638466 0xd9e2ab85550946 0x52402b811702e5))) (q (q (w 0x194c403845506d7 0xdac304437b8bc6 0x178c32982f706f6 0x52402b816e86d7) (w 0x174425b84570442 0x5be32985e306d6 0xe41b5c5e500d5 0x43c331437b806a)) (q (w 0x4621c3c1c5040e 0x1b1430443a3829e 0xe1c02a858887eb 0x5bc19c82130346) (w 0x35407c83e309b2 0x15d4010881e82df 0xcc335806a884b 0xcf422b82b3006e)))) (q (q (q (w 0xce06a80930112 0x115c09383e70b75 0xcc0e480b90b9a 0xc84110816f084a) (w 0x3e41f185d1096e 0x3542f883670ca6 0x1ae1a180f90067 0x49e2e88657096d)) (q (w 0x5be0e683e30aaa 0x3541a180f900d6 0x5e4027816480d7 0x194c0e28629021e) (w 0xd0e10381e30d8a 0xd9e04480b90c19 0x10d2212c653038e 0xdc428f406b80d6))) (q (q (w 0x118c15f85148867 0x13f60bc823a889f 0x145427fc0510ed9 0x113e1f88463089e) (w 0x354281c3f1097e 0xe4c11145e181f2 0x16e436d84468447 0x7221c9c3ed07d2)) (q (w 0x100c2008095025e 0x3422ffc1e70bf3 0x8ea01ac205006a 0x4d41b8816d0d0e) (w 0xd410481fb025e 0x20c20286c50022 0x17fc41c871d04ba 0x194c07c80d50346))))) (q (q (q (q (w 0x254312403583ce 0xd4318c1c7038a 0x178403581e7016a 0x1c243a3851e806b) (w 0x145428d83210442 0x17861f883ed093e 0x195e1f883e90a41 0x1782338c22110ad)) (q (w 0x1a0e035803501aa 0x5ec28f84330215 0xdc4085443382ea 0xbc431984048d3b) (w 0xd1a35bc33b0e8e 0x1a0c30c46b98d2e 0x1b1e1f884be8d07 0x19c624f83210ce1))) (q (q (w 0x1d5413283750809 0x1660c380588dd7 0x1d1c2e583710d9d 0x841c946cf8b16) (w 0x215a379c65308aa 0x1bcc110832103ce 0x1bce06a81e70172 0x171a382c1a306c5)) (q (w 0x20c2395c5b90e12 0x9741768011004e 0x79c32984031072 0x1d961f484b48e77) (w 0x1d1c39547778442 0x3541f683e90b0e 0x1d9619087648e57 0x1bcc38287770e56)))) (q (q (q (w 0x194c05c83f48de7 0x173a1fac6f303ce 0xfd4382872b87d2 0x1ac01a86830de6) (w 0xfd61b88550806b 0x18c2341c0350c25 0x1a4c1fa463183ce 0xd7c305872d0a9e)) (q (w 0x19f415f84050d8a 0x155c2ff85450e3a 0x18c40d181e70ca6 0xd4233868300d6) (w 0x17fe0d1862c87eb 0x182c01e882f10ad 0x17fc0e383630112 0xc840f3865301aa))) (q (q (w 0xfd42ab80f90946 0xd603580350d06 0xd41fac3f10a31 0x2c4044860c8c63) (w 0x2c63298343038e 0xd0e0d183e90b49 0xd42a484cd0162 0x414318806b03ce)) (q (w 0xd8a058c03508de 0x194c1a181c706ce 0xd405880f903ce 0x113a01ac63100d6) (w 0x2c607f806b81aa 0x1b1a1b3c3bd06ad 0xbdc23c40b18162 0x17ea0b0c1610676)))))) (q (q (q (q (q (w 0x17ea318c4b71012 0x18c419085d10fb2 0xd9428f45d182c2 0x64434e46318a36) (w 0x1a4e0ba810a8d07 0x1f4423582bd08e9 0x8560c882148de7 0x1bcc17883710ba9)) (q (w 0x3fc06a833d0676 0x1cb40d187648e5b 0x1cae0d1872b01f6 0x71404a812f0ba9) (w 0x2c40ef872b038e 0x193c19c472b806a 0x1742327c04d009e 0x3fc07d80d50e56))) (q (q (w 0xbdc2e4472b806a 0x1d9639583f48e5b 0x81c314c3870c51 0x71c04484250c9e) (w 0x1d941a181df0ca6 0x3fc395846f099a 0xdb41ad4035806a 0xfc4338850e884b)) (q (w 0x1b3c03580f901aa 0x17c401a831701aa 0x30c101406b8d8e 0x7bc03540c38192) (w 0x30c186836280d7 0x1ae03585f08187 0x1d3a327c2eb1071 0x193c18b80d503ce)))) (q (q (q (w 0x9ea035c03500d6 0xc5c0b0427b85ee 0x1ac06a803501f2 0x584019810482c3) (w 0x58406a816f00d6 0xce01a80c300d6 0x193c2e881df0bf1 0xd407d80ff01aa)) (q (w 0x1742035c0330162 0x71c0e280950c4a 0x3fc05881df00d6 0xce06a803301f6) (w 0x1ae1f883430a31 0x2c601a80c30066 0xfd432986c50c51 0x1ac1038203047e))) (q (q (w 0x11bc186857d00a2 0xcc26680b101fe 0xfb428d4033806a 0xa0c184403587e2) (w 0x2c6201840105ca 0x147a061c3710901 0xd9420241618e5e 0x7560ea877a82df)) (q (w 0x12211fc18709f1 0x2040a980d10732 0x1ec20e81ad0016 0x21403b809e8093) (w 0x1a4421683d7035a 0xa3204fc02903de 0xfa41c985b90e7a 0x3460f3865307da))))) (q (q (q (q (w 0x58a146c7670409 0x124101415982b2 0xcb411480b50093 0x1e82172c1050efa) (w 0x12060bd83d1071e 0xdc424083f10a3d 0xf4404f80990802 0x54c3c544f981f2)) (q (w 0xc5228dc1ad0016 0xe740d6829d00fa 0x105628d81fd082a 0x111e22383e70879) (w 0x34007851b8d82 0x27c3aa8009049e 0x13e41a584150736 0x1056019833901f2))) (q (q (w 0x1d5412a87b30cad 0x3e420a8399013e 0x9543aa44158066 0x27c312c3c309f3) (w 0xf4434c830b0652 0xb9407c84150cae 0x7441a3409f8066 0x81c27883810132)) (q (w 0xf4431783c70622 0xe062b282008133 0x195a20ac36d0801 0x26604f80330132) (w 0x15961e888230d31 0x18a61b881930765 0x159432b464f8b0a 0x184c019809f0132)))) (q (q (q (w 0x27e0bd86d88133 0x1b0614f877509a9 0x18a2367c6f3067d 0xe0c0a946d990f6) (w 0x10742158315007e 0x8a405a841b0406 0x147a215c77d065a 0xb34132472b857a)) (q (w 0xf0c12986e0859b 0x1d3e1b98369068e 0xa4a04cc0990be1 0x19f418a803f0706) (w 0x2d420d807b083a 0xa4e3be832d0452 0xc523b2c38f0f45 0xa7408e80110172))) (q (q (w 0x1d540e4861d05b6 0x1d9404a83050606 0x79c329817b0902 0x1b642c2429d8ab6) (w 0xa7619c855b053a 0x2e404f86c508a1 0xc5216dc1e70ca6 0xe743ee83290cfa)) (q (w 0x27c228814f007e 0x81410181a30d8a 0xe3c0f3865305b6 0x1ad40068446807f) (w 0x68c1a586c50db2 0xa7401f83950702 0x27e19c81e70ca6 0x79c04f84110bf1))))))) (q (q (q (q (q (q (w 0xa760f386ea813f 0xbac14e800d0725 0x107420c87d70652 0x193a14ec1e70ca6) (w 0x1bfc22842db8eea 0x171a181c0b903fa 0xc0c1c381a307d2 0x79c32984d500aa)) (q (w 0xb6c3ba86290607 0x35404f829d0412 0x224425409f8672 0x17fc1c342db83ce) (w 0x1f0416d860b0172 0xce40f38653013e 0x18341a18626813f 0x10660f3865305b6))) (q (q (w 0x106410486d9108d 0x35404f85630a92 0x79c3298293020a 0x27e01983390132) (w 0x421d9c87b0765 0x68c08e83d904ba 0x115a1ecc1c70392 0xf6404485f987c6)) (q (w 0x194c18680b90836 0x17fe0d1821287b3 0x17e21ecc3d90406 0x17e605c81fd0dfe) (w 0x191c17b812906f5 0x1541c3437b8b12 0x24c1bd86230c9f 0x1d0401081c7040e)))) (q (q (q (w 0xdee32980d50346 0x19f612882910021 0xf642fc837b0425 0xdee32980330672) (w 0x41235ac3e30aa9 0xcc04f842b06f6 0xf9c2cf437b8132 0x10d2375c5a51082)) (q (w 0x2640f1809f06f6 0x8140a786cc8133 0xdee1de838c813f 0xc6412bc27304ad) (w 0xabc19e833f052a 0x166c23682bf055a 0x15742c7857b0633 0xfcc04c80d5011e))) (q (q (w 0x2642c683390f72 0x10143a383888ecb 0xbc435e43898642 0x12a40f7859b0712) (w 0x3e42c683898af6 0x1dde04c80d50eca 0x151c23681d310a5 0x74c42c477d81aa)) (q (w 0x1df407c85470b36 0xce404c80d50eee 0x812172c2e503a7 0x412024c2290092) (w 0xb960e982e50856 0x1d1a3bbc55f0db1 0x1a040bd82bd0896 0x1ddc225c59502f6))))) (q (q (q (q (w 0x1df62a3857b0eef 0x10fa3c5c58d01aa 0x17ca21fc31f0636 0xce40e982e50f16) (w 0xa4c08241d38132 0x74c3b281e70ca6 0x1c14010885e85cb 0x1c1c0ba83ff0ca2)) (q (w 0x3542cd82210eea 0x12a42a381e70ca6 0x15ec3bb833901f2 0xce406a858d0a8e) (w 0x8617281d30132 0xe1c172c1a3079d 0x1b1432986050172 0xce4265805503c6))) (q (q (w 0x1dec17e8428879f 0x1c1618d831f0432 0x74c2bd83cf0b31 0x1cca010c0210132) (w 0x84427e40998412 0x16a4237853103a7 0x1c1e14f84d4879f 0x14e429a82210e11)) (q (w 0x162a384c53f0942 0x74e296846b03a6 0xf3e009844f079d 0x4c06a844f07e9) (w 0x1b1e01080130d8e 0x19c2399c3f10a19 0xfc4292849f0e2e 0x170438185b48ce3)))) (q (q (q (w 0x13e22dac5690b7e 0xb43d9842d0596 0x171a27cc5b70b72 0x16d427c81991092) (w 0x1c5e0bd870689f3 0x1b0624d820f0d81 0xfb41f4814509f1 0x5d40bd81cd03ee)) (q (w 0x83c053823b0472 0x1ccc1f884bf093e 0x3e419c80d50ce2 0x8400986c707ea) (w 0x842f88012897f 0x19ca25fc613097e 0x86c03244f9825e 0x14ec216853f09fa))) (q (q (w 0x14c260875107d2 0x11940bc852d057e 0x79c009833901aa 0x14cc29484dd097e) (w 0x8740ed421b8042 0x1b1e11d823d0432 0xc8411087750e11 0x14e2384c4a10a7e)) (q (w 0xf4439486c702f6 0xfa429a853b0e12 0x86c07c84a107da 0x35404784dd0a66) (w 0x6dc01080130672 0x86e25f81e707e6 0x1ca229dc1e710e5 0x20a423d470987a2)))))) (q (q (q (q (q (w 0x15dc2d984ef0b16 0x35411d82110416 0x1aa435987f489df 0x5e41f684710156) (w 0x13be27781750d0e 0x16022bbc4b90475 0x161419083ed0ed6 0x215a2d9c58b094e)) (q (w 0x12cc2e586b38642 0x1ade42b86b68ea3 0x1c0c0a285d90ad1 0x12d403880ab06ca) (w 0x1c60db84ad095e 0x51405585d90b69 0x7dc2de86330b9e 0x1adc03880a70642))) (q (q (w 0x1d4425c81e70472 0x5d425c83ed07d2 0x15dc0bd85b302ee 0x13bc07c84ad83ce) (w 0x20a225ac33901aa 0x11dc275856f0b5e 0x824105807b0b0e 0x9d2277c23b07d2)) (q (w 0x1a1c29d830506e2 0x41419684ef02ea 0x12fc10d84b501aa 0x189213ac0210026) (w 0x10b41e8830b0652 0xfa4104864100f6 0x18ba185c1e70476 0x16dc2e385bf068a)))) (q (q (q (w 0xfb41f48145032e 0x1eec10781f703ea 0x1c24320453b8966 0xdc43ea45698c7e) (w 0x29c0fb81450b6a 0x15a4038c23900e2 0xce429d83ed07d2 0x5d40bd817703ce)) (q (w 0x9d407c853b8616 0x4c19c80d5096a 0x9d610d84bf0042 0x135a1f2c3e50859) (w 0x136a1f2c3e507d2 0x117a25ac0d50d4a 0x134225ac4b502f2 0x1dd426a83ed0ed6))) (q (q (w 0x12e424d84db0642 0x12d606a84b501f2 0x35422f83e50e0d 0x86c13a81e7096a) (w 0x8419c8013097e 0xf9407c86c087cb 0x35410d8275096a 0x86e01080130672)) (q (w 0x7d411c81b103b5 0x11bc07c84ab014e 0x84411d817702f2 0x16740db80d5011e) (w 0x110c2d2427589ca 0x5e411d83e90412 0x158c06a846f020a 0xfb41f48070820b))))) (q (q (q (q (w 0x5d40bd81770b46 0x3e4255820f0476 0x35413a85a9020a 0x79c1f980130672) (w 0x8410d8531097e 0x176a038c21b099a 0xcea082c465057e 0x87410dc423087e)) (q (w 0xcea13ac23b0432 0x86a1f2c2f70e0a 0xf940ebc23903ae 0x3e4250827502ee) (w 0x14b417b82fd020a 0x14f426e85290a66 0x1622082c01301aa 0x16c427684791052))) (q (q (w 0x8ec1f1820b0ae6 0x5e41b0421b81aa 0x1c408280130436 0x12da10dc0210672) (w 0x8ec13ac20f07c6 0x4540d881f487cb 0x6c625b80a70472 0x6c20ebc2fd03ad)) (q (w 0xf940bb827507c6 0x23c082821b01f2 0x84009833901aa 0x10d403884bf036e) (w 0x1f3c22f410580e2 0x41426480d509b2 0x6c6010801300e2 0x6c407c869f0935)))) (q (q (q (w 0x8408284c101aa 0x83c17b81d68363 0x136425d84c5099e 0x5e422f80f90936) (w 0x132426081b102ee 0x84009833901aa 0x414266810500e2 0x41633f855680e3)) (q (w 0x119c0d8c2bf0ed9 0x4120ebc54901aa 0x71404a8197085a 0x5942a9810f0392) (w 0x1542082c1e707d2 0x1db42a682bd0e06 0x5d42a183ed0c5a 0x75c07c84a3020a))) (q (q (w 0xce406a85450f82 0x149c2a484bf0026 0x137a07cc02100e2 0x3e435a410585ee) (w 0x130c01080710026 0x1c9414d402180e2 0x1c61ca838b005a 0x8ea07cc78f0391)) (q (w 0x86e0bc81d781d2 0x34213ac0e9089d 0xe1c10d81a30412 0xce405a857b03ce) (w 0x34413d858881a3 0x15ec3dc846b04ea 0xcea068c0e90672 0xb1c21f842905e6)))))))) (q (q (q (q (q (q (q (w 0x194211810d058a 0x5e427e8219043a 0x15fc3dc846b094e 0x3a42bd855909c2) (w 0xd52032c0d10672 0x1012068c255049e 0xbc419a810d90c2 0x1ee03d85248433)) (q (w 0x15ea10ec55b0db1 0x1a213dc51507e2 0x21214dc0290252 0x216050809b05d2) (w 0x9e01380890dfe 0x1d0410380390535 0x1ba01cc0430346 0xbc409a833f0566))) (q (q (w 0x28a050c4030802 0x28438e83db05da 0x191c02180390052 0xd4c32980b505b6) (w 0xa4a050c1e30af6 0x8a421582030342 0x191a050c0b50142 0x161a14dc0b9016e)) (q (w 0x15ec1b181a307d2 0x6dc07486c685d3 0x16140bd857f09c2 0x23c1f982e9043a) (w 0x284362829b094e 0xce4074806504f6 0x1962bd83530042 0x28615782570bb5)))) (q (q (q (w 0x3a42ae858f0631 0x23c1f9844f00aa 0x17cc032833901d2 0x10ac1968048843b) (w 0xa32024c21d016a 0x24219821d8d02 0x3c30b425781d2 0x5d4219865b04f7)) (q (w 0x9ea14dc205051a 0x8240eb8433001a 0xa41f882570536 0x58a12bc0b500aa) (w 0x1a742ca427b80aa 0x8742af817502f6 0xce402a80e904ae 0x1e1a10ec1ef016a))) (q (q (w 0x87419682930102 0x19401080490be6 0x11a439e86de8093 0x9ec0ba81790d0e) (w 0x194c102813f0d8a 0x87619c80b503ce 0x3412bc3710d25 0xb6c234847503ae)) (q (w 0x874104821b0eea 0x3a419c81e70ca6 0x8760f386530526 0x114439d83710e3d) (w 0x9ec0ba817b0cb6 0x68c3298205027e 0xb6e01481e70c9e 0x1144128838d0dbd))))) (q (q (q (q (w 0xc52174c011085e 0x9fc3a283fd10b6 0x10c034806f0076 0x75c0ba82e9001a) (w 0xa4c10481fb0eea 0x3a432781a30ca6 0xa40f380b50d8a 0xa4c10e86c505b6)) (q (w 0x2d419c81e70ca6 0x78c2ff864e843b 0xb6e05a827f8672 0x78c172c2e50c9d) (w 0x12410e82db0b32 0x19419c8021016a 0xc7c18d80a08093 0x11b425482bf0f8a))) (q (q (w 0x23c13a855d0b1e 0x19419c805501d2 0x1782050c3f30092 0x1ec32b421d81d2) (w 0x1ee10e830d07e2 0x8cc10ec6010cad 0x124188807b03fa 0xa34004843280f7)) (q (w 0x15401483f10536 0x7f62038233080e 0x149430782bd0c61 0xfc432b876d07da) (w 0x8403d81fd051b 0x19419c805501d2 0x1ee0f780a10092 0x28403d877d0711)))) (q (q (q (w 0x17cc024833901d2 0x2860bc86c680f7 0x115423484310872 0x72400b808483fb) (w 0x7f200bc0890dfe 0x86a042c0e90172 0x1154234829b8442 0x5d436f868685b7)) (q (w 0x81409f83a304f6 0xce40db83f3010a 0xb6e16d860885d3 0xce416d823305d1) (w 0xdc400683b28467 0x5e4343846905b7 0x194c19c827b02ea 0x9ee102813f03ce))) (q (q (w 0x11a40ba82db0d0d 0x9ec104821b03ae 0xce404780850466 0x194c1f981b700ca) (w 0x12403d81e7002e 0x1a841c940858042 0x194c18880b9085e 0x96c19983148467)) (q (w 0x96e129825d04a2 0x196c09a871f0eb9 0x4408c81e70052 0x193c0d1865304b6) (w 0x4660f380170466 0xe540a9800d0db1 0xce4102829d007e 0x1a44098628807f)))))) (q (q (q (q (q (w 0xc0a030c06108a2 0x5d4030800d0db2 0x8240eb87750052 0x2141198119007e) (w 0x840f38653002e 0x124032833901d2 0x5c119403f80f6 0x7341f1812680c3)) (q (w 0xf62030c0e900c2 0x1840f180b70bf2 0x19401f827f0042 0xffa01fc07b0092) (w 0x75c3ba865102ea 0x186074859b0442 0x1a60db80e90141 0x1a423686d90895))) (q (q (w 0x2e432781a300c2 0x79c32980170c0a 0x163c074808f07e6 0x186254855f09c6) (w 0x2e405b86c50c09 0x78c030859905ca 0x194024807b007e 0xce201fc3390042)) (q (w 0x1452024c0e903a6 0xfc009806187e2 0x100c1eb883480cb 0x185a034c755080a) (w 0x23203dc00907e2 0x1d5404e80a3002a 0x1db200ac047018a 0xf22042c3f10e56)))) (q (q (q (w 0x100c0d483db0d72 0x1540428012811b 0x19401f80e90672 0x9941b78404813b) (w 0x64c03740a18eaa 0xaa41cb808d012e 0x8bc06980830142 0x2341658878811b)) (q (w 0x1ec1888015013a 0x2cc057830d0626 0xfc00980e9079e 0x560f780210672) (w 0x146a03dc0e90109 0x93c006800f0f26 0x21612a800904a6 0x20d2046c22f019d))) (q (q (w 0x8bc20280cd0106 0x27604680470eaa 0xcac19380a100f5 0x540f78055013a) (w 0xce40748021079e 0xfc0098065010a 0xc440d4821c802b 0x4d40374065815e)) (q (w 0x10b42b282cf012e 0x11c32486570c1e 0x28a03dc1a900d2 0x32c01480470eaa) (w 0xcb403d80298102 0x5413a806503de 0xfc0098021010a 0x1960f38878802b))))) (q (q (q (q (w 0x99404182eb0199 0x8bc202840306ea 0x1d3203dc1e70eaa 0x20c06540858566) (w 0x1b140084083864e 0x156c03d80b3015e 0x2bc3628646812f 0xcac023808d0166)) (q (w 0xfc0108049012e 0x79c0344049802a 0x101421684f880d3 0x276097860e812f) (w 0x2440e381c9035e 0x1b1400880450196 0x28619881e7012e 0x21c0e4812d0135))) (q (q (w 0x28204dc0a10102 0x5e427740298052 0x191a050c0e908d6 0x1b1401480b3015e) (w 0x156c19680690142 0xce401080490a5a 0x540f3803f0026 0x11440ba86a88053)) (q (w 0x8dc0eb843d0566 0x182410883ed0eda 0x24006800f0a56 0x12619c805501d2) (w 0x3a403286f30ed9 0x196024833900aa 0x82406680810021 0xa8c347846103ae)))) (q (q (q (w 0xcac0468045054e 0x1b14303833900ca 0xcac04640458092 0x181c022807b008e) (w 0x26a022c0490d8a 0x1a4362860703ce 0xe4c0cb862e80cb 0xc540a280a503f2)) (q (w 0x9443cd852b08b2 0x24129800d001e 0x114196806504aa 0x8400a81e70052) (w 0x5601f80130672 0xa600980e90ce1 0x83c11c81cd0519 0x15439983f1093e))) (q (q (w 0xce4014840700c2 0x5401f801301d2 0x119414d84a08053 0x1acc23d40458a7e) (w 0x11425c821b08ba 0x14b2022c0e90672 0x14e2030c0e9095a 0x8843ba81d704ae)) (q (w 0xce4074853f0942 0x18425681e70092 0x79c0748339008a 0xe6c116841c808b) (w 0x7f2024c0690652 0x1a1c024800d001e 0x3a419c808f0616 0x2052030c1b707e6))))))) (q (q (q (q (q (q (w 0x5ec29c8049001a 0x137429984a10d8e 0x6dc1f980e9011e 0x114030853b0672) (w 0x5401481e7002e 0x4c07483390042 0x14242e14015807e 0x8341058114802f)) (q (w 0x23c074823b047a 0xda41db4029836e 0x17b43b682b3008b 0xa40ba817b0b92) (w 0x1884074858900aa 0x542f983e30672 0x213a00ac03f0026 0xac2014c23d0376))) (q (q (w 0x146201fc24b049a 0x5410483f10832 0x12600a85a70b1a 0x54030c3f50b19) (w 0x2061a1864e80d3 0x15f40f3858d016a 0x2e4040408f8672 0x11bc04780270c1a)) (q (w 0x79c329858d09fa 0x8403483390afa 0x9e02480150b4e 0x1d5432480910dd5) (w 0xe404183db0806 0x2d4362860d0086 0x1a40f386530526 0x9c06d80f70956)))) (q (q (q (w 0x542b180210b4e 0x189c37f8010804f 0x16341f180268073 0x2e404f4027802a) (w 0x168c381846e8087 0x158c0ba817b02f2 0x12ac03285a88093 0x12411d820f0422)) (q (w 0xfb41f4859f0b4a 0x14c41fa8563086a 0xce400a858d004e 0x79c42840498042) (w 0x7cc378816680d3 0x234023807a8103 0x2ac36d87450c0e 0xfb40f380650b3e))) (q (q (w 0x36c07b84ab086a 0x158c01083f50092 0x5600a80270b1a 0xc52010c3451085) (w 0x1e44148838d0782 0x1b92013c1c9038a 0x5430a40478ea6 0x19617b85908093)) (q (w 0xe0203dc2130379 0x7bc43940838346 0x1ee415f8268811b 0x18642cd408f88be) (w 0xd601a886c8123 0x1bc03680311025 0x47c3a0406d876a 0xfb41f484d109ae))))) (q (q (q (q (w 0x16e2037c4cb0fde 0x26e328859107d2 0x1304024801500dd 0x73c1e24049802a) (w 0x1c5c311406f8786 0x34128879a813f 0x1a426a40a184aa 0x131c30a862309a2)) (q (w 0x12f40ba817b013e 0x7c400983ed002a 0x120437740698092 0x131c1e8872909aa) (w 0x185431180ab0fde 0xb2c337833e813f 0x10241c786fb0566 0x9420283cb0eaa))) (q (q (w 0x188c26387ed0e52 0x961f684d10fde 0x103411b83370d15 0x136c108802509aa) (w 0x135c00c84d3013e 0xfb41f4806909a2 0x7c400a84bd0026 0x5600a84cd0092)) (q (w 0xfb42a340198c26 0x128a012c0150a9a 0x47c212404981ba 0x79c36d80ab04da) (w 0x151a00cc019004a 0x5400c855507c6 0x132c04784d0802b 0x9638f85d48033)))) (q (q (q (w 0x1a611381e90485 0x23e32b83eb0a2d 0x23e04788550a41 0x1fe204fc1e90fe5) (w 0xf4403740a583d2 0x1be04783470bea 0x542f981ed03a1 0xd5a037c06f011e)) (q (w 0x1172055c1350252 0x192057c0dd01ce 0x187c42785230226 0x59200cc019067e) (w 0x1ee406a80190532 0xfdc0ba86f30672 0x1a407f80a50fe6 0x6600a808f00de))) (q (q (w 0xe043ee83bd0155 0x29411387f30032 0x7a400a808f00de 0x1af44044019802a) (w 0x118a032c33f0fb2 0x18541f8844f01ce 0x1a600a80030f0a 0x1be29685f70b05)) (q (w 0x11cc23d868b08e9 0x3fc2818002811f 0x29600a806901aa 0x540c886df0be5) (w 0x1d342ea40ab8032 0x4d437980af0167 0x3bc22486d3031e 0x2ac2f981ed0486)))))) (q (w 0x164a062c015014a 0x2442ca84a910ca 0x17cc0f682410412 0x24403985948197) (w 0xcc37980cb02ea 0x2ac06280fb01fe 0x6600a8019014a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,12483739734),(9,12886425686),(10,12886327449),(11,9150639005139001606187),(12,1053942380041019489),(16,1094503917570941062),(18,76171514204269011489194137),(19,40380067282975934759047468857209077894),(20,23878683261842879380979743),(22,1139543212648169648),(25,1135009921240342615),(26,1884342),(28,58639839069355527435075730),(31,5302149134),(33,76473708765688919074758795),(34,132506654998704),(35,1121523866068074690),(36,7084252339176946802719),(44,11745239175),(46,11678122127),(47,544988885588344857),(48,1491040),(50,9297861653862831292448),(51,101167352111254),(52,6863008546220384919649),(53,102816350470231),(54,72845455270037576767119496),(55,8633913938910936162318),(56,9335137998011658223760),(60,116009685147786),(61,2031858),(63,16616891588724640790027769954500288533),(64,55617339480852336122085390),(65,8966171565502290649262),(66,119311038160928),(70,136905372663961),(71,76171182126798501602263056),(72,16912924796),(75,9335174016363987927223),(76,103916264497184),(77,1982694),(78,1139547611231355047),(79,1139516821147615385),(80,129205704016046),(82,837769597927235681),(84,2028404386284037923464322595741730),(87,702640713216827423),(88,1121530462466408600),(89,75264192429539714589655072),(93,851278746333962378),(97,136905372598417),(104,15571148995),(111,79167052046361),(118,292766414593564689),(119,106115557187614),(124,6789226060323517489166),(130,4464548962835624091665),(131,133605830877331),(132,138554573168781),(133,76171514199765411928932528),(134,9187451427389522444336),(136,102265319989334),(144,1121502422369714342),(160,7158165463547868733606),(161,53332085841953),(163,1486246156249423882),(172,274745968703152142),(173,100617059246230),(176,72542264228618128427761696),(181,1049434931854622862),(183,1121528813870317752),(192,9187573050422145663062),(204,9335174031210683621558),(205,12953551008),(207,873799495061995695),(211,8965991420966902775942),(213,1085474175173714095),(216,3579060206900091166734),(220,1094503917570801798),(229,824256600088977543),(234,1000285777286411089550051131417),(237,297135834677153679078179749912),(265,16644980823),(266,136905372598465),(268,75262421181789881689120816),(271,15089999657227778498594),(273,307039355139028688265558638620),(287,100617059180686),(308,463918595744325646),(309,1121523865061171383),(310,13423403142),(311,15436669062),(318,16644243545),(320,128104850079910),(325,297137347494842340577020051490),(331,1116958680366063631),(335,139104932995102),(338,833234654902837280),(341,508960089509019718),(352,79172421288017),(358,72846303982418745798033553),(361,16107839632),(362,117112015749264),(368,8523269561548874842287),(369,83569393999950),(381,106115154444448),(383,106115154436256),(384,828762948562706567),(391,136905574121649),(398,122408351372412926619615298),(401,307039356319737415769300418588),(402,139104530301141),(407,846779546028187787),(412,1425454),(419,15705358563),(420,16242229475),(421,16242262243),(424,13724918087124272185396),(425,16643711054),(430,127008760971398),(432,136349106233360),(435,9039999098385983758502),(437,435798722628920782726720323616),(445,9039999100033305043114),(447,8744815161660094955674),(448,1053945679448522926),(463,9298244509318174679241),(466,1089973376754573487),(471,96768768532615),(472,1139547607875936432),(479,134704335896755),(486,563016481593065532),(494,106114617417881),(506,12214599767),(507,1139547611231355057),(509,1094478076094898330),(519,1089954680358510679),(521,134706416558269),(522,136905574113464),(527,12953526454),(528,8634116660276386717862),(529,1842027226665943074),(530,136904701427878),(531,14647165200672710262850),(532,14942313105852063088706),(533,1139547057717362845),(534,1139547611231617208),(535,124804368777350),(538,2031712),(539,106115490054319),(541,80273610948638),(542,1035908187906162790),(543,123314123386407213708361757),(546,132506923581645),(547,1089997563459879046),(550,1089973376754573489),(552,1080944184179867760),(555,1116972981198831736),(556,1053922586415644778),(586,96768768655499),(590,1067415241073893455),(604,1134992872366907451),(623,436897547668414481),(632,139104933011672),(633,136905574113463),(637,139104932995265),(639,29319661219454985995280401),(640,626472924366164548418442690754),(642,436899746758762513),(645,9335137998014409965762),(657,9150620988537844391975),(744,76171476923422911161360416),(745,783705507583754289),(746,1121523865061171353),(747,1117024659184681049),(749,436897547735801887),(750,100617260687510),(751,15839617219),(753,828762948495417479),(754,114905475383328),(755,508942495779250208),(756,8855139778499468304443),(757,436897547735474193),(758,2031846),(759,9335169527061703000269),(760,16644489303),(761,2031798),(763,481917598943272974),(765,544988887064903712),(766,1116994967538450464),(769,1121530463808848073),(770,80273610948694),(773,864771402066083904),(774,80273610948704),(775,1139547611231748280),(776,16913465468),(777,12886392896),(781,1040432131183337622),(782,139103053611202),(784,16644522042),(787,103366643826827),(789,1058448728581857446),(790,16241918016),(793,9298280537558256320614),(794,1139547611231748312),(795,1080911193931391023),(796,1139543210634641553),(797,1044962120432017583),(798,1040432130981970062),(801,15503745190),(802,783706608773414958),(803,80273610948686),(805,842269899086766219),(806,106114617491598),(808,1982567),(809,842274297670213779),(810,132505715417264),(812,842261651407437968),(814,8855000164164455546922),(815,1135039612953886896),(816,1135039612953501872),(817,94011398602766),(818,481917598876090382),(819,1094477526070509718),(820,103912238383212),(821,97311141625888),(822,103908211359776),(823,12886081569),(825,1089973376754573478),(826,1139543212648317098),(827,292766415130460189),(828,1139544862318485724),(829,130299711848496),(830,129206240559238),(831,562982392370028573),(833,9298280541961001115832),(834,8560226104488653357120),(836,138555110088899),(837,563012083009585200),(838,7084252354570109820987),(840,16712106200),(842,1094477526070542490),(843,136904701575321),(844,1139547611231781084),(845,14564253830),(847,292766414593589277),(848,1094498968359362743),(849,270248416054075421),(850,562985691509030944),(851,106115490054193),(852,1121528813870252208),(853,869297544769020057),(854,436897547668422673),(855,508966138500882511),(856,8966176068551893532811),(857,75262421235833075002507293),(858,136352327458880),(861,508963937799503889),(862,563003285641101341),(863,128108608635078),(865,127005875183766),(866,12282175623),(868,9039999095634050605222),(869,436884902009831449),(870,9335169527061636006076),(871,1080943081916399648),(872,436897547735523345),(874,136905574121665),(875,1121530462130856089),(878,1135044011537268920),(879,1135044011470176432),(880,1094490721619607746),(881,106115154460838),(882,136904701657304),(883,136904701657271),(884,127555698098265),(886,73449401725068866288173190),(887,9335174031210750476482),(889,131951059804241),(890,508950193568473105),(891,360331405596811281),(892,128658095595687),(894,3800466176182080364561),(895,101167352135815),(896,1121530462130938039),(901,111605799575566),(902,1139540462862344379),(903,3800421136337515831313),(904,1139544860908806301),(905,136904701575361),(906,563013732679901244),(908,9335151511563212128460),(909,76473745654662473696542925),(912,1085494518957547718),(913,132506990485703),(914,132506990485680),(915,1085495067505336465),(916,1121530463808970936),(918,9150665986049667965015),(919,508960090113040416),(920,1139516821147566234),(922,103366643826845),(923,1139543212648243401),(924,58639839069350577686372486),(927,138554573152451),(928,1094477526137757862),(929,563003285104230429),(931,508960090381475872),(932,75262753561001015309910150),(933,1139544862318362829),(934,119303521828896),(935,9003105615186568749260),(937,1044962122311344322),(938,1121515617918664857),(939,846779546028163211),(940,1121502421899804825),(941,1089974476467519658),(942,136904768684215),(943,136904701575351),(944,1139547611097555160),(945,14564253847),(947,94011465785358),(948,4612194984016132972623),(950,3579060207453001220110),(951,436896997979717657),(952,1058448728716075162),(953,508942496047562769),(954,508942496047685664),(956,292766414929133593),(959,133605831155925),(960,8966176092743431454914),(961,14564253839),(962,106113610752145),(964,127005405601962),(966,702614870398582801),(968,873796744135131270),(970,4612194960923368357905),(971,1040432681274695830),(972,6567734513308464062525),(974,1040450824424702118),(978,508960090381533216),(980,127008760971407),(981,102265051004955),(983,1121528813870399654),(984,98410317701162),(987,16108011632),(988,9664061455),(990,9297861628023703978016),(991,1135039063265132714),(993,1139547061408858300),(995,4612122911024099860497),(996,129758144053387),(997,1094503917638443174),(1001,508950193299922958),(1004,1134986279256858705),(1005,53198639723788536736989320),(1006,1139544862251368636),(1007,136902151110816),(1008,702630267856855070),(1012,136905573728423),(1013,1135044011536875687),(1017,1139516821147680944),(1018,1121528814205984944),(1019,1139532212565377168),(1020,1139543209829425336),(1022,136904701657263),(1023,1040455770481934478),(1025,14564303000),(1026,12953264273),(1027,563003285641371677),(1028,702640713217220636),(1029,1053944579198673062),(1030,136904701059161),(1031,1062978719843827886),(1032,100617126535307),(1035,76171514204269011489194167),(1036,1085486821436424344),(1037,846779546229465235),(1038,76171477315285562806436023),(1040,100617126535338),(1042,4612194978516896579613),(1043,102816283967627),(1045,132503433502890),(1046,1049400840886288401),(1049,869292045667369112),(1051,75262753561001015309992088),(1053,842270998262898835),(1054,842274297670353043),(1055,1040432681274720431),(1057,127008761110662),(1058,355825057190502431),(1062,52779712503823),(1065,292764765259038737),(1066,1982519),(1070,123315045737123898500644930),(1073,702630267856855126),(1077,1121529913650503855),(1082,4612194960923368349713),(1083,1121528813870252207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182039c3f10b19 0xcc2c640198032 0x11cc08285928157 0x3162c185c309a6) (w 0x314065c5f70c41 0x4a4339860f0f72 0x91c0ba8785026a 0x24c09e40cd83be)) (q (w 0x33e08f86c306d2 0x33406784fb0bd9 0x6400a81df0672 0x1d1a069c0150322) (w 0x3140be84df0432 0x160c2df84d308e6 0x3543a6809681ef 0x47c3d881c4820b))) (q (q (w 0xce42fe85ed028a 0x35407b801503be 0x34c37981050412 0x77c19c80cd01fe) (w 0x1132082c019002a 0x17f208ac7dd07a2 0x3dc08cc3390bee 0x414120811502ea)) (q (w 0x3fc3dc80d30de6 0x540ef80cd01aa 0x312066c3390032 0x3162e284b10d66) (w 0x17b2069c0cd0dbd 0x77c12380d3019e 0x117a067c0150032 0x312057c0af0f1a)))) (q (q (q (w 0x14dc2e284b1042e 0x540c880ce818b 0x34e4028014819f 0x164c07bc0e70ed9) (w 0x1352082c58309a6 0xbc436884db0d16 0x23c08280cb0baa 0x91c0ba81350f72)) (q (w 0x1bcc0ef833901f6 0x2060a280808197 0x204296876d0a5d 0x14e2082c7b90de6) (w 0xd7c2fb806f0d76 0x90c04a81190baa 0x8241208175011e 0x2bc06287b9020a))) (q (q (w 0x5400c81df0196 0x33406780d30de6 0x9040ba80f90672 0x2bc06281050412) (w 0x33c06980cb0f72 0x640ef8339019a 0x207403d406f802a 0x1fe40c881df0dbe)) (q (w 0x1bc00a801903be 0x89c0448748811f 0x1b32062c1df0ca6 0x194c01c80c50346) (w 0x156a01cc1df044e 0x35401c855f0eda 0x90c07f87b90de6 0x1ee407c81df044e))))) (q (q (q (q (w 0x1fcc121817501fe 0x640ef8339044e 0xe6047806f002a 0x166c25488250af5) (w 0x5f423540c58b2a 0xcc06240cb8b0a 0x1aac40280af048e 0x174406240cd83be)) (q (w 0x4d40948741004a 0x77c3558805015e 0x1bc0478039019a 0x17da012c0150032) (w 0x14c04082090d4e 0x2ac123403988de 0x14c4402803880a7 0x15f42d0801503be))) (q (q (w 0xe601283390032 0x14e00a87f300a5 0x77c094806b0389 0x4a40e4406b802a) (w 0x14c035858c80df 0x640ef80250072 0x17542914019802a 0x99c17882f706b6)) (q (w 0x960b282af067e 0x1a428c83f10005 0xf41dd83148073 0xb440a886790bde) (w 0xb439283850c3a 0x203c27d80a100e2 0x14e0c8803d872a 0x5940ba82310481)))) (q (q (q (w 0x85c0fb81f50152 0x13942ce80530b52 0x12ac29885190ac2 0xd6c1af83a880a7) (w 0x99c1c5859f071e 0xa2409f810f0226 0x1bd40b181650dee 0x14c2d185d30582)) (q (w 0x12ac23784cd014e 0x2942be85190a62 0xe407d80ff0f72 0x7a400a83390032) (w 0x3ec1224039802a 0x157c3414053844a 0x15ec3e3846c80d3 0x35440284a90b36))) (q (q (w 0x27c123803300a6 0x27c12380330b1a 0xe400a819103d2 0x1bcc09a80b280a7) (w 0x20140f486ab015e 0x12a43a1859a80d7 0x1ac12380718066 0x7a435580af0de6)) (q (w 0x20942cd406b900a 0x94040c5950952 0x942e8857a804b 0x91c0ba81350252) (w 0x1bcc11381e90d56 0x2bc0358071100a 0x1ee40f486ab0de6 0xce40308227100a)))))) (q (q (q (q (q (w 0x9600a803900a6 0xc34189837b0835 0x1d9c398875b0402 0x5d419c87b900c3) (w 0x1aac37980710482 0x2014012824301aa 0x6401c805303d2 0x1840194053802a)) (q (w 0x9040ba80530b1a 0x20143dc80250486 0x5419c803903d2 0x36425540258032) (w 0x132c1f684d08073 0x1861f6847080a7 0x1ae02980e708da 0x1634038c3ed0b3d))) (q (q (w 0x9540638026811f 0xc5c17887bf0146 0x58c19e833f027e 0x8404786f300d6) (w 0x64409981290ce6 0x3ec115824702ea 0x20143dc86c503be 0xe6437083c6804f)) (q (w 0xe2c12a83490822 0xa1c33e8663071a 0x43c097811f04de 0x71404380950126) (w 0x16b2035c6c5038e 0x1104213834f0d5e 0xfc1568295028e 0x1bcc3dc80cb013f)))) (q (q (q (w 0xeb404f85848143 0xcf419f82df0142 0x96413887910056 0x25c09e835f06ee) (w 0x19cc04a80930042 0x1ee436283790392 0x109a015c6f301aa 0x51c0508441069a)) (q (w 0xab4157829504e6 0xb7c37987b9007e 0xab4017833d067e 0x1ee41bc81670196) (w 0xac08781650de6 0x35411887b900d6 0x65c0fa402b85a6 0x133425580a700d6))) (q (q (w 0xf4169802b0a62 0x20143dc81df048e 0xce401382310412 0x9e00a8019004a) (w 0x11d42ca86fd0b6d 0xe2c1c783ab0b0a 0x1ee43798163027e 0x167c160870e8057)) (q (w 0x13342d1846f0b1a 0x8433e802b0afa 0x4a40e48673010e 0x9c010c1750322) (w 0x201436281df0032 0x9e00a80250672 0xce401380210481 0x201436281df0032))))) (q (q (q (q (w 0x165a010c015004a 0x2e42cc86b1079a 0x163430280690642 0x91c01984a90b36) (w 0x1aac32986c50322 0x9e113820903be 0x53c3e481090081 0x9c39f80110172)) (q (w 0x77c329867d044e 0x1cb42ca40278d8a 0xae37983ab067e 0xe3c01580430c19) (w 0x3142c6402b8f86 0x2542ea802b0066 0x4d409487410392 0x90406a81750322))) (q (q (w 0x194c35580270486 0x1b14402805d0042 0x5400c802503be 0x3a40718486802b) (w 0x3a407a847e8033 0xdb430786728043 0x12c1b54025823e 0x22c13180050036)) (q (w 0x7241848101034a 0xa0c09d87df0242 0xf4430783f70fd2 0x25c17880250136) (w 0x78441b81e1044e 0x38c06e847c804f 0x11fc075849a8057 0x1cbc1a9402b8056)))) (q (q (q (w 0xce1f185c8805f 0x57c00a827d005e 0x15ec3978594805f 0x57c00a827d005e) (w 0x4bc3a78672805f 0xed41db802d0822 0x18e42f28191044e 0xbc0c882470202)) (q (w 0xb60af801504fa 0xb412188330481 0x54013815f002a 0x5401581dd02be) (w 0x19ec2eb402782be 0xbc418b8405083a 0x4d4379833f067a 0x90407e81750322))) (q (q (w 0x57c00a81dd0486 0x90a016c0270456 0x8ac01680d503ba 0xbe42a34027804e) (w 0x1a12017c33f005b 0xc8a01ec2b3057a 0x18e41b9826505ba 0x15442338193007a)) (q (w 0xad415e82bf0572 0x1514203833f0676 0x642a1854b0a82 0x2f401680150986) (w 0x57c00a8027090e 0xf409d806c805b 0xafc2a884670326 0x40c01782b3057a))))))) (q (q (q (q (q (q (w 0x15142438019005a 0x57c00a80270986 0xb6431859a804f 0xbe3088321096d) (w 0xc842c5403d87c6 0xc84259403f894e 0x9ac13e40418b96 0x1b3c0af801505e2)) (q (w 0x3540c78191026a 0x10e0ee82430482 0x12e24c82f90b35 0x124a02ec2e30f79) (w 0x202034c47d104a 0x1a6025806905f2 0x1ae0c780fd0fbd 0xcfc36782b30429))) (q (q (w 0x1c2c171406d80d6 0x1bcc0af8015062a 0x71406480c1077e 0x4d409783710fbe) (w 0x1b4178870104d6 0x1ee4021822503ba 0xda42f6404380d6 0xcfc1598191076e)) (q (w 0x57c00a804304fa 0x63c07e824680db 0x20403686ce8103 0x54021827d03ba) (w 0x854020404382be 0xcec19f82bd0566 0x10c0af801500ba 0xb8c1b880688083)))) (q (q (q (w 0x57c00a80410dd2 0xb2020c04303ba 0x9f4021833b007a 0xf60af80150082) (w 0x10607380f308fd 0x10422f80e308b5 0xf401580810083 0xf60af801503ba)) (q (w 0x1242021c3530af5 0xcc2ca405d85f2 0x1b9c36484f28067 0x15542a681e5023e) (w 0x1a631683e307da 0xf42a38027007a 0xdd41844027804e 0xf6307842d0efe))) (q (q (w 0x442036c01b0ccd 0xf842dc408181fa 0xf9c2e6409387be 0x161c15f8476813f) (w 0x24c04f85ba8143 0x171c1ef85c88127 0x171c1f385b6813f 0x1be03787f28147)) (q (w 0xd5a052c3690cbd 0x9a054c11f026a 0xc8440440ab846a 0xbe42ca40b38fb2) (w 0x20400940bd8926 0x30603b881a8103 0x25a062c34d0515 0x394429409783ca))))) (q (q (q (q (w 0x960f28024818f 0x1a0a064c1e1102d 0x98416a40cb89f6 0x33e1b0846c819b) (w 0xf0a069c18f05f5 0x4d406440d984a6 0x3d608b862a81e7 0xb8207cc1a10021)) (q (w 0x133207ec1250c86 0xe6057846f0072 0x91a057c0d70955 0x1d439c40d7830a) (w 0xb82082c08b001e 0x842614109830a 0x177433341118032 0x52441341138346))) (q (q (w 0x3e607c8202822b 0x126a024c0490985 0x12602480f101d2 0x3c62a680e909a1) (w 0x46630580e90875 0x3e2093c1891021 0x4c40b840f98eae 0x118c3ca850c825b)) (q (w 0x1e542e441338a4a 0x117209dc4790a7a 0x1e54261414780a2 0x11ea0a8c4d508be) (w 0x37c266417980a2 0x153a020c041091e 0x37e26985a101d2 0x14520c8c3710eb9)))) (q (q (q (w 0x35a0cbc58107de 0x36c26640d783d2 0x12602485490956 0x36e26482bd09a9) (w 0x1bb20d4c5e90aa1 0x46c21241af865e 0x6bc0568010836f 0x3a426c40ad865e)) (q (w 0x4c41fb41af8b4e 0x1d7409a84948377 0x6c0b941bd822e 0x73e0d081c30022) (w 0x31206cc25501b1 0x3161d683ab02ba 0x5d40e8c2e10671 0x7420ebc1cd03a7))) (q (q (w 0x8e20bec17502fa 0x74611d877503ae 0x8f40ae81b503b5 0x5760bd83a70476) (w 0x1484055817b0aa5 0x161a0ebc5a510aa 0x5f408641db8e5e 0x5bc2e382c90ae2)) (q (w 0x169442a852103ce 0xd2a086c09b08ee 0x2243c8835d029a 0x49431e8797038a) (w 0x15c42c380550672 0x22604d88550a42 0x35407480d30aa5 0x34e42a85210b4a)))))) (q (q (q (q (q (w 0x2ac3ac81850671 0x1dd40e9417d81fe 0x61c17041d38476 0x215429081e70ae2) (w 0x6d416180c483bf 0x5940ae85e70002 0x74c0ef850703ae 0x171c27585af0ae2)) (q (w 0x154c06981e702de 0x215429085a502fa 0x402680888003 0xfb426b82f1021a) (w 0xbcc17c82f507c6 0x103c0f3809b0b4a 0x610988550a42 0x42404d404d8b2e))) (q (q (w 0x169405583390ae2 0x2154290855303c2 0xaf42ed408980f6 0x1e4401181b6818b) (w 0x15c404d8125038a 0x176a069c8550a42 0x53431e80570142 0x4092835d0696)) (q (w 0x215429085970136 0x142d2808909ae 0x1e5c04d400181a6 0x79442a85210002) (w 0x603d88550a42 0x286002800b0115 0x1692069c0e909ad 0x5d402240e9867e)))) (q (q (q (w 0x26a049c0930213 0xacc0ba80930d52 0x17dc111409381d2 0x101c2d28423087e) (w 0x22411e823b036a 0x15bc27580010a0e 0x22411d81590b5e 0x1704000850700aa)) (q (w 0x87c11d4001872a 0x16bc00085cf10ba 0xae404484eb0ade 0x24c2d280e90b0e) (w 0x13ac2d7821e8003 0x173c42e80890476 0x16bc11d8209083a 0xc5c04485a50ade))) (q (q (w 0x3a42c382b90002 0x169419d80930b4a 0x1692000c04d09ae 0x13400085c703b6) (w 0x62d2808901a6 0x20ea026c1570845 0x7940e340898342 0x9e01385488127)) (q (w 0xeda069c0150611 0x342074c371061e 0x1d841a5410d86ca 0x55e1b886350dca) (w 0x152429886770955 0x55c0c8819682b3 0x5760f2819e82af 0x14520b2c7a90ffd))))) (q (q (q (q (w 0xfb42c0417d833a 0x65e0ee84368323 0x6760e487630809 0x7a424680eb0b19) (w 0x50c2c640eb8952 0x3742c641438a8e 0x20604084cb0952 0x914123822501d5)) (q (w 0x50c06a8081031e 0x163407384ca8103 0x1472040c08108da 0x100206ec59307e2) (w 0x39e098812906ce 0x145c04080290af5 0x2043d240298996 0x39c08540eb8b1a))) (q (q (w 0x734104860f0406 0x21da073c23d0476 0x1654040833d0566 0xce42f9803501d6) (w 0xb2075c58d0052 0x39c0e680b50c1e 0x3a2016c365047a 0x2041e88635010a)) (q (w 0x2042af802c810b 0xc2f9858d01d6 0xb628b8855006a 0x1a64048868b0301) (w 0xaf418b83ab071e 0x215401a85f30af6 0x3ac01685950a2e 0xa601483390b1a)))) (q (q (q (w 0x1932016c01f04d9 0x46c0db87130f06 0xef433483808103 0xf2c1bc855f0ea6) (w 0x157c06585950722 0xd438980030102 0x145c42a860f0122 0x151c2f981eb0802)) (q (w 0xd41b680290007 0x1d4c38940818be6 0x2042c9834506da 0xd42af80290a8e) (w 0xa628b88550be6 0x21542af8345008d 0xd42f9836d0a2e 0x151c36f8636808f))) (q (q (w 0xdb40ba87130c6a 0x16540bd80028103 0xdb40ba80d30caa 0xce4023808101ba) (w 0x17cc28b88550052 0x2140524003806a 0x1b542a3817b0b2a 0x215400183d30b1a)) (q (w 0xdb401481750a2e 0x11c19c80350be6 0x24436f865c8007 0x5c400f869b0c6a) (w 0x6dc06e8341027e 0x21ac3fe87890df2 0x17cc01a836d0006 0xa40ba851710aa)))))))) (q (q (q (q (q (q (q (w 0xa603e81ac8007 0x5c41ac82770059 0xb61b4811b008a 0x502023c0b908a1) (w 0x1f608b818503ba 0x27a040c0e50475 0x19c0f281170cce 0xebc336810480cf)) (q (w 0x4c426a80e1039a 0x19c0ee85510926 0x3760e2808583c6 0x81c06e8123008d) (w 0x1352023c0670112 0x61423a85510102 0x5b40e7805702ea 0x82402381c302e6))) (q (q (w 0x73a023c0670ada 0x8140e18173006e 0x19c2b680470402 0x1e41a386a0808f) (w 0x5240a58741024a 0x19c042809f00f3 0x1d8c0db4047808e 0x1d0403380a30ebe)) (q (w 0x11e08b8085008e 0x57200cc0190a91 0x19e2bc822f030a 0x1b72040c0e50ee5) (w 0x45c03381a30502 0x15343b9847080cf 0x1832042c66f0ca2 0x191c305843b018a)))) (q (q (q (w 0xbc400d808500ae 0x11643b4860c810b 0x25408080570c8e 0xd7c04282ff044a) (w 0x4d407a820906da 0x72400d8371008e 0x3e403386dd025e 0x6840068149006e)) (q (w 0x6f40d181c10036 0x68c32184468037 0xde0d080110386 0x684023c0150115) (w 0x1334070801880cf 0x26a00cc111091e 0x70c21280858346 0x116a011c0370046))) (q (q (w 0xfa4000403785f2 0x2561b886dc8113 0x68c1a587af0109 0x142c0b740858386) (w 0xe541c58349051e 0x68c042814f0cea 0x2160e08023001a 0x25204fc7550115)) (q (w 0x2160e081a3010a 0xc2204ac0bd0b45 0x100409e82e7050a 0x98c28040a3880a) (w 0x2f61fc80d30162 0x3400280b901f1 0x5aa062c3390046 0x7040d186dd0036))))) (q (q (q (q (w 0x6e01181490386 0x70c011814902e5 0xec01882a881bb 0x27c209841101ba) (w 0x61c202840105a6 0x140d081a3026a 0x8c0e08085001a 0x57419c801b018a)) (q (w 0x6e19c8023001a 0x57c011800500cd 0xb042d1401b8036 0x7940e440238de6) (w 0x6fc3f540318036 0x402018c1a30062 0x1bc0c7801b0856 0x77400a82430482))) (q (q (w 0x169201dc227032e 0x19e05585a707be 0x65c19c406f8346 0x614410406f80de) (w 0x2140338338810b 0xc40d1806f03f6 0x2ac32240318076 0x71c31380c10c1a)) (q (w 0x59a01dc0310dfe 0x11c41e813f109a 0xec19c80ef0156 0x71408786ff022e) (w 0xc60ee8031038e 0x5b40a085df02a9 0x61408b81dd092a 0x502023c0310077)))) (q (q (q (w 0x45c0ee83a501b2 0x65c033c411030a 0x502023c031008e 0x45c0ee83a50d12) (w 0x11e0188047030a 0x72400780fb0115 0x1f403382310602 0x65c0c281170076)) (q (w 0xc417f804703c2 0x98c069875c8077 0x7141d0812f04be 0x22c00780770196) (w 0x11e0f0803b002a 0xc2412f86550741 0x1d7420080c907a6 0x5402381c9025e))) (q (q (w 0x1992023c1e10076 0x14c423784cd009e 0xef440780ab0b42 0x43c09784010192) (w 0xec19c80930392 0x23a027c1e10062 0x71408f80678156 0x11c027808b00ee)) (q (w 0x8c403580150672 0x784120803b0062 0x28c1b68066808f 0x5419c8047023a) (w 0x23a023c1e10076 0x10041de80ab0152 0x4a409a80f30dc6 0x78401d8339008e)))))) (q (q (q (q (q (w 0x4a40dd8672808f 0xf041bf8698809f 0x3641ba80bd0176 0x183c050803d0162) (w 0x4840e4867307a2 0x8ac04b803b002a 0xc427d804f0482 0x26a027c04703c2)) (q (w 0x13c04e8031004a 0x2ac21a81e1008e 0x2062012c03b0672 0xc6394816f05ce) (w 0x1b200dc01b0391 0x94c350401d803a 0x71201dc011085e 0x4740f2801b8036))) (q (q (w 0xf5416b83c6808f 0x19e41f8014809f 0xb2036c2290e69 0xdb41a3402d8312) (w 0x1de0bc84da80df 0x1f601580af091d 0x59a042c2290159 0x2c02d408f80aa)) (q (w 0x6bc2aa4007800e 0x25e39785c88127 0x108204ec5890b4e 0x14fa04fc3470df2) (w 0x28625c84a10442 0xa051c1030fb5 0x2172009c013004a 0x2a619d833f0572)))) (q (q (q (w 0x22403d801b0025 0x1fd415086a88157 0x15240768530815f 0x1d430d40bb8956) (w 0x69c3b84075834a 0x3060dd83b0817b 0xa062c2bf0bd5 0x1742cf40c987e2)) (q (w 0x32e012862c80bb 0x1f2c09a813901f9 0x9427a80cb024a 0x7c093805a81a7) (w 0x9427a81390c76 0x16c0c480fc80b7 0x154202dc02509ea 0x1f4a06ec467105a))) (q (q (w 0x37431d80e184ce 0x16c2a884f502ea 0x16e01284670a8a 0x1254305801d02a9) (w 0x1c069805b02da 0x9427a81250196 0x18ec0708544800f 0x5c42338551026a)) (q (w 0x9427a8125000e 0x49400381710312 0x1512003c02509ea 0x119c01284c300a2) (w 0x13d2003c025000e 0x1e0038025030e 0x3f42a381e50d69 0x1e01284f5000e))))) (q (q (q (q (w 0x902010c021091d 0x16e0128227083e 0x16a065c29708f1 0x63c3fb405b830a) (w 0x34e113819b0762 0x89c0cd86590405 0xc5206ec3b1031e 0x7fc00581530706)) (q (w 0x1d6c06e81ad0052 0x9406080d30e1a 0x942f9805b044e 0x2005c05b002a) (w 0x7422b40298792 0x17b431e807b00ea 0x1ea02dc5f30172 0x16e02d85f30d2a))) (q (q (w 0x3f203ac0250be5 0x17c40b483fb0132 0x24c02d85ed0112 0x1d42aa80b70b32) (w 0x52400e801080eb 0x1ec2ba805b0be2 0x184a00ec0750b32 0x121a02dc54700d2)) (q (w 0x1ac02040218042 0x1d62034c02b0083 0xf1c000406b8316 0x2261a2800080eb) (w 0x2049c1a70001 0xf440004099877a 0x2e616c8000816f 0x2060c1a30001)))) (q (q (q (w 0x1a6400040d387a6 0x386192800081bb 0x2072c60f0001 0x10b400040e78dde) (w 0x3be0cc800081d7 0x26a03dc3b900f5 0xf4000409b8772 0x3ce0898000807b)) (q (w 0x207ac1070001 0x36400040ad815a 0x1e603c800081b3 0x207cc7cb0001) (w 0xec00040fb87f6 0x13e02780008077 0x2055c3b90155 0x20c0004085810a))) (q (q (w 0x4063c080008107 0x2081c4f10001 0x6e400040bd817a 0x4160d485388003) (w 0x1c8206ac0d501ad 0xacc3b740d78e46 0x3408c8562820f 0x9e43ce41118012)) (q (w 0xae01584cc8227 0xe5407080d704c9 0x180a06bc089088a 0xe5407380b70e6e) (w 0x5840c680ae81c3 0x11ec3ec8504822f 0x2bc132411d8b52 0x1dba057c307021a))))))) (q (q (q (q (q (q (w 0x1a086c47d1012 0xdc2374027804e 0xacc3548022806f 0x1aa406680ae8243) (w 0xafc3b740af8caa 0x2843468556819b 0x46608c860c8247 0x28609180a10a4d)) (q (w 0x322091c6a50a61 0x4e60128519004a 0x13da09ec3f10ab9 0x92c1554143908a) (w 0x15ac2b08559049a 0x9240c4815c8293 0x50a09ec13d0a22 0x4f42ac824d0496))) (q (q (w 0x157209ec4c50292 0x4f42b9414387c6 0x7ac2f8413d8286 0x3e20a1c0250026) (w 0x3c08840f986da 0x168c43a85308223 0x1524266846f0b52 0x47c0ce835a8293)) (q (w 0x39208fc36d03ca 0x164201ec03d00de 0x5d4076405d80ba 0x49400381e70282) (w 0xfb41f8859f0a32 0x4c2b1801502be 0x10d423784ab0a62 0x32c15f80f6800f)))) (q (q (q (w 0x1c00984d908f2 0x1be021801307c6 0xcf41788157007d 0x5f41a8403f867e) (w 0x19fc1e581b30dae 0x47422982170816 0xbcc19a81570852 0xb142bf83f305e2)) (q (w 0x32e09e846b058e 0xc5c0ab871b0ea9 0x32c35e833b0b16 0x156c253803f0566) (w 0xcfc4068190807f 0x1324296803f0046 0x1bc00380390026 0x32e1f48102807f))) (q (q (w 0x1dc19081470fc1 0xbc406582ef055e 0xe4011833f067a 0x236178808c80ef) (w 0x1d52065c0b3067e 0x2dc08180d90e96 0xe418b80cb07d2 0x1c037803f00ee)) (q (w 0x23419d40cb8026 0xe400980770196 0x1e01f806f000e 0x133426480cd08fd) (w 0x1be01283f4807f 0x60c0e680310b45 0x152405d815902ea 0x9a43b7859f00de))))) (q (q (q (q (w 0x2fa018c01300a2 0x1de4031817f00fe 0x18e09e820f01da 0x29c031806f0a91) (w 0xadc272859d0a62 0x4c01882bf0576 0xc40d8848e8063 0xe4003803f00a2)) (q (w 0x13ec2a240318026 0xb14163858b00c6 0x1eac3b786f30d7a 0x122c2bf84e10a5a) (w 0x4c018857d05c6 0x12aa018c0070072 0xe40098031021a 0x1dbc21a4031800e))) (q (q (w 0xfe00980390062 0xfc21a82bf0085 0x1ab4245403f8062 0xc413e803f091e) (w 0x482018c0070072 0x119c238820f0cd6 0x2cc06784fb07da 0x117419f80230676)) (q (w 0xc4237803708ca 0xc60098039000e 0x8ea01bc1930d51 0xe63bc86a3009a) (w 0x16ac2a6843f041e 0x4f427d803709ce 0x28411d8556807f 0x18cc354872702ea)))) (q (q (q (w 0xe201fc03f0b7a 0x147c0128027020a 0x16dc27485ad087e 0xacc01883ed007e) (w 0x1af419d82b9057a 0xe609e801307e2 0xfe06d829f09b5 0xfb429a80370a71)) (q (w 0x4c35e803f0072 0xde15e82b30062 0xfa425880e10141 0x1540b181450476) (w 0x6540c684a30672 0xfb425786a902ea 0x126c25084a50966 0xacc0188013006e))) (q (q (w 0x1a7c2434037857a 0x124201cc175032a 0x124c01c86a907da 0xaf401b848508fa) (w 0xcfc01880130566 0xe607f806a806f 0x7943ae812f0035 0x10e1f88594807f)) (q (w 0x1363db811f0065 0x10e02680430a3d 0xa241c2837d0b7d 0xd042058317062a) (w 0x56c00a404d827e 0x18e09e842880a3 0x2a2035c13d0639 0x82407d406f827a)))))) (q (q (q (q (q (w 0x9e012802680ef 0x1dba015c07d0055 0x1a9423d407d81c6 0x147c099850e80ff) (w 0x2861f48002811b 0x47c2cd83ed0b79 0x342048c6110122 0x44217824f0d7e)) (q (w 0x10f41f68604814f 0x8f402d40a7814e 0x2ce0c684788153 0x167a022c1890089) (w 0x4d41ad40bb81e2 0xfa405b40bf8252 0x123c025848d04fa 0x12e178827d0d22))) (q (q (w 0x120a034c0690041 0x1a424740cb87e2 0xbc4152816e80d3 0x3340e88094819b) (w 0x123424483ed00ba 0x121c108827d00d2 0x32c242804b004a 0xbc401f404b891a)) (q (w 0x1234065804b04fa 0xc01f80128097 0xbc413e804b05f2 0x1d7c1f6805c807f) (w 0x9f417880730a32 0x125a01fc03f0b1a 0x25a025c48d07c6 0x17b42c4857501ae)))) (q (q (q (w 0x202c15f80b280bb 0xfb42dd81250ede 0xacc08440698b32 0x5c02a807d02c6) (w 0xfb42dd80690672 0xfc26c858900ba 0x1ec01f809d0b32 0x1de4211806e802f)) (q (w 0x156108823b02ee 0x1be092808902c9 0xce40378069012d 0x2441f685bb00aa) (w 0x1ec01f853d002e 0x942aa84ed0b62 0x20fa00bc5990b12 0x30400e8125025a))) (q (q (w 0x8ec0ea86ca803b 0x1a4104808280d3 0xae419d831b00c6 0x7419c807d056a) (w 0x1b425b83ed0b76 0x155427685b100ba 0x166426c8589004a 0x1dc034405d8182)) (q (w 0xcec017806b016a 0x7419c807d0572 0x17404883ed0b76 0x15542c484d9002e) (w 0xfc2cc85b109da 0xca00bc02500f6 0xcfc39782b3008a 0x18e4166401d807e))))) (q (q (q (q (w 0x31c054846d02ea 0x179c01985470abe 0x151c027801d0672 0x3042bd84cb004a) (w 0x1e6402f401d8026 0x24440384a9016a 0x151c0ec803f003a 0x4c0608017004a)) (q (w 0x5c1f185ed00f6 0x17cc0128019086a 0x47c00140178096 0x761f4809b002e) (w 0x4fc03c808f0671 0x71c087808b107a 0x5c0f280470036 0x15ec00180130182))) (q (q (w 0x12743db402f803a 0x2c4070835f01ba 0xf42cf858101ca 0x2dc06c811f03ca) (w 0x20403f4033802e 0x5743db8175030e 0x84402a83390356 0x16042b385ab09ce)) (q (w 0x47c0f2859f0a6a 0x16c1f68017007e 0xbc1f680330122 0x1cbc0214045803a) (w 0x6c094812f0216 0x7942cf85810ace 0xcc00b803f023e 0xbc00e804507da)))) (q (q (q (w 0x1c6408380e88037 0x145401f8037065a 0xce00b80ef016e 0xe7438880a3015d) (w 0x7c073861d000a 0x4c41ad81130d36 0xf41b6812b026e 0x3bc05b85190066)) (q (w 0x5c01a81031006 0xbc1f8801b0a26 0xe7c0b04005803a 0x34c40183090202) (w 0x144c01f8401080a 0x7e00b836d0a32 0x4c407c866102c1 0x5c01f801f0256))) (q (q (w 0x141f88519006a 0x741f8801b0a2a 0x30c06d4005805e 0x31419f845f0566) (w 0x13342648017007e 0x282002c019000a 0x105200cc005004a 0x5c05b800b0286)) (q (w 0x7ac00f401b800a 0xfc428a8025002e 0x6c00280250006 0x1401280350032) (w 0x5c020802a8033 0x116a002c019000a 0xacc15f84930186 0x5c01f833f0e5e))))))))) (q (q (q (q (q (w 0x123c010848b000a 0x940654017800a 0x16002848d002e 0x540f381250155) (w 0x5e050807b000a 0xafc354818d08bd 0x6626482b301b6 0xbc400dc6970009)) (q (w 0x3e00780a6803b 0x3a00bc0170135 0xf7400240098012 0x7e4028004801f) (w 0x35400a40218062 0x21c053402b800a 0x140ad86c5024e 0x62404f802c805f))) (q (q (w 0x164000880a805b 0x5400b811b030e 0x140038033800a 0xde2fd813a800f) (w 0x48a01ec32d082d 0xe7401e8091006e 0x5d405f826d04be 0x3f400080230132)) (q (w 0x1b14017884300ce 0x4c00b802703c6 0xcc00280150236 0x19bc00380130be2) (w 0xfc404640018066 0x7bc1b6802d01ca 0x19bc00080f9023e 0x5400b811b0066)))) (q (q (q (w 0x17b4000c013000a 0x1d541cc80e6800f 0x2dc07580d9060a 0x13fa011c017000a) (w 0xb60308027857e 0xbe00080130322 0x1400a818702b9 0x2600680088067)) (q (w 0x1302006c0510009 0xbc0a4403782a2 0x440a6882b006e 0xcc337800d010e) (w 0x79c2f180230122 0x240038005002a 0x8fa004c001006a 0x160421e802d00ae))) (q (q (w 0xd1c07a801307da 0x178c00b80010012 0x1400a800703ce 0x4c038800100a6) (w 0x1e00080350002 0x400383ed0175 0x5c01d40018026 0x1c04380f2800f)) (q (w 0x5c06081150396 0x17cc003c005002a 0x9c23140098002 0x4003800307e2) (w 0xbc408b8754801b 0x541f885130036 0x340038003000a 0x322006c0090002))))) (q (q (q (w 0x1c0068515000e 0x203419f400d8002 0x1400a800d0032 0x1c00183f50012) (w 0x400380350002 0xf2c38a804c800f 0x1d404880a50412 0x21405680df0172)) (q (w 0x1e2408c835d0126 0x61c02c864b0c56 0x2d4088866f0236 0x400b80070092) (w 0xa2004c005002a 0x24c05e80b9068e 0x61c02c864b0232 0x19bc08880b50012))) (q (q (w 0x5c00080070092 0x84000c005002a 0x174400f8000800f 0x5400780070016) (w 0x40128003000a 0x192001c0010272 0xc40058139003a 0x5400780030072)) (q (w 0x9401a8001000a 0x802b0002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h64 h84 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1495 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),(R u1 Z11 1)⟩,⟨Z486,(R u98 Z1837 98),Z3922,Z486⟩,⟨(R (R Z825 u79 79) u112 112),Z2247,Z4028,(R (R Z825 u79 79) u112 112)⟩,⟨Z1197,Z2733,(R Z4108 u103 103),Z1197⟩⟩,⟨⟨(R u65 Z128 65),Z1516,Z3318,(R u65 Z128 65)⟩,⟨Z616,(R u98 Z1943 98),Z3945,Z616⟩,⟨(R u84 Z953 84),Z2345,Z4047,(R u84 Z953 84)⟩,⟨Z1273,(R (R Z2805 u86 86) u114 114),(R Z4136 u112 112),Z1273⟩⟩,⟨⟨Z244,(R (R Z1654 u95 95) u128 128),Z3665,Z244⟩,⟨Z700,Z2021,(R Z3965 u79 79),Z700⟩,⟨Z1025,Z2488,Z4065,Z1025⟩,⟨Z1370,Z2958,Z4159,Z1370⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1736 98),Z3900,(R (R Z352 u79 79) u103 103)⟩,⟨Z783,(R u98 Z2145 98),(R Z3993 u103 103),Z783⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2652,(R Z4085 u112 112),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1427,(R u63 (R u59 Z3023 59) 63),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u65 Z27 65)⟩,⟨Z546,Z1852,Z3927,Z546⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2271 u107 107) u112 112),Z4032,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u84 Z1215 84),(R (R Z2748 u119 119) u125 125),(R Z4112 u103 103),(R u84 Z1215 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1536,Z3493,(R u84 Z184 84)⟩,⟨Z630,Z1955,(R Z3950 u107 107),Z630⟩,⟨(R u84 (R u82 Z997 82) 84),(R u109 Z2363 109),Z4051,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2882 u55 55) u184 184),(R Z4140 u112 112),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1659,Z3793,(R (R Z296 u66 66) u86 86)⟩,⟨Z713,Z2031,(R (R Z3969 u79 79) u103 103),Z713⟩,⟨Z1063,(R (R Z2538 u81 81) u114 114),(R Z4070 u112 112),Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z4163,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z400,Z1763,Z3905,Z400⟩,⟨Z787,(R u98 Z2158 98),Z4009,Z787⟩,⟨Z1158,(R u84 Z2680 84),Z4094,Z1158⟩,⟨(R u84 Z1437 84),(R u63 (R u59 Z3030 59) 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1504,Z3221,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z595,(R u109 Z1898 109),Z3934,Z595⟩,⟨Z934,(R u111 (R u109 Z2315 109) 111),Z4036,Z934⟩,⟨(R u84 Z1226 84),Z2755,(R Z4118 u107 107),(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1551 u86 86) u90 90),Z3517,(R u65 Z221 65)⟩,⟨Z652,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3956,Z652⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2375,(R Z4056 u112 112),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u18 Z1290 18),(R (R Z2906 u119 119) u128 128),Z4149,(R u18 Z1290 18)⟩⟩,⟨⟨Z309,(R u98 (R u65 Z1692 65) 98),Z3823,Z309⟩,⟨Z722,(R (R Z2059 u103 103) u112 112),(R Z3975 u79 79),Z722⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 (R u18 Z2561 18) 34),Z4075,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1400,Z2992,Z4167,Z1400⟩⟩,⟨⟨(R u1 Z423 1),Z1799,Z3912,(R u1 Z423 1)⟩,⟨Z793,Z2223,Z4017,Z793⟩,⟨(R (R Z1180 u95 95) u119 119),(R u84 Z2691 84),Z4098,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,(R u63 (R u59 Z3037 59) 63),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1512,(R (R Z3225 u125 125) u128 128),(R u65 Z118 65)⟩,⟨Z610,(R u34 Z1923 34),Z3939,Z610⟩,⟨(R u84 Z949 84),Z2341,(R Z4041 u112 112),(R u84 Z949 84)⟩,⟨Z1236,Z2787,(R Z4122 u107 107),Z1236⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1629 u31 31) u64 64) u160 160),Z3633,(R u65 Z232 65)⟩,⟨(R u109 Z664 109),Z2016,Z3960,(R u109 Z664 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4061,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u59 Z1345 59),Z2912,Z4155,(R u59 Z1345 59)⟩⟩,⟨⟨Z332,(R u98 Z1730 98),Z3868,Z332⟩,⟨Z779,(R u109 Z2109 109),(R Z3979 u79 79),Z779⟩,⟨(R u18 Z1081 18),(R Z2643 u119 119),(R Z4079 u103 103),(R u18 Z1081 18)⟩,⟨Z1413,(R (R Z3015 u90 90) u114 114),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1827 98),Z3916,(R u65 Z447 65)⟩,⟨Z814,Z2230,Z4021,Z814⟩,⟨Z1190,Z2700,Z4102,Z1190⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z3111,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1496 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨Z498,(R u98 Z1839 98),Z3923,Z498⟩,⟨(R (R Z826 u79 79) u112 112),Z2265,Z4029,(R (R Z826 u79 79) u112 112)⟩,⟨Z1202,Z2736,(R Z4109 u103 103),Z1202⟩⟩,⟨⟨(R u65 Z129 65),Z1525,Z3328,(R u65 Z129 65)⟩,⟨Z617,(R u98 Z1944 98),Z3946,Z617⟩,⟨Z960,(R Z2354 u45 45),Z4048,Z960⟩,⟨Z1274,Z2859,(R Z4137 u112 112),Z1274⟩⟩,⟨⟨Z275,(R (R Z1655 u95 95) u128 128),Z3726,Z275⟩,⟨Z701,Z2025,(R Z3966 u79 79),Z701⟩,⟨Z1037,Z2499,Z4066,Z1037⟩,⟨Z1381,(R (R Z2959 u123 123) u125 125),Z4160,Z1381⟩⟩,⟨⟨Z369,(R u98 Z1739 98),Z3901,Z369⟩,⟨Z784,(R u98 Z2151 98),(R Z3995 u107 107),Z784⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2671 u20 20),(R Z4086 u112 112),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u84 Z1428 84),(R u63 (R u59 Z3024 59) 63),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1501,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u65 Z28 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1877 u45 45),(R Z3928 u103 103),(R (R Z560 u79 79) u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u111 (R u109 Z2303 109) 111),Z4033,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,(R (R Z2750 u119 119) u125 125),(R Z4113 u103 103),Z1216⟩⟩,⟨⟨Z194,Z1542,Z3495,Z194⟩,⟨Z632,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3952 u112 112),Z632⟩,⟨(R u84 (R u82 Z998 82) 84),(R u109 Z2364 109),Z4052,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4141,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 (R u1 Z1663 1) 34),Z3794,(R (R Z298 u66 66) u86 86)⟩,⟨Z719,Z2053,(R (R Z3970 u79 79) u107 107),Z719⟩,⟨Z1064,(R (R Z2539 u81 81) u114 114),Z4071,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z2965,Z4164,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z402,Z1782,(R Z3906 u103 103),Z402⟩,⟨Z790,(R u98 Z2160 98),Z4011,Z790⟩,⟨(R Z1176 u95 95),Z2681,Z4095,(R Z1176 u95 95)⟩,⟨(R u84 Z1438 84),(R u63 (R u59 Z3031 59) 63),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1507,Z3222,(R u1 Z100 1)⟩,⟨Z596,(R Z1901 u103 103),Z3936,Z596⟩,⟨Z935,(R u111 (R u109 Z2317 109) 111),Z4037,Z935⟩,⟨(R u84 Z1227 84),Z2779,(R Z4119 u107 107),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1552 u86 86) u90 90),Z3553,(R u65 Z225 65)⟩,⟨(R u109 Z653 109),Z2011,Z3957,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2381 u112 112),Z4057,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u18 Z1297 18),(R (R Z2907 u119 119) u128 128),Z4151,(R u18 Z1297 18)⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1694 65) 98),Z3848,Z310⟩,⟨Z723,(R (R Z2061 u103 103) u112 112),(R Z3976 u79 79),Z723⟩,⟨(R (R Z1072 u81 81) u86 86),Z2594,Z4076,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1401,Z2994,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1801 34),Z3913,(R u65 Z440 65)⟩,⟨Z795,Z2224,Z4018,Z795⟩,⟨(R (R Z1181 u95 95) u119 119),(R u84 Z2692 84),Z4099,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z3071,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1513,(R (R Z3226 u125 125) u128 128),(R u65 Z125 65)⟩,⟨Z612,(R u98 Z1932 98),(R Z3940 u79 79),Z612⟩,⟨(R u84 Z950 84),Z2342,Z4044,(R u84 Z950 84)⟩,⟨Z1247,Z2793,(R Z4123 u107 107),Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3635,(R u65 Z233 65)⟩,⟨(R Z665 u79 79),Z2018,(R Z3961 u79 79),(R Z665 u79 79)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4062,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u59 Z1350 59),Z2946,Z4156,(R u59 Z1350 59)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1731 98),Z3895,(R (R Z348 u79 79) u103 103)⟩,⟨Z780,(R Z2114 u107 107),(R Z3980 u79 79),Z780⟩,⟨(R u18 Z1093 18),(R (R Z2645 u119 119) u123 123),(R Z4080 u103 103),(R u18 Z1093 18)⟩,⟨(R Z1418 u20 20),(R (R Z3016 u90 90) u114 114),(R Z1418 u20 20),(R Z1418 u20 20)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1828 98),Z3917,(R u65 Z449 65)⟩,⟨Z815,Z2233,(R Z4022 u103 103),Z815⟩,⟨Z1191,(R (R (R Z2722 u55 55) u61 61) u181 181),(R (R Z4103 u103 103) u107 107),Z1191⟩,⟨Z1478,Z3113,Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1497 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1840 98),Z3924,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z827 u79 79) u112 112),Z2269,Z4030,(R (R Z827 u79 79) u112 112)⟩,⟨(R u84 Z1213 84),Z2745,(R Z4110 u103 103),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1529,Z3488,(R u65 Z130 65)⟩,⟨Z618,(R u98 Z1948 98),Z3948,Z618⟩,⟨Z961,(R u109 Z2361 109),Z4049,Z961⟩,⟨Z1277,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4138 u112 112),Z1277⟩⟩,⟨⟨Z282,(R (R Z1656 u95 95) u128 128),Z3745,Z282⟩,⟨Z702,Z2026,(R Z3967 u79 79),Z702⟩,⟨Z1038,Z2525,(R Z4067 u103 103),Z1038⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),Z4161,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z377 u136 136),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3902,(R Z377 u136 136)⟩,⟨Z785,(R u98 Z2154 98),(R Z3999 u112 112),Z785⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2678,Z4089,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R u84 Z1429 84),(R u63 (R u59 Z3025 59) 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1502,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u65 Z30 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u109 Z1886 109),(R Z3929 u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u111 (R u109 Z2306 109) 111),Z4034,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1218,(R (R Z2752 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),Z1218⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1547 u86 86) u90 90),Z3496,(R u1 Z211 1)⟩,⟨Z650,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3953,Z650⟩,⟨(R u84 (R u82 Z999 82) 84),(R u109 Z2365 109),(R Z4053 u103 103),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4145,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),Z3800,Z300⟩,⟨Z720,Z2056,(R (R Z3972 u79 79) u112 112),Z720⟩,⟨Z1065,(R u34 (R u18 Z2557 18) 34),Z4073,Z1065⟩,⟨Z1394,Z2966,Z4165,Z1394⟩⟩,⟨⟨Z404,(R (R Z1794 u103 103) u107 107),(R Z3907 u107 107),Z404⟩,⟨Z791,(R u98 Z2163 98),Z4013,Z791⟩,⟨(R (R Z1177 u95 95) u119 119),(R u84 Z2682 84),Z4096,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,(R u63 (R u59 Z3035 59) 63),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1509,Z3223,(R u65 Z116 65)⟩,⟨Z598,(R u34 Z1910 34),Z3937,Z598⟩,⟨(R Z941 u20 20),(R (R u109 Z2327 109) u125 125),(R Z4038 u103 103),(R Z941 u20 20)⟩,⟨Z1228,Z2781,(R Z4120 u107 107),Z1228⟩⟩,⟨⟨(R u65 Z226 65),Z1606,Z3582,(R u65 Z226 65)⟩,⟨(R u109 Z654 109),Z2013,Z3958,(R u109 Z654 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2446,Z4059,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1299 18),(R (R Z2909 u119 119) u128 128),Z4153,(R u18 Z1299 18)⟩⟩,⟨⟨Z320,(R u98 (R u65 Z1695 65) 98),Z3854,Z320⟩,⟨Z777,(R (R Z2062 u103 103) u112 112),(R Z3977 u79 79),Z777⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2641 u119 119) u123 123),Z4077,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1406,Z2997,Z1406,Z1406⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1814 34),Z3914,(R u65 Z443 65)⟩,⟨Z796,Z2228,Z4019,Z796⟩,⟨Z1182,(R u84 Z2693 84),Z4100,Z1182⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R u59 Z3081 59),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1514,(R (R Z3227 u125 125) u128 128),(R u65 Z126 65)⟩,⟨Z614,(R u98 Z1937 98),Z3943,Z614⟩,⟨(R u84 Z951 84),Z2343,Z4045,(R u84 Z951 84)⟩,⟨Z1248,(R (R Z2802 u86 86) u114 114),(R Z4133 u112 112),Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1631 u31 31) u64 64) u160 160),Z3639,(R u65 Z237 65)⟩,⟨Z671,Z2019,(R Z3963 u79 79),Z671⟩,⟨(R u84 Z1021 84),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4063,(R u84 Z1021 84)⟩,⟨(R u59 Z1356 59),Z2947,Z4157,(R u59 Z1356 59)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1732 98),Z3896,(R (R Z350 u79 79) u103 103)⟩,⟨Z781,Z2117,Z3985,Z781⟩,⟨(R u18 Z1094 18),(R (R Z2646 u119 119) u123 123),(R Z4081 u107 107),(R u18 Z1094 18)⟩,⟨(R u84 Z1425 84),(R (R Z3017 u90 90) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1829 98),Z3918,(R u65 Z452 65)⟩,⟨Z817,Z2240,(R Z4023 u107 107),Z817⟩,⟨Z1192,(R (R (R Z2726 u55 55) u61 61) u181 181),(R (R Z4105 u103 103) u112 112),Z1192⟩,⟨Z1479,Z3117,Z1479,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1499 u95 95) u125 125),Z3177,(R u65 Z25 65)⟩,⟨Z541,Z1850,Z3925,Z541⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2270 u107 107) u112 112),Z4031,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u84 Z1214 84),(R (R Z2747 u119 119) u125 125),(R Z4111 u103 103),(R u84 Z1214 84)⟩⟩,⟨⟨Z172,Z1530,Z3489,Z172⟩,⟨Z621,(R u98 Z1950 98),(R Z3949 u103 103),Z621⟩,⟨Z963,(R u109 Z2362 109),Z4050,Z963⟩,⟨Z1280,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4139 u112 112),Z1280⟩⟩,⟨⟨Z288,(R (R Z1657 u95 95) u128 128),Z3756,Z288⟩,⟨Z703,Z2029,(R Z3968 u79 79),Z703⟩,⟨Z1046,(R (R Z2537 u81 81) u114 114),(R Z4068 u107 107),Z1046⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),Z4162,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u136 136),Z1746,Z3903,(R Z378 u136 136)⟩,⟨Z786,(R u98 Z2157 98),Z4005,Z786⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2679,Z4092,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1430,(R u63 (R u59 Z3029 59) 63),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1503,Z3220,(R u65 Z32 65)⟩,⟨Z565,Z1888,(R Z3931 u112 112),Z565⟩,⟨Z917,(R u111 (R u109 Z2313 109) 111),Z4035,Z917⟩,⟨(R u84 Z1225 84),Z2753,(R Z4116 u107 107),(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1548 u86 86) u90 90),Z3498,(R u1 Z213 1)⟩,⟨(R u109 Z651 109),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3955,(R u109 Z651 109)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2374,(R Z4054 u107 107),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2897,Z4147,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1689 65) 98),Z3817,Z308⟩,⟨Z721,(R (R Z2058 u103 103) u112 112),(R Z3973 u79 79),Z721⟩,⟨Z1069,(R u34 (R u18 Z2560 18) 34),Z4074,Z1069⟩,⟨Z1395,Z2989,Z4166,Z1395⟩⟩,⟨⟨Z405,(R (R Z1798 u103 103) u107 107),(R Z3909 u112 112),Z405⟩,⟨Z792,(R u59 Z2178 59),Z4015,Z792⟩,⟨(R (R Z1179 u95 95) u119 119),Z2690,Z4097,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u84 Z1440 84),(R u63 (R u59 Z3036 59) 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1510,(R (R Z3224 u125 125) u128 128),(R u65 Z117 65)⟩,⟨Z606,(R u34 Z1911 34),Z3938,Z606⟩,⟨(R u84 Z948 84),Z2329,(R Z4039 u107 107),(R u84 Z948 84)⟩,⟨Z1235,Z2782,(R Z4121 u107 107),Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1628 u31 31) u64 64) u160 160),Z3602,(R u65 Z231 65)⟩,⟨(R u109 Z663 109),Z2015,Z3959,(R u109 Z663 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2450,Z4060,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1341,(R (R Z2910 u119 119) u128 128),Z4154,Z1341⟩⟩,⟨⟨Z329,(R u34 (R Z1729 u2 2) 34),Z3866,Z329⟩,⟨Z778,(R u109 Z2096 109),(R Z3978 u79 79),Z778⟩,⟨(R u18 Z1077 18),(R (R Z2642 u119 119) u123 123),Z4078,(R u18 Z1077 18)⟩,⟨Z1407,Z3003,Z1407,Z1407⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1826 98),Z3915,(R u65 Z446 65)⟩,⟨Z797,Z2229,Z4020,Z797⟩,⟨Z1184,(R Z2694 u114 114),Z4101,Z1184⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z3087,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1515,Z3317,(R u65 Z127 65)⟩,⟨Z615,(R u98 Z1942 98),Z3944,Z615⟩,⟨(R u84 Z952 84),Z2344,Z4046,(R u84 Z952 84)⟩,⟨Z1259,(R (R Z2804 u86 86) u114 114),(R Z4135 u112 112),Z1259⟩⟩,⟨⟨(R u65 Z239 65),Z1644,Z3641,(R u65 Z239 65)⟩,⟨(R Z692 u142 142),Z2020,(R Z3964 u79 79),(R Z692 u142 142)⟩,⟨Z1023,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4064,Z1023⟩,⟨Z1369,Z2948,Z4158,Z1369⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1735 98),(R Z3897 u79 79),(R (R Z351 u79 79) u103 103)⟩,⟨Z782,(R u34 Z2128 34),Z3990,Z782⟩,⟨Z1129,Z2647,(R Z4082 u107 107),Z1129⟩,⟨Z1426,(R u63 (R u59 Z3019 59) 63),Z1426,Z1426⟩⟩,⟨⟨Z472,(R u98 Z1836 98),(R Z3919 u79 79),Z472⟩,⟨Z820,Z2242,(R Z4025 u112 112),Z820⟩,⟨Z1196,Z2732,(R Z4106 u103 103),Z1196⟩,⟨Z1490,(R (R Z3118 u123 123) u128 128),Z1490,Z1490⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
