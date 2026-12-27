import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1679555) (lf 3244363) (lf 9518817198302440800262)) (node (lf 47830836387863) (lf 14832803989) (lf 15435874334) (lf 47830836387863)) (node (lf 127005338427527) (lf 136905372803273) (lf 15436636262) (lf 127005338427527)) (node (lf 531455546046693398) (lf 8121147447) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 13355901063) (lf 13490512009) (lf 105562780467216) (lf 13355901063)) (node (lf 102814874558611) (lf 136903761928345) (lf 11677728814) (lf 102814874558611)) (node (lf 129205167055019) (lf 68727060930637) (lf 16107044950) (lf 129205167055019)) (node (lf 16711622839) (lf 136905574121656) (lf 16711622839) (lf 16711622839))) (node (node (lf 112710479093899) (lf 14027432077) (lf 13087473688) (lf 112710479093899)) (node (lf 2080612377) (lf 16980353181) (lf 128655075131446) (lf 2080612377)) (node (lf 96218677297294) (lf 7449927759) (lf 131957099724906) (lf 96218677297294)) (node (lf 103366643826858) (lf 139104060407996) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 936828446616682632) (lf 131955422757008) (lf 126454307012636) (lf 936828446616682632)) (node (lf 6510092305) (lf 4353927054535982596166) (lf 12885450816) (lf 6510092305)) (node (lf 1080969475564880016) (lf 134156727894226) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1581121) (lf 8657969217) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1204363) (lf 1745101) (lf 3318163) (lf 1204363)) (node (lf 100615582834823) (lf 531473140380385302) (lf 16643981342) (lf 100615582834823)) (node (lf 1368201) (lf 1925227) (lf 704590) (lf 1368201)) (node (lf 101167352135830) (lf 7986798679) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10268844169) (lf 15638143177) (lf 126453501706256) (lf 10268844169)) (node (lf 12550643867) (lf 14832787659) (lf 131953073193006) (lf 12550643867)) (node (lf 128655344124075) (lf 139104396091597) (lf 827488) (lf 128655344124075)) (node (lf 136902151184537) (lf 8389615723) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 43432789811215) (lf 495439944778072134) (lf 126454038577176) (lf 43432789811215)) (node (lf 2080579601) (lf 70925010280529) (lf 138550679928886) (lf 2080579601)) (node (lf 35737416622097) (lf 70926084186161) (lf 133057014022256) (lf 35737416622097)) (node (lf 1548349) (lf 1007735) (lf 1548349) (lf 1548349))) (node (node (lf 936845489248239752) (lf 16309199059) (lf 138548935098396) (lf 936845489248239752)) (node (lf 1315106070263595042) (lf 127558852821190) (lf 12885688384) (lf 1315106070263595042)) (node (lf 63225878470707) (lf 133605831098546) (lf 63225878470707) (lf 63225878470707)) (node (lf 12953551024) (lf 3326211) (lf 12953551024) (lf 12953551024)))) (node (node (node (lf 1543626759) (lf 56630687948871) (lf 3252619) (lf 1543626759)) (node (lf 119307280507029) (lf 66526426882133) (lf 786467) (lf 119307280507029)) (node (lf 1908913) (lf 130307900137643) (lf 16107044942) (lf 1908913)) (node (lf 35737953558581) (lf 4722911483303528562744) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 13624254603) (lf 13758980235) (lf 136349106503696) (lf 13624254603)) (node (lf 103914386137229) (lf 120960373571738) (lf 102266795671606) (lf 103914386137229)) (node (lf 1433647) (lf 138554573168844) (lf 16241279072) (lf 1433647)) (node (lf 67624059232283) (lf 8255266875) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 43433863667727) (lf 62128917192783) (lf 136349643374616) (lf 43433863667727)) (node (lf 6509813777) (lf 106994141370980030466244642) (lf 12482953274) (lf 6509813777)) (node (lf 16174686383) (lf 132506990543024) (lf 138554706460786) (lf 16174686383)) (node (lf 106115557187741) (lf 8658067577) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013723795) (lf 6241820755) (lf 12482723870) (lf 12013723795)) (node (lf 12282355879) (lf 127008761233574) (lf 133053792796736) (lf 12282355879)) (node (lf 133603213598867) (lf 139104664576213) (lf 133603213598867) (lf 133603213598867)) (node (lf 614467) (lf 3326245) (lf 614467) (lf 614467)))) (node (node (node (lf 10134610055) (lf 1646665) (lf 9663922192) (lf 10134610055)) (node (lf 972878684850651272) (lf 66526426882121) (lf 11677491246) (lf 972878684850651272)) (node (lf 32438747504683) (lf 129758144315562) (lf 786518) (lf 32438747504683)) (node (lf 12953526455) (lf 136905641238713) (lf 12953526455) (lf 12953526455))) (node (node (lf 11476885643) (lf 6241755211) (lf 95667712540696) (lf 11476885643)) (node (lf 990895282651873428) (lf 16980353237) (lf 12214452278) (lf 990895282651873428)) (node (lf 495421800352890894) (lf 7584210991) (lf 131956831289446) (lf 495421800352890894)) (node (lf 549472143847866394) (lf 139104664527037) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 95667176464522) (lf 132505178579089) (lf 102265050841116) (lf 95667176464522)) (node (lf 6509797393) (lf 133056612294850) (lf 131953878499386) (lf 6509797393)) (node (lf 12953460881) (lf 134706483716307) (lf 12953460881) (lf 12953460881)) (node (lf 105565801365660) (lf 8658034801) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 117108525703317) (lf 14832836821) (lf 639006) (lf 117108525703317)) (node (lf 15503646887) (lf 132506789404873) (lf 704579) (lf 15503646887)) (node (lf 133053390676114) (lf 138555110105300) (lf 133053390676114) (lf 133053390676114)) (node (lf 1663171) (lf 3227973) (lf 1663171) (lf 1663171))))) (node (node (node (node (lf 1138823) (lf 1745091) (lf 3342667) (lf 1138823)) (node (lf 47832447000599) (lf 16443416725) (lf 15704342558) (lf 47832447000599)) (node (lf 127005875298439) (lf 16712081641) (lf 16241942642) (lf 127005875298439)) (node (lf 531455546046595094) (lf 7986896999) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 13356032135) (lf 14564335817) (lf 9664315408) (lf 13356032135)) (node (lf 10537361555) (lf 119311240331416) (lf 11677769774) (lf 10537361555)) (node (lf 129204361715851) (lf 139104396091627) (lf 16241279062) (lf 129204361715851)) (node (lf 136901614297241) (lf 136905573990584) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112710479126669) (lf 15906611405) (lf 10201186328) (lf 112710479126669)) (node (lf 2080612369) (lf 139103053652125) (lf 131953610063926) (lf 2080612369)) (node (lf 1450033) (lf 7449927727) (lf 133056611369066) (lf 1450033)) (node (lf 103366643826842) (lf 1056891) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7674638247921714299016) (lf 131955422724240) (lf 128653330300956) (lf 7674638247921714299016)) (node (lf 352291) (lf 4353927054535982596134) (lf 13087801408) (lf 352291)) (node (lf 1466419) (lf 134156727894194) (lf 1466419) (lf 1466419)) (node (lf 576496490458316848) (lf 8657838145) (lf 576496490458316848) (lf 576496490458316848)))) (node (node (node (lf 1597579) (lf 116561924391106) (lf 3309923) (lf 1597579)) (node (lf 83573018345606) (lf 531472590289027094) (lf 16912449566) (lf 83573018345606)) (node (lf 1908903) (lf 4501501009324950700074) (lf 786510) (lf 1908903)) (node (lf 101167352037526) (lf 7986798647) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5033287691) (lf 1663051) (lf 128652524994576) (lf 5033287691)) (node (lf 12550627475) (lf 1728715) (lf 133052584837166) (lf 12550627475)) (node (lf 128654538793098) (lf 138554573168874) (lf 15435874400) (lf 128654538793098)) (node (lf 16711622809) (lf 8389615675) (lf 16711622809) (lf 16711622809))) (node (node (lf 43433863553039) (lf 495439944778072078) (lf 128653061865496) (lf 43433863553039)) (node (lf 4362330137) (lf 576514084792107088) (lf 105565599039546) (lf 4362330137)) (node (lf 62126769446959) (lf 132507057856721) (lf 136355548954736) (lf 62126769446959)) (node (lf 68723839311931) (lf 1007727) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 5570224147) (lf 16309182611) (lf 286750) (lf 5570224147)) (node (lf 1368103) (lf 127558852821158) (lf 126456722931776) (lf 1368103)) (node (lf 102816619585683) (lf 2007157) (lf 102816619585683) (lf 102816619585683)) (node (lf 12953518256) (lf 3350935) (lf 12953518256) (lf 12953518256)))) (node (node (node (lf 2617368583) (lf 127007083520135) (lf 3187075) (lf 2617368583)) (node (lf 828746454143238280) (lf 53332287348809) (lf 100067235512366) (lf 828746454143238280)) (node (lf 1908921) (lf 129207851638955) (lf 16241279054) (lf 1908921)) (node (lf 66524279136309) (lf 4722911483303528431672) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 10403045515) (lf 15772246155) (lf 138548129792016) (lf 10403045515)) (node (lf 121508719730837) (lf 1810525) (lf 105565330604086) (lf 121508719730837)) (node (lf 495422350444281894) (lf 7584211051) (lf 16643981408) (lf 495422350444281894)) (node (lf 67623924949035) (lf 2072701) (lf 67623924949035) (lf 67623924949035))) (node (node (lf 81604190059559036492267526) (lf 53331750412305) (lf 138548666662936) (lf 81604190059559036492267526)) (node (lf 6510092319) (lf 133606435250403) (lf 12483035194) (lf 6510092319)) (node (lf 106114751783057) (lf 132506722107568) (lf 138555109113976) (lf 106114751783057)) (node (lf 139101174472891) (lf 8658067569) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013756563) (lf 6241853525) (lf 12885426206) (lf 12013756563)) (node (lf 11745419399) (lf 1908841) (lf 136352327729216) (lf 11745419399)) (node (lf 102266796662930) (lf 139104933028053) (lf 102266796662930) (lf 102266796662930)) (node (lf 680003) (lf 3326251) (lf 680003) (lf 680003)))) (node (node (node (lf 11208351879) (lf 14027399367) (lf 95667175669776) (lf 11208351879)) (node (lf 32437673631771) (lf 66526426882073) (lf 13087653934) (lf 32437673631771)) (node (lf 58827831894059) (lf 129207784521898) (lf 827478) (lf 58827831894059)) (node (lf 106115288719513) (lf 136905641107641) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13624500363) (lf 15906480331) (lf 100065759117336) (lf 13624500363)) (node (lf 990895282651873420) (lf 14832803997) (lf 12214517814) (lf 990895282651873420)) (node (lf 96768768688294) (lf 7449960551) (lf 133056342933606) (lf 96768768688294)) (node (lf 549471593488007194) (lf 139104597410012) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 95667176464518) (lf 132505178546321) (lf 105563585773596) (lf 95667176464518)) (node (lf 6510092317) (lf 827491) (lf 133053390143546) (lf 6510092317)) (node (lf 16174817457) (lf 134706483716275) (lf 16174817457) (lf 16174817457)) (node (lf 138551351550138) (lf 8658034785) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 116558702747794) (lf 16443449557) (lf 704542) (lf 116558702747794)) (node (lf 15503515783) (lf 16175145191) (lf 1597526) (lf 15503515783)) (node (lf 1499191) (lf 8121147507) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 3260741) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 3277139) (lf 1204359)) (node (lf 47832447049751) (lf 531473140380483654) (lf 16107044894) (lf 47832447049751)) (node (lf 1450151) (lf 16175145161) (lf 16644595832) (lf 1450151)) (node (lf 531454995955236886) (lf 7986896983) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 7305658333200028598407) (lf 15638077641) (lf 9664380944) (lf 7305658333200028598407)) (node (lf 102814874558603) (lf 1810643) (lf 126455514972206) (lf 102814874558603)) (node (lf 129205167022219) (lf 132507057873101) (lf 16643981398) (lf 129205167022219)) (node (lf 12953526425) (lf 136904768684216) (lf 12953526425) (lf 12953526425))) (node (node (lf 1171471) (lf 15906480269) (lf 10201251864) (lf 1171471)) (node (lf 4362330141) (lf 1135028616360984732) (lf 133053121708086) (lf 4362330141)) (node (lf 26941189365777) (lf 7449731119) (lf 136355146301546) (lf 26941189365777)) (node (lf 103366643761306) (lf 1056887) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 936845489248256140) (lf 1728595) (lf 131951865233436) (lf 936845489248256140)) (node (lf 811043) (lf 4353927054535982366758) (lf 12885540928) (lf 811043)) (node (lf 32439284441139) (lf 134156727763122) (lf 32439284441139) (lf 32439284441139)) (node (lf 106115490054320) (lf 3162371) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1597587) (lf 1630279) (lf 3342691) (lf 1597587)) (node (lf 100065692762246) (lf 1777753) (lf 11677319203) (lf 100065692762246)) (node (lf 1515697) (lf 130307900334283) (lf 15435874382) (lf 1515697)) (node (lf 100617260679318) (lf 7986667575) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5033517067) (lf 12175328511995280900106) (lf 131951059927056) (lf 5033517067)) (node (lf 12550627467) (lf 1728667) (lf 136351119769646) (lf 12550627467)) (node (lf 128655344099466) (lf 131957302051020) (lf 15704342624) (lf 128655344099466)) (node (lf 1531963) (lf 8255332459) (lf 1531963) (lf 1531963))) (node (node (lf 25840603750411) (lf 495439944778039310) (lf 131951596797976) (lf 25840603750411)) (node (lf 6509813785) (lf 1859683) (lf 13087752250) (lf 6509813785)) (node (lf 12953460911) (lf 132506990739664) (lf 138554572243056) (lf 12953460911)) (node (lf 68723570860085) (lf 974959) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 12013707411) (lf 1089987672217763986) (lf 11677319198) (lf 12013707411)) (node (lf 30239724199943) (lf 1044962122311188646) (lf 128655746220096) (lf 30239724199943)) (node (lf 133603213631667) (lf 139104933028083) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054320) (lf 3293455) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 11208302727) (lf 126457260597442) (lf 83572547584016) (lf 11208302727)) (node (lf 7969822186296669536392) (lf 66526963769431) (lf 102266258800686) (lf 7969822186296669536392)) (node (lf 1908873) (lf 129758144512202) (lf 16643981390) (lf 1908873)) (node (lf 35737953558553) (lf 4722911483302723125304) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 11476787339) (lf 1053954476615417994) (lf 85772107743256) (lf 11476787339)) (node (lf 846763051944411276) (lf 68725987057749) (lf 12214362166) (lf 846763051944411276)) (node (lf 495422350444281870) (lf 7584211047) (lf 16912449632) (lf 495422350444281870)) (node (lf 67623924949019) (lf 4722929496601989447740) (lf 67623924949019) (lf 67623924949019))) (node (node (lf 96216999387275) (lf 62127843434513) (lf 10469228572) (lf 96216999387275)) (node (lf 4362313753) (lf 128658297348290) (lf 126456320278586) (lf 4362313753)) (node (lf 132504104607919) (lf 1990771) (lf 132504104607919) (lf 132504104607919)) (node (lf 139100906021021) (lf 8658067553) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161436819) (lf 14564368595) (lf 548894) (lf 14161436819)) (node (lf 15503581351) (lf 66528037642343) (lf 138551351017536) (lf 15503581351)) (node (lf 133053390700723) (lf 136355885498580) (lf 133053390700723) (lf 133053390700723)) (node (lf 811075) (lf 3350935) (lf 811075) (lf 811075)))) (node (node (node (lf 13355835527) (lf 14564270279) (lf 100065222246416) (lf 13355835527)) (node (lf 32437673615379) (lf 66526963769369) (lf 11677581358) (lf 32437673615379)) (node (lf 90068884532266470469812234) (lf 1941613) (lf 15435874390) (lf 90068884532266470469812234)) (node (lf 136902151184567) (lf 136904835801273) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7453250302387237781643) (lf 14832771277) (lf 102264782405656) (lf 7453250302387237781643)) (node (lf 17044242358287) (lf 16980353229) (lf 12214599734) (lf 17044242358287)) (node (lf 96768768688270) (lf 7449960527) (lf 136354877866086) (lf 96768768688270)) (node (lf 103916399648939) (lf 139104597409980) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 114908697059469) (lf 131955422757064) (lf 10469687324) (lf 114908697059469)) (node (lf 6509764625) (lf 1892455) (lf 136351925076026) (lf 6509764625)) (node (lf 16174686353) (lf 134706483585203) (lf 16174686353) (lf 16174686353)) (node (lf 138551150198940) (lf 8658034753) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 1237015) (lf 14564368533) (lf 786462) (lf 1237015)) (node (lf 100617059360903) (lf 136904835915977) (lf 786499) (lf 100617059360903)) (node (lf 65424633258023) (lf 8121147495) (lf 65424633258023) (lf 65424633258023)) (node (lf 1859779) (lf 3293509) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1597575) (lf 1745097) (lf 3342675) (lf 1597575)) (node (lf 100615582834835) (lf 531473140380483606) (lf 16241279006) (lf 100615582834835)) (node (lf 1515687) (lf 16712016073) (lf 16913031292) (lf 1515687)) (node (lf 101167352135846) (lf 7986896951) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 84122371432583) (lf 14027399305) (lf 9664462864) (lf 84122371432583)) (node (lf 10537361547) (lf 1810635) (lf 128654538260526) (lf 10537361547)) (node (lf 102266259726474) (lf 139104127639757) (lf 16912449622) (lf 102266259726474)) (node (lf 16711688377) (lf 8389615731) (lf 16711688377) (lf 16711688377))) (node (node (lf 25840603766799) (lf 8707854109071898132620) (lf 10201333784) (lf 25840603766799)) (node (lf 6509813789) (lf 53332555800657) (lf 136351656640566) (lf 6509813789)) (node (lf 62125695688749) (lf 1974385) (lf 138554169589866) (lf 62125695688749)) (node (lf 102816283967642) (lf 1056879) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 936845489248256136) (lf 12470512450370236071954) (lf 133051376877596) (lf 936845489248256136)) (node (lf 827437) (lf 4353927053985891008550) (lf 12885606464) (lf 827437)) (node (lf 32439284424723) (lf 1099011914909499570) (lf 32439284424723) (lf 32439284424723)) (node (lf 12953551032) (lf 3187075) (lf 12953551032) (lf 12953551032)))) (node (node (node (lf 106662426919046) (lf 47834058006599) (lf 3285391) (lf 106662426919046)) (node (lf 1253401) (lf 53332287348821) (lf 704547) (lf 1253401)) (node (lf 1450121) (lf 130307900334251) (lf 15704342606) (lf 1450121)) (node (lf 1515577) (lf 4722911483303528562776) (lf 1515577) (lf 1515577))) (node (node (lf 11476770955) (lf 15772262603) (lf 133050571571216) (lf 11476770955)) (node (lf 103914386186389) (lf 1663131) (lf 138550143057966) (lf 103914386186389)) (node (lf 4094042157) (lf 138554371817676) (lf 16107044960) (lf 4094042157)) (node (lf 67624059232307) (lf 8255332411) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 25840603750407) (lf 1712209) (lf 133051108442136) (lf 25840603750407)) (node (lf 4362330129) (lf 63229100089443) (lf 12482887738) (lf 4362330129)) (node (lf 11879702673) (lf 132506990739632) (lf 136355683172466) (lf 11879702673)) (node (lf 68723570860077) (lf 70376932425838) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10403111059) (lf 1744981) (lf 12214255646) (lf 10403111059)) (node (lf 56628540203047) (lf 127558852591782) (lf 131954281152576) (lf 56628540203047)) (node (lf 133602945163411) (lf 136905641320661) (lf 133602945163411) (lf 133602945163411)) (node (lf 581699) (lf 3178789) (lf 581699) (lf 581699)))) (node (node (node (lf 13355786375) (lf 109964519030918) (lf 85771570872336) (lf 13355786375)) (node (lf 972878684850667656) (lf 53332287348761) (lf 105564793733166) (lf 972878684850667656)) (node (lf 1400875) (lf 129758144512170) (lf 16912449614) (lf 1400875)) (node (lf 66524816023607) (lf 136905641238745) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 13624270987) (lf 1679437) (lf 10200793112) (lf 13624270987)) (node (lf 990878240020267148) (lf 68725987057741) (lf 13087719478) (lf 990878240020267148)) (node (lf 495422350444249102) (lf 7584211023) (lf 128658296356966) (lf 495422350444249102)) (node (lf 549472143847866410) (lf 139104664527069) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 96216999387271) (lf 62128917192721) (lf 95667980976156) (lf 96216999387271)) (node (lf 6509797401) (lf 133056343859394) (lf 128655343566906) (lf 6509797401)) (node (lf 132503030849681) (lf 4501537042520553046066) (lf 132503030849681) (lf 132503030849681)) (node (lf 139101174472861) (lf 8658067521) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 86321931657363) (lf 16443416787) (lf 1597470) (lf 86321931657363)) (node (lf 12282290311) (lf 136905372803303) (lf 1597518) (lf 12282290311)) (node (lf 133053122240658) (lf 138554908754132) (lf 133053122240658) (lf 133053122240658)) (node (lf 1630403) (lf 3178821) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11208417415) (lf 15638012103) (lf 102264245534736) (lf 11208417415)) (node (lf 32437673615371) (lf 136903762026649) (lf 11677646894) (lf 32437673615371)) (node (lf 102816082649227) (lf 68727060930667) (lf 15704342614) (lf 102816082649227)) (node (lf 12416639129) (lf 136905574121688) (lf 12416639129) (lf 12416639129))) (node (node (lf 86321394720907) (lf 15906513101) (lf 105563317338136) (lf 86321394720907)) (node (lf 17044175241230) (lf 14832738461) (lf 126456051843126) (lf 17044175241230)) (node (lf 96768768655502) (lf 7449960495) (lf 138553901154406) (lf 96768768655502)) (node (lf 102816351084699) (lf 139104597278908) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 792713258540826760) (lf 114912656949392) (lf 10469769244) (lf 792713258540826760)) (node (lf 6510092313) (lf 61029808136231) (lf 138550948364346) (lf 6510092313)) (node (lf 132504104607889) (lf 133605898215603) (lf 132504104607889) (lf 132504104607889)) (node (lf 138551351550108) (lf 8657969249) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 30238650343447) (lf 16443482325) (lf 827422) (lf 30238650343447)) (node (lf 127005875364007) (lf 16712016103) (lf 1597536) (lf 127005875364007)) (node (lf 531455546046693414) (lf 8121147479) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 11953940565911115726914) (lf 3162443) (lf 11953940565911115726914) (lf 11953940565911115726914))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155612883370491 0xb822abc2230415 0xce4252455986fa 0xd0c254455b8a72) (w 0xb9a2adc55b066a 0xbd4299455d81de 0xb4c174455f8a56 0x63408381888ac3)) (q (w 0x159619a83ce8ac7 0x159e0fc81fd0629 0x4ca2b4c20d0509 0x45c099456b81de) (w 0x11b409084708adb 0x15c60c783928adf 0x14722b9c2f3071d 0x14922bac37d06fe))) (q (q (w 0x15d62ba853d0712 0x15de256837f093d 0x15e61bf838d098d 0x15e429283810975) (w 0xdf41c084be8af7 0x131c1c5853c8afb 0x46c09a457d8afa 0x34c06784268aff)) (q (w 0x160e0b8800e8b03 0x2ea2c2c3230699 0xdb41b2458783ae 0x13d40e884de8b13) (w 0x75c0ea84ca8b17 0x56c0f5458b8b16 0x28c053800e8b1b 0x134c0ea8534814f)))) (q (q (q (w 0xf5e1eb85348b1f 0x3a2c8c4e3001d 0x1bc046459389fe 0x139c1c684b280df) (w 0x11bc1c6847a811b 0x12de25b800e8b2b 0x14ca2cbc2bd0415 0x166625e84e9032e)) (q (w 0x166e28c837f0a65 0x12221fbc3f703fd 0x12222cec47b06fe 0x11e22cfc46f0702) (w 0xfc22d0c485066e 0xe8a1f5c0e907d6 0x2b40e243f186da 0x169608583a48b47))) (q (q (w 0x169e0e180390381 0x13c22d4c1210275 0x13ca2d5c4f306f6 0x7922d6c4b30702) (w 0xdb41b1415582aa 0x16c616983168b5f 0x16ce1ea83d10a65 0x16d623e83db0911)) (q (w 0x16de1ec83df0a65 0x16e627483db09e5 0x16e41f183dd0a65 0x3d417d82ee8b73) (w 0x12f41ed84c68b77 0x129417b84a88b7b 0xa04059807a8b7f 0x12041a084788167))))) (q (q (q (q (w 0x11e419e84828503 0x121c0b684708b83 0x170e24583a70756 0x171624b834509c9) (w 0x139a2e3c49b001d 0xb3c24145c98512 0xafc05b45cb890e 0x14ac1ed853c8b9b)) (q (w 0x174608f813c8b9f 0x174e1c483830a45 0x16dc29783db0a95 0x21c0b581888a97) (w 0x88c11483528b6f 0x127c14a84ac8bab 0x176611f83308baf 0x17a0dcc1690371))) (q (q (w 0xcba2edc02f006a 0xcbe1a9834f047e 0x71a2eec1170271 0x104c1f245df8256) (w 0x1786074800107de 0x2173c0eb05cd 0x6121f2c3e707ca 0x5a40db43e782c6)) (q (w 0x137408d84ac8bc7 0x124c0cb84968bcb 0x17a607781388bcf 0xde01a80370635) (w 0xeea2f5c323062d 0xae42cb45ed8646 0x17be03f81808b2f 0x9b22f8c1690301)))) (q (q (q (w 0x104c1ff45f384ee 0x104e08d813287ff 0xb8a2fac21d0415 0xe8a2fbc2f301de) (w 0xe922fcc39f0226 0x59c2f045fb8222 0x4340f3416582ca 0x5b40c6416783d2)) (q (w 0x17f60b681c68bc3 0xeea2ffc27b0775 0xf8c27a460186da 0x87410b460387aa) (w 0x12b42f381808c0b 0xc3419645e78926 0x181e1dd83610476 0xf3a304c16d06d1))) (q (q (w 0x86c177460b86f6 0xd741ba460d844a 0x183e1f083ce86bb 0x92a308c15b069d) (w 0xf3a309c33704a2 0xdf41e74615868a 0x186619383148c2f 0xc6a30dc16d06c5)) (q (w 0x187e169861d8466 0x12ba310c0830511 0xe2c14446238646 0x20c21c46258926) (w 0x127c1088625053e 0x124c1b785f9051a 0x188c2544625894a 0xa22311c3d907a2)))))) (q (q (q (q (q (w 0x33421c4627810a 0x31c05384568c53 0x4942fe462b8936 0x18b617d82ea8bfb) (w 0xb82317c15903d5 0x31c22b463185e6 0xac423682bb0c67 0x18ac23646358942)) (q (w 0x8cc315c6350942 0x18de10882888c6b 0x18e622b80c708d9 0xe042528341079d) (w 0xeac007816f0926 0xdbc2568623093a 0x12bc1b48583092a 0x126c186836106e2))) (q (q (w 0xbc2311c6350c56 0x18ee17486358216 0x18ac1868623042e 0x67431746238936) (w 0x37406f841b092e 0x10e424e86250942 0x18961b785f9053e 0x22407b819f0315)) (q (w 0x18ae066843901ef 0xf3a31ec1d103cd 0x18ac236463f8756 0x2a4319462b8926) (w 0x19060eb81e68c67 0x175c315862708d9 0x127c10884ad06fa 0x188c31284a1093a)))) (q (q (q (w 0x189c2494625894a 0xcc407d862c8c57 0x190e01182ea81f7 0x19161b0837101f5) (w 0x188c312820905a6 0xd0417a82e08c47 0x191e09285828c4b 0x19260b98009024d)) (q (w 0x7aa325c389079d 0x124126464d834a 0x844312464f8836 0x194e31f84948ca3) (w 0x128232ac1bf024d 0x204144465787be 0x61a32dc4390cb3 0x19761c481a105ce))) (q (q (w 0xda418d80390ca9 0x124c0b686528cab 0xd6c2fc828d0c4e 0x11b42ad84a907a6) (w 0x197e252849f0712 0x10e40d586310749 0x189c330c28d052e 0x12b432f865d0926)) (q (w 0x84432a82cd0c4a 0x128424e846d0712 0x90c11d82b1093e 0x129419384af0952) (w 0x188c10583250ab6 0x94416546258936 0x3e432386488cab 0xbfc17482eb0046))))) (q (q (q (q (w 0xd841b4831b06f2 0x8ec193862505a6 0x188e24d86230416 0x18c2312c2110509) (w 0x6ac20583a505a2 0x10e40ff83fd0812 0xff61498297051e 0x127a324c2690415)) (q (w 0x115a32fc4a50712 0x175a331c0c7016e 0x844142828d07fa 0x123424c8237093a) (w 0x99418483550946 0x197c2ad84a50c46 0x188c24d8649093e 0x57c32643fd8942))) (q (q (w 0x33424b841b0872 0x192220dc0d301a2 0x188c24d83fd064a 0xbac08383a487fb) (w 0x1996169865f85fe 0x125c333c0df0871 0xbaa334c19d0346 0xe3424982ff01f2)) (q (w 0x19ae1fe82d3093e 0xba21fcc3f903fd 0x994142820d05fe 0x19b631183fd05a6) (w 0x127c336828d0cc9 0x85a335c3fd0cd6 0x19b617482eb0046 0x127c2bb85d70509)))) (q (q (q (w 0x18ec106862304ca 0x12841fe82d30cd6 0x188e2cb860087fb 0xe242ad86610511) (w 0x12941088085094a 0x194c0b6865c8cc3 0xb3410886610926 0x128418a849d08da)) (q (w 0x156c24d820b045e 0x12a432b849f0712 0x1272329c4a507fa 0xacc14684a10caa) (w 0x12bc1b686010bf2 0x12a41fe86570ca6 0x195e1bc83608ca7 0xe3a2acc2110ab1))) (q (q (w 0x197617a837d07b2 0xc5424e82cd0ab1 0x12b417a849f045e 0xff4254855b0ca6) (w 0x156624d820b094a 0xd32329c25906a1 0x96432746618c62 0x8441a08661049e)) (q (w 0x127c24e846d0712 0x15641178315059a 0x12941fe849b0416 0x18c6318839e8ab3) (w 0x196a327c2110aa9 0x18c41c4828d053e 0x11b41c483410422 0xd84166849f093a))))))) (q (q (q (q (q (q (w 0x15662ac84a506de 0x194215cc2b90775 0x8ac18a463186fa 0x8443188555059a) (w 0x194620d846c8c63 0x129424e86310952 0xff4256849f0942 0x8bc10545598ab2)) (q (w 0x19b42eb85728c63 0xdbc256849b0aee 0xb4c1b0836b0942 0xc5424d86310ab2) (w 0x15ce2ac83fd05a6 0xf54256836d095d 0xd842b984a107b6 0xf3a2acc55905a6))) (q (q (w 0xe24312457387a6 0x62400f81868cb7 0xb5e0fe82d68cc3 0x852335c06d00f5) (w 0x7dc10b421583ee 0x9b60fd826c842f 0x17ca11ac1f90469 0x7dc30245f383f6)) (q (w 0x8b60f8822c8c0b 0x99a071c0e30239 0x394168411d83e6 0x99e1ef82ca81cb) (w 0x189a168c33505c1 0xa5c3104335871a 0x19be1c683ce8c43 0x3a2000c3e90001)))) (q (q (q (w 0xfec0ff40e987de 0xfa620883f883ff 0xfb20ffc40f03fd 0xfd41f943ed8812) (w 0x61fa800087df 0x39616d81f501c9 0xd720fac1fd05a9 0x7f400742db84ee)) (q (w 0xfce23b800e86bb 0x3a1fac501001d 0xe3431043f98a06 0x156424d864887f7) (w 0x103e11783148813 0x4aa208c33b079d 0x21414345018072 0x19261d483ce8c43))) (q (q (w 0x9de1b1827706d1 0xf3a338c0850301 0x40c0c54673867a 0x15a613285688ceb) (w 0x2b40c381030b8d 0x74c1e0467782da 0x19ee1d883ce8cf3 0xf3a33ec387079d)) (q (w 0x6c007467f866e 0x189631284a48d03 0xf3a341c2650509 0x75c05c4685875a) (w 0x7240f3468788ae 0x1a2e33f84a88d13 0x79a346c3730bf1 0x125c21c81d70336))))) (q (q (q (q (w 0x17fa347c0d3019a 0x75c0f445ff84f2 0x31c34784568d23 0x87c10d834c8d1f) (w 0xd44112834e8d27 0x1a5e16986568d2b 0x234cc2d30629 0x934124802b0022)) (q (w 0xa24035811c8003 0x42034011850a 0xa14144806b023a 0xff417c85608003) (w 0x47611d823480d7 0x82c17d86930ac1 0xeec34c8371045e 0x7fa203c49b0646))) (q (q (w 0x99420285590432 0x126425182850022 0x84c2e340118956 0x15dc328868a83ff) (w 0x1016192840e8433 0x934124802b0459 0x103e11784088493 0x158403582f90d32)) (q (w 0x1a5c10385588aef 0x1a5e0d281e68d27 0x34c24b869b83a6 0x1a7623680cd0872) (w 0xebc24a83a7095e 0x7fa34fc2190956 0x1a6418d83fd024a 0x7fc20446a185a6)))) (q (q (q (w 0x1254350822f0466 0x12bc34983ab04d6 0xcc20ffc577080e 0x101e34c83fd040a) (w 0x1a7c0ff86930556 0x84c17841ff8432 0x1a8e06984968d43 0x5bc2e381030d41)) (q (w 0x1a1c24b410385a6 0x1cc03680d3018e 0xac20b7c2d306d2 0x40c30f82330072) (w 0x15641b4816f02e6 0x115a01cc46d05a6 0x34c06384970b0e 0xab418d8127005e))) (q (q (w 0xb4c23680390556 0xe634f81ff0d3a 0x15a434c806b080d 0x175c24f86930552) (w 0xbc410f82ea80d7 0xedc15386988207 0x99a0b7c2d306c2 0x15a42bb84a904a2)) (q (w 0xe4159806b02de 0x175c24f82190792 0xabc2ef40398d3e 0x2ac2b8867680d7) (w 0xd941b5806b0562 0x74c2f3416f82da 0x8ec03583c102c6 0x18cc158406b846a)))))) (q (q (q (q (q (w 0x5bc249808500d6 0x12541d484af0792 0xe423684a70762 0x86424f85d70d3e) (w 0x1ec331406b895a 0x181c0e2837103aa 0x2b4158803b0062 0x11b4328806b0012)) (q (w 0x12541d484af0d3e 0x86401c84a70762 0x61c0cf808a8063 0x4ac00180f90bc2) (w 0x124a035c16d038e 0xab4236806b0c42 0xf24018826504d6 0x125434f85d7093e))) (q (q (w 0x86401c84a70762 0xc416086388063 0xe425383a9095e 0x1a3c31540318432) (w 0x12541d584af08da 0xe625282110792 0x1564103868f06f1 0x5b4304836505aa)) (q (w 0x1a7c01880390936 0x11b410c849f0bae 0x8641e4846d0c56 0xc425282110bae) (w 0x2a40e14039893e 0x844341803880d7 0x8641e48031094a 0x1612018c5d7093e)))) (q (q (q (w 0x155201cc2230452 0x2940e2407b8456 0x70a0b7c1250117 0x158425241ff8a02) (w 0x87e19883148433 0x1282133c16d030d 0xaec10540318062 0x57c0f542a9857e)) (q (w 0xc541218330855b 0x9241ff83f6855f 0xa4c108823907ef 0x9cc12883410c9e) (w 0x12a418085848473 0xb2a139c24f04a2 0x19b21ffc2b5051e 0x82a22bc2e9043a))) (q (q (w 0x18a2280c2a1053e 0x106c2504555853e 0x12ac24f83850d16 0x6a40f5441b88da) (w 0x9e411e85568ad3 0xd3c08683a48aaf 0x15de0d483a48ae3 0x127a2c3c22f0c31)) (q (w 0x124c177820d07f6 0x6ac0d081070872 0x171e01882ff074a 0x68421c83fb0925) (w 0x161c10545d78356 0x126c34683a5060e 0x127c10885d7094e 0x12842e384a505ae))))) (q (q (q (q (w 0x5da2e3c4af0062 0x177e0e081c500e6 0x12ac1d383ad0b8d 0xa8431445c78836) (w 0x126c19385550416 0xf040e986a28aab 0xb2a2aac0310aaa 0x1554159859704e6)) (q (w 0x125425385c7051a 0xe9c1d783ad095e 0x126c250846d0836 0xe92139c4ab0062) (w 0x106e17f82b38342 0x125619183030ae1 0x12ae1a083370b7d 0x115a2aac0210c09))) (q (q (w 0x101a2b8c49b05a6 0x188a203c2fd081e 0x61a207c49b07fa 0x19d22dfc35b01f2) (w 0xbfc25245c78112 0x1786018849f0712 0x179e01886690741 0x179c1cd85bf08ad)) (q (w 0x12941c684930936 0xc4139849f0712 0x12922dfc5e10942 0xe341c484930836) (w 0x106e2df8031093e 0x124e25383a90ce5 0x99411786990c49 0x10262ac83fd0812)))) (q (q (q (w 0xb54108868306c1 0x192425342d5894a 0xc411484ab0812 0x127c139828d0836) (w 0x10e432c846c8813 0x1a0c14685590542 0x1294108828d0836 0x9cc01884090ae2)) (q (w 0xffc0004409893e 0x12bc20484928957 0x8442eb44098836 0x8a41d08571094a) (w 0xdb4250849f081e 0x103e13984090062 0x69c24b81ab0ccd 0xdb425082ff0742))) (q (q (w 0xb5401882730812 0x10241b6840f093e 0xc4139849b051a 0x106c1e742d58836) (w 0x83410882188813 0x129433284a68433 0x1024207c341067a 0x102616a82730062)) (q (w 0x44200829307d1 0x128c18482190492 0x42249c3550932 0xd5410c8493058e) (w 0x38406980528023 0x102c17283ed0026 0x93401582d101ca 0x4e10882510c9e)))))))) (q (q (q (q (q (q (q (w 0xe8c1b586890769 0x4c19084970352 0xa3c14b843907ee 0x129410886550526) (w 0x128c1a38251080e 0x103c25783550932 0x4e253849f05e6 0x129410882390955)) (q (w 0x12a420382510026 0x1264251849f0606 0x129c2078355091a 0x11b2009c4af0752) (w 0x10e42bb849701a6 0x4c24f8655052e 0xb54250841b0812 0xd4a015c03104e6))) (q (q (w 0x6ac21c4053821a 0x14c12782cb052e 0x127c01584a9074a 0x106c16a84090026) (w 0xae01882730942 0xadc15a840f0021 0xea4253802b093e 0xb542048013095e)) (q (w 0x9cc01884a10836 0x4e1b685f88023 0xc4008827305aa 0x82c19486008023) (w 0x82a015c2690b2e 0xdcc1054031864a 0x8661d6841080a7 0xd8211cc0ad0bf9)))) (q (q (q (w 0x17fc105427384d2 0x1842147c3230072 0x5c40e3429385f6 0xb1e1068288856b) (w 0xb4617f81ab0749 0x70a16ac2090659 0x58c0c343218b06 0x46008849c868f)) (q (w 0x69c1d083b903c9 0x155c1cf43b582b6 0x90c1a643ed8776 0x69c1d243f78416) (w 0xc0c1da8610880f 0x12b425484af076b 0xf6c1ef83d5092e 0x4600884a107c6))) (q (q (w 0xe84204c27b06ed 0x103e169863a8817 0x4d21c8c5990721 0x4840e34411822e) (w 0x10e6169831a8837 0x712246c3ab0961 0x9d41b044938152 0x15c09f449984f6)) (q (w 0x127616984988937 0x1932250c0f505d5 0x28405c44a382b2 0x8a410544a583aa) (w 0x129e169849d08ae 0x702254c0f50275 0x14c2255c1c500e6 0xeac1d384d302da))))) (q (q (q (q (w 0x12be06c8454895b 0xb8a2acc11b0615 0x1c4007457185e6 0x175e0b983688b7f) (w 0x1786269811b0a59 0xb8a2f3c0ef05c9 0x46c0db45ff859e 0x6c00e82f08c0b)) (q (w 0x181e0a581348037 0xd1a30cc5d50415 0xd1e09981b701d6 0x186a018c5d50061) (w 0xa941df461b86da 0x5cc155831b037a 0xdb41b1836100ea 0xc5c11d831a8c3f))) (q (q (w 0x18961e9863e8c43 0x139c272865b09d5 0x17a429c46078c0e 0x18c02286070986) (w 0x119406384848c53 0x14420c462b8a5e 0x11c21146338096 0x181c319c63308f2)) (q (w 0x9404880b50c56 0xa8c10a862900b2 0x99418a824507fa 0x7ec24c820b051a) (w 0x44408a810b06c2 0x794117855b0452 0x4940df8647037a 0x82c1ce81170242)))) (q (q (q (w 0x5cc08881fb0932 0xd8c1b080750452 0x2141c68286804b 0x11cc0688420816b) (w 0x94310421589d2 0x7ec24c82290416 0x6ac151402586c2 0xaac10f43fd840a)) (q (w 0xe8424c861f07fa 0x1192012c361004a 0xff626c84850136 0xd840fd82ff08ad) (w 0xc5411f825c8843 0x9411183610556 0x4341d040258842 0x101410583070baa))) (q (q (w 0xd840fd8499004a 0x36c22a40258bf2 0x139402884728843 0x1ee03d831a88cb) (w 0x156e217815309e1 0x4f409d80330d01 0x17560e284ab0067 0xf041de827f06e9)) (q (w 0x3f4044818c8c0f 0xd8c13b83788c53 0xce05580328c57 0x139a31cc103042d) (w 0x4ea323c4eb0422 0xbc2327c10d020e 0x95c2884651841a 0xc8c1a7425784a6)))))) (q (q (q (q (q (w 0x198e1b683bc8cb7 0xcb2333c2110971 0x48432746698486 0x19d60d381ea8ce7) (w 0xefa185c2cd0615 0xcba1dec3bd0cd2 0x4fa33bc13b0242 0x126a080c01b0202)) (q (w 0x47c00780f381e6 0x154007449b88ee 0x11dc24d813d00ae 0x8941a5825c8937) (w 0x7c09f425d847e 0x62c0c385bf0032 0x1a062cb83c08697 0x986130820504c5))) (q (q (w 0x11ba12fc20904bd 0x11ec2ce838d0346 0x4fc01a812c84c7 0x434083864f025b) (w 0x1a261ad82d68d0f 0x792249c1d50925 0x4141a9468b83a6 0x41c08281ec8d1b)) (q (w 0x1a3e1f183ce83db 0x10dc349c0df08e5 0x1a7e06f84368d3b 0x1a860d381ab0d39) (w 0x1a8e23e8303074a 0xd32352c6a108f9 0x155c35283a1076e 0x1a8e18184770d46)))) (q (q (q (w 0xe82353c3fb086d 0x1202350c3030d42 0xa2416f80eb05d6 0x65404183cf0306) (w 0x14041d6847b086e 0xc8c194848305b2 0xf8c243828d08ee 0x754210419588de)) (q (w 0x654354c3c105bf 0x186623b8618832b 0x58c1abc5cb06ad 0x41417581870902) (w 0x120c16c83ad0c32 0xc0c23b83230652 0xe6c1b586a9090e 0x1a841b68373032a))) (q (q (w 0x11ea0cac3030d46 0x56c3454619870a 0x18640ca84730d53 0x1a841b6839b090e) (w 0x1a941d2419588fa 0xd5a0cac303032a 0xbac237848102d2 0xe9416c81070342)) (q (w 0xdac1818477092a 0x11c41b68487075e 0x6842374357832a 0x121c1ab8387074a) (w 0xd5e2fc830306da 0x12561d081a70d25 0xca4280843708fa 0x156230cc4770776))))) (q (q (q (q (w 0x1204236833b0b96 0x1a34175831d02a2 0xdb416c834d06a6 0x161424183b10c32) (w 0x11f22e5c47108ee 0x106423980e181c2 0xe8230cc15d02b6 0xdcc24a468d834e)) (q (w 0x1404105843708fa 0x11dc30c834f0652 0xd5c0ca85cb0446 0x82a0cac6a30606) (w 0x8742b0435784b6 0xbfc17544958452 0x49c07a86388b97 0x1866002803b05a6))) (q (q (w 0x19b40b981130315 0xfcc10980230042 0xec16984770c32 0x11f404a86a68047) (w 0x129c13483610506 0xb4c23b822f0416 0x19b4089847b041a 0x11bc10980170042)) (q (w 0x11dc011816d0b06 0xfca010c03b05a6 0x9dc318821304d6 0x11dc01d802106d2) (w 0x8cc1f9402185a6 0x11f204ac26b0047 0x195c191848500f6 0x8341038213012a)))) (q (q (q (w 0xb4c010831708f2 0x16002821680f7 0xdc400280fb07e5 0xc5c119826906c2) (w 0x84310807b0416 0x49a002c2d308ee 0x9a43224021827e 0xa641f4407b8412)) (q (w 0x92414284010522 0x994031841904aa 0x12142d086570222 0x1014122823f064e) (w 0x5c03d820b046e 0x167433682170036 0x11fc23a847708f6 0x122423c820d0612))) (q (q (w 0x5e16980050d32 0x4cc319814300c5 0xbc23683450272 0x45c23c80370246) (w 0x88410d80050636 0xb4c00b810301d6 0x1cc1db82b0805f 0x9ac1b083690cae)) (q (w 0x81c109802f07e6 0xb4c0028699002e 0xb4c10e865e800b 0xbfc3364017800a) (w 0x141698477002e 0xeac2454005881e 0xe94244401788e2 0x154a017c28d052a))))))) (q (q (q (q (q (q (w 0xde2d9853507b6 0x18e30183d709d1 0x1ee14a829b088d 0x1ec22882970a65) (w 0x146414e844480f7 0x8860cc81ea812b 0x2542924237829a 0x3ac172407b80f6)) (q (w 0x113c14b8530812b 0x9de01a813a8493 0x62c0c3807102f1 0x9de13b813e8523) (w 0xa662408005090d 0xcbc1d0827b0061 0x42c09f4031874a 0x3d40fa429b8222))) (q (q (w 0xfbc07380e2853b 0x8b4200840307d2 0xffc165802d056e 0x83c1e781350756) (w 0xf7c125824d03e2 0x6a431e402d84a2 0x1604070841881c7 0x19ac0e8817281c3)) (q (w 0xcfc2bf40e780da 0x83e0fe82d883e3 0xae210ac0e10429 0xec42ac422d86e2) (w 0xade14b86588497 0x182a015c1fb0055 0xccc2b942b987a2 0xb619c802c8597)))) (q (q (q (w 0x16602c800300b5 0xae202dc33f0495 0xea4165424b874e 0x8661c182188573) (w 0x1a12165c3df079d 0x31c23442d9870a 0x190c10b43b78a6a 0x4ea1e8c56105a6)) (q (w 0x84429f412d825a 0xec09343d78a2e 0x1222093c317062a 0xbc218bc48105ea) (w 0xb041df42f18c72 0xd3a1c9c39306d6 0x954289430f861e 0x3c409d4255885e))) (q (q (w 0x69c0a681e487d3 0xffe09085d487df 0x7f40fc8201043d 0x87e05681c68403) (w 0x11cc06c862f0831 0x5441f4440181b6 0x10160b681c08807 0x5b4133801f0311)) (q (w 0x181c16a8374803f 0x88c1d242d5877a 0x44409d4223844a 0x3f40a04225874a) (w 0x50607c818a81fb 0x11e21bac0f905e1 0x129e236847f868a 0x35c20081a5086d))))) (q (q (q (q (w 0x11e2200c1d108aa 0x84400045538422 0x1006200847c8003 0xea424380050905) (w 0x3c40c54559874e 0xb3c02d4561833e 0x11e02381368aff 0x6e22c0c36d0741)) (q (w 0x96410541b9875e 0xebc1d684d68b67 0x180e1c5853a8bab 0x1fe042807f0889) (w 0x1fc21d80810975 0x324066842680ff 0x3261ed83ce8103 0x14f626380ef0a79))) (q (q (w 0x182e1d482330a59 0x1034072c0e505c5 0xcc612283308c33 0x1462203c2ff080d) (w 0xd142854631810a 0x18c6318847c8c73 0x190e1c3838d0a45 0x19161a2833f0a1d)) (q (w 0x18202dc31f00b5 0x7a2030c065021e 0x80c32b431f82a6 0x93232bc1fd03f6) (w 0x124a336c2110682 0x46409946938242 0x1a8619983ce8d33 0xfaa351c33f079d)))) (q (q (q (w 0xea435041938326 0x1a8609285a287d7 0xe2c32182d30a39 0x48e091813c8d4b) (w 0x1742312c3330c49 0x6c17845d180aa 0x27e04f83e48037 0x172a1f2c2f70741)) (q (w 0x1aae16986a781ea 0x1114356c14d0c99 0x34c28c46af819a 0xf3a358c47b09ce) (w 0x1abc35846b38af6 0xbaa357c51908f6 0x190c1e746b58222 0xc0c28083a48d6f))) (q (q (w 0x2e235cc1ab0652 0xdb41df46bb80ee 0x44c32d86868d7b 0x1afe1d785228d0f) (w 0xe2c360c343079d 0x1b161a285088d87 0x127a363c17d036d 0x1aca364c6af0d8a)) (q (w 0x149c28c83d50756 0x1342359c6c909a2 0x1b2e29383d50c7e 0x149c1d586c70271) (w 0x1b3602885088d8f 0x1344357849f0d8e 0x27a363c4bb0d96 0x3a40dd809d813a)))))) (q (q (q (q (q (w 0x13e409c80ed02fa 0xeac24f848f0a36 0x1b340e681cf0976 0x1abc24f86cb0d8e) (w 0x18fa04fc4d10a4e 0x1344293851907aa 0x82c24a865e82fb 0x1474012836f0c42)) (q (w 0x147c0be838b0d4a 0x13ec04f81170236 0x1abc24f84bb09a2 0x274074409f8a32) (w 0x27c321863e813b 0x14641ea86c90d66 0x11ec26885270976 0x147c0b18604813f))) (q (q (w 0xb8c166861f0b5e 0x3bc1b683a105e6 0x3a625d838b0686 0x188a0bec0510271) (w 0x7361508501064e 0x40c105837104e5 0xb4c30f41cf81d6 0xb8e36483ce84e7)) (q (w 0xb8a05ec0bd08f5 0x146429283db0af6 0x1a5411685b285c7 0x16ce191852786a2) (w 0x51c0a28521084a 0x11ea0a2c14309f6 0x56c32d404d809a 0x51e17982f50a42)))) (q (q (q (w 0x5140b2804f08f5 0x13e409c8133009a 0x6cc077848f0a36 0xec41d7851f0a46) (w 0x1abc24f809f0796 0x5fa026c4bb09a2 0x127c25d80ef0af6 0x136171804d0d5e)) (q (w 0x514027c1930c31 0x147c247851b0266 0x13a099c0ef0a46 0x51c02681330232) (w 0x12ec247851b01de 0x1ac404f86af093e 0x147c1e5857b0a4a 0x134417183af0762))) (q (q (w 0x13e366849e809b 0x1484099c6130a11 0x45c21c85eb0456 0xb4c1e585190272) (w 0xebc29183b10a3e 0x13c04f849f028b 0x1344026851d08f6 0x161c0e786af05c6)) (q (w 0x148c026851d05a6 0xb8c1d883af0a3e 0x13604f84d109f6 0x4ca074c1a701d1) (w 0x147c08b831b0456 0x18140db8185017a 0x148c16b81690372 0xb741c580ef01d2))))) (q (q (q (q (w 0x2f61da85210976 0x1474074c2ff0d19 0x146435880bd06da 0x1344357849f013e) (w 0xce425d86b7009a 0x14841ef86af093e 0x1ac404f804d076a 0x15c42c040bd8a32)) (q (w 0xb3428e80ef034e 0x147c291861f04e6 0x2f41e483b1075e 0x1341da85210672) (w 0x1abc24f84bb09a2 0x1a62026c6b1013e 0x51c07240bd825e 0x1492072c3550612))) (q (q (w 0x1d40b940c98192 0xed41658520825f 0x12ec1c583430192 0x146404f86af093e) (w 0xdc41df40c98d62 0x1af2099c5970416 0x9cc0a3c6630cd2 0x27c1da804d0392)) (q (w 0x32428e82e30d62 0x127c36282ca8193 0xb8c1da85210d5e 0x59628c86b1013e) (w 0x12ec0b280c90c85 0x64c20680e48193 0x146c07780bd02fe 0x148c28f84bb091e)))) (q (q (q (w 0x3ac0818132817b 0x161c23d804f028a 0x13ec05e851d05a6 0x1ac404f86af093e) (w 0x6bc1e483cb0392 0x148c1d8851f009a 0x13e26880c9075e 0xfc42c082290b2d)) (q (w 0x13c29281a70d7a 0x72406483af0a46 0x134427d86b1009a 0xc8c1a8404d813e) (w 0x27e03f847a809f 0xbc205ec3ab0d1d 0xc0c1d240c985a6 0x4ce12c835681cb))) (q (q (w 0x3fc0a2c2770695 0x5960a8868681ff 0xa420bfc0f10289 0xdec291419381e2) (w 0x6ce0888580835f 0xd4a0dcc0f1027d 0xbba0e7c2f904b6 0xa841d2422b843a)) (q (w 0xd3a13bc1a305fa 0x66435840318062 0xb2e358862f009a 0xb8e1bf83850a9d) (w 0x120a045c11f0115 0xcfc16c42f1824a 0x7bc0f9828a85b3 0x7ce13682b083df))))))))) (q (q (q (q (q (q (q (q (w 0x9b61c683850989 0xbe61d483a70a85 0xc2184c2110ab9 0x14140434b8606) (w 0xe3433843578b82 0x10360a780f286f7 0x1442247c6150a15 0x10b2199c33d0666)) (q (w 0x95e12b842304a2 0x172a211c3a90a59 0xe5c22b442d85a6 0xb4c21680250b4a) (w 0xbfc177402589fe 0x13ee1d484c8893f 0x12fa284c3d30a5d 0x1a3a28dc38d0712))) (q (q (w 0x8041054521868a 0x14422aec303060e 0x10da288c3450672 0x6e22e5c07f0106) (w 0x10440e241b9829e 0x18160cf81888823 0x5dc004812b0955 0x184e03a82b08957)) (q (w 0x185628783ad0a25 0xd3a0e0c1ff0381 0x14020ffc30302ba 0x1ae40ff4619864e) (w 0x19a61f0852f03ff 0xac401d83110255 0xefc0e183c105b6 0x124c16081d50152)))) (q (q (q (w 0xb6e18283528257 0xac401d83110239 0xefc35e83c10be6 0x124c16081d50152) (w 0xe8c18380528077 0x4762808053874a 0x3a182c2330631 0x18da188c1f90466)) (q (w 0x187429643bf852a 0x50429582d70432 0x13fc35c41418a62 0x6560ca84848433) (w 0xd1433744938672 0x179e10885e68be7 0xa420cac14b0329 0x19c61d283f10216))) (q (q (w 0xe920e6c1cd07e1 0x7dc174468785ee 0x10c280468d83fa 0x1a9608880668d33) (w 0x19c02f82410ab9 0xe941d1811106de 0xb0435d803a8abb 0x91411f80608d5f)) (q (w 0xfc415085010c46 0xa4082805e848b 0x24c13e866a8c47 0xd4311427d812e) (w 0xfc0b68267038e 0x62c00a827c806b 0xaca00ac0890cc2 0xa42ed81110816))))) (q (q (q (q (w 0xeac26c427d8346 0xebc28942b38a9a 0x2ee0ed80ba8c47 0x2e2335c5010131) (w 0xc1c105807904fe 0x14040ed83a50746 0x1e405b427f8346 0x3dc00742bb8576)) (q (w 0x4760d1811c8d67 0x62c0bc810b0b01 0x10405b80910312 0x68c33880f7001e) (w 0x42404940418586 0x10403b80870316 0x4261c4863e8083 0x3dc05381a30081))) (q (q (w 0x17942a24041823a 0x5e617d83528217 0xe34161c48f0021 0x19a4031448f8a32) (w 0x14cc27f84bd091e 0x502247c0d301c2 0x14042e680630122 0xaec13e83770746)) (q (w 0x3dc2c9803f006a 0x68c2db803b0152 0x314070845f091e 0xd606984ff0a66) (w 0x2462d38661001d 0xd41bf83dd0585 0x4aa01ac0d30a32 0x12b40b585350076)))) (q (q (q (w 0x14c4216852c8283 0x14d213ec3a70752 0x9f6054827d0d5e 0x14ac13e85990301) (w 0x58c0c280eb01de 0x2a41e480110386 0x17740e34181897a 0x21402880ef07ce)) (q (w 0x960d5802484fb 0x188430580fb0b05 0x18ac0de84390b62 0x9f429582d3004a) (w 0xe9c1d485310a5a 0x2140c0858f03aa 0x6b428c84ff097a 0x142c05483c90796))) (q (q (w 0x34c01a80c508be 0x17f42c940258022 0x14c42968089010e 0x163c1d383a90c0a) (w 0x2a401281410386 0x6b401a80c508be 0x16e41e7402581a6 0x464076809c806b)) (q (w 0x18c1e7409d8322 0x14ba07dc38d01db 0x4661e082190c1e 0x50625e838d0069) (w 0x78c09a809d026d 0x14bc1f0814b017e 0x50408c81c903fe 0x38422f80fb0582)))))) (q (q (q (q (q (w 0x12f41c68085018a 0x13fc27e84910a52 0x3b204ec051068a 0xbdc01840ed868a) (w 0x3b428540fb8346 0xd2076c0d30022 0xd1427f80ed0082 0x94269850b013a)) (q (w 0x31422f80110a32 0x10c13f40ed81a6 0x171c15480a70176 0x68c020852b04ee) (w 0x117c076859b0712 0x142c04e80c501c2 0x134c28c84ff0022 0x2fa04ec0d3004a))) (q (q (w 0xf0c0f140bb8362 0xfc430c860081db 0x46627f818f0b32 0x50c0a585b30a5d) (w 0xb0405d811901da 0x21406280e108be 0xec429684ff097a 0xeac29a83af0a62)) (q (w 0x109a05dc50b00a2 0x52c0a4852f0b66 0xdd2076c4ff0286 0xd7c158411985a6) (w 0x61c2df82330636 0x4d408b80950316 0x25629584ff0abe 0x14bc191815d0a4d)))) (q (q (q (w 0x4642958211012a 0xb040cf80f7014e 0x314070845f0082 0x142c02880bb01da) (w 0xeac29685310a6a 0xf2c1e483b1075e 0x146401284d3013a 0x9606984ff0022)) (q (w 0x256089810705d5 0x17ca04ec4570cbd 0x11ec237847907c6 0x2a42b681c48177) (w 0x11e41a280db08aa 0x3b60d5803081c3 0x156424080ef01c1 0x11c4237848b0176))) (q (q (w 0x108205dc02508da 0x4ac21040e18152 0x6061d684868283 0x5dc03680710125) (w 0x70c0d58029048a 0x11dc319814101c2 0x646012804508da 0x11e41a280e10821)) (q (w 0x386012846d0322 0x198c19385010bf1 0x384238419186da 0x1a3a05dc0250176) (w 0x122c241833f0752 0x2440b6848681c3 0x16dc23d8477070a 0x148423c41b18346))))) (q (q (q (q (w 0x11dc04885c3038b 0x2460d881a30b6e 0x70c0b6824b090d 0x1154241833f0152) (w 0x122c048848901b6 0x70c0b586b28123 0x1154048816f0152 0x14920b7c47701b6)) (q (w 0x7020d7c2e3035e 0xb6424341b182da 0x11ec1f184830362 0x5435083f28363) (w 0x8660d185b70076 0x226044808707e5 0x10140b681250c0a 0x6c410c81408467))) (q (q (w 0x11c4012846d02de 0x122a05dc0250176 0x11ec1c683e30c92 0x5be241833f08de) (w 0x5060b781950281 0x3b20d8c025094d 0x3bc10882e505e6 0xe3423b80050902)) (q (w 0x6ac07240ed88f2 0x866192865281cb 0x11dc122c50101c9 0x213ec0250432) (w 0x93c12d820b04de 0x12041ca82f306a6 0xf2c1d3855908f2 0x12240cb8295038a)))) (q (q (q (w 0xf8c245827d04ff 0xe3423a846b08ee 0x50410c846f08f6 0x52c24281490832) (w 0x9f60a1802508da 0x13c191825b0d01 0x121420c814104fa 0x52c0a1847108ee)) (q (w 0x9423680bb0292 0x15341d48540809f 0x96e32283ce8283 0x71213ec38d0611) (w 0x8cc2438385074e 0x11ec238848b0122 0x246027802508da 0xa41f985db0b45))) (q (q (w 0x7160e0816b01ee 0x71411983230c0d 0x11c42428419032a 0x2440a4814b0286) (w 0x2ec012846d009e 0x2461f183ea809f 0x2ee1c683390d1d 0xa402f86990ab9)) (q (w 0x19b402286330356 0x156422a84870902 0x94405d80db074e 0x244241847708f2) (w 0xa6205dc48b071a 0xa541ca824b05ea 0x7161c683e3032e 0x1841ac85d90629))))))) (q (q (q (q (q (q (w 0x8bc02180450562 0x1024054802d0552 0x77c01782a10a02 0x43408883a1074a) (w 0x122405d816108f2 0xce40488483038a 0x122c23b846d090a 0x94c336402d871a)) (q (w 0x121a017c4190c66 0x18634783a701da 0x11ec1c680e10916 0x12040ae802e8123) (w 0x24423c868f0ab2 0xe34245846d0362 0x9423d846f005a 0x12240cb81e2805b))) (q (q (w 0x11bc0e483e3005a 0x6c4030402d804a 0x11ec237838d0916 0x11b40a5848502de) (w 0x9fc0168143004a 0x5bc24284190432 0xb40a1814b0292 0x11d4237848b071a)) (q (w 0x11ec238847708d6 0x13c012846d07c6 0xbe2ab80b6805b 0x146c28e838b0975) (w 0x11c401282de80c3 0xb6016804f004a 0x170c1d482f1038d 0x11e41a283cf0916)))) (q (q (q (w 0x3dc2db80a907e6 0xf8c06d8455033e 0xb7c016802508da 0x94238804f004a) (w 0x24607c8266809f 0xe241c28481090e 0x14ea05bc47b04c6 0x2ee2e9851d070a)) (q (w 0x13c0168025016d 0x122a016c02508e2 0x121a027c47f017a 0xf3c24183af0322) (w 0x11dc1f184930cf6 0x65c1f18392816f 0x1224358846f052a 0x11b402780b70842))) (q (q (w 0x11b205bc02d004a 0x13e0168025009e 0x6b421084770081 0x41388284817b) (w 0x84414a82510caa 0xf04160842081c3 0xf8c07084850646 0x120423c847508d6)) (q (w 0xebc2418487000a 0x2f4244868f0762 0x1ac4012846d08fe 0x2de02780b7005a) (w 0x1204076c2cd04f9 0x11e424380050c3e 0x1a3c1d883af0906 0xb4358847f08de))))) (q (q (q (q (w 0x526012846d009e 0xebc24181cd090d 0x5240d1868f0762 0xb4027847f08ee) (w 0x78a0a4c02508da 0xbd4242865b0286 0x14240839505e6 0xec41d78483090e)) (q (w 0xf8c23781970d1e 0x8a0aec489052a 0x29c0c482b1010e 0x67c07b868906b2) (w 0x11dc16081270bda 0x12140ec8323000a 0x11ac0d683e301c2 0x14240847908ea))) (q (q (w 0xec41d78483090e 0x524244815d0d1e 0x1ac4012846d08fe 0x13c05b81c9005a) (w 0xd8409783628047 0x29e0ca859c809f 0x167424080fb0909 0x52c05384770b2a)) (q (w 0xe24012846d0286 0x1672053c0230d62 0xd1a05bc595017a 0x46c05b848b0396) (w 0x120424380050906 0xe14053859504c6 0x9423686b10712 0x8c1e483cd005a)))) (q (q (q (w 0x142c1a284128047 0x29e17b809c805b 0x8e012802308f9 0xf3a012c08d079d) (w 0x1b0c24b40b78b8a 0x3861f385ae817b 0x38427982950511 0x139c27280850c8e)) (q (w 0xea41d684f509e2 0x11cc27681f5017a 0x125c27580ef0716 0x12cc36184ea817b) (w 0x14040d5805281c3 0x13cc076858709c6 0x13943238289052a 0x13ac1c5834309d2))) (q (q (w 0x139c2598473010a 0x3bc1c5818480a7 0xda2097c08501f7 0x994097816301da) (w 0x139404286470516 0x13d41d384f109ce 0x13a405e80e100a6 0xe2c24b834308e6)) (q (w 0x14e01184b309d6 0x21414482c90cd9 0x139423284e70c8e 0x12cc275838b08e6) (w 0x8c24b805309d2 0x934106863a80a7 0x13bc128849708ca 0x13a42718053014e)))))) (q (q (q (q (q (w 0x125c19f802309ca 0x1a8c24b40bd8046 0x3b60d583e481c3 0x31c22d858b0779) (w 0x3b4107836d0766 0x83c1b680e10762 0x11cc274808d017a 0x23601184ed00a6)) (q (w 0x4ac05ec0c708b5 0xec4095c4cb01db 0x13a404685ad01c2 0x23601184ed08e6) (w 0x23427a83a90049 0x8c24b84ed067e 0x23617f809c804b 0x276011805309c6))) (q (q (w 0x274169867d09e1 0x1714259802500a6 0x7fc10a412f8046 0xf042c580bc8293) (w 0xa842808597064e 0xebc1d384f505a2 0x27416984f1025e 0x14c23984e309d2)) (q (w 0x2da04ec023004a 0xebc09540b78b5a 0x97408a86a4825f 0x3ac175801b024e) (w 0x2fc10a81b5030a 0x139c042849708ca 0x13c416981ad08e6 0x12cc23985ad025e)))) (q (q (q (w 0x13a409584e9016e 0x4140e7401b88e6 0xbec1e840bf8206 0x2fe1698215017e) (w 0x944126820d081d 0x45607586508207 0x13c405f810309dd 0x2dc00d84f5074e)) (q (w 0x13942e28465013a 0x14c011849709d2 0x524277401b804a 0x6c03185b907be) (w 0x6e01184e309d2 0x125c1a183830d09 0x1b0427540258046 0x186c27a4053892e))) (q (q (w 0x14c1d883a90996 0x9427884e70712 0x7d427684eb0036 0xd0c30b40258046) (w 0x132c07684f4813b 0x2741d883a9016f 0x9427984e908e6 0x8c275849709da)) (q (w 0xe0c3608496804b 0x1644092861c813b 0x132c0cf80f70b6e 0x13c4275809d075e) (w 0x8c012801b05ae 0x16dc11c8590813b 0x13d41d584cb003e 0xe241e781cd003f))))) (q (q (q (q (w 0x139c0d1834309c6 0x2fe00d8023092e 0x25a076c07d0b91 0xbcc01c8585044e) (w 0x19741c7820b09de 0x9941b0836b06e2 0x138c2c380ed050a 0x1394275821106fa)) (q (w 0x18dc2754039852a 0xb9c0c5409789ca 0xe4166809700fa 0x13ac108837d0686) (w 0x67c00f829509ca 0x13cc1be84e900a6 0x13ac012809d017e 0x139c01184970036))) (q (q (w 0x10405e401f8046 0x7ca012c4e3035a 0x82415e8231015a 0xec00a811d0b22) (w 0x11cc01284cb0b6e 0x16e40d1806309c6 0x8c274801f0036 0xa840158360802b)) (q (w 0x18c00a83f106da 0x13bc00d85b90346 0x8c274801f07be 0x161c08e401583ea) (w 0x540d181cd05ae 0x16e4011806309c6 0x127a00ac01b003e 0x171c13b821701f2)))) (q (q (q (w 0x7e00d80150346 0x542e3820f06e9 0x24426540258036 0x6c01280e10762) (w 0xdfc27685b9002a 0x8c00f84f309ce 0xd2012c01b033e 0x8c00f85ab0b8a)) (q (w 0xebc1d380b68057 0x13a400f84f10056 0xdd200fc02308e6 0x7c169801b0b8e) (w 0x6c0cf8025002a 0x6e0528590802b 0x7e1c38383097d 0x7e00f86030989))) (q (q (w 0x7c011c25b0021 0x4d408b85de804b 0x136c1d885428057 0x74c0f340358baa) (w 0x5401280350073 0x148c1d6851e8077 0x14e04281848083 0x13640b4804d090a)) (q (w 0xe41ef84c301de 0x7c1da85490a72 0x14c244409187be 0x16f426e8169009a) (w 0x18cc09b409787b6 0x276345814302be 0x152c29e854f012e 0x191400a83db0122)))))))) (q (q (q (q (q (q (q (w 0x24601d801f0022 0x3bc01683490afd 0xb61da852f097a 0x134a04bc6310309) (w 0x25a016c02d0072 0xe625e80ef02d2 0x152c01c809d09a5 0x14c429580ef005a)) (q (w 0xec048852d097a 0x7c0088645002a 0x191401a83ce805b 0x6940164039803e) (w 0x31c241402d802a 0x102c2bb403b88c6 0x3bc2ff803a8123 0x84425d40978c8a))) (q (q (w 0x12e426082cf05c2 0x120204bc645012e 0x7c04b8461018e 0x2761d68546812f) (w 0x179c29140b7874e 0x25c262853b0a26 0x1914071809105e6 0x9204bc01f0022)) (q (w 0xcd2012c02d016e 0x148c24382950422 0x13142a7853b0a26 0x5401c8097004a) (w 0x121a01cc02d0022 0x3bc0c18523010a 0x63c01284c50a76 0x9600f80110072)))) (q (q (q (w 0x9429686850a61 0x9600f80110c8a 0x3bc16785710121 0x14fc2a885470073) (w 0x7c32283d50992 0x14aa048c0370352 0x14b425e85310072 0x9401b81a90122)) (q (w 0x191400a801f005a 0xd4011401f8022 0x94136804c804b 0x9b41c384ba805b) (w 0x7a40a1802a8073 0x31c0e884628057 0x143c24180510056 0x74434b402b8c8a))) (q (q (w 0xac01c86848123 0x443228015005a 0x131432180248057 0x31c24340258056) (w 0xac012809108ce 0x1a142964025802a 0x12f41c380110c8a 0x1512012c0250a62)) (q (w 0xae2a38541076a 0x5a432083fd0375 0xed426184d90236 0x3ac316402d8352) (w 0x1340428039830a 0x131c26e854b02d2 0xf0c008802d0b6a 0xf6c1ea802b078a))))) (q (q (q (q (w 0x83c00f802507be 0x29c2a6402d802a 0xf541ef8507006e 0x15241da854e812f) (w 0xf7c1ed8097005a 0x9400f820f002a 0x11f404d81ba805b 0xf0c0d4864108be)) (q (w 0xe204dc1690236 0xf1404d854b0c62 0x14ba01cc53102d2 0x14d401b83d3014e) (w 0x12f426980390137 0x5401684ff0a5a 0x9400f820f0022 0xe60d2868a805b))) (q (q (w 0xb4012869b012d 0x25e00a820f003e 0x1aa2046c4ff0119 0x83c046854b034a) (w 0xb404b84ff0136 0x54107801f004a 0x961b6804e803f 0xb6322857d079d)) (q (w 0x23626783b10a1d 0x7c0fa80250059 0x694320402d8022 0x26e0638462812f) (w 0x13742388085077d 0xec1d884b109aa 0x13404b808d0afa 0x7c0fa8025005a)))) (q (q (q (w 0x5f42da402d802a 0x3bc2a285150bca 0xb42e783db0b7a 0x4432281f5004a) (w 0x15ec12d4025803e 0xee0d2858c805b 0x2360d482ff0b01 0x7c0088015005a)) (q (w 0x414175402d804a 0x6940f58111014f 0x120c1d88470816f 0x31c0688416817f) (w 0x128c071c0bf01c3 0xb600a802d012e 0xb401d808d0a95 0x9600f8015004a))) (q (q (w 0x10ac28f804b0cd9 0x92016c50f0a6e 0x52012c0150d36 0x540d2808d8b1a) (w 0x3b61d584d6812f 0x8c1d883a90b15 0x1840ac8257005a 0x10ca016c01103c2)) (q (w 0x34420f842b00b6 0x19141e78141017e 0x34420e405b8022 0x16c081c595071a) (w 0xb425180b7059a 0x6a40f38569009a 0xb600a8025012e 0x16e1d883a909bd)))))) (q (q (q (q (q (w 0x6a40f3802d03b9 0x1532016c025002a 0x26205bc3df07aa 0x4761bc828304f6) (w 0x4ae04c85550125 0xf41058213001d 0x39c1b282ab048e 0x1dc05780b30162)) (q (w 0x7d4177812b00f2 0x16408e81e7009e 0x43c088810504c2 0x195c094832b02b2) (w 0x540d280150c9a 0x2c61db848a815f 0x2bc25180e30045 0xb400f80150af6))) (q (q (w 0x8e0128097016e 0x9626c811b0a81 0xb620f81f10855 0x5640f380e10801) (w 0x2463268091034a 0xf3a011c0150046 0xea42454097816e 0xe0412d40af8906)) (q (w 0x4442c085330a96 0x134c32683b1034a 0xe3428c40b38a5a 0x2cc29a862501c7) (w 0x54269803b0a5e 0x12f4296801f0022 0x38c2b9401f8046 0x5434d85350752)))) (q (q (q (w 0x191400a803b0a5e 0x8c25e852d0022 0x66c2c6401f803e 0xee0cd81ea8047) (w 0x2ce07084af0831 0x120a070c4a30029 0x7c423840e381a2 0x18cc01680e301a2)) (q (w 0x66c00881eb0286 0xb60708015003e 0x66c31e84a30165 0xb600a801f005a) (w 0x66c0f381c9068d 0xec0a1811b0762 0x54322852d09a6 0xee0168011003e))) (q (q (w 0x128c061c0c3084d 0x18f4071c45f08fa 0xb401d80150336 0xebc243401f803e) (w 0x190407080b2805b 0x5432080e3002a 0x10cc068848a8077 0x25e1d5809681c3)) (q (w 0x38e20f80d108e1 0x3840718103012d 0x44288804d0946 0x38601d808d002a) (w 0xf4c288866f0099 0x134c1d584bd0a5e 0x23401d80e10a6a 0xeac2a8403b8022))))) (q (q (q (q (w 0xe9c26d404d875e 0x117a026c04d09be 0x30e23e808d8186 0xee00a81a50075) (w 0x18f420080910119 0x54251803b034a 0xee00a81a503ce 0x11ec2e1864b0901)) (q (w 0x25a046c0b70a22 0x109421984290712 0x144404680d1083e 0x14ac1e98108811b) (w 0x134c29785190a6a 0x61c1488119011a 0x7ac0ad81050a22 0x128c07b819b03ae))) (q (q (w 0x24605980c2811b 0x44251801f011a 0x66c0f380150076 0xf2046c0150076) (w 0x2b409283050662 0x74c0118201001e 0x3dc0cd85b70622 0x128c02c808d03ce)) (q (w 0x5400f803b0336 0x34c066843e802b 0x8e069869e803f 0xee06680c70869) (w 0xec21b80d708a9 0xf619182928077 0x19d202cc1810905 0x37421b408d82b2)))) (q (q (q (w 0x33420a409781a2 0x18bc04bc0970832 0x2b609880150332 0xa8a059c05b01d9) (w 0x16041f88499060e 0x37619181268187 0x27617c809d0aa1 0x16e02d80b30a8d)) (q (w 0x2ce26f811b0a8d 0x3860ad82fb065d 0x1ad2071c6bf09a1 0x5ec2e540e781f2) (w 0xe241a085e681db 0x61c4800081f3 0xa8a081c20704bd 0x564110410986e6))) (q (q (w 0x4662a98480821f 0x47626a8211099d 0x49621783af083d 0x49e22783af0879) (w 0x4a622583b10879 0x11a2095c1fb06c1 0x13e2097c48b0182 0x3c42d4413583de)) (q (w 0x5060b5800e826f 0x52629583410a15 0x117a0a5c2950cb9 0xcf4286415d8182) (w 0xb6016847082c3 0x5be26983af0a61 0x5ee26983b10a59 0x48a07fc14d01fd))))))) (q (q (q (q (q (w 0x7c34e412380aa 0x60608f821e82fb 0x31c22d80a10035 0x5040e1401b88e6) (w 0x60e31184ce8283 0x11ca0c4c0770125 0xeb427840bd817a 0x34c22a419189da)) (q (w 0x11e205ec0bd01b6 0x120206dc4e501a6 0x5020cac4eb01a6 0x34c1f9414183aa) (w 0x2f400d80a1032f 0x65e0cb85908037 0x113a0b0c1610a6d 0x14da0cdc44b075a))) (q (q (w 0x4720d1c53b075a 0x143a0d8c3d70756 0x5860b0833b0682 0x6a0dac3ab0a2d) (w 0x4fa00dc0bd014a 0x3b404f40a5821a 0x7ec00685d6813f 0xcdc2a040ed83fa)) (q (w 0x20423e41bb8666 0x142a040c097088e 0x34c276409781b6 0x71624180db8a5a) (w 0x116c21f80c108e5 0x72e0658434838f 0x143a0e6c15b0ce9 0x19d20ddc3330376)))) (q (q (q (w 0x72a0e7c1a70bf6 0x8f41a641cb818a 0x117c062847c83b3 0x14b2062c0bd09d2) (w 0x1a520eec50b067a 0x1540cb41df8646 0xf7c1f184ee83c3 0x142c1ed851483c7)) (q (w 0x42c1ed852c83df 0x7c60d680110236 0x7d20f9c31f0101 0x35422a40e981d2) (w 0x3560e381cb086e 0x145a0e3c08b0641 0x127a0e5c50b07aa 0x28400741ff81ea))) (q (q (w 0x14d2045c08b038e 0x122205bc0b70a12 0x11ba0e3c53301a6 0x552100c4bd01a6) (w 0x6ca109c1d3034a 0x193c0c541b3821a 0x6407e418b81e2 0x4ae0fe812a81fb)) (q (w 0x1fe03f809f08dd 0xf1431b409f850e 0x954024866c8433 0x148c2a485130a76) (w 0x932024c487085e 0x3fc05d421f841a 0x14c405680110a06 0x190c26284f1033a))))) (q (q (q (q (w 0x4340c940ad835e 0x3fe06984868177 0x2b20c9c015089d 0x3e2056c53101fe) (w 0x155c04c40f985e6 0x13c4067848681ff 0x4dc0a7814d085e 0x5140a78048819f)) (q (w 0x3c4327840306ea 0x83c281818b01fa 0x39c02440fd819e 0x33c1078151029e) (w 0x92410886588093 0x40407b853b089e 0x2b4281816b001e 0x2b62438513023e))) (q (q (w 0x2ac04381410075 0x4fc0c6801907f2 0x2b407885310a06 0x83c08f85230092) (w 0x27200cc0cf01fa 0x13c200cc019019e 0x31c06984670d22 0x6402684870a62)) (q (w 0xa2a00cc0190176 0xd32024c185022a 0x88c15140ab8606 0x4341b98015074a) (w 0xc0c1a783ed02a2 0x138c03185b9015b 0xa8a05dc4e903c6 0x2ec05540cf802a)))) (q (q (q (w 0x2ee2dc84e903c6 0xf8429780ab0b71 0x2b2055c0bb07c6 0xf8c1f0852f09fe) (w 0x18c2dc80bb0156 0x2b627f82448157 0x2b422380cb08f9 0x13a41f0852f0652)) (q (w 0x2b62dc80630156 0x10fc056808f02f9 0xf8c19484e3048a 0x18c05580ad03c6) (w 0xbdc34640638b72 0xc8c2b386808157 0x2ee0a8865a815b 0x12a2073c1a102fd))) (w 0x9c03340fd82a2 0x2780ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943730260033700543557558457627852834),(2,133606435250206),(8,1425454),(9,139104933011672),(10,1425561),(11,138550948356126),(12,1089971726882660466),(13,864793943195304033),(15,105563317608479),(16,6862981522973755818122),(17,10201342017),(18,8855491099955487432747),(19,7674638264415126954119),(21,8633945489401927565418),(22,133053390217246),(23,65591937326901093029019788),(24,76171514199765411928932528),(25,7158178970498392998043),(26,133056611958907),(27,16913465473),(28,1139516821147615385),(29,10470228065),(30,1139543212648358081),(32,133056611442774),(35,4058499894839288782865),(36,571996606812477373198469840918),(38,138554706968699),(39,1099011914909302966),(41,4353823444802960932895),(44,133056611442718),(45,138554170097787),(48,15436529783),(49,1572993),(53,103366643826845),(55,100065961238662),(61,16644243545),(63,12215058455),(64,1245328),(68,824242854582894622),(69,73449401725068867697614982),(70,16711688337),(72,1278096),(74,15503999161),(75,1572942),(77,1053928081825996831),(78,138554707361915),(79,6715299454850729435218),(82,101716570980494),(83,127558852821169),(85,136905372786883),(86,1139543212648104124),(87,138554169581598),(88,16912711804),(89,9298212957725321977899),(90,396364601467789343),(91,16913399937),(93,1139543212648366255),(94,12886179937),(95,128655343706142),(97,9335174031210079256728),(98,1573020),(100,1094503917570801798),(103,119311240331438),(106,12886179992),(109,128655746220063),(110,9335137998015013798062),(112,1135039612953878721),(113,133053390217302),(114,136905372663961),(115,1121502972125511855),(116,1121530463339176129),(118,133603750527158),(121,96768768483463),(123,12282175623),(124,8596646656944328073263),(125,463901001544753174),(126,132506654728362),(127,66800863146530565543592072),(129,14295900304),(132,9335174032308987035800),(133,9150639005139001606187),(135,12953510033),(140,126449676247070),(142,1035930174715650106),(145,1058442681200550027),(146,1089973374069727248),(147,1089973374606598168),(148,1053944577587634200),(149,16376553667),(150,1053944579198673062),(151,138548935098393),(153,1085484072456175761),(154,7919394838),(163,9335174031211019190460),(164,15435948128),(165,4464634545523806445655),(170,1085473625686343855),(174,85768349671449),(176,15705358447),(178,1139543209359646895),(179,1581244),(183,133053390217312),(188,132506654998704),(189,128655343706208),(190,12886147169),(192,102816284008587),(193,133053390217294),(196,6789108968389319221384),(200,1089999765570019392),(201,133052584837144),(202,126456722931809),(203,864771402066083937),(205,1089999762885664792),(209,1089999768120156262),(216,9298194943326745714759),(217,139104933011633),(218,138546720129083),(220,100617059180686),(221,16108044399),(224,1053945679448522926),(226,15705047146),(227,16643981377),(229,16912490574),(230,16712081601),(231,16711876801),(236,1085497268139434189),(238,15704383584),(239,1139543212648112304),(240,58034896359533268515733601),(246,12953551015),(247,16644055118),(248,9150638998538911440939),(249,106115489980568),(250,15705358563),(255,136904701427887),(256,12214345782),(263,16242262243),(265,9335137974922652278937),(266,1573008),(267,13423403142),(268,4759723890163034218518),(271,896276804355612686),(274,9187451427393683931302),(277,1044962121707233446),(278,139104530301141),(282,128656552321162),(283,12953510063),(290,1121528812058198169),(293,68727597850734),(313,9335174031210683621558),(320,15435948062),(327,9335137998014409965762),(329,132506990731457),(333,15637799054),(334,128658095595687),(340,121509458231453),(342,132504104665233),(343,9298240006267967611082),(345,1135039059975954544),(346,1094477525197996179),(347,4353868498392762802201),(348,68727396507755),(355,896281202939060246),(357,12483436630),(362,9335169527061636006076),(363,16242229475),(365,132505111437488),(389,8375371309099063795754),(391,8892389116999019921579),(395,1117019159009239070),(399,106115489980561),(407,1135039612953886896),(410,396364600662482975),(421,9298280541961001042096),(427,16308363294),(430,124804368777350),(445,391843957598208031),(456,5030513005691547555113410560327776),(474,139104932995265),(478,1139544862251368636),(491,1135033558256771143),(498,1121530463808970936),(500,100617126535338),(503,136902151209135),(504,1139547611231617208),(505,80273610948638),(506,1035908187906162790),(507,72846340916443688849703106),(509,436896997308817433),(511,8670843516337842946223),(515,136904701575361),(518,11745239175),(525,1058448728716075162),(529,128651250065504),(555,1044962122311344322),(582,837769594638655542),(586,1094503917571219657),(589,6899875013318856024094),(590,1094503917571219669),(592,127558852821167),(593,12953264273),(594,9335043396029929128083),(595,11677851678),(597,73148646009691107638010030),(603,819735405792378934),(637,1135007169910759478),(640,1121515617918664857),(677,16644964481),(683,121510599205058),(685,8929021365024385925136),(687,1117019159009239136),(688,100617059246230),(689,12282380438),(690,576527830432489575),(693,4058747597217511890986),(695,1058439924568932382),(696,8596714223584733315110),(698,16644882551),(700,136351656632407),(702,136354878374007),(704,1139547611231748280),(705,8965991420966902775942),(707,139103993348301),(708,1139547611231568050),(713,80273610948704),(714,12214788126),(719,136351656632350),(720,16107036702),(722,136903694680231),(724,1058448728581857446),(727,1139547611231699122),(730,16644055070),(733,132506654916783),(734,136351656714294),(736,15704383518),(743,136354877939814),(744,842269899086766219),(751,1089974476467519658),(752,1053944573828915243),(753,4501523500931586908202),(756,4058747597217444741134),(757,1139543212648317098),(759,4353683833214512390169),(760,4353949547791953354774),(762,977397681063780546),(763,70424282919606135317520431),(764,16712106200),(768,1139547611231781084),(772,1094498968359362743),(774,127007620407462),(776,132506990739649),(777,990902980709662867),(778,133056611442766),(783,9335174031210683580598),(787,4353827965996116664351),(788,824256600088977543),(789,1135043461848514738),(791,12953518225),(794,128108608635078),(795,4353895520541424082966),(796,7449870383),(802,15704383535),(806,12953452697),(807,12416573610),(813,1139543212648366256),(815,136904701657304),(817,1139547611231781052),(818,1121529913650503896),(819,819711762869313590),(821,75263159416392232671019144),(822,463918595744325646),(825,129205167136943),(826,16711688368),(827,76171219011303095710113958),(828,1139540462862344379),(831,576527830432489551),(833,950324398467506246),(835,1121528813870317752),(838,15571148995),(841,1139539910891790493),(851,136904701657263),(853,1121529913650503855),(854,12953444505),(856,1572950),(862,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x69422280d70a31 0x7a40f581d108ba 0x40635882cb02b2 0x109428c80d108f5) (w 0x17401741018202 0x10c12c8068805f 0x17600e82168087 0xfc2034c21d014a)) (q (w 0xfbc16a40a58a02 0xbb410d805c822b 0xbec07a8179027e 0x4de1a1856a823f) (w 0x16ec09f860d00b9 0x7c274405d853a 0x12141ef847c803f 0x11f4065801e8283))) (q (q (w 0x32e0be801f888e 0x33a0a2c0810c5e 0x5341f4416b8412 0x5fc00a814482ff) (w 0x5160cc81e7037a 0x5140c3810503d5 0xa941b041058332 0x5fe1be8564828b)) (q (w 0x61626a83ab0a7d 0x8dc00a810f0101 0x7c41ed84d2821f 0xed40e5410b8216) (w 0xf54245418783de 0x109c1ed84308317 0xd740fd8608831b 0x5b42b14199801e)))) (q (q (q (w 0x6be066819a833b 0x78e298801500b2 0x84412283fb0335 0xd4c1a781a3047e) (w 0x13140a886a70606 0x185400c80410a62 0x18da0cdc503041e 0x131414a81a3010a)) (q (w 0x64020811f00b2 0x153c10783c90c2a 0x78c29881510336 0x1040e981148083) (w 0x6ba020c035013a 0x14c402c8041002a 0x10406981908083 0x312020c0590a62))) (q (q (w 0x27408ac1d503a6 0xb0404d4191806a 0xd404e86790337 0x1041d6852d00b2) (w 0x5dc0df86128347 0x70c054809a835f 0xaf411d85df035e 0x64401a809d065a)) (q (w 0x16402083ad0a5a 0x70410981f28137 0x6fe04e8191006a 0x5dc0d780090469) (w 0xca40df819b0bbe 0xd404e81a30136 0x1041d6852d0322 0xeb402c80db00b2))))) (q (q (q (q (w 0x41406d409b8082 0x1041d680350136 0xec4276403580b2 0x9a41b240418996) (w 0xec4269405986e2 0x10602080db01a6 0x26e20f83b10855 0x27622c83b108c5)) (q (w 0x26c00a81d7063d 0x31c0688129013a 0x5ec05f8041019a 0x754035404180b6) (w 0x3140ac81e880d7 0x1ac06281d30122 0x304057406b8082 0x24623181a50896))) (q (q (w 0x7440d2812f08a5 0x26c1d480908137 0x24602081d100d6 0x56421580d90a59) (w 0x36429a409b88c6 0xea423481590866 0x74404881eb0136 0x702048c04100d6)) (q (w 0x10404881e9029a 0x26e06985348123 0x24403584f5015e 0x1ac06d80ae813b) (w 0x1ae048809d0752 0x36c1d4809b09e9 0x26e1b683608123 0x115a04ec18700c5)))) (q (q (q (w 0xd0c2f440c18d1a 0x3661c48636818f 0x206dc151023d 0x48409e40018682) (w 0x47e1ec817e820b 0x14d2097c4fb0981 0xdb4074413d8846 0x74c0b341598b5e)) (q (w 0x12e025813882ef 0x5ee29a83ab09a5 0x57601d815d088d 0x22a0bfc1db0171) (w 0x19d40be408b83aa 0x61c33a801e830f 0x61e0c5847c803f 0x14bc299855f0721))) (q (q (w 0x13ca0c5c57d0a96 0x2142404191838e 0x189c016419b897e 0x33a0d1c28d0792) (w 0x696102820903fe 0x6be28080cd024d 0x14ec016816f034a 0x140c0d1820d0422)) (q (w 0xa8c00c80148347 0x49a00cc2050412 0x64280816f01be 0x68c262810f09e2) (w 0x6ba00cc50301c6 0x641d78471099a 0x34409240df82de 0xb5c0d28217081a)))))) (q (q (q (q (q (w 0x8141048587019e 0xebc238816f01be 0x60c02680350032 0xc00e80208033) (w 0x41c08682ef042e 0x161c16b82ff074a 0x81411783270632 0xe00c804d006a)) (q (w 0x7626683af0a05 0xe940d581a70195 0x17e41b9820b060e 0x740018019009a) (w 0x6624684c88007 0x7613c855707ed 0xdbc162824303b1 0xc00e839f0552))) (q (q (w 0xb342fb401d8606 0x114c1d5843c8043 0xb4c1708184809b 0x16c1e483cb059a) (w 0x38e0da84ce81bf 0x43628383ab0999 0x107c04680d30995 0x49600b817b01a2)) (q (w 0x10206fc0df055d 0x4941b6814505a6 0x476080811d0006 0xadc21e81ab0149) (w 0x47415e84d308e2 0x49426681010792 0x6cc00f40a58006 0xdb409580130a02)))) (q (q (q (w 0x13200fc003057a 0x5c08ec3c9056e 0x132092c1b102f6 0x7c0bd8017019a) (w 0x434180801c824f 0xe9417980df003e 0x40433281b10356 0xc00f82a700b6)) (q (w 0xafc058401d824e 0x434093801d0a02 0x7605283ab003e 0x1f404285610031) (w 0xa2400a80170202 0x40415b804d051a 0x6c400b83c902f6 0x33c35580198202))) (q (q (w 0x16c14f82a10006 0xa8c24e8124803f 0x7e001805b003e 0xc02d84950031) (w 0x40200cc101003e 0x7e0bd8017023a 0x7c052c6650361 0xc02d80190202)) (q (w 0x640528100803f 0x93202dc00300b6 0xacc14d8251008a 0xf2c0d580e5074a) (w 0x7c00a805b0032 0xac200cc17b01c6 0x32a00fc17300e6 0x162400f8045821e))))) (q (q (q (q (w 0xa8c0618275061a 0xc9c2808229073a 0x4ac00e85f90c02 0x16e001801906da) (w 0x187c186801f0b11 0x16c2c086010342 0x7e0018019003a 0x68400f8265013d)) (q (w 0xc9c280805b0b02 0x40409586010792 0xdb400e85f9051a 0xe02080030032) (w 0xa1405a86670335 0x661428119050e 0xb40018005062d 0xa540804005817e))) (q (q (w 0x1405d8484803b 0x1600b80bf05e6 0xf241e1801d071d 0x141b580030912) (w 0x6240388365000b 0xd8200ec02d04d6 0xac432780050626 0xfcc13580a3003a)) (q (w 0x2fc016812301e6 0x31400b82c10052 0x1623e814f0196 0xc7c35681d70075) (w 0x1600b847d000a 0x760e981d501a9 0x121c24d80330569 0x122c05783a70ade)))) (q (q (q (w 0x6b40a784770262 0x11dc08a83fe803f 0x7e002801f029e 0xd403581710935) (w 0x16002814f003e 0x7600e831f0195 0x1b40de864f0125 0xb04252401f80e2)) (q (w 0x53c062849b00ee 0x53c00e8039003a 0x121415c8482803b 0xb42b7813a805b) (w 0x41c089859f0cee 0x6b409881ab033e 0x7c20d40338916 0x41402b849b0036))) (q (q (w 0x6e0a786ad0052 0x36424081790059 0x11ec2ca828d005e 0x62404c807d0112) (w 0xa424584770066 0x31403b80a10012 0x1222004c4790d5a 0x14042408485023e)) (q (w 0xa6c12080f5065e 0x264033805f027e 0x11dc24d80770012 0xcc00d80c50052) (w 0x1400e86ad08fa 0x241f94005829e 0x11dc1ff805700aa 0x41c07f80b88013))))))) (q (q (q (q (q (q (w 0x126c09f80a100ee 0x53c014806708ee 0x7406280050012 0xea002c14f0d5a) (w 0x2623e80cb03a2 0x2600481e90195 0x1400481530195 0x54402e8352800b)) (q (w 0x58400882fb0942 0x75c0b340098c8a 0x2600481ba8037 0x106a00ec0f906a5) (w 0xf54015401f8b06 0x64a015c06307b6 0xb62988487019a 0x1932017c1df0159))) (q (q (w 0x34422784f10ab6 0xb601680cd01a6 0x36c07e82fb061d 0xb601685308067) (w 0x121a01cc1510065 0x8c223402d805a 0x11441da844c8047 0xf5422983db07be)) (q (w 0x130c1ef84bc80ab 0x15602a844680b7 0xed401283df0bc1 0xaa012c0110216) (w 0x2ca015c52d07be 0x18c01284d307aa 0x96015811b0262 0xda02ec1cd00c5)))) (q (q (q (w 0x176031805d02ee 0x152c0e981470bbd 0x43c012805d016e 0x2da012c11700c6) (w 0x14fa02ec06302ee 0x109a02fc52b07aa 0x402036c43307aa 0x1540314073810a)) (q (w 0x12f41ea84c880ab 0x18a03ec063021e 0x24e05b808982b6 0x51c031810f0955) (w 0x43c2a5814702ea 0x24c044813100c6 0x4041bd85b48113 0x58c08783b50b7a))) (q (q (w 0x22403181e5031e 0x1d4185809a8127 0x198c18e805d02e6 0x43c01583c70786) (w 0x5d202ec0630a96 0x43c049805d02ee 0x17ba02ec063004a 0x1540c3807d078a)) (q (w 0x7940c780370352 0x174044816300c6 0x61c02881ca80bb 0x134c1ed84dc8113) (w 0x72401281b68127 0x24c1e1816300ba 0x17403181d3076a 0x17c03980fa8127))))) (q (q (q (q (w 0x1f40b1806301c2 0x26a039c093030e 0x5d403a836d01d2 0x152c05b81d302e6) (w 0x1740398063021e 0x1ce2f1802c80bb 0x18a03ac143026d 0x22409c409381c2)) (q (w 0x1f4049805f01de 0x17a2044c025078e 0xf6c2824093878e 0x5dc031409f89fe) (w 0x4cc025818c8143 0x16f4077809f078e 0x16d2025c063021e 0x40433680a580a2))) (q (q (w 0x173c0ad8351049e 0x2241da809d0526 0x742de40ad80c6 0x18c0ad83b5021e) (w 0xd9c03d8682803b 0x12c08183710946 0xf140808211003a 0x18c1da805d004a)) (q (w 0xb740fa8089013a 0xee41858362803b 0x17401283c70786 0x224056831d0056) (w 0x82c0f6860c8057 0xca404f805d00b2 0x742e78179015a 0x18c0ad8089076a)))) (q (q (q (w 0xf1c10f401d8056 0xbec0bc82e9049e 0x83c05280930b9e 0x274012815b003a) (w 0x43c04483b50b7a 0xf7c269401d80c6 0xf7c29c402b89b2 0xe640f3404b8a56)) (q (w 0x29c00e83bd00c6 0x50c01281370096 0x16600e8147041e 0x2262c482a50d79) (w 0x20c04485f10059 0x154050802b0202 0x1640f2818f0352 0x7402e8063078a))) (q (q (w 0x74031810f00b6 0x74087805a80b3 0x564039408980c6 0x17401283c30056) (w 0x1640e981c9003a 0x742a5808900c6 0x72a00ec01d016e 0x17d417740258432)) (q (w 0x3bc02f80ab0d0e 0x18c1da807d01d6 0xf1c023818680b3 0x141a023c063076a) (w 0x18a02ec4ff07aa 0xc0c1d28073834e 0x1b402c80468113 0xe5c018814302be)))))) (q (q (q (q (q (w 0x174044839b04f6 0x1842018c063076a 0x7401883250606 0x1cc1d0403180c6) (w 0x9402f40478062 0xed4018807307ca 0x96080828d00c6 0x11c180813102d5)) (q (w 0x4040418054808f 0x1f401280470a02 0xe8c03183b500ba 0x12a012c03100e6) (w 0x9cc30f85810042 0x16c00e83c7078a 0x1cc03180b7021e 0x14c0a04021804a))) (q (q (w 0xb40b48101078a 0x2dc0bb802b0042 0x18c087802500b6 0x16c02580ef0043) (w 0xae031810f004a 0xe82018c2fd0455 0x101c17f80310212 0xac00a802101d6)) (q (w 0x18c01280b700e6 0xf403140218262 0x842a5801d006e 0x16f403a802e804b) (w 0x942e78063021e 0xdc2a585eb022e 0x372015c01d0042 0x4c4031802b03a6)))) (q (q (q (w 0x8401b854b003a 0xf142b886108057 0x7401b8323078e 0x16f42e780ef0a96) (w 0xb34031810f0042 0x59200ec0250056 0x442a581550142 0x18c1f78063003a)) (q (w 0x7aa010c01d0022 0x440e9854b02ca 0x860318021003a 0x534010867500c5) (w 0x86031801d0022 0x18c00e814d0021 0x96027802c803b 0x2da015c021006d))) (q (q (w 0x1cc1a5402f8042 0xbc015802100ba 0x861e7801d803a 0x302015c1130131) (w 0x114a017c01305fe 0x122018c44b0752 0x58c1e4836104ca 0x4bc08080af010a)) (q (w 0x1ac001816d005e 0x197c1cb80c0805f 0xb1c177402f805e 0x40400a807f020e) (w 0x7fa01bc3a1051a 0xe8401b80f500d2 0xd6c001816d0792 0x143a01bc06b005e))))) (q (q (q (q (w 0xda01ec5170752 0xbc1ad85f905fe 0xa3400c402f80d6 0x40404d82650026) (w 0x19d4048401382da 0x14da00cc0af0222 0xf410883d70752 0xf61e48288806f)) (q (w 0xc40d580190749 0x4f401e828d052e 0xdc057812f010a 0xbc0fa83c90026) (w 0x1ac001816d0202 0x66011843e8027 0x19fa011c08d0101 0x14427b401d803a))) (q (q (w 0xb4c016402f88ee 0xf62c1802c806f 0xb2023c26b0059 0x8b4016404982da) (w 0x13e315802c8097 0xb2028c3570059 0x664016405381da 0x1660ce802c80ab)) (q (w 0xb201ac3550069 0x7c016405b8116 0x176064802c803f 0x82009c0130059) (w 0x33425e402d8712 0x12ca02fc43b08de 0x17c00a86ad0402 0x18e0e8816680bf)))) (q (q (q (w 0x13fa034c0030041 0x1ae003800b032e 0x13ba01dc03b08f9 0x21409a406d81a6) (w 0xaa405180b880e7 0x13e41c6807280eb 0x34c270407388ea 0x13f403984b5021e)) (q (w 0x54409f407388ea 0x4cc1a8407d81ea 0x4e00980208107 0x892044c00d00d5) (w 0x22e33981210b4a 0x1a2009c0610025 0xa3400a80130116 0x334226401380c2))) (q (q (w 0x13ba034c52f090a 0x14bc24280d30d5a 0x2034c069002a 0x57401d400180e6) (w 0x1ce1c280208077 0x10cc22984a309e9 0x122c06880cd01a6 0x15d4010408b8a6a)) (q (w 0x24e1a08020811b 0x168414080330b81 0x23c065808102a6 0x23e06684a7019a) (w 0x782036c06d0909 0x34c238409b80ae 0x34c27a409d8996 0x6ac335409f8916)))))))) (q (q (q (q (q (q (w 0x9c01f81968143 0x26c05e817d00ca 0x106c0bf4027842a 0xa3c043806f00e2) (w 0x80c04c818904f2 0x92c000403f80f2 0xd0414a833508d6 0xac32d40018422)) (q (w 0x404b402b851e 0x19c0dc824f00be 0x27c050819104de 0x10c10180790056) (w 0x5f410a8029017a 0xfc04d400182a2 0x44c0ca800100ae 0x5f4014804305f6))) (q (q (w 0x40410a8151017a 0x1d433b81da80cb 0x41c101820702a2 0xac02b809b007e) (w 0x2f4014804300f2 0x5f4101821502a2 0x40ca402b80ca 0x6080802b00fa)) (q (w 0x8540358133004d 0x4cc16d820a804f 0x10c0008027001a 0x8540be80bd0052) (w 0x18d4346400182a2 0x9e007835d03ee 0x12dc063802f0021 0x4401383f5022e)))) (q (q (q (w 0x43c0354027801e 0x1102013c00f004e 0x164c03580cd0d5a 0x9e013800f07e6) (w 0x14aa00bc063002d 0x2742694029832a 0xbe04786388057 0xfe00883450495)) (q (w 0x1ec14681cf0195 0x11441bf80208087 0x6c00b4057888a 0x15e422a80cb0042) (w 0x33404780450202 0xe4297401781ae 0x52419b80110073 0x18c0bd8021005e))) (q (q (w 0x142c065803b0036 0x11400b81010af2 0x4f40bb80ca8023 0x440ee80210082) (w 0x1140808579002e 0x5e02880208023 0xea00cc0110031 0xfa00dc0190036)) (q (w 0x1124228815f0066 0x43c03f808101b2 0x44222801b08a6 0x92a017c0190086) (w 0x1144017844d066e 0xbe008801b08a6 0xce04080950559 0xdc019801d0899))))) (q (q (q (q (w 0x18c02680d90892 0x10c03f802f0076 0x43c222845106fe 0x110c008801b0032) (w 0x5dc094401b8022 0x4400d80570062 0xcf422140198032 0x4400d844b0032)) (q (w 0x402008c0cb0046 0x1a4c015401980e6 0xd41d383af0116 0x4400a80c50032) (w 0x71419e80968033 0xe4000806c8037 0x4400a8097066e 0x600c801b0032))) (q (q (w 0x340fc80270635 0xd0404b4007800e 0x360008019032a 0x400681490031) (w 0x435680108003 0x52000c011002a 0x20a006c0110d5a 0x4b200cc04b02ae)) (q (w 0x3d40a7840d00ba 0x6e00880150002 0x85200ec2c10775 0x9c09d401b8036) (w 0x4400a814f0246 0x3dc0788087042a 0x8e00880150ac2 0x62013c08500bd)))) (q (q (q (w 0x4400a80010646 0xee418680248033 0x52c01440258002 0x6c03481010322) (w 0x9400e836b0032 0x1dc05c80470562 0x53c091800f0146 0x854206800100a6)) (q (w 0x8c1608011002a 0x741b5818b018a 0x1dc05c82b1004a 0x11c06282c10146) (w 0x53c2068123001e 0x4400a82150032 0x401180530036 0xa41d58092801f))) (q (q (w 0x6c2ba802b012e 0x39a007c00f0116 0x660088015029e 0x1e0fe800b000d) (w 0x1c00780190429 0x2e00980d8800f 0x9c04b80290682 0x6c08080010022)) (q (w 0x400b8007001e 0x3c00380610006 0x10404640078036 0x3e00d800702c2) (w 0x3c001802d0051 0x40400d800702c2 0x1e00080548007 0x18a4003808700b1)))))) (q (q (q (w 0x5400080490302 0x2401040078022 0x10342d4805b0122 0xe3400280f5029e) (w 0x854003810100be 0xc00080c50112 0x13a004c011002a 0xf402d801f03ea)) (q (w 0x8540a7840d0ba2 0x406280a90112 0x2400880150006 0x17c042800a801f) (w 0x85400280070202 0x4400a80030002 0x25c00480290682 0xd001e))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h16 h31 h84 h86 h90 h95 h109 h111 h125 h128 h184
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1731 98),Z3665,(R (R u1 Z18 1) u2 2)⟩,⟨Z519,(R u98 Z2161 98),(R Z3975 u79 79),Z519⟩,⟨Z962,Z2690,Z4092,Z962⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3025 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1829 98),Z3903,(R u65 Z129 65)⟩,⟨Z650,Z2269,(R Z4025 u112 112),Z650⟩,⟨Z1064,Z2767,(R Z4120 u107 107),Z1064⟩,⟨(R u84 Z1429 84),(R (R Z3119 u123 123) u128 128),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨Z282,(R u98 Z1944 98),Z3927,Z282⟩,⟨(R u16 Z778 16),(R u109 Z2365 109),Z4045,(R u16 Z778 16)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2823 63),Z4158,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z2061 u103 103) u112 112),Z3955,(R Z401 u80 80)⟩,⟨(R u16 Z797 16),(R Z2615 u179 179),Z4065,(R u16 Z797 16)⟩,⟨(R Z1232 u86 86),(R (R Z2959 u123 123) u125 125),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z1606,(R u63 Z3273 63),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1739 98),Z3756,(R u65 Z28 65)⟩,⟨Z546,(R (R Z2195 u47 47) u171 171),(R Z3979 u79 79),Z546⟩,⟨(R u84 (R u82 Z999 82) 84),Z2700,(R (R Z4103 u103 103) u107 107),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3035 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u84 Z184 84),(R u98 Z1839 98),Z3912,(R u84 Z184 84)⟩,⟨(R u109 Z654 109),(R u109 Z2307 109),Z4030,(R u109 Z654 109)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2793,(R Z4133 u112 112),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1439,(R u63 Z3126 63),Z1439,Z1439⟩⟩,⟨⟨Z309,(R (R Z1979 u47 47) u167 167),Z3934,Z309⟩,⟨(R u16 Z782 16),Z2452,Z4049,(R u16 Z782 16)⟩,⟨Z1190,Z2874,Z4162,Z1190⟩,⟨Z1500,(R u63 Z3237 63),Z1500,Z1500⟩⟩,⟨⟨(R Z405 u80 80),(R u109 Z2096 109),Z3960,(R Z405 u80 80)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R Z2641 u119 119) u123 123),(R Z4070 u112 112),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1248,(R (R Z2964 u123 123) u125 125),Z1248,Z1248⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3327,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1763,Z3854,(R u1 Z99 1)⟩,⟨Z595,Z2226,(R Z3999 u112 112),Z595⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2736,(R Z4110 u103 103),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1395,(R Z3093 u188 188),Z1395,Z1395⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z1887 109),Z3916,(R u65 Z227 65)⟩,⟨Z714,(R (R u109 Z2327 109) u125 125),Z4034,Z714⟩,⟨Z1129,(R (R Z2805 u86 86) u114 114),(R Z4138 u112 112),Z1129⟩,⟨Z1457,(R u63 Z3139 63),Z1457,Z1457⟩⟩,⟨⟨Z320,Z2019,Z3938,Z320⟩,⟨(R u16 Z786 16),Z2513,(R Z4054 u107 107),(R u16 Z786 16)⟩,⟨(R u84 Z1215 84),(R (R Z2909 u119 119) u128 128),Z4166,(R u84 Z1215 84)⟩,⟨Z1529,(R u63 Z3265 63),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z2122 34),(R Z3965 u79 79),(R u65 Z446 65)⟩,⟨(R u84 Z948 84),(R (R Z2646 u119 119) u123 123),Z4076,(R u84 Z948 84)⟩,⟨Z1280,Z2997,Z1280,Z1280⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3496,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1799,(R Z3897 u79 79),(R u65 Z125 65)⟩,⟨(R Z617 u80 80),Z2231,Z4020,(R Z617 u80 80)⟩,⟨Z1025,(R (R Z2750 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),Z1025⟩,⟨(R u84 Z1425 84),Z3112,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1910 34),Z3922,(R u65 Z237 65)⟩,⟨(R Z720 u80 80),(R u109 Z2361 109),(R Z4038 u103 103),(R Z720 u80 80)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z2815 63),Z4154,(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z1470 u31 31) u157 157),Z3221,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z2053,Z3945,(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 Z792 16),(R (R Z2539 u81 81) u114 114),Z4061,(R u16 Z792 16)⟩,⟨(R u84 Z1225 84),Z2946,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1547 u86 86) u90 90),(R u63 Z3269 63),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨Z498,(R u98 Z2154 98),(R (R Z3969 u79 79) u103 103),Z498⟩,⟨(R u84 Z952 84),Z2679,(R Z4081 u107 107),(R u84 Z952 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3017 u90 90) u114 114),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3635,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1732 98),Z3670,(R u65 Z24 65)⟩,⟨Z522,(R u98 Z2163 98),(R Z3976 u79 79),Z522⟩,⟨Z963,(R u84 Z2691 84),Z4098,Z963⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z3029 63),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1836 98),(R Z3906 u103 103),(R u65 Z130 65)⟩,⟨(R u109 Z651 109),(R (R Z2271 u107 107) u112 112),Z4026,(R u109 Z651 109)⟩,⟨Z1065,Z2781,(R Z4121 u107 107),Z1065⟩,⟨Z1430,(R (R Z3120 u123 123) u128 128),Z1430,Z1430⟩⟩,⟨⟨Z288,(R u98 Z1948 98),(R Z3928 u103 103),Z288⟩,⟨(R u16 Z779 16),Z2375,Z4046,(R u16 Z779 16)⟩,⟨Z1182,(R u63 Z2824 63),Z4159,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3232 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z402,(R (R Z2062 u103 103) u112 112),Z3956,Z402⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2616 u179 179),Z4066,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,(R (R Z2960 u123 123) u125 125),Z1235,Z1235⟩,⟨(R (R Z1628 u31 31) u160 160),(R u63 Z3274 63),(R (R Z1628 u31 31) u160 160),(R (R Z1628 u31 31) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3773,(R u65 Z30 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z2196 u47 47) u171 171),(R Z3980 u79 79),(R (R Z560 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2722 u181 181),(R (R Z4105 u103 103) u112 112),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3036 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),Z1852,Z3913,(R u1 Z207 1)⟩,⟨(R u109 Z663 109),(R u111 (R u109 Z2313 109) 111),Z4031,(R u109 Z663 109)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2801 u86 86) u114 114),(R Z4135 u112 112),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),(R u63 Z3128 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z310,(R (R Z1982 u47 47) u167 167),Z3935,Z310⟩,⟨(R u16 Z783 16),(R (R Z2456 u47 47) u176 176),Z4050,(R u16 Z783 16)⟩,⟨Z1191,Z2897,Z4163,Z1191⟩,⟨Z1504,(R u63 Z3238 63),Z1504,Z1504⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z2109 109),(R Z3961 u79 79),(R u1 Z421 1)⟩,⟨Z917,(R (R Z2642 u119 119) u123 123),Z4073,Z917⟩,⟨Z1273,Z2965,Z1273,Z1273⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3328,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1782,Z3866,(R u1 Z100 1)⟩,⟨(R Z612 u80 80),Z2228,Z4017,(R Z612 u80 80)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2745,(R Z4111 u103 103),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1398,(R Z3094 u188 188),Z1398,Z1398⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z1898 109),Z3917,(R u65 Z231 65)⟩,⟨Z716,Z2329,Z4035,Z716⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z2808 63),(R Z4139 u112 112),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1465,Z3177,Z1465,Z1465⟩⟩,⟨⟨Z321,Z2020,Z3939,Z321⟩,⟨(R u16 Z787 16),Z2525,(R Z4056 u112 112),(R u16 Z787 16)⟩,⟨Z1216,(R (R Z2910 u119 119) u128 128),Z4167,Z1216⟩,⟨Z1530,(R u63 Z3266 63),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z2128 34),(R Z3966 u79 79),(R u65 Z449 65)⟩,⟨(R u84 Z949 84),Z2647,Z4077,(R u84 Z949 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3003,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3525,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1826 98),Z3900,(R u65 Z126 65)⟩,⟨Z621,Z2233,Z4021,Z621⟩,⟨Z1038,(R (R Z2752 u119 119) u125 125),(R Z4116 u107 107),Z1038⟩,⟨Z1426,Z3113,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1937 98),Z3923,(R u65 Z239 65)⟩,⟨(R Z721 u80 80),(R u109 Z2362 109),(R Z4039 u107 107),(R Z721 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2817 63),Z4155,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u157 157),(R (R Z3224 u125 125) u128 128),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2056,Z3946,(R (R Z351 u79 79) u103 103)⟩,⟨(R u16 Z793 16),(R u34 (R u18 Z2551 18) 34),Z4062,(R u16 Z793 16)⟩,⟨(R u84 Z1226 84),Z2947,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1548 u86 86) u90 90),(R u63 Z3270 63),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z2157 98),(R (R Z3970 u79 79) u107 107),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z953 84),(R u84 Z2680 84),(R Z4082 u107 107),(R u84 Z953 84)⟩,⟨Z1341,(R u63 Z3019 63),Z1341,Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3637,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),Z3703,(R u65 Z25 65)⟩,⟨Z531,(R (R Z2191 u47 47) u171 171),(R Z3977 u79 79),Z531⟩,⟨(R u84 (R u82 Z997 82) 84),(R u84 Z2692 84),Z4100,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3030 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z139,(R u98 Z1837 98),(R Z3907 u107 107),Z139⟩,⟨Z652,(R u111 (R u109 Z2303 109) 111),Z4028,Z652⟩,⟨Z1069,Z2782,(R Z4122 u107 107),Z1069⟩,⟨(R u84 Z1437 84),(R (R Z3122 u123 123) u128 128),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨Z300,(R u98 Z1950 98),(R Z3929 u107 107),Z300⟩,⟨(R u16 Z780 16),(R Z2381 u112 112),Z4047,(R u16 Z780 16)⟩,⟨Z1185,(R u63 Z2826 63),Z4160,Z1185⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3233 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u80 80),Z2064,Z3957,(R Z403 u80 80)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2619 u179 179),(R Z4067 u103 103),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1236,(R (R Z2961 u123 123) u125 125),Z1236,Z1236⟩,⟨(R (R Z1654 u95 95) u128 128),Z3317,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1746,Z3774,(R u65 Z32 65)⟩,⟨(R (R Z564 u79 79) u107 107),Z2223,Z3981,(R (R Z564 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2732,(R Z4108 u103 103),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3037 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1877 u45 45),Z3914,(R u1 Z213 1)⟩,⟨(R u109 Z664 109),(R u111 (R u109 Z2315 109) 111),Z4032,(R u109 Z664 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2802 u86 86) u114 114),(R Z4136 u112 112),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1447,(R u63 Z3135 63),Z1447,Z1447⟩⟩,⟨⟨Z314,(R (R Z1983 u47 47) u167 167),Z3936,Z314⟩,⟨(R u16 Z784 16),Z2488,Z4052,(R u16 Z784 16)⟩,⟨(R u84 Z1213 84),(R (R Z2906 u119 119) u128 128),Z4164,(R u84 Z1213 84)⟩,⟨Z1507,(R u63 Z3241 63),Z1507,Z1507⟩⟩,⟨⟨(R u65 Z440 65),(R Z2114 u107 107),(R Z3963 u79 79),(R u65 Z440 65)⟩,⟨Z934,(R Z2643 u119 119),Z4074,Z934⟩,⟨Z1274,Z2992,Z1274,Z1274⟩,⟨(R (R Z1658 u80 80) u128 128),Z3388,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1793 u103 103) u107 107),Z3895,(R u65 Z117 65)⟩,⟨Z615,Z2229,Z4018,Z615⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2747 u119 119) u125 125),(R Z4112 u103 103),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1400,(R Z3096 u188 188),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z232 65),(R Z1901 u103 103),Z3918,(R u65 Z232 65)⟩,⟨(R Z718 u80 80),Z2341,Z4036,(R Z718 u80 80)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z2811 63),(R Z4140 u112 112),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1466,(R Z3203 u190 190),Z1466,Z1466⟩⟩,⟨⟨Z329,Z2021,(R Z3940 u79 79),Z329⟩,⟨(R u16 Z789 16),(R (R Z2537 u81 81) u114 114),Z4059,(R u16 Z789 16)⟩,⟨Z1217,Z2912,Z1217,Z1217⟩,⟨Z1536,(R u63 Z3267 63),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2145 98),(R Z3967 u79 79),(R u65 Z452 65)⟩,⟨(R u84 Z950 84),Z2652,Z4078,(R u84 Z950 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z3015 u90 90) u114 114),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3613,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1827 98),Z3901,(R u65 Z127 65)⟩,⟨Z630,Z2242,(R Z4022 u103 103),Z630⟩,⟨Z1048,Z2753,(R Z4118 u107 107),Z1048⟩,⟨Z1427,Z3117,Z1427,Z1427⟩⟩,⟨⟨Z244,(R u98 Z1942 98),Z3924,Z244⟩,⟨Z735,(R u109 Z2363 109),(R Z4041 u112 112),Z735⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2820 63),Z4156,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1478,(R (R Z3225 u125 125) u128 128),Z1478,Z1478⟩⟩,⟨⟨Z383,(R (R Z2058 u103 103) u112 112),(R Z3950 u107 107),Z383⟩,⟨(R u16 Z795 16),Z2594,Z4063,(R u16 Z795 16)⟩,⟨(R u84 Z1227 84),Z2948,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1551 u86 86) u90 90),(R u63 Z3271 63),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨Z512,(R u98 Z2158 98),(R (R Z3972 u79 79) u112 112),Z512⟩,⟨Z960,Z2681,(R Z4085 u112 112),Z960⟩,⟨Z1356,(R u63 Z3023 63),Z1356,Z1356⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3639,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1736 98),Z3706,(R u65 Z27 65)⟩,⟨Z541,(R (R Z2193 u47 47) u171 171),(R Z3978 u79 79),Z541⟩,⟨(R u84 (R u82 Z998 82) 84),(R u84 Z2693 84),Z4102,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3031 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z172,(R u98 Z1838 98),(R Z3909 u112 112),Z172⟩,⟨(R u109 Z653 109),(R u111 (R u109 Z2304 109) 111),Z4029,(R u109 Z653 109)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2787,(R Z4123 u107 107),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1438 84),(R u63 Z3125 63),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨Z308,Z1955,(R Z3931 u112 112),Z308⟩,⟨(R u16 Z781 16),Z2446,Z4048,(R u16 Z781 16)⟩,⟨Z1186,Z2859,Z4161,Z1186⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3234 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z404 u80 80),(R Z2089 u45 45),Z3958,(R Z404 u80 80)⟩,⟨(R u18 Z896 18),(R Z2620 u179 179),(R Z4068 u107 107),(R u18 Z896 18)⟩,⟨Z1247,(R Z2963 u125 125),Z1247,Z1247⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3318,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1751,Z3823,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z565,Z2224,(R Z3995 u107 107),Z565⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2733,(R Z4109 u103 103),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1394,(R Z3092 u188 188),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z1886 109),Z3915,(R u65 Z226 65)⟩,⟨Z703,(R u111 (R u109 Z2317 109) 111),Z4033,Z703⟩,⟨(R u18 Z1087 18),(R (R Z2804 u86 86) u114 114),(R Z4137 u112 112),(R u18 Z1087 18)⟩,⟨Z1454,(R u63 Z3137 63),Z1454,Z1454⟩⟩,⟨⟨Z317,Z2011,Z3937,Z317⟩,⟨(R u16 Z785 16),Z2499,(R Z4053 u103 103),(R u16 Z785 16)⟩,⟨(R u84 Z1214 84),(R (R Z2907 u119 119) u128 128),Z4165,(R u84 Z1214 84)⟩,⟨Z1509,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1509,Z1509⟩⟩,⟨⟨(R u65 Z443 65),Z2117,(R Z3964 u79 79),(R u65 Z443 65)⟩,⟨Z935,(R (R Z2645 u119 119) u123 123),Z4075,Z935⟩,⟨Z1277,Z2994,Z1277,Z1277⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3488,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1794 u103 103) u107 107),Z3896,(R u65 Z118 65)⟩,⟨(R Z616 u80 80),Z2230,Z4019,(R Z616 u80 80)⟩,⟨Z1023,(R (R Z2748 u119 119) u125 125),(R Z4113 u103 103),Z1023⟩,⟨Z1401,Z3111,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z233 65),Z1905,(R Z3919 u79 79),(R u65 Z233 65)⟩,⟨(R Z719 u80 80),Z2343,Z4037,(R Z719 u80 80)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z2814 63),Z4153,(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1469 u31 31) u157 157),Z3220,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨Z332,Z2031,Z3943,Z332⟩,⟨(R u16 Z790 16),(R (R Z2538 u81 81) u114 114),Z4060,(R u16 Z790 16)⟩,⟨Z1218,(R Z2934 u185 185),Z1218,Z1218⟩,⟨Z1542,(R u63 Z3268 63),Z1542,Z1542⟩⟩,⟨⟨Z486,(R u98 Z2151 98),(R Z3968 u79 79),Z486⟩,⟨(R u84 Z951 84),Z2678,(R Z4080 u103 103),(R u84 Z951 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3016 u90 90) u114 114),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3632,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1828 98),Z3902,(R u65 Z128 65)⟩,⟨Z632,Z2265,(R Z4023 u107 107),Z632⟩,⟨Z1063,Z2755,(R Z4119 u107 107),Z1063⟩,⟨(R u84 Z1428 84),(R (R Z3118 u123 123) u128 128),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z275,(R u98 Z1943 98),Z3925,Z275⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u109 Z2364 109),Z4044,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2821 63),Z4157,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,(R (R Z3226 u125 125) u128 128),Z1490,Z1490⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z2059 u103 103) u112 112),(R Z3952 u112 112),(R Z400 u80 80)⟩,⟨(R u16 Z796 16),Z2613,Z4064,(R u16 Z796 16)⟩,⟨Z1228,Z2958,Z1228,Z1228⟩,⟨(R (R Z1552 u86 86) u90 90),(R u63 Z3272 63),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨Z518,(R u98 Z2160 98),(R Z3973 u79 79),Z518⟩,⟨Z961,(R u84 Z2682 84),(R Z4086 u112 112),Z961⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3024 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3661,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
