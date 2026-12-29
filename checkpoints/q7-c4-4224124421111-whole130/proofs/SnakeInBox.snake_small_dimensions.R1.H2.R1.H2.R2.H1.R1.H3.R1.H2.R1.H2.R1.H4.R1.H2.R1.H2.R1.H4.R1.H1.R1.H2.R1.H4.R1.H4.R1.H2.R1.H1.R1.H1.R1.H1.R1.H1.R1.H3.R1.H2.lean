import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (lf 12416524425) (lf 12175256455500821782538) (lf 66527500755017)) (node (node (lf 9731940489) (lf 113261912113206) (lf 9731940489) (lf 9731940489)) (lf 63225878454323) (lf 132506252353741) (lf 16309313715)) (node (node (lf 88520954929289) (lf 131957099724906) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 118761685926086) (lf 3547567)) (node (lf 6509830161) (lf 516155) (lf 12839352759550854397980) (lf 3342663))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 7315529805) (lf 1117024664621220008)) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (lf 1089971177462849682) (lf 63228026216531) (lf 136355885252788)) (node (lf 1946378259) (lf 106115288703129) (lf 53332287332377) (lf 3260709)) (node (lf 123705863938193) (lf 1679561) (lf 794719) (lf 3211609))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 1941677) (lf 5302214727) (lf 62129722712141)) (node (node (lf 1237015) (lf 123159127523406) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 1089988771796639890) (lf 136905573990584)) (node (lf 120409073868947) (lf 11584834534455803985946) (lf 136903762026649) (lf 3326259)) (node (lf 1368103) (lf 127008023060679) (lf 123709622460577) (lf 3162467))) (node (node (node (lf 918828891648401546) (lf 126454307012636) (lf 918828891648401546) (lf 918828891648401546)) (lf 12953428113) (lf 62128917192781) (lf 16175177961)) (node (node (lf 100615582834823) (lf 126458467762266) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 14564368533) (lf 8658034785)) (node (lf 8117414155484147122316) (lf 11658630518499183001628) (lf 12765570287405265141786) (lf 3277117)) (node (lf 127005338427527) (lf 14564270279) (lf 56631493189671) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 129206509478091) (lf 13282196222757367775272)) (node (node (lf 14027071633) (lf 126456051843126) (lf 14027071633) (lf 14027071633)) (lf 63225878437907) (lf 123709085524113) (lf 2007157)) (node (node (lf 119307280507017) (lf 133057014022256) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023577) (lf 118761685827734) (lf 3522841)) (node (lf 53328528777241) (lf 1581121) (lf 123709890977949) (lf 3490127))) (node (node (node (lf 92919001325703) (lf 123154966773776) (lf 92919001325703) (lf 92919001325703)) (lf 837765199746654346) (lf 15906480331) (lf 1630362445917470762)) (node (node (lf 7748434236364146507923) (lf 113262583201856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639475) (lf 12470404365078758055954) (lf 66528305946681)) (node (lf 50031738724379) (lf 136902151184553) (lf 103972048106303450790821912) (lf 3211559)) (node (lf 123708011454617) (lf 1630279) (lf 6376054863) (lf 3473755))) (node (node (node (lf 13624369291) (lf 128653061865496) (lf 13624369291) (lf 13624369291)) (lf 1360121175480811558) (lf 114363102478534) (lf 1639371844329504812)) (node (node (lf 5838675991) (lf 133054732320846) (lf 5838675991) (lf 5838675991)) (lf 9002857885867424759956) (lf 5973385299) (lf 1990891)) (node (lf 981886983818403978) (lf 12550824107) (lf 136903761928345) (lf 3473719)) (node (lf 56628540203047) (lf 127008023044231) (lf 123709555343520) (lf 3408231))) (node (node (node (lf 139271) (lf 136349911810076) (lf 139271) (lf 139271)) (lf 16174817449) (lf 62128917192721) (lf 1990771)) (node (node (lf 118209782145159) (lf 1785946) (lf 118209782145159) (lf 118209782145159)) (lf 101167352135830) (lf 9003002018649834406036) (lf 8657838145)) (node (lf 270359) (lf 103916399665309) (lf 14832853195) (lf 3440961)) (node (lf 1035927981128999046) (lf 15638077641) (lf 1612345298024710182) (lf 3482023)))) (node (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 129206509461643) (lf 132506789404841)) (node (node (lf 5570224147) (lf 1490998) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 8855378520966094717072) (lf 1675405039931916340)) (node (node (lf 119309428007061) (lf 1982578) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 66526426882133) (lf 3408159)) (node (lf 35736342700049) (lf 96718788228421268288241696) (lf 123709890863261) (lf 3277139))) (node (node (node (lf 900812294115631238) (lf 133050571571216) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 14027432077) (lf 130307900334283)) (node (node (lf 99516339626131) (lf 126456722931776) (lf 99516339626131) (lf 99516339626131)) (lf 7852204085) (lf 133605092925651) (lf 13872528070710125068344)) (node (lf 6107127819) (lf 9150449853405299277976) (lf 123709622509769) (lf 3309867)) (node (lf 1008911880453062800) (lf 47834057990151) (lf 53332555800657) (lf 3244381))) (node (node (node (lf 95117487743115) (lf 1245208) (lf 95117487743115) (lf 95117487743115)) (lf 11745468561) (lf 1712209) (lf 130307833036972)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 7852466261) (lf 1925307)) (node (lf 88521223397517) (lf 1548349) (lf 9150593986187708924056) (lf 3211577)) (node (lf 10847144907794660253702) (lf 1646665) (lf 194620672491619) (lf 3211625))) (node (node (node (lf 385035) (lf 105564793733166) (lf 385035) (lf 385035)) (lf 1080969475363537064) (lf 132505178595533) (lf 1666395641519816754)) (node (node (lf 963870386017198214) (lf 133055940280416) (lf 963870386017198214) (lf 963870386017198214)) (lf 1515577) (lf 12617996333166656897094) (lf 3227907)) (node (lf 2214830105) (lf 864795044787683500) (lf 14698504347) (lf 3178821)) (node (lf 7046897705) (lf 15638012041) (lf 127558852821158) (lf 3539315)))) (node (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 10994736874783114616842) (lf 5436448843) (lf 136905372803241)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 1728595) (lf 136905641074869)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 66526426882121) (lf 3522847)) (node (lf 88521223381137) (lf 12953559201) (lf 995415378645057692) (lf 3424599))) (node (node (node (lf 352267) (lf 100065759117336) (lf 352267) (lf 352267)) (lf 1417387) (lf 8707854109071898132620) (lf 129207851638955)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (lf 12148170901) (lf 133605092909203) (lf 136905641107641)) (node (lf 120407060603027) (lf 33539064422427) (lf 119311441666201) (lf 3522863)) (node (lf 1417385) (lf 12027736546106405347334) (lf 106390194929471084095471648) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 113260167282716) (lf 95118293082253) (lf 95118293082253)) (lf 16174669993) (lf 62127843434569) (lf 13577380161132188991568)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579666835849238) (lf 16443416787) (lf 1056831)) (node (lf 6936696433977169445004) (lf 33539064504349) (lf 50033349713947) (lf 3473723)) (node (lf 100616656707719) (lf 5973352521) (lf 15705358563) (lf 3391851))) (node (node (node (lf 647215) (lf 136351119769646) (lf 647215) (lf 647215)) (lf 1080969475229286544) (lf 114912858284177) (lf 16443662547)) (node (node (lf 48932092846103) (lf 131956831289446) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558553) (lf 119311441748167) (lf 3350935)) (node (lf 2214797329) (lf 4362592311) (lf 53332555817037) (lf 3293509)) (node (lf 15637749927) (lf 58829979639883) (lf 1908841) (lf 3342709))))) (node (node (node (node (node (lf 141838208024582) (lf 3539321) (lf 141838208024582) (lf 141838208024582)) (lf 15637881001) (lf 12175328513094859710474) (lf 66527500754985)) (node (node (lf 10805715085) (lf 117659958689846) (lf 10805715085) (lf 10805715085)) (lf 32439284424723) (lf 123709085556881) (lf 16309182643)) (node (node (lf 101715631349911) (lf 133056611369066) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023605) (lf 972895731106496662) (lf 3383707)) (node (lf 6510092321) (lf 4228309039) (lf 12839366271999003951132) (lf 3342667))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 7315628109) (lf 1925227)) (node (node (lf 12013756563) (lf 133053390143546) (lf 12013756563) (lf 12013756563)) (lf 1089973376486105234) (lf 50033618214931) (lf 2039929)) (node (lf 1946378251) (lf 136902151184565) (lf 66526963769417) (lf 3309861)) (node (lf 123708011454621) (lf 1745097) (lf 6376087639) (lf 3359067))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 12322848423588720623686) (lf 62129722712109)) (node (node (lf 1677910035) (lf 126457662455886) (lf 1677910035) (lf 1677910035)) (lf 12685058197) (lf 1089990970819895442) (lf 1121530463204868280)) (node (lf 120409073868939) (lf 11584834533905444192282) (lf 136904298930377) (lf 3359031)) (node (lf 30239724216359) (lf 127008023109831) (lf 123709823844560) (lf 3309923))) (node (node (node (lf 918828892453707914) (lf 128653330300956) (lf 918828892453707914) (lf 918828892453707914)) (lf 16174817453) (lf 62128917192777) (lf 16175177937)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 16443482325) (lf 8658034753)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 121510733439179) (lf 3309885)) (node (lf 127005875298439) (lf 15638012103) (lf 1612345848116297798) (lf 3285391)))) (node (node (node (node (lf 9799024774) (lf 3359103) (lf 9799024774) (lf 9799024774)) (lf 58827026571307) (lf 113813212455051) (lf 13282196226605859799080)) (node (node (lf 936836693155217544) (lf 128655075131446) (lf 936836693155217544) (lf 936836693155217544)) (lf 11289668611578937106450) (lf 132506252353681) (lf 66528306159701)) (node (node (lf 119309428007063) (lf 136355548954736) (lf 119309428007063) (lf 119309428007063)) (lf 94300641405253634983526424) (lf 118211594469526) (lf 3244315)) (node (lf 35736342732817) (lf 35738222010401) (lf 121510733455517) (lf 3244369))) (node (node (node (lf 92919001391241) (lf 126453501706256) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 13758980237) (lf 1630362445917274154)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 4094074931) (lf 12470512451469814947858) (lf 66527500640313)) (node (lf 3959644179) (lf 136902151184537) (lf 123709622509781) (lf 3309863)) (node (lf 123708011454609) (lf 47834058006599) (lf 778327) (lf 3490139))) (node (node (node (lf 13624500363) (lf 131951596797976) (lf 13624500363) (lf 13624500363)) (lf 11745452199) (lf 13960339658) (lf 132507057873101)) (node (node (lf 47832447000599) (lf 136353267253326) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 6241820755) (lf 1990875)) (node (lf 981886983751221386) (lf 12550824091) (lf 9150593986187843240136) (lf 3506487)) (node (lf 56628003266567) (lf 963883583378350214) (lf 1013430876934635680) (lf 3424615))) (node (node (node (lf 385041) (lf 1277980) (lf 385041) (lf 385041)) (lf 16174620817) (lf 101553310987325458780586000) (lf 64329148424243)) (node (node (lf 819738705199775878) (lf 126458870415456) (lf 819738705199775878) (lf 819738705199775878)) (lf 828762948696850582) (lf 1761367) (lf 3162371)) (node (lf 221207) (lf 103916399599773) (lf 121510733373595) (lf 3506497)) (node (lf 1035927981531652230) (lf 14027399305) (lf 128108608643239) (lf 3506545)))) (node (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (lf 58827026554891) (lf 981897982156300426) (lf 136904835915977)) (node (node (lf 3422773267) (lf 105565599039546) (lf 3422773267) (lf 3422773267)) (lf 100617462112403) (lf 8855446076609906966672) (lf 136905641320661)) (node (node (lf 6789122479188201341064) (lf 2031736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297269) (lf 53332287348809) (lf 3440927)) (node (lf 53328528744465) (lf 11806492703664705601568) (lf 1008927827197329612) (lf 3342675))) (node (node (node (lf 900812294652502150) (lf 136349106503696) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 15906611405) (lf 15906726091)) (node (node (lf 117108525670547) (lf 128655746220096) (lf 117108525670547) (lf 117108525670547)) (lf 7852236853) (lf 118211795902611) (lf 13872528070709319761976)) (node (lf 6107389979) (lf 1531963) (lf 136904298930391) (lf 3440943)) (node (lf 1008911880453030032) (lf 56630151012359) (lf 53332287299617) (lf 3342685))) (node (node (node (lf 112709673787531) (lf 100066027552796) (lf 112709673787531) (lf 112709673787531)) (lf 16174669997) (lf 53331750412365) (lf 131957301805228)) (node (node (lf 3691175943) (lf 126458199326806) (lf 3691175943) (lf 3691175943)) (lf 30239992635415) (lf 7852499029) (lf 1794235)) (node (lf 103914386186389) (lf 35738222026805) (lf 1794139) (lf 3309881)) (node (lf 10847144912192706764806) (lf 5436416071) (lf 194621209362531) (lf 3309929))) (node (node (node (lf 647179) (lf 113261375242286) (lf 647179) (lf 647179)) (lf 1080959579624636560) (lf 114912858316945) (lf 1666395641519685682)) (node (node (lf 963870385950048390) (lf 136354475212896) (lf 963870385950048390) (lf 963870385950048390)) (lf 35737953558581) (lf 12617996333166656897046) (lf 3260675)) (node (lf 2214830097) (lf 851282596235411612) (lf 990912328639266970) (lf 3195205)) (node (lf 1384615) (lf 8560262142083443769480) (lf 1044962122311188646) (lf 3178869)))) (node (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 10994736881380184383498) (lf 6241755211) (lf 1117024664621465768)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 50033618231379) (lf 136355885498580)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 48934106505241) (lf 3178789)) (node (lf 106113677893785) (lf 12953526433) (lf 6510338139) (lf 3473751))) (node (node (node (lf 614411) (lf 102264782405656) (lf 614411) (lf 614411)) (lf 12684992683) (lf 1695823) (lf 15772246187)) (node (node (lf 117110136348821) (lf 1572928) (lf 117110136348821) (lf 117110136348821)) (lf 16443154611) (lf 133605361344659) (lf 136904835801273)) (node (lf 102814874558603) (lf 32439015923739) (lf 136903762043033) (lf 3162419)) (node (lf 1482921) (lf 118211393167559) (lf 106390194929471083827036192) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 12953444497) (lf 62128917192783) (lf 1657395039200706664)) (node (node (lf 84023517546404981246148614) (lf 136353804124246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11437260579116744491030) (lf 14295916693) (lf 778303)) (node (lf 8117288054694580748428) (lf 33539064438813) (lf 12765570287955625001034) (lf 3506491)) (node (lf 127005875314855) (lf 7047094345) (lf 16242229475) (lf 3457387))) (node (node (node (lf 9961593105863934033926) (lf 1425454) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1466419) (lf 132506252353743) (lf 16443662515)) (node (node (lf 84628054252200188107210760) (lf 133056342933606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023607) (lf 119311441748119) (lf 3449251)) (node (lf 4362346521) (lf 4362592303) (lf 53332555816989) (lf 3342661)) (node (lf 1515689) (lf 50033081278475) (lf 66528037642343) (lf 3252619))))) (node (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 12175328519691929477130) (lf 66528037642281)) (node (node (lf 14026940557) (lf 119858981978166) (lf 14026940557) (lf 14026940557)) (lf 63225878470707) (lf 132505178579089) (lf 133605898215603)) (node (node (lf 119307817394327) (lf 136355146301546) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 118761685926038) (lf 3244303)) (node (lf 18143888220177) (lf 516151) (lf 123709890978005) (lf 3408207))) (node (node (node (lf 891803995751907463) (lf 117657408552976) (lf 891803995751907463) (lf 891803995751907463)) (lf 129205167055019) (lf 14027432139) (lf 59930565173291)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (lf 1089973376620322962) (lf 63227757748243) (lf 66528306077785)) (node (lf 3959660571) (lf 136901614280857) (lf 53332287234073) (lf 3326245)) (node (lf 106113677861009) (lf 1745101) (lf 6376087631) (lf 3391835))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 114912858300615) (lf 62129722466349)) (node (node (lf 1677910023) (lf 128656685744206) (lf 1677910023) (lf 1677910023)) (lf 16443220149) (lf 1089990970954113170) (lf 136904768684216)) (node (lf 981870491076804746) (lf 12685107379) (lf 123709622395033) (lf 3408183)) (node (lf 56628003282983) (lf 118211393151111) (lf 123709823844512) (lf 3342691))) (node (node (node (lf 918828892453732493) (lf 131951865233436) (lf 918828892453732493) (lf 918828892453732493)) (lf 16174653585) (lf 53331750363153) (lf 16175145169)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 14832803989) (lf 8657969249)) (node (lf 2214813719) (lf 106115557187757) (lf 14832853203) (lf 3350935)) (node (lf 819750800968704134) (lf 13490512009) (lf 1612345848116297766) (lf 3375473)))) (node (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 11289920813158069854226) (lf 8855446076609906966728) (lf 66528306159669)) (node (node (lf 101715631349909) (lf 1966192) (lf 101715631349909) (lf 101715631349909)) (lf 94300641436780481642561560) (lf 1777753) (lf 3522845)) (node (lf 53328528777233) (lf 11806208975238779568160) (lf 121510733389981) (lf 3342673))) (node (node (node (lf 110511187435657) (lf 128652524994576) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438154) (lf 14832771277) (lf 1630361895557480490)) (node (node (lf 99516071190675) (lf 119859653066816) (lf 99516071190675) (lf 99516071190675)) (lf 7852171315) (lf 12470512453668838203410) (lf 13872528070710125199448)) (node (lf 6107127827) (lf 136901614182553) (lf 136903762043093) (lf 3162411)) (node (lf 864779649611399312) (lf 56630687899719) (lf 778319) (lf 3539291))) (node (node (node (lf 909820593553113227) (lf 133051108442136) (lf 909820593553113227) (lf 909820593553113227)) (lf 11745444006) (lf 13960339654) (lf 132507057627309)) (node (node (lf 3691175955) (lf 1687630) (lf 3691175955) (lf 3691175955)) (lf 31339772796967) (lf 7852433491) (lf 1990843)) (node (lf 1286173) (lf 12550758555) (lf 8265118743802991411352) (lf 3522871)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 1859683) (lf 3457383))) (node (node (node (lf 647185) (lf 100067235512366) (lf 647185) (lf 647185)) (lf 16174817425) (lf 101553901283135817486237712) (lf 63228563054643)) (node (node (lf 963853893275631750) (lf 128657893703776) (lf 963853893275631750) (lf 963853893275631750)) (lf 101167352037526) (lf 48934106587159) (lf 3187075)) (node (lf 10551960982613844508694) (lf 106115557138589) (lf 14832853147) (lf 3522881)) (node (lf 1384489) (lf 15638143177) (lf 128108608413863) (lf 3391859)))) (node (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 1053962173263995018) (lf 136904835915945)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 8855446076609906933904) (lf 136905641320629)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 66526963769431) (lf 3473695)) (node (lf 53330676293657) (lf 11806492703664705568800) (lf 1008927827197329564) (lf 3359063))) (node (node (node (lf 1138699) (lf 1179664) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 14832738445) (lf 15772442827)) (node (node (lf 99516339658901) (lf 131954281152576) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 133605361377491) (lf 136905641238745)) (node (lf 85232590957988797898440714) (lf 33539064487979) (lf 123709622509721) (lf 3457327)) (node (lf 434217) (lf 56630687883271) (lf 106390194929471084095537232) (lf 3318163))) (node (node (node (lf 95118293049483) (lf 102265050841116) (lf 95118293049483) (lf 95118293049483)) (lf 12953444521) (lf 62127843434573) (lf 1974385)) (node (node (lf 5838659591) (lf 128657222615126) (lf 5838659591) (lf 5838659591)) (lf 11437260579666835947558) (lf 14564368595) (lf 133056612221114)) (node (lf 121508719730843) (lf 35738222026797) (lf 51133398278171) (lf 3359035)) (node (lf 100617059377319) (lf 5973286983) (lf 194621209395299) (lf 3342697))) (node (node (node (lf 385031) (lf 117659421818926) (lf 385031) (lf 385031)) (lf 1080969475363537040) (lf 123709085573321) (lf 1666395090623021106)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 12617996333166656798742) (lf 3293443)) (node (lf 4362346525) (lf 864795044384964764) (lf 1810525) (lf 3227973)) (node (lf 12416524455) (lf 1663051) (lf 127558852591782) (lf 3277173)))) (node (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 7315497035) (lf 1080992019110232232)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 63227757764691) (lf 136355885498548)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 66526426882073) (lf 3195173)) (node (lf 123705863938201) (lf 106115490054304) (lf 6510338135) (lf 3490135))) (node (node (node (lf 2885902347) (lf 105563317338136) (lf 2885902347) (lf 2885902347)) (lf 1548461) (lf 5436465227) (lf 1062978719843958954)) (node (node (lf 954862087250813074) (lf 117661569302606) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 1089990970954121427) (lf 136905574121688)) (node (lf 120407060603019) (lf 11584834534455804051498) (lf 136904298930389) (lf 3277107)) (node (lf 1482925) (lf 127007486189767) (lf 123709890961617) (lf 3514795))) (node (node (node (lf 112711552966797) (lf 119857237147676) (lf 112711552966797) (lf 112711552966797)) (lf 16174817455) (lf 53331750412305) (lf 1657395039200706640)) (node (node (lf 100615582834835) (lf 1753174) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 14832836821) (lf 210015311609918)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 12765570287955625000986) (lf 3522875)) (node (lf 100617059360903) (lf 7047159881) (lf 16242262243) (lf 3178861))) (node (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 123709085573265) (lf 134706483585203)) (node (node (lf 101715094462613) (lf 136354877866086) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136297) (lf 119311441649815) (lf 3482023)) (node (lf 6509830169) (lf 532543) (lf 53332555767837) (lf 3162439)) (node (lf 1384585) (lf 58829174300683) (lf 62129454243913) (lf 3375481))))) (node (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 120410416455883) (lf 13282160193960348811304)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 63225610002451) (lf 132506252353737) (lf 1099011914909499570)) (node (node (lf 101715094462601) (lf 1917034) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023593) (lf 972895731106496662) (lf 3211543)) (node (lf 35736342732825) (lf 516143) (lf 123709890977997) (lf 3457359))) (node (node (node (lf 84122371432583) (lf 119856431841296) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 14832738507) (lf 1630362445917470794)) (node (node (lf 14161436819) (lf 1523770) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 63228026183699) (lf 66528306077753)) (node (lf 6107144219) (lf 106115288604825) (lf 66526963769369) (lf 3162407)) (node (lf 123705863905425) (lf 14228750536) (lf 778331) (lf 3440987))) (node (node (node (lf 11476885643) (lf 126454038577176) (lf 11476885643) (lf 11476885643)) (lf 3154468903) (lf 114363102478534) (lf 1639370194860736556)) (node (node (lf 3691192343) (lf 131955220676686) (lf 3691192343) (lf 3691192343)) (lf 16443154581) (lf 1744981) (lf 1121530463204868280)) (node (lf 981886983818403986) (lf 12685107371) (lf 136904298930329) (lf 3424567)) (node (lf 56628540153895) (lf 127007486173319) (lf 123709823778976) (lf 3359079))) (node (node (node (lf 139275) (lf 133051376877596) (lf 139275) (lf 139275)) (lf 12953395345) (lf 62127843385361) (lf 132506990739664)) (node (node (lf 118209782145171) (lf 136354072559706) (lf 118209782145171) (lf 118209782145171)) (lf 101167352135846) (lf 16443416725) (lf 8657969217)) (node (lf 270363) (lf 106115557187741) (lf 121510733439131) (lf 3375425)) (node (lf 1035923583082487942) (lf 14564335817) (lf 1612345848116068390) (lf 3457393)))) (node (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (lf 32438747488267) (lf 120410416439435) (lf 132506789404873)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 11289920815357093109778) (lf 8265082710607389065360) (lf 1675403390463148084)) (node (node (lf 101715094446217) (lf 136355683172466) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 53332287348821) (lf 3359007)) (node (lf 53330676293661) (lf 11806492703664705601592) (lf 123709890928797) (lf 3162451))) (node (node (node (lf 756688309946753158) (lf 131951059927056) (lf 756688309946753158) (lf 756688309946753158)) (lf 1053944578930204810) (lf 15906513101) (lf 15906726115)) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 4094107701) (lf 120410953392339) (lf 13872528070710125199416)) (node (lf 3959644171) (lf 7084382990303170461848) (lf 119311441764505) (lf 3244331)) (node (lf 1008894837687255184) (lf 56630687948871) (lf 1843297) (lf 3178845))) (node (node (node (lf 86321394720907) (lf 136349643374616) (lf 86321394720907) (lf 86321394720907)) (lf 12953444525) (lf 13893189830) (lf 131957302050988)) (node (node (lf 5838659603) (lf 119861129461846) (lf 5838659603) (lf 5838659603)) (lf 31339772796951) (lf 6241853525) (lf 1925339)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 9150562459341049888920) (lf 3178809)) (node (lf 10846928735012546469894) (lf 1035945575462789254) (lf 63229100089443) (lf 3506535))) (node (node (node (lf 5301985297) (lf 102266258800686) (lf 5301985297) (lf 5301985297)) (lf 864786797510852752) (lf 123709085573325) (lf 1666395641519816786)) (node (node (lf 963870386017198226) (lf 131956428636256) (lf 963870386017198226) (lf 963870386017198226)) (lf 100617260679318) (lf 48934106488855) (lf 3195139)) (node (lf 1318945) (lf 106115557073053) (lf 14698569931) (lf 3547567)) (node (lf 3825541159) (lf 14564270217) (lf 127558852821190) (lf 3424627)))) (node (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 10994520702001000833034) (lf 1679437) (lf 136905372803273)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (lf 102816485367955) (lf 8855446076609772716176) (lf 134706483601589)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 53332287348761) (lf 3490079)) (node (lf 53330676293649) (lf 12953559225) (lf 1008927827197264028) (lf 3408215))) (node (node (node (lf 221195) (lf 85772107743256) (lf 221195) (lf 221195)) (lf 7315365933) (lf 15906480269) (lf 15772442795)) (node (node (lf 117108525703317) (lf 133053792796736) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 120410953375891) (lf 136905641238713)) (node (lf 102814874558611) (lf 33539064487963) (lf 136903762043081) (lf 3506479)) (node (lf 160532187676712) (lf 12027664488512367419398) (lf 106390194929471084095537184) (lf 3375457))) (node (node (node (lf 112710479093899) (lf 105563585773596) (lf 112710479093899) (lf 112710479093899)) (lf 11745435793) (lf 53331750412361) (lf 62129722695761)) (node (node (lf 5838921751) (lf 131955757547606) (lf 5838921751) (lf 5838921751)) (lf 11437260579666835947542) (lf 14832804051) (lf 1056863)) (node (lf 121508719730837) (lf 35738222026781) (lf 51133398212635) (lf 3391803)) (node (lf 127005338443943) (lf 7047028807) (lf 133606435250403) (lf 3359083))) (node (node (node (lf 647175) (lf 123156980039726) (lf 647175) (lf 647175)) (lf 1080969475363504272) (lf 132505178595529) (lf 16443662563)) (node (node (lf 48929945346069) (lf 128658296356966) (lf 48929945346069) (lf 48929945346069)) (lf 35737953558569) (lf 12617996332616565440534) (lf 3326211)) (node (lf 6509830173) (lf 4362592315) (lf 53332555817045) (lf 3260741)) (node (lf 11342766217) (lf 50033081294923) (lf 127008761233574) (lf 3309941)))) (node (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 6241787981) (lf 1117020816129196200)) (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 837769598330101906) (lf 63228026200147) (lf 134706416484532)) (node (lf 1269787) (lf 136901614297241) (lf 66526963769429) (lf 3227941)) (node (lf 106113677893777) (lf 178126521466952) (lf 6510338127) (lf 3539287))) (node (node (node (lf 5033385995) (lf 113259898847256) (lf 5033385995) (lf 5033385995)) (lf 1417357) (lf 5436465223) (lf 1941613)) (node (node (lf 954862087519248530) (lf 119860592590926) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 981902380739747986) (lf 136905574121656)) (node (lf 120409073885339) (lf 11584834534455804051482) (lf 123709622493337) (lf 3309875)) (node (lf 12081004712) (lf 113812943986823) (lf 123709890961569) (lf 3539297))) (node (node (node (lf 774704907479523466) (lf 123155772080156) (lf 774704907479523466) (lf 774704907479523466)) (lf 16174669969) (lf 62127843434513) (lf 1657395039200673872)) (node (node (lf 118207768879251) (lf 123159932829786) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 16443449557) (lf 8658034801)) (node (lf 8117414157133615939724) (lf 11658617006051033448476) (lf 12765570287955624935450) (lf 3178813)) (node (lf 127005875364007) (lf 14027399367) (lf 1892455) (lf 3244397))) (node (node (node (lf 5435957257) (lf 105565330604086) (lf 5435957257) (lf 5435957257)) (lf 63225610018867) (lf 132505178595473) (lf 16309313747)) (node (node (lf 119307280507029) (lf 1884262) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136281) (lf 118211661586583) (lf 3514795)) (node (lf 4362346513) (lf 4228341807) (lf 53332555702301) (lf 3211591)) (node (lf 1908905) (lf 58829979607051) (lf 62129454243881) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110a25ac4b50a01 0xe9a48ac45b0b3e 0x1144225491787ce 0x113c1ef844a9233) (w 0x2476035882a9237 0x1c3a48fc80d0f8d 0x24863b3870f901a 0x2004399492382da)) (q (w 0x23ac2fd88f28e67 0x249e2938846924b 0x112a494c80d0ecd 0x1c043b6492b88e6) (w 0x23f449388ea8edb 0x24b640087fe924f 0x4cc44d492f8ed2 0x24ce1f385509263))) (q (q (w 0x1ee249ac539074d 0x1ac42dd87ff1002 0x1ffe2d085ba8f73 0x17ec35649378306) (w 0x2384099889c9273 0x24f638787b69277 0x1c0e381880b0db9 0x1eda49fc80d0ff9)) (q (w 0x20344054941901a 0x251636e87b71287 0x20343aa49478b76 0x1de43da87228eab) (w 0x1f324a4c39f036e 0x25362f4894b8dfa 0x1b744a1c9430ff9 0x1d0a4a8c939129f)))) (q (q (q (w 0xea4227493f927e 0x255617882e892a7 0x245a4abc1f90c41 0x256e2268959884a) (w 0x1f924aec4250899 0x197c405895f901a 0x11e41d349618dba 0x1c0438c496388e6)) (q (w 0x1c7c3fd87de92cb 0x932323c1b70c8e 0x724124471f844a 0x25a6228844c92cf) (w 0x205a4b5c8150db9 0x1c644b6c6dd0e02 0x25be1ab88648e33 0x21c24b8c3a90899))) (q (q (w 0x38c284497386fe 0x256e4ad844e92eb 0x20a24bbc40f089d 0x21ba4bcc18302fe) (w 0x197a4bdc37b06ee 0xe542dd897d8d56 0x25fe3b387b70fca 0x1cea4c0c47d0899)) (q (w 0x6dc146871b100a 0x260e16086a08e77 0x14224c2c6050cb5 0x1f1a4c3c3df07ce) (w 0xad414f47c792be 0x1d563aa876692bf 0x17c24c4c7fb0ee9 0x14ec362498b83be))))) (q (q (q (q (w 0x263e23d85c8931b 0xe4a4c8c31b0225 0x1ef43dd499386ee 0x16e43b5c76b132b) (w 0x1e1e3f48786932f 0x1e224ccc4870b91 0x1bec3a347898f7a 0x266e49e85b88df7)) (q (w 0x1e8a4cec13d0015 0x267e3db87a3901a 0x1d5a3adc6ff0eb5 0x268638887579012) (w 0x2a3adc75b0f55 0x269609b89a38276 0xe9a4cbc9970725 0xf0c22349a788ea))) (q (q (w 0x269e2c389a69353 0x1d32408c8110db9 0x14bc49a496d92da 0x1cd637e8734926b) (w 0x51e0a48009028d 0x23720a4c46f074d 0x16ac45e49ab8b56 0x20343a149ad8b5a)) (q (w 0x1d2a4d7c7670e87 0x20043cc49b18dfe 0x13d44d9c7130f33 0x1e564068794936b) (w 0xb6a4dbc6fb0e25 0x26c614287171362 0xbba39cc7010e71 0x145444749b983be)))) (q (q (q (w 0x1c5a4ddc8871106 0x14ec36046ff8dfe 0x22bc17d88f28e2f 0x201c38e49bd910e) (w 0xba23a8c1b70ea2 0x93c0df49bf863e 0x21ea4e1c87b1383 0x271e4e189c584aa)) (q (w 0x21b24e4c771073d 0x1c924e5c387070a 0x270237cc1b70df2 0x1dac1c9472584aa) (w 0x273625b85048ed7 0x1e5c4e7c8090f49 0x24324e9c55d13a3 0x11324eac8ff0c1a))) (q (q (w 0xeec22649d78786 0x233423d890c93b3 0x27764a5879a93b7 0x278627a89df8bce) (w 0x6fa399c7330e8d 0x1b14162874783fe 0xe742a3823d0d82 0x2fa4f1c3170352)) (q (w 0x55e16184e502ae 0x171c2238427074d 0x279e15b82e693cb 0x55a4f4c46f13c9) (w 0x51c0264097812e 0x21ba0abc4270b0e 0x1c92437c3870702 0x21ca4f3c1df13ce)))))) (q (q (q (q (q (w 0x169c46749eb8b5a 0x77c12649ed8b56 0x112c1e7804b13df 0xd5c43549f1889a) (w 0xe4c494880a93e7 0x128445b49298dba 0xe1c43849f5915a 0x17ec2f3487186fa)) (q (w 0xc2e3a8830a93ef 0x2fa3a8c5cf11d9 0x49c46f49f98572 0x12cc28249fb90be) (w 0xa8a4ffc52f13fb 0x2182500c2bb0cf6 0x2052501c89d024a 0xa6417448158f7a))) (q (q (w 0x109424b4a0581ba 0x113422783e7140f 0x1f9e37e87e69413 0x21d643a851510f1) (w 0x125a329c42f0ca5 0x1f5a505c3a3074a 0x20043f747d7901a 0x20361e2844c8fdf)) (q (w 0x283644281c911c1 0x1baa3aac755067d 0xc38d8a0f900a 0x82c1098a11836e) (w 0x1fb640487ec9427 0x189a50ac3ef0061 0x9ec1724a1787ea 0x1bb437580029433)))) (q (q (q (w 0x1bb61ef83ce8dd7 0x112a50dc0210899 0x8ba376c44f0dda 0xbec4274a1d8472) (w 0x84443c4a1f85f2 0x11dc1d34a21914a 0x1c06380875c9447 0x1d223aec1c90bd1)) (q (w 0x104422746fd8dfa 0x2896206844e8e93 0x1f6a513c06b1051 0x1bf43e647db8fd2) (w 0x1f36142833e8dfb 0x1d143ecc8090fb1 0x1fa626c84c08e8b 0x18b2514c4770899))) (q (q (w 0x1c0419e4a2b8b9e 0x1dc4402878e945b 0x269e2c289a68f1f 0x170a517c5c50b92) (w 0xbfc45c4a3188f6 0x28d61de844c9467 0x14141dd852b074d 0xeec2844a378a16)) (q (w 0x142251dc5311473 0x135426b85c3088a 0x28de51d8a37074e 0x113a3e5c8010f95) (w 0x161c1d348018786 0x7c011850a947b 0x290626e83a6947f 0x111a521c0230891))))) (q (q (q (q (w 0x8c2844a458776 0x6f413c4a47803e 0x199c0ff861e9493 0x14ac29883a69497) (w 0x293e1e2850a949b 0x1cce16c87330491 0xbba528c543074d 0x29342844a5384f6)) (q (w 0x295e108889294ab 0x1a7a52cc4d7074d 0x296e35e86c50582 0x9d252ec5851479) (w 0x112213ac2770372 0xeec28082778ac6 0x22c42e788b28ac7 0x2986203844894bf))) (q (q (w 0xb62531c0490895 0x187237ec5e70dfa 0x299635e86c10406 0x1b5c32f87c70bcd) (w 0x299e0ff86c48f8f 0x1132534c2270499 0x11d40a44a6b87c2 0x194e12086528293)) (q (w 0x79a536c47b088d 0x29be17782e903ea 0xe7c0018a0f0ee1 0x283e15b839c8ee3) (w 0x284214fc95f053e 0x5624afc27d0506 0x1712538c05506de 0xe9a539c50509ae)))) (q (q (q (w 0x10b42e24a75890e 0xe942a78a778b92 0xc541ce4a798742 0x29f611e839c94f7) (w 0x29fe2e383e70b89 0xf2a540c6e91175 0x1dac2db4a8387c2 0x16541d285968ed7)) (q (w 0x165e23485ba8b2b 0x1faa542c049089d 0x24d44ba4a878f7a 0x1d563aa899292eb) (w 0x2a2635e82030d81 0x21b4545c06b1039 0x5b449e85b690db 0x16ac064816c951b))) (q (q (w 0x2a4614982e8951f 0x171a404c8090e21 0x1ac2549c1ab0906 0x16da4a1c6dd1286) (w 0x273c4074a95928a 0x2a6636e855b152f 0x2a6e1fb83fb0ee1 0x2a761f483df0be9)) (q (w 0x49454789a10681 0x2a862998504953f 0x170c2e281a10921 0x1942551c3a50746) (w 0xcec33a4aa58866 0xf940194aa78c5a 0xe040b64aa9803a 0x66c1ce4aab8266))))))) (q (q (q (q (q (q (w 0x1e9640487a4955b 0x2026099855f1556 0x11ac1cf89890f15 0x128c24d87709313) (w 0x151429f83a68937 0x2ac61848394955f 0x29d2528c53d14a1 0x9045524a758902)) (q (w 0x1b242614aa58cce 0x24f42dd4ab38d9e 0x2ad6092816c927b 0x5cc41b4ab78702) (w 0xf0c2854ab99032 0x2af60f9824c9577 0x16da55fc3f50895 0xc2560c55d133e))) (q (q (w 0x1d943c14ac38402 0x100e00184030dee 0xb5a3ddca870f75 0x1c640b6496d92da) (w 0x2b164db82d6950f 0x196249ec93d02d9 0x26d40b6465988b6 0x2b1e1c280d7136b)) (q (w 0x18460ed86110be1 0x16da564c4570b75 0x7cc0f34acb8a4e 0x1b7440a879c959b) (w 0x2aaa567c4f5102b 0x203c36e4ad18e32 0x2b4e1b38aac901f 0x44a3bdc77b073d)))) (q (q (q (w 0xe145674ad5804e 0x11ec2254acf81ae 0x202c4a085b495af 0x1e763de879c9017) (w 0x205a4a0c1a70b91 0x1b741a18ad98e02 0x1d363b7874c95b7 0x2b7606582ff12d9)) (q (w 0x141256fc47b0899 0x1b02570c5010042 0x842274ae3863e 0x2b9e0d4839c95cb) (w 0x1b12574c74d05b5 0xf342804aeb8a1a 0x841764aed95c2 0x14cc5324aef8046))) (q (q (w 0x2bce29985c295e3 0xb9c174801f03cd 0x2bde4cf85b895eb 0x170a57cc0d702d9) (w 0x1fda57dc433085e 0xe7c34787790f6a 0x2bfe2fd85e295fb 0x17c2580c31505cd)) (q (w 0x1dd41cf4b0383b6 0x17c401183ca8eeb 0xf1c2fb4b058bde 0x17bc4ab85f6960f) (w 0x2c2630686bc92af 0x112a585c4110895 0x2c3e0a48b0d8812 0xe9a588c1330685))))) (q (q (q (q (w 0x7e430e4b0f961e 0xba258ac6c51627 0x157a58bc31f01c2 0x1de41cf4b198266) (w 0x204e40986dc8ef3 0x2c6e20484710895 0xe9a58ec53315d9 0x202c36e4b1f9636)) (q (w 0x1e3e3c7839e9017 0x1eaa590c5410d81 0x2b6436e47ab8f7a 0x2b6606b82d68f7b) (w 0x13a2591c06102c1 0x1ef419f4b25816e 0x2c9e4a285b88f7b 0x1572594c4510cbd))) (q (q (w 0x172254bc6dd152e 0x110a595c5c709ba 0xebc48a4b2d875e 0x2cbe1e18500922b) (w 0x1b02598c60d0ccd 0x26c4fc4b338632 0x24e636f893893f3 0x27fa49bc6e9126d)) (q (w 0x169c55549ff81be 0x261636f89849557 0x2be22cbc6e50b2d 0xe5c4f34af9870a) (w 0x2a8e2c78aa293cf 0x2a7a0abc59102ad 0x1ba43b54a9f8702 0x24f62d0893c8ed7)))) (q (q (q (w 0x27a2560c59b1581 0x1b8c4bf49e98742 0x2cd60bc8aaa92ff 0xa37ac6f50005) (w 0x1bbc00146f78dee 0x1bc637880028ddf 0x6da001c6f30005 0x1c740db46f38e36)) (q (w 0x1c7639081b68e37 0xe7a0dbc723036d 0x1ddc1cf47218ee6 0x1b7640b86dc873f) (w 0x1c32384c76f0e11 0x20143e0470d8ede 0x1dbe402877c8e47 0x1cb2393c8050e4d))) (q (q (w 0x201c377472d900a 0x1c6e403871a8ddf 0x1bc2390c8070e41 0x1fec3ba46f18ff6) (w 0xe3f180028ee7 0xe7a38ec7e30e39 0x1ed437a439f8fc6 0x1dd63da87788deb)) (q (w 0x1bda3a0c7650e81 0x16ac57c46f78eca 0x1dde2d388088ecb 0x27c20abc43502ad) (w 0x5c454f4779800a 0x1ed62d58ace8efb 0x170a3e0c9dd0bc5 0x5ac27b47e3884e)))))) (q (q (q (q (q (w 0x20444e787990ac2 0xfe459647fb901e 0x1e164e78784900b 0x292c328c2410ca1) (w 0x2026205844a900f 0x203a40bc3570721 0xfe454c49dd939e 0x1804301894893e3)) (q (w 0x1c0508a6e9533 0x2b3e3818766953f 0x1cfa57cc4fb05d1 0x101c2254b2d8dea) (w 0x2ce60938764966f 0x199a59dc9d10ac1 0x33c37b4b3d8ca2 0x2d063498b08967f))) (q (q (w 0xeae1d883ab0ee1 0x112a5a1c4b1165d 0x28425f4b45884e 0x2d260d085c6968f) (w 0xe525a5c5910906 0x116424d4b4d959e 0x1aca22cc07300ee 0x1e4a497c395125e)) (q (w 0x49c5474b4f8dee 0x2d4e4ee855e96a3 0x25525aac60d1549 0x14f45a0495584f6) (w 0x2d66178839c96af 0x178c2ad87ab0f9d 0xe425adc3f9075e 0xf3c2264acf959e)))) (q (q (q (w 0x2a1a5afc00516bb 0x2d8e2828b618182 0x19ba5b2c0cb09e5 0x1f443034b678d12) (w 0x189c3ed879a8c0f 0xfe41d785cf09e2 0x12bc57647d18942 0x1e644b884f496d3)) (q (w 0x2db60bc8a8e96d7 0x9ca353c6a70cbd 0x1aca5b7c39d047a 0x1ab43f287fd0d4e) (w 0x1e041dc46a78ffa 0x12642824b718dee 0x2dd61d785e296e7 0x2a7a5bbc3190d89))) (q (q (w 0x26405e4a9f814e 0x142a5bcc16302be 0xc5c1ce4b7b8752 0x1e3e3c784aa96fb) (w 0x1f82405c45b1015 0x6541c84b7f8df2 0x140405084c29703 0x183c2f74b838a12)) (q (w 0xf042f74b858782 0xec400784f4970f 0x1acc158868e8763 0x3942844b898d5a) (w 0x107c20d84429717 0xec00786f6971b 0x1ec42c04b8f8886 0xdb40df45818ee6))))) (q (q (q (q (w 0x110c01d84048f63 0x2e46215808a880b 0x14225c9c5fb0cbd 0x189a5cac5e30752) (w 0x1f525cbc4230836 0x10d40454b998df2 0x2e6e4fc8118886b 0x2e762fb83e30be1)) (q (w 0x5b25cfc3c90a11 0x2ac054499b9336 0x2e8e53a85c69743 0x13c25d2c3ed1679) (w 0x25c08e4ba7875e 0x171204bc39d0236 0x2e0a5d4cba30a56 0x2e0a5d5c3a307be))) (q (q (w 0x2cf25d6c3a30782 0x2dca5d7c3a10c1e 0x12643394bb18182 0x2ed614d82e69767) (w 0x16362c6858b074d 0x2ede17886890d7d 0x7925dcc2890ce5 0x2eee2f885ef0046)) (q (w 0xbbc17682b50545 0x2efe1788394977b 0x13da4acc4d512b1 0xe9a5e0c4a5019e) (w 0x14b41d34bc38c2e 0x184c2f74bc58a6e 0x2e1e3098b86978f 0x2c125e4c0e9173d)))) (q (q (q (w 0xe9a5e5c5ef07c2 0x24f25e6c5490a82 0xaec35f4bcf8192 0x2f4e2718a5a97a3) (w 0x245a5eac60d1612 0x296a48bc4dd085a 0x199a5ebc3a30c2e 0x1a7c3604bd98c96)) (q (w 0x2f7619586c497b7 0x28625efc5ed05d9 0xfa452d4a1985e2 0x1bdc3c14be18746) (w 0x2f04202807300ee 0x1cb410b4405875e 0x1fbc3374be38de6 0x17e42f74be59022))) (q (q (w 0x2fa62fc85e697cf 0xc4c3604beb8d7a 0x2fbe24c850697db 0x46a5f8c2c50d3d) (w 0x109c579402b8056 0x6ec34f4bf3884a 0x2f7c2854bf58c3a 0x267e4cf855e97bf)) (q (w 0x12845d34bf78b6e 0x2f6653a8bd8974f 0x2fb240ac815174d 0xf9c5d74bed8d2a) (w 0x2fee063816c97f3 0x17ba5fec40d0895 0x1a643604bff8786 0x300e1fa844e9803)))))))) (q (q (q (q (q (q (q (w 0x301630c860d03cd 0x178a5b2c51716c9 0x1b1a603c5f912e2 0x7408c46c78d12) (w 0xee2604c3cf0042 0x5627984f1002a 0x302e1d183bb1705 0x1792606c7210efd)) (q (w 0x178a0e3c603038e 0xc641ce46038752 0x30462138a40981f 0x2d4a609c5f90be9) (w 0xf8c2234b538266 0x12e40738504982b 0x24ae204892a982f 0x26a460cc4290ccd))) (q (q (w 0x112a60dc4710c1a 0x10242234c1d8852 0x288e2388a22983f 0xe9c23b86171679) (w 0x291623b8a449843 0x308e1d083a50a95 0x1942612c0d71555 0x306459e46518852)) (q (w 0x19463288a4a9833 0x309e22683e31679 0x30a623b83a10d92 0x2962615c47f0899) (w 0x1cf41454a59884e 0x30b63ba87f68e7b 0x16ea617c56f089d 0x17e459e4c318a2a)))) (q (q (q (w 0x112c1d484070bc6 0x78c5834c33889a 0x78c1e385f4960f 0x30de1e3844c986b) (w 0x130a61cc4d50985 0xf0c3a44c3b8a5a 0x14240508b2e987b 0x27455d4c3f8786)) (q (w 0xb843604c41814a 0x17bc1f689569887 0x185419686c4988b 0x2f1e1de8bc6988f) (w 0x1132217c42f074d 0x1eec32f4c49877e 0x13ca3ddc4690b2e 0x12842784c4b8942))) (q (q (w 0x253e4a786b2989b 0x313e2ad89d109ed 0x2932628c75b0681 0x9ec1734c53966e) (w 0xa2c3a0877a98ab 0x1d0627183a68517 0x199a62bc7010681 0x17ba62cc3a70866)) (q (w 0x11bc5284c5b8c1a 0x317e19486c498bb 0x1b041ce84e317e1 0x318e26f869e98c3) (w 0xb1435f4c658d7e 0xfb40ff862098cf 0x31ae215806098d3 0x2a636c1290ab9))))) (q (q (q (q (w 0x31c600f8c6f8142 0x86a639c3c50a11 0x223a63ac6f30e5a 0xabc0db4c778612) (w 0x105263cc237060e 0x256a63dc44f08e6 0xf1463ec50909aa 0x1e44404c7f949e)) (q (w 0x320e23f844a9903 0x3216095812f0ded 0x321e09681310de9 0x32262c8858f074d) (w 0xc041c84c8b8b86 0x15ec5604c8d86a6 0x32460368880991f 0x267e099899f0b69))) (q (q (w 0x932649c4d5097d 0x274a64acabd03d2 0x100a4e9cc4d0942 0x8c1264c978076) (w 0x28f626e8a3c9933 0x294264dca1d0499 0x17c264ec53d17b2 0x13545a34c9f83ae)) (q (w 0x32862128414968f 0x2cee2508b3b174d 0x27462b089d109e1 0x171a5d3cc2d1711) (w 0xc841ce4c2d88fa 0xdb41ce4ca386da 0xdf4374896a994b 0x22c0fe8aa8994f)))) (q (q (q (w 0x32a61b787b09553 0x58a497c5fb125d 0x7a204cc15f0132 0x90c0304cab83f2) (w 0xe9a121c15b02ba 0x7041264cad877a 0x32c61e28448995f 0x1af2659cba50ca1)) (q (w 0x2fd45324bd397a6 0x13e44ad4bf594b6 0x32de15d82a0996b 0x32e62808c710a11) (w 0x113a65dc5a111e9 0x30e42844cbd8776 0x330604f800a997f 0x32540f481b9045d))) (q (q (w 0x330e64a80471936 0x1422650cca10899 0xf324acc44d12b2 0x3316285850507c2) (w 0x8cc5084cc7896e 0x332e0ee8c9a9993 0x792666c1df05d9 0x7962f785f703f2)) (q (w 0x142260ecc1d1495 0x333e1e28a4f09aa 0x17d2668c47f1051 0xf0c2fb4cd387da) (w 0x335e1d485e899ab 0xba266cc3c303c9 0x79c0dd81f50546 0x32fc28541f5977a)))))) (q (q (q (q (q (w 0x72c0e28a1099b7 0x72e1428672838b 0xeda66ec3bb17e9 0x10b424b4c0d981a) (w 0x33863f6867299bf 0xb52671c7390491 0x256455d4ce5850a 0x32d24acc3c31002)) (q (w 0xf8c2844cb589aa 0x261c4ec4ce787da 0xcf40e08c5499d3 0x315639c87010492) (w 0x28a2675c1c911d5 0x11dc6134a29877e 0x33b630685f0984f 0x33be2e4858f0291))) (q (q (w 0x334a678c6350829 0x7045294cd3877a 0x33ce213841494a7 0xf3a67ac3e3079d) (w 0x185c3334cf787c2 0x33ee036882e99f3 0x208a67ec06d103d 0x26b267fc07900d6)) (q (w 0x197a680ccbb0a66 0x33ac4434d0388be 0x341606b84f299d7 0x341e45781811041) (w 0x2162684c17d1085 0x2192685c895024a 0x2432686c8a1024a 0x33fc43d4d0f8dce)))) (q (q (q (w 0x196637286589a23 0x22a2516ca2d0db9 0x278c4524d1380f2 0x20ec43e88931136) (w 0x345e37a87309a2b 0x14545604217842e 0xc9c19089c09583 0xd3c36682a09a33)) (q (w 0xc5c68c89ca9a37 0x159c26b84c29397 0x77407082ee8acf 0x34761be88ba9a33) (w 0x12dc28149cb9396 0x25ce4b988928a07 0xf2a68fc3c70049 0x175c2fb4d21973a))) (q (q (w 0x1b642508ac09a47 0x349626b84be9583 0x349e12682211935 0x34a622e8469118d) (w 0x323a695c57b10d5 0x149c41b4c8f8db2 0x149c4214d2d90d2 0x25ec4b94d2f91ce)) (q (w 0x25ee673861e92e7 0x2152698c2b505dd 0x174a699c89b0af6 0xfe42214d358f8a) (w 0x171c21881629a6f 0x7741774d398b22 0xc8c19481be9a77 0x34fe2f686bc9a7b))))) (q (q (q (q (w 0x23a26a0c5950871 0x2a6447f4d2b9a56 0x1b3466d4d438d1a 0x171453b859899b7) (w 0x351e368822c9a8b 0x35261a7809f1a35 0x16626a5c5cf1111 0xd8c1ce4d4d89ba)) (q (w 0xfec1fb849a9a9f 0x354e1a6824c9aa3 0x2a6aac1e10499 0x7c38f4d578446) (w 0xe841d185989ab3 0x357669588f49ab7 0x17126afcd5b14fd 0x22426b0c5750a1a))) (q (q (w 0x2b840754d63870a 0x17742f84d658a0a 0xe9a6b3c6d10d9a 0x176a6b4c4830912) (w 0x2c4a6b5c63d0d92 0x1afc3608d6d87da 0x137c1d18b149adf 0x125258acd6f0d3e)) (q (w 0x123a249c4930742 0x92c173448f874a 0x35c622d85b8892b 0x2eba6b9c5fb0cb5) (w 0xe9a6bac3a314ea 0x29d42e14d77884a 0x35ee1fc855e9af3 0x35f62e284e31a89)))) (q (q (q (w 0x130c5c180070799 0x80c1f686209aff 0x8443144d818d76 0x361630a85f09b07) (w 0x112a6c3c0490295 0x1b844894d8988fa 0x2a0447a4d8b91ea 0x363e18c82e69b1b)) (q (w 0x25362e7894d1025 0x21da6c8c4a1189d 0x147441d487590ea 0xfa43104877914a) (w 0x36562b285009b27 0x365e28a851d1089 0x365c427851711e5 0x234429388409b2f))) (q (q (w 0x19f405382a29b33 0x199430e467d8576 0xe942484d9b87d2 0x366446d4d9d8746) (w 0xfe44834d999b2e 0x20fc28b88bc9b3f 0x368e15d82e69b43 0x2ccc282867d05d1)) (q (w 0x7740764da58632 0x14041f18aec9b4f 0xb9c04f82a29b53 0xfac0184dab85da) (w 0xe8455789989b5b 0x11ec2458cfe9b5f 0x36ac1a282e69b63 0x33d46cd844c9b67))))))) (q (q (q (q (q (q (w 0x309e1d08c269b6b 0x36de1d084151235 0x2b9a5fdc17117f5 0xf8c3624db98656) (w 0xd9c1ce4dbb8a02 0xf940184dbd8656 0x36fe284811b0046 0x37062e3852b0291)) (q (w 0xc26e1ca4d0b91 0x2d408e40198032 0x1dec03886f69b8b 0x3246648881c9b8f) (w 0x265e1ab818f132d 0x37265e683251b89 0x159a5a3c4fb168d 0x1146354567814a))) (q (q (w 0x25e64bc8d0698d7 0x36f2651c19b1945 0x169c58c4d078336 0x11de23b8cf89633) (w 0x312a682c5ab1a09 0x3a469d4c4b8b46 0x20162d288049a77 0x2f025d5c3e71755)) (q (w 0x5c45a84bc18b56 0xdde1bb8c8c96a3 0x35c2646c5a1194d 0x1b7c6b94ca78dca) (w 0x2e063748b809ae3 0x27a26b9c5371b75 0x169440a49e9874a 0x254636f8950902b)))) (q (q (q (w 0x202a1d8c5a90761 0x169459d480b8dca 0x27462d189d09677 0x350a627c5a3189d) (w 0xdec4974d438d16 0x2d6e2d48b5a925f 0x1a9a3fdc5ad0ff5 0xdfc62a46a78dbe)) (q (w 0x2ac63718ab086ff 0x3c2202c5ad0809 0x2d92077c0ef000e 0x168c62640f18b3a) (w 0x2d9629b8c0a8b3b 0x329a626c6d319b5 0x167c4054c558b3e 0x27c62d289f09017))) (q (q (w 0x36424e9c5a313a5 0x16a43e84ca78b46 0x1f46373892e8b53 0x2e4a497cabd1b69) (w 0x1c1403d4cdb8dbe 0x15ac20a4d918de2 0x5dc435456b8092 0x7745de4db591ea)) (q (w 0x323e2508c8e9b77 0x32aa6dec5cf0bc9 0x20d2655c0230bda 0x21626e5c8cd08ba) (w 0x111a6e6c81b08ba 0xc3c0df4dcf99ea 0x374e5288b329ba3 0x79a6eac1d5037d))))) (q (q (q (q (w 0x23fa6ebc2a3000e 0x14226ecc8cd075e 0x77c6b74ddb879a 0x377e6db83ce9bbb) (w 0x6fa6f0c04b0dd9 0x37741764de384aa 0xea41fa89d09bcb 0x1b6c4f04de78896)) (q (w 0x17c45ce862093c3 0x23fc2fd89129bd3 0x135c24885c29bd7 0x18226f6c3a3074a) (w 0x7cc6d946099732 0x36ce0f98daa9733 0x126a6f7c60d0d7d 0xfd42244df1875a))) (q (q (w 0x2fde2bd8bf69be7 0x23026facd5d13a5 0xba26fbc82908be 0x37426fcc6bf0576) (w 0x17da6fdc1fb049e 0x10443764d219a42 0x312c4684dfd800a 0x15826ffc8f111be)) (q (w 0xfe43164e0187f2 0x199c21b8b3c9c07 0x38162288806886f 0x2fde36d86d917ed) (w 0x378a703c09d0289 0x229a704c36506c6 0xfc40194e0b8702 0xd941b181be9c1b)))) (q (q (q (w 0x2746a3834e9c1f 0x1b442ee4d478012 0x384e1c3887a9c23 0x49c5604e1584ba) (w 0x386607282e89c2f 0x98c70dc269037d 0x14741d789e09c3b 0x384e6fd8e129c3f)) (q (w 0x6fa710c1df1bd1 0x136434f4e238522 0x389e1198be29c4b 0x312a3b0c71d0ec1) (w 0x138c5fa4e298192 0x2dd62e78b749c57 0x305630e83e91829 0x1aba716c5c10895))) (q (q (w 0x31437b4e2f8bf6 0x38c623485b8818b 0x38ce1b48291069d 0x38d613082671c45) (w 0x38de1b38137069d 0xa6c5da801f05d1 0x76471182e89c73 0x13f40764e3b803e)) (q (w 0x38fe28e8c4a9c7b 0x39061f483e70d89 0x390e299854701d9 0x391614d82910d3d) (w 0xba2719c13b1c65 0x391e14c834f013a 0xb9a724c0e705d1 0x12c2254e4b83be)))))) (q (q (q (q (q (w 0xbb40ed8e229c9b 0x31945bb4e4f85d2 0x1afc63186c498cb 0x394e19486151ca3) (w 0x6a42e281fd012d 0x395e14282d69cab 0x318c34f84d915c1 0x230c0e4888098c7)) (q (w 0x396e14982e69cb3 0x2eea72ec12510b9 0xfe446f4e5f8c1a 0x4cc72e4e619182) (w 0x398e1fc87769cbb 0x399606b80c71081 0x222a37ec1c90df9 0x2062733c87d0422))) (q (q (w 0x1820c4c18d0312 0x39a60b1815d0082 0x3392735c6e1128d 0x49c42a4ce58702) (w 0x20ec06488969cdb 0x20e406488829cdf 0x5f441448839cca 0x7246724e6582f2)) (q (w 0x39ce035881e9ce3 0x924108806b1059 0x338e67186dc9ceb 0x12d273bc06b1065) (w 0xb6225ac3df07ce 0xe46644e7981ae 0xe043de4cc98492 0x39ee1128abc8f7b)))) (q (q (q (w 0x260a73ec1dd0e3d 0x1e44604e7f89be 0xbe40bd83909d03 0x3a1614182da9d07) (w 0xac60f782b1036d 0x317a743c0e30015 0xc4c0754c5f8c2a 0x3a260048005064a)) (q (w 0x164a745c4df0d35 0x3a360ae815900b6 0x72a6ffc79d1bfd 0x5ec42341cb8942) (w 0x3a4617d8b4c9d1f 0x57a628cc510abd 0x1ac4124e938aea 0x2e061848b809d2b))) (q (q (w 0xbb2564c5231591 0x19a46d54e9781c2 0x92400881d29d33 0x17c40ff8de89d37) (w 0x1bcc3938e9a9d3b 0x3a6e3bc8c9a8e4f 0x31c274fc7db0c51 0x103c2254ea1881e)) (q (w 0x3a9609786ea9d47 0x1c0a753c40d15ad 0x151c3604ea98702 0x36160eb8d849d57) (w 0x2b3a62bcc570db9 0x27b2567c5a10306 0x1722756c9ad081a 0x163c6b44eaf88fa))))) (q (q (q (q (w 0x2abc758c5c90b8a 0x101c56b4eb39696 0x3ade5ab8a749d6b 0x2cda75cc36f037d) (w 0xb141b94ebb88de 0x3afe65187249d7b 0x3b0634a83230d81 0x1baa761cd690b91)) (q (w 0x11bc5574ec581a6 0x3b2636589ec9d8f 0x45c089801b1429 0x170a50ac2bd0586) (w 0x13343484ecb8292 0x2ece3448bb28d23 0x3b365d1853d0b89 0x1f32767c4e102c5))) (q (q (w 0x14fc6b447cd8702 0x1ef2768c5c50b8e 0x337c2254ed3850a 0xc845734cdf9236) (w 0x38be36f8e2e95cf 0x17942f483d70c15 0x192c2428b308c17 0x3b5e21983a69dab)) (q (w 0xb5276cc19f1d29 0xb6a76dc2fd0386 0x4ac7524edd82d6 0x3b1276fc6f31d4b) (w 0x2d2c5284ec5819a 0xc8c1ce4ee19d5e 0xe041088a2c9dc7 0x26665288998945b)))) (q (q (q (w 0x16440a48a510b91 0x16445284ee58b1e 0x28b2773c5c70b92 0x1a4433a4ee984f6) (w 0x1fe42e886918ce2 0x174637986f90e46 0x1bd2775c4d30d1d 0x922776c07500e2)) (q (w 0xec2b04eef8412 0x3bce2458b489de3 0x3aaa77ac1ab1859 0x1ba45674ef78656) (w 0x1c843d08528959f 0x1e86108833c8a53 0x35bc77cc2bb1629 0x3bf62e786749df7))) (q (q (w 0x2c0a77fc0dd0015 0x13443474b038406 0x1922268c6af0d66 0x1074324468f96fe) (w 0x2dfe3f086488d5f 0x1b124b0c5fb12c1 0x152618f86130a92 0x173c40787d90c59)) (q (w 0xadc15e82e69e03 0x3a6e23d8e9a9e07 0x3b9a5a4c5891691 0x36aa782c47d0342) (w 0x29442e24f0783aa 0x3c2e06082ec9e13 0x3b9a768c1a71da1 0x22a786c58f14ea))))))))) (q (q (q (q (q (q (q (q (w 0x28541724f0f8212 0x2bd250ac2b70376 0x3c4618c860d04ba 0xa3a789c2fb10a5) (w 0x1c2c09a428f965a 0x1e446641358de2 0xa3e049828e8e17 0x1d92596c2f70729)) (q (w 0xd7a562c0d7158a 0x11a4486435f8ec2 0x3c5603688cc8ec3 0x1bca78bc0791189) (w 0x1dc09a4f1985e6 0x1ac4174f1b80e6 0x3c7e03588349e3b 0x30c2790c06b1035))) (q (q (w 0x2162618c9131b96 0x20d2791c81b00da 0xfc40184f259e2a 0x208c22d882e9e4f) (w 0x49c5464d299a52 0x3ca62718e44951b 0x1532795c45d117d 0x1b0435f84dd07da)) (q (w 0x287c63b88389e5b 0x287c519883c9073 0x28ce2758882943f 0x208263bc3250d81) (w 0x13b42ae4f2f80d6 0x26cc6254f318f56 0x100e20d84029e67 0x371a79ac1f31775)))) (q (q (q (w 0x129c264841900ea 0x273c1ec855d0abe 0x15ec4078b27152a 0x9ac0df4dc7824e) (w 0x218a79cc2651e6f 0x2a1a481c9031b8e 0x3cc654a896b1e62 0x15ec5464f3b824e)) (q (w 0x1e742aa84f2951b 0x15564b58a95150e 0x207279ec45b128d 0x27e279fc83305f6) (w 0x1bac3ee4f4189ce 0x15fc2be877a8fbb 0x3d0e03588268aff 0x2a1a7a2c1331e61))) (q (q (w 0x1e444a4f47824a 0x1e46858a869e93 0x4cc2bd8f309e97 0x3cee79d88549e63) (w 0x21627a6c07910f5 0x36aa7a7c8bf0252 0x1b44144f5183b6 0xc1c1aa81b69ea7)) (q (w 0x1b127aac7750606 0x35c4424f578c1a 0x10642af4f59919e 0x203c59389cf0833) (w 0x371c42d4f5b8af2 0x347a46cc8d9119e 0x347e01380e103c6 0x5127aece2315e9))))) (q (q (q (q (w 0x45a7afc005000e 0x1c0a54f6181e6 0x4cc43e4f63800a 0x3d9e016808a9ecb) (w 0x4727b4c05b02b5 0x2d40894f6b8062 0x1dcc3c5846c9edb 0x1e2e510890488db)) (q (w 0xaa510c0cf150d 0x1c1c06d402b8636 0xc4414a8e1881b7 0x3bb46438a208637) (w 0x1b9c494470780ea 0x321e72286c09443 0x3dbe0c781971035 0x1b027b8c1c119c5))) (q (q (w 0x4527b9c3250d2a 0x31da7bac4dd09ca 0xb143604f778d32 0x3c4e78988689ef3) (w 0x3dee44082fb1195 0x3df62a080b7022d 0xcb6192832d037d 0x251a3efc7df0c91)) (q (w 0x19d27bfc51308ae 0x72a7c0c2850942 0x1a546f74f838d12 0xea45f386589f0b) (w 0x2f9e34a86be8cb3 0x1dea7c3c49d0ee1 0x5a40b586f71eb6 0x13d27c4c07100ea)))) (q (q (q (w 0x2e226f8c4f31be2 0x15dc3fb877b0c02 0x33c54a87070dee 0x1d40388df102d2) (w 0x1e6438187fd0a2a 0x59c20c47079022 0x1c1c2bc8a950b6a 0x1c0c40787b7139e)) (q (w 0x5dc42b44198a2a 0x1c1e1088b108b6b 0x128462581650ab9 0x4c41ff85609623) (w 0x37c611c81be9713 0x36f27c5c17710a9 0x1e44614f8d8392 0x3e4613181be9f1f))) (q (q (w 0x3e4e0bb81811035 0x24327cac181103d 0x8444804f978dca 0x2e6c70c4f999142) (w 0x6f41394b9b81ca 0x2ada7cec1bb1f37 0x1b441a4f9f82ee 0x3e8e0b9885e9f43)) (q (w 0x3e9640f81251035 0x207a7d3c469128d 0x3cc6035881b1e62 0x20f279dcf451e75) (w 0x15527d4c18302fa 0x20622aac5170192 0x99c6e84fab80d6 0x3ebe1ce8fad84c2)))))) (q (q (q (q (q (w 0x20da7d8c261037d 0x6ba7d9c17d02ee 0x3d2a7dac39d04da 0x149c4654f4b870e) (w 0x3ee603c8fb7907e 0x3eee47381331149 0x206a7dec5271149 0x6260c488370326)) (q (w 0x3efe42885271225 0x16bc7e0cd5d1529 0x3ef67de883a9f87 0x3f1641f8d0b151d) (w 0x3f1e0358a8f1031 0x36827e4cdcb0b75 0x145c46e4da180f2 0x3efc7e44fcb90a2))) (q (q (w 0x7fc5da8c649f93 0x3f3618a81bb03e6 0x214446e8b5110d5 0x6040be881896a3) (w 0x3f467818daa9f9f 0x216445f8c8f1191 0x139405e4c8f917a 0x20427e9c15902be)) (q (w 0x11440648b6b96d6 0x67c53e4fd5928e 0x251c2288b6a94fb 0x1c2c0be8fd496d7) (w 0x2e9a7eac517070e 0x118c20f892d09a6 0x2a5440885fb12a2 0x8c6624fd79cd6)))) (q (q (q (w 0x342a7ecc2ed0a16 0x18727edc16d00f2 0xc6459986bf0a6e 0xdbc11f81609fbb) (w 0x1dda7f0c1af1fbf 0x164c0b04fe387ea 0x1edc56589129fcb 0x3f9e2d78d5d0e1e)) (q (w 0x19e43418af91665 0x1afc2f586868cf3 0x140435a85ee95f3 0x13f42f68b769fd3) (w 0x363c57c86771fd2 0x17da7f4c67905d2 0x1afc5ef82e309fa 0x3fa4340867b1666))) (q (q (w 0x13fc2fb46798cf2 0x1d8441a4bdf85c2 0x20b27f4c5bb0ec3 0x1ac413881f0e0e) (w 0x3fa47f5c7bf0e02 0x3fbe09988e89fdb 0x98c7ee4ff1914e 0x2bd414a81bf0cf6)) (q (w 0x39da7f9c2450cf2 0x5f47f68ff58a4e 0x3ef47cf8d2c9fef 0x35747f38a951f3f) (w 0x3fee0df8a7d1ff3 0x19dc51180bb0591 0x3e441b6866517fe 0x209c7f1881e9ffb))))) (q (q (q (q (w 0x16bc6ae806b089e 0x19fc5974fe382fa 0x364c5058bff1266 0xf0c2268fe31ffa) (w 0x3d42d7824515ea 0x1c2c7ea86cb11ba 0x6fc1318ff69ffb 0x1b247fe827b052a)) (q (w 0xe1c7ea88dd1fe6 0x275a7fec0c10d96 0x1ec41ce4fff88fe 0x400e53e819f2003) (w 0x241c3168211114d 0x11e43eb89570b9a 0x113c22687b707ea 0x35747f38f9f0b6e))) (q (q (w 0x2bd41e18fff2006 0x5f407a85af048a 0xa547fd4f9f8182 0x1b247f98ffd1f3e) (w 0x23740be80f50b5e 0xe1c7ea86cb0e16 0x1a0c55d4f9f8182 0x79c3418a4e9fcf)) (q (w 0x3f9e17482ed1fce 0x11327f9cc450a11 0x3e7c7f34ffb9266 0x1c2c7ea824511ba) (w 0x3f9e08f81609f3f 0x11441b78055127a 0x11347f184e109ba 0x36046698fff0aa2)))) (q (q (q (w 0x2c0df8b2f0a1a 0xf0c66a85f50cfe 0xc3c0be80f50b5e 0x3a47cf82e10632) (w 0x1c2c06088dd01ce 0x334e1c38fd50d96 0x3e427fec4b11445 0x10947f24f91861e)) (q (w 0x2c02a844f1b0e 0x282c0df80bd06de 0x3d42d7844d1fc6 0xe1c2d78ff89fc7) (w 0x5827f2c17d01ea 0x2c531836f00aa 0x139c2718a0b037e 0x3f8c27f86871306))) (q (q (w 0x3ec406088dd0b5e 0x334c2ec8f911fca 0xb7c46e80e901ce 0xc3c3658fd50182) (w 0x1c2c3648f9f0632 0x3f8e7fe844c99a7 0x3f8a7fccabb0786 0x3f8e5378a4f078a)) (q (w 0x2cf42288feb0b75 0x14142868551074a 0x9b47f1827b0d06 0x9146148ff912f6) (w 0x5f407a83870b5e 0x2374669870b0d92 0x3f543658f9f0632 0x33a433f89568aa3))))))) (q (q (q (q (q (q (w 0x291a4bdcabb0786 0x29bc1e28ccf1ff6 0x9ec7fb4b3d85de 0x3d41c385af167a) (w 0x3ec4122870b0d96 0x334c46e855112f6 0xc3c3858fd50d92 0x3c7a2a8cf9f0632)) (q (w 0x4cc40f4b3d84ce 0x334e0b6806b104e 0x2a2a8cb3d0aa1 0x3e7e0738ce981d2) (w 0x2a2a8c6cd0aa1 0x39247f1c70b187a 0x91457a8fd511ba 0x103c4004feb8632))) (q (q (w 0x1c2c46e8e490016 0x2bd400f8feb0daa 0x15447ea82451b1e 0x67c6a04feb8632) (w 0x18bc7cd80530112 0x37bc0058bc50c6a 0x1b3c59983190bee 0x35062268cfe8c5f)) (q (w 0x3f747fbc26d0cca 0x3a427e862f1fbb 0x1afc2d7824511ba 0x3f72317cb330632) (w 0x177446e84fd0bee 0x303c59986bf0c5e 0xb8c15182b70576 0x3f5418c8feb013e)))) (q (q (q (w 0x3f8c57a462f8aa2 0x237407480e7048a 0x18d44004fdd9faa 0x3fe607a8fb89fd7) (w 0x5f438cc71919a5 0x3f7418786cf1f62 0x3f6a7eec0c1070e 0x9b467f4fdb870e)) (q (w 0x2ffc332844c9ff7 0x3f5474a8ffd8786 0x9b4802c5510bba 0x400c7a550079ff6) (w 0x4026060817d19fe 0x14046c9856f1351 0x23741e18bff188a 0x2bd480390090daa))) (q (q (w 0x17743178fd5048a 0x3a527eec5511fba 0x3c7a803c5dd19aa 0x402e18790099f62) (w 0x1b3c38c4fdd9fba 0x3040be838704da 0x16ec22d890c8e33 0x1c3c3db8ff9119a)) (q (w 0x2a7edc17d1fb6 0x40362258ff98822 0x3e6c044819f1fb6 0x91446e80e90e32) (w 0xe7431780c11faa 0x27c15182e31e06 0x1c667ee82df0aa2 0x19447edc13d0ae5))))) (q (q (q (q (w 0x11341dd84ff0016 0x16dc2dd857508a2 0x3a44a28ff5013e 0x33fc80386d51d2a) (w 0xe1c2d78fb504da 0xb7c7ea817d01ea 0x27c15182e31e06 0x5f47a545bb8aa2)) (q (w 0x25147518fe4928b 0x2240cf80e90016 0x1c642dd8f9b11ba 0xb8c1518f03073a) (w 0x18bc7ee809f05be 0x15447ea82450182 0x113461d8fd88b77 0x7d4332802311ba))) (q (q (w 0xa4c6fc8b331bde 0x1b3c13181bf0576 0xc6417482ed048a 0x3cb4271869e8c5f) (w 0x26c0538fdf0a16 0x6fc15185ed0146 0x2dbc7cd81af18ca 0xc6417682e91df6)) (q (w 0x14b4559850a8e33 0x37e459985ed11ba 0xba417682bb0526 0x142c46e49458632) (w 0x319415185ed014e 0xbb43178efb128a 0x3192317c31905d2 0x3fda4a2c3191bf2)))) (q (q (q (w 0x2ace1228c050046 0x193c60780890871 0x2c02981bd056e 0x15bc2b28bc50546) (w 0xba42858509014e 0x17b446e86d50632 0x2acc77d871903c6 0xba4176862f128a)) (q (w 0x18be2d782450632 0x237455d83c3197d 0x2aea38cc2e90526 0x1c6415188dd014e) (w 0x288a38cc6cf05d2 0x8c22688dd199e 0x91467f871903ce 0x16ec1768fd50aa2))) (q (q (w 0x844671471984da 0x2ffa559c89711aa 0x2c20789a90cca 0x31fc0f34c3b83c6) (w 0x9141498ab31876 0x79a559c5dd0382 0x237400384b71576 0x91436a8ab30546)) (q (w 0x1c647fd82e905da 0x3f542a885bb070e 0x135451147199f22 0x2aec1e1844d0a12) (w 0xbbc14990089567 0xa4e2a885bb177a 0x135431a89331351 0x2aec1e18509188a)))))) (q (q (q (q (q (w 0x18bc2d788dd0e16 0x3d47ea85510b76 0x116c46646358e32 0x135436784c29267) (w 0x8c46e8a3f0a12 0xa4c31a81e7000e 0x3f542a885bb048a 0x18d61e18ff28527)) (q (w 0xa4c46e85dd0e16 0x15442dd862f0e32 0x20d251fc0f51faa 0x24344a38c3b88d2) (w 0x24b46f586b2997f 0x8444834f919022 0x7046718fb5914e 0x3e444864fd985da))) (q (q (w 0x3efc7efc9131fbb 0xa4c51f8fd905e2 0xe1c2dd862f0e32 0xa4e2a88fd501ea) (w 0x2cbc5d68ea11351 0x2ffc62289571b26 0x7d22ddcde90786 0x18be54f8bbd0046)) (q (w 0xa4a38cc1bb1ea1 0x1b448024293967a 0x3ffc46e4a3f8526 0x28fe7ea8ffb147e) (w 0x28fc80582631eb9 0x22fa51fc293048a 0x5b403c8859024e 0x35742db87bf12ca)))) (q (q (q (w 0x30467f90030da6 0x2eb618c83870b5e 0x313441287bb11ad 0x17e42f682991c6a) (w 0xc644a282e905da 0xd9c76c8c0e988b 0x216e4678a8d10b6 0x2f421684311fcd)) (q (w 0x282c24b8367127a 0x3e6c22681af08a2 0x1b02546c5af16de 0x2f141d38b2f09b2) (w 0x39c546844d08e6 0x2f1c369885b0786 0x177462280c1175a 0xe1c12283190da2))) (q (q (w 0x17742dd88dc90b7 0x18d446e4a8d8da2 0x1c2c54686d10bba 0x3f540be80f510b6) (w 0x216e51f82930aa2 0x18741d183ed17b5 0xc6457a829118ca 0x2f6e71a8af4975b)) (q (w 0x2eb45ed82f11fbd 0x9144b589951fd2 0x5f41c38a3f10b6 0x216e59e82930aa2) (w 0x363c34c85ed1705 0x1b045bb8e23037e 0x4ec0b04b3d8632 0x8fc27184e7035e))))) (q (q (q (q (w 0xd9434f8c0f04c2 0x39c0058b3d037a 0x16bc3698da11792 0x2cf618c850d0d82) (w 0x39145b784e71fc1 0x393c71a834b1e52 0xc643608b3d05d2 0x3ee428685af048a)) (q (w 0x216c149855101ea 0x13645c14b3d947e 0x23745edc3c3165e 0x311618c86c10da6) (w 0x2a346d0c3c30a11 0x16bc59e8c451b32 0x1434149855101ea 0x2a3651f8fd510b6))) (q (q (w 0x28fc5468bad1f7d 0xa4c2a880f5048a 0x3f347df455190b6 0x3d4149885b0aa2) (w 0x15462fd894e8527 0x216e17381f315e9 0x226251fc3c312b5 0x328c75c4a8d9a66)) (q (w 0x3743658c92967b 0x1a5478182e915f2 0x2be618d8bed052a 0x2eb601084fd1505) (w 0x18546c7867b0d7d 0xdb47d94c4583b6 0x2be41b94d33837e 0x303c11e8d33167a)))) (q (q (q (w 0x214257ccc4502de 0x1b2c7e04c458526 0x3a8655683870b5e 0xe1c2d78b3d1f81) (w 0x3a863658c451d42 0x9a413386cb1fd9 0x3a840ed82e704f6 0x34ca750c6c9070e)) (q (w 0xe7411e881904ce 0x328c0df4d3382de 0x5bc59e839c9db3 0x3c0c1088f70967b) (w 0xe1c1b9886310aa 0x20b4774881e9ea3 0x2cf40ed826705ce 0xd4411e8d331ea2))) (q (q (w 0x5bc0bb8181073a 0x2cf636482931d42 0x34ce1c38b6b1e95 0x3a866518eb91559) (w 0x38640608d3311b9 0x3a841b982b705d2 0x3c7c0d2839d047a 0x36d2699c29310a2)) (q (w 0x5bc1ce823d1db2 0xa4c2d788511a66 0x3c7a59ecb3d0e32 0x3745484d3384da) (w 0x3ae63068b769523 0x1ac40c8fff1f71 0x1412774c5af1b32 0x3d460728e190d06)))))))) (q (q (q (q (q (q (q (w 0x3cc628a8f3111cd 0x3a847c98f511d2a 0x1b2c1348ee904da 0x143475c8293070e) (w 0x9b440c4ee9967a 0x3946df4f5180d6 0x3945598cfe9ebb 0x3e4c1c38f3111b2)) (q (w 0x143475c87191d42 0xa4c3678f5104da 0x2e6a559cee9167a 0x2e142828031095e) (w 0x3a52798c0e51792 0x3a8479889130a2a 0x177436a8c4504da 0x3ae477487191566))) (q (q (w 0x3a82559cb3d0a1a 0x282c6a04ee98e32 0x3e746d5869f0bda 0x303c11e8ebc9a83) (w 0xae408c4ebd834a 0x27e2798c2a30062 0x3864282811709b6 0x3cec7a149f981ca)) (q (w 0x3a8436585af1aba 0x2cf42868c5f10a2 0x3a541498af9070e 0x9841b946798cf2) (w 0x2fb433c81a5181e 0x143462f88511d42 0x350233cc293167a 0x2ddc36082450b5e)))) (q (q (q (w 0x19e45598b3d0a1a 0x1b044288ea11d7a 0x2cf4286829318be 0x66c0188b9a8cf3) (w 0x12c40ed8f5d0782 0x2f2428282ed0a12 0x14547d58e9501ca 0x6fa559c50d1cee)) (q (w 0x2e6e6518af984ce 0x145446e4d4194fa 0x3cee4fc89131d7b 0x2acc62281a51a82) (w 0x19e459e850d0526 0xf040538f309567 0x38645e485090a0a 0x3eac28a8e9501ca))) (q (q (w 0x2f2638c850d1cee 0x21440d28ee91e75 0x143433c8ab31792 0x36aa33cc293167a) (w 0xadc57a4ab3962a 0x2f2601181e6967b 0x36aa6a0cdb316dd 0x5626ebcaf51bae)) (q (w 0x375a774c043008e 0x283e1338af5141e 0x2bd4798c295037d 0x6941ce823d048a) (w 0x311433c8f1f04ce 0x3c7c0d28a0e9e77 0x19e41228c451e76 0x19e418b88508cf3))))) (q (q (q (q (w 0x1b441946798526 0x2aac42e4a0f9196 0x371c4744f3b956e 0x341c369891110d6) (w 0x1b344898679070e 0x19e27a1c679188a 0xd9c6074f518d9a 0x3d760b78fb3109e)) (q (w 0xd8c1b28fcd037d 0x21a27cdcc0f1ee3 0x3d7418b8f9b15a6 0xa4c7a1816f02ee) (w 0xf0c67f42938cf2 0x3944fc8509034a 0x2a54286851511b2 0x357414986cd070e))) (q (q (w 0xc5c56985af0da6 0x17c27a1c679188a 0x2b327aec1db03fe 0x39428482ed0046) (w 0x2a54286851511b2 0x16bc12286d31aba 0x311418b8ad3070e 0xa4c7a18f510cf2)) (q (w 0x1edc61888dc8527 0x3af465f4c318e06 0xc5c5698f929e87 0x3d4633c8c450526) (w 0xe741b1836515f1 0xc5c149816f1ea2 0x1532149c679188a 0x2a2a6c4df09fa)))) (q (q (q (w 0x372c4a34679881e 0x3d463408f5c988b 0x3eae425851711ad 0x3ee641d8517112d) (w 0x3f227e0c0490dd9 0x109c2b54fcd8f6e 0x38361028e0c8ad7 0x3ec2519c2cb1465)) (q (w 0xe0419f4fd584ce 0xd061c08340867f 0xcf21a1c3810685 0x169469b433d8702) (w 0x2e262d38b889a6f 0x351a6fcc3131bf1 0xe145fd4d47813e 0x394e0dd8e5297f7))) (q (q (w 0x3a0a72ac3271ca9 0x1b9c1ca4e8386f2 0x167e2cf8ac89fb3 0x2cb2564c6191e21) (w 0x13546f64b2d86f2 0x31461c08c509bdb 0x3aca50ac2bd1429 0xe145624eb38332)) (q (w 0x16ae2d58ac6958b 0x1ee2563c38115b5 0x1ba44cb47b98dc2 0x16862d0899a932f) (w 0x1eea37ec3830df9 0xde474847bb8dca 0x2b6e1c08c569337 0x2c4262bc31918c9)))))) (q (q (q (q (q (w 0xe1c76e45a38b46 0x2ff65fe8c329623 0x39e22cdc59b1b8d 0xe0472b4c33870a) (w 0x371e1bd8fd898cb 0x3b6a2cfc6e10b3d 0xe1456c4e578706 0x16962d28d7a870b)) (q (w 0x2f823d0c3810f41 0xe0438343e787ce 0x265e1c089968e0f 0x2b3a4cdc6e31335) (w 0x5dc2cd4acf86fa 0x123e1d1848e8b37 0xe745b783631731 0x209c560883295b3))) (q (q (w 0x36ca412c831104a 0x17ec3dd4ac19f3a 0x1134503844e97c3 0x35ee14988f4940f) (w 0x49c45386d311d1 0x25947e38f21024a 0x6a474a83870dba 0x5bc6bd81a30356)) (q (w 0x20cc28e88189b67 0x3a4628e88509cf3 0x289a76dc1251ce5 0x32455b4edd8526) (w 0x6fc1878d4e9e23 0x153a7e3c26904c6 0x225a7ecc5c91656 0x13542b94fdf90ee)))) (q (q (q (w 0x3246ff896a9fc3 0xe1c4688d99108a 0x38de14c8e369fcb 0x237441a8b6d10a1) (w 0x166471b8fd3023e 0xc3c53c85c71656 0x2db64b586ff073a 0xe1c5a8cb5111d1)) (q (w 0x163c76785c49fcf 0x3b3c0a48cfe9d9f 0x8fc11c8b6d1fce 0x1bfc18a824504e6) (w 0x3f941ce838712d6 0xc547d88db30526 0x2db66d9839d061e 0x3b3e41381791085))) (q (q (w 0x2d427f2c1791035 0xe1c5a8c96b0dfe 0x2db65b683671fcf 0xd8c1b28af91e3d) (w 0x2be66d98b6d16fa 0x229c47480c91669 0x98474a883510a2 0xe7418a830f037e)) (q (w 0x25ac37f8af91b66 0x9146a04b6d870e 0x2df418a81be96fb 0x2be47f3836d06de) (w 0x2d425becb6d1b66 0x2df413383871952 0x2b045b74b6d96da 0x2db46d98317048a))))) (q (q (q (q (w 0x15d46364ac195f2 0x1284453886b1da2 0x203c4e78ed911d2 0x2b0413388dd070e) (w 0xc5c1ce823d11ea 0xa4c57c8b6d1b66 0x5c44354ac19222 0x2db60b8886495f3)) (q (w 0x2ada5bec6d31581 0xdb46a0c86b15f2 0x214445381bf0192 0x25ac37f823d11ba) (w 0x99c5be8faf070e 0x2ada5becdb31e3e 0x3e745cc4fe782e2 0xc5c1ce823d04e6))) (q (q (w 0x3fa655785c89733 0x3b442c285871ad2 0x9146bd8b991fdb 0x2b066d98b7d1582) (w 0x2df655c81711fc9 0x14fe2e2853f1745 0x3f62560cd331581 0x7fc62b4a6b94d6)) (q (w 0x400c1b94b998376 0x35a421a8a929fcb 0x278c35f8e0d1ba6 0x78c18c86c10a7a) (w 0xadc1628f0315ea 0x9146bd8b6f1fca 0x2e646078f71047a 0x10d65608db30632)))) (q (q (q (w 0xadc1628ac90d7d 0x18346eb4ac98632 0x2e6421a8ac918ae 0x2b0418c8c0f1ee2) (w 0x238221acdb3048a 0x2b0627a8c4b075e 0x172253dcdb314f5 0x402c1ce4a6b94d6)) (q (w 0x229a53dca7b1b66 0xdfa564c4350d9a 0x2b241c086dd1f6a 0x29ec1cb86cd06a2) (w 0x10d621a86c9086a 0xa640054a7b938a 0x315e14889c09593 0x1b445e8515191d))) (q (q (w 0x12437688f5104a 0xd3c08f81451ebe 0x96c62b84951c8e 0x385c45148259aba) (w 0x226c42a8899112e 0x35744898381104a 0x228e7a188f4904b 0xe6c0b78913104a)) (q (w 0x369c174482584b6 0x388c24a8e4705ce 0x229c1c08cbe892b 0x66c6cc88f5092a) (w 0x93c1cd825b104a 0x10d443d8a7b02de 0x315e36988a6904b 0x5bc62b83811145))))))) (q (q (q (q (q (q (w 0x10d443d825b104a 0x177471088259226 0x315e21a887b14f6 0x227440f8be11135) (w 0x226a5f0c3811142 0x2f84647c8970a2a 0x5bc6184cbf8702 0x18de31b89ee9863)) (q (w 0x315c41281df1bd2 0x209653d843510f6 0x315e415806d1185 0x125239ec0030e79) (w 0x14744234495849e 0x3a4446e4da791a6 0x21ec1cd84949b67 0x20940d48a7b086a))) (q (q (w 0x21440928a8e892b 0x21ac706c38111ba 0x229c1c0896b0dfe 0x3241c08f469c2f) (w 0x236c42788a510d2 0x5bc24a8e169d23 0x125641281a90346 0x228a412ce2110f5)) (q (w 0x228a7afce0f1c16 0x5bc7058e17034a 0x29ec4898e0f1952 0x3c4443248a3892a) (w 0x383c70b4f719096 0x228c0d181a91c2f 0x12560b78a7b092a 0x1254451c25d10f5)))) (q (q (q (w 0x382443d4495886a 0xdb41b78de294f7 0x9546e8839c9c13 0x21ec12a8e0f049e) (w 0x23d27f9c435092a 0xe744898f5f0312 0x62612d82551bf6 0x6fc4f3830f0739)) (q (w 0x2ad24f3c24f04aa 0x25ac42f889b0dfe 0x20a255accbf1e86 0x244a7a1cf931f46) (w 0x28540608f43156a 0x62418b839d06e6 0x62612d824f13ce 0x9540c48dfb2001))) (q (q (w 0x10d443d8ff3049e 0x99c56c4189892a 0x385c0bc8ab8956b 0xe7412a825b106a) (w 0x125421a887b1bf6 0x9546fd839d0f62 0x125421a887b049e 0x112c2a28c109573)) (q (w 0x114446685c70b92 0x20d43f286a71a06 0x2a1a353c5fb0e06 0x20bc6868ad982e6) (w 0x229c1c086a710ca 0x17246d6811c8d4f 0x280c1c08ad89b5b 0x1a9c430882b113a))))) (q (q (q (q (w 0x3040708dad0a1a 0x9541b982c3142a 0xc5c1ce824f04b6 0x1a9c1b689c68d4f) (w 0x3fcc43d89e70312 0x2ae418b839d086a 0x5cc7a346a7892a 0xdb450a88690182)) (q (w 0x34540df88330702 0x3d418b839d0d4e 0x95412d824f1572 0x16bc24a83890596) (w 0x10d47f9887b0312 0x23d20c4c4351146 0x2f843658d5d152a 0x1b346cc887b04b6))) (q (q (w 0x30c224ac4350312 0x2cd447246a796d6 0x17ec41a88a11096 0x234c35388ea942b) (w 0x1ff437f86ad142a 0xb24381896b0d12 0x30407686cb0162 0xa5417382e903ba)) (q (w 0x5bc5f084950e4a 0x1b3443d825b0736 0x12566cc84350312 0x229441983811f4d) (w 0x366424a88f31216 0x1b3443d825b02de 0x35da24ac4350312 0x36dc376844d0d2e)))) (q (q (q (w 0x22541d485d90d0e 0x1b2c36480090142 0x7740768e1f13c2 0x17ec17382e90382) (w 0x20ec7378877052a 0x225c45081bf113a 0x1b2c5a846978702 0x68c74886978d2e)) (q (w 0x9541cd816f092a 0x624366887b049e 0x281c6fb4495886a 0x114423483a907e6) (w 0x20d42fd865f0bce 0x1f943e5890d11fe 0x40408287031022 0xa5417382e90382))) (q (q (w 0xe6c0b78cbf138e 0x21ec12a861b04b6 0x6a421a81890d9a 0xb9a080c913092a) (w 0x40471081df0d02 0x62443d839b04aa 0x1542080c399086a 0x3c4443044959b66)) (q (w 0x1a9e469889d108e 0x225e46b8f711141 0x27860c486cd1c15 0x1a5a503cebd11e9) (w 0x1b3443d8255049e 0x125234bc189086a 0x244c47f869705e2 0x38241ce449593c2)))))) (q (q (q (q (q (w 0x10d443d84951bf6 0x212a24ac90d0202 0xe8c7b5469796da 0x1a1c36584bf1926) (w 0xa541618a911a32 0x96c12a839d058a 0x176424a89c7062e 0x21ec364810113ce)) (q (w 0x228a080c189086a 0x3c7a080c101086a 0xa4c47a81898356 0x2be4428443590f6) (w 0xd8c55a81be892b 0x278621a839d06ca 0x135c5768eaf1e3d 0x17143698d5f1a8a))) (q (q (w 0x10d47098fdd0a1a 0xbc414988f50202 0x28547d78e76942b 0xe5e21a89e1072e) (w 0x163c2c48bab074d 0x278653b85c90b8a 0xe9c71b80bd1a71 0x14ac29881bf0472)) (q (w 0xe74187831513c2 0xa4c1cb88f506ce 0x2f6080843510f6 0x217a1cbc1ab19fd) (w 0x1b3405e4a1582e2 0x92c4d1834e817b 0x388c69d8e4905ce 0x95412d8399035e)))) (q (q (q (w 0x6be05e8101049e 0x20b24d1c06d1055 0x24644664ab580da 0x247c3f28d030cbe) (w 0x37ac41a85cf0bca 0x2434488890711fe 0x92c1a781450092 0x388c72482e70382)) (q (w 0x40412a83990da6 0x68c0d580bd049e 0x29ec1ce4145835e 0x37ec05e8245028a) (w 0x2f636886cd017a 0x14d40a2cd7b10f5 0xc5c569843513f2 0x37520d7c101017a))) (q (q (w 0xbb414881af049e 0x2f418b8e1901ca 0x7cc6eb40bd8202 0x6ec59e41af9b56) (w 0x246621a839d035e 0x119c008868b1819 0x19c457f85e50c82 0x173c6b88d030cbe)) (q (w 0x241c47f8deb106a 0x1c0c3f284eb1222 0x1fb448688110f96 0x37ac6de4467901e) (w 0x29ee488890711fe 0x96c080827b08cd 0x2ae63c083b688cf 0x1a464285e507ae))))) (q (q (q (q (w 0x22842e7894d00da 0x242448088f9105e 0x242654388110f96 0xb9c06081c114f6) (w 0x13ac0b7846705d2 0x20443e5891904b6 0x119e05e81011c16 0x241a34bc6971211)) (q (w 0x17ec2f289110b9e 0x70406086971213 0xdb478188ff05d2 0x1f2c233839d056e) (w 0x13ac3928e0b1022 0x40405e891904b6 0x2dec2f344679226 0xa8c0e082e3014e))) (q (q (w 0x243234bc2b71b56 0x20443e588ff1212 0x39417681c11c16 0x244c05e810108ce) (w 0x24260d189e088cf 0x142448cc0c11fcd 0x2bfc48483a910d6 0x229c7df85cf11ea)) (q (w 0x404488890710a2 0x1f2c36e8965062e 0x382c7ee850d1022 0x243423382f1017a) (w 0x382a233c91311fe 0x35044284909817a 0xbb40d481a30182 0x9241a881c1073a)))) (q (q (q (w 0x23d44b2873906fe 0x1b7414988a71f6a 0x21440608b3493c3 0xc6c41a82e911d2) (w 0x1c9412d82950d96 0x21ec36e8965114e 0x2f4080890913c2 0x8441bf446788ce)) (q (w 0x11442e488f486ff 0x17ec2a8865f0a1a 0xa4c47f87030fca 0x2f4392887b10de) (w 0x119c1cd830f05e2 0x2426696885e88cf 0x119e48984671219 0x17224f0cf9d035d))) (q (q (w 0x6ac47a4a7b8922 0x278643d89e10526 0x2b6647a8d5d1c61 0x1ef41a1835b0431) (w 0x1bd4174873104f6 0x19c03480c10186 0x2b640d488511fce 0xe0436e870112ca)) (q (w 0x21ac474812902de 0x35745654129914e 0x6940d5885111ea 0x9143678129106a) (w 0x1edc311816f13c2 0x229c1c0890d0e06 0xba448c88508253 0x4a41ce86971c32)))))))))) (q (q (q (q (q (q (w 0x1b7440889650f96 0x229c1c088ff10d6 0x4044868deb0d92 0x1722094c467017a) (w 0x23d41cd81a59652 0x3e443f2850d1f7e 0x37ac45383811d52 0xc5c17880bd121a)) (q (w 0x12d42e441298252 0x3c1a1adc5311abe 0x30ec32f46978376 0x67c47a87318bf6) (w 0x243475487e50346 0x6ba48cc8ff114e 0xe741b7836d1bc6 0x68c0d241af9232))) (q (q (w 0x1acc2868fbf11ea 0x1ff40d782f1062e 0x37ac4538ea90fca 0x1b2409480bd121a) (w 0x16ea05ec91308ce 0x2ffc66a863503f2 0x6967a688cc8253 0x2f436885dd0252)) (q (w 0x3d7471041af8202 0x2f436885dd035e 0x4a41cb88f4835f 0x4a20fcc2930bba) (w 0x6ac18bccff1fd6 0x2f408081f911ea 0x33fa0fcc87b0526 0x1c621cbc5dd0252)))) (q (q (q (w 0x18dc2ee4467862a 0x119c0fc85bb9c42 0xcfa0d7c0bd035e 0x9546f441f9824a) (w 0x18d60ef82e70d02 0x2f40d784350736 0x6fc1338edc835f 0x13f453b8a7a8c6f)) (q (w 0x7fc72785f30782 0xe7411e8b6f03b6 0x21ec31b81bf04ce 0x1b441b185dd0252) (w 0xe7411e8101017a 0xdfc78b43c1835e 0x17740948f490dba 0xadc7248fe310f6))) (q (q (w 0x21bc7e8837303c6 0xd4411e83c110f6 0x6bc05e8101073a 0x35a45268a7286ff) (w 0x3eb41cb43c18906 0x21ec080837f017a 0x27a41708a548907 0x188438583c30bea)) (q (w 0x120c36788f51abe 0xdfc18a887b0526 0xdfe0d780bd0202 0x3bd475789e91a99) (w 0x1b2c47a870b0786 0xe7411e83731f3a 0x25ea1b9c87b0526 0x120e1e185f505c2))))) (q (q (q (q (w 0x23d41ad86210e16 0x21ec1498373062a 0x2f4080837f0d9a 0x2f40d789e7035e) (w 0x5160d18144835f 0xc3c18a8fb11e49 0x17740948145073a 0x40436886cd06ce)) (q (w 0x4020a2c1af017a 0xc5c05e887b072e 0xc5e08080bd10f6 0x119c1ce836d1fc9) (w 0xc5c1308dd104c2 0x5140d780bd08ce 0x3d445804145886a 0x275a18bcb6f03b6))) (q (q (w 0xc5467f84831b26 0x21ec05e8101062e 0x374413090008203 0x514080826704c2) (w 0x16ea080c1af086a 0x51608080bd04aa 0x51431a839b13cd 0x21e205ec0bd0202)) (q (w 0x2dca080c8cb00f2 0xc3c65241458a1a 0x21ec69980bc835f 0x36c44eb8cfe861f) (w 0xc5e1e18ade862b 0x74a18ac26d0629 0x1c6c39d87290002 0x2f412e830e8003)))) (q (q (q (w 0x235c28a88ee817b 0x323c452430f9216 0x173c0608b9486b7 0x24244268849156e) (w 0x294c2f443738a1a 0x142424c83a90cea 0x70464d437f8a0a 0x10d614c8e48872f)) (q (w 0xdfa233c1810b2d 0xa7472444838b9e 0x16ee7df8fdc8b2f 0x1f422f9c0e71399) (w 0x7dc0f346358612 0x64e0c9882083ef 0x22ec31bc30910a1 0x224c0ca883a8e77))) (q (q (w 0x242605e8d1c90f3 0x29ba2ddc73b0b75 0x16ea39dc29901ce 0x224a2ddc0bd1212) (w 0x2f448cc38106fa 0x35ac329844a92f7 0x2522329c2270822 0x25446b8868b0c86)) (q (w 0x1b4447f8911120e 0xc1c181846108c6 0x1c0c7ee8e6b0fca 0x2f448488bb0306) (w 0x39424149cd921a 0x244450389070907 0x14342d786d111fe 0x20443e5880f0fda)))))) (q (q (q (q (w 0x279e0c188ba93c3 0x16ec48489e11399 0xd5449449cd8d9a 0x25442698775036e) (w 0xc0c230846311fe 0x3f747358a95060e 0x246445d88a70306 0x254648680bd139a)) (q (w 0x278617780a71779 0x1f2c529c9f711fd 0x70428483a91022 0x394286850513c2) (w 0x16ec48c851511ba 0x24344e680bd12a2 0x70434182ee94ab 0x23fc40887cb13ee))) (q (q (w 0x39428285090752 0x143428a88dd1232 0x16ec4e68a5512a2 0x38622ddc90d017a) (w 0x149c455883d1396 0x166c42649518a2a 0x23ea4e5c8371086 0x166e43088e10b36)) (q (w 0x22fa4e6c40d0dd9 0x20f252ac89515a2 0x66408941938326 0x141446e4a738156) (w 0x2a53dc50d0a2a 0x2aac6974acb813a 0x2b6606080e51f7a 0x16d256fc19902b1)))) (q (w 0x60c45445b58306 0x2ca60c188b09603 0x22cc4568e011151 0x3dfc232807a966b) (w 0x1bdc378877b0e0a 0x3dc00f019e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,6937391252185562137352696987500616),(12,900812294585450633),(21,65288746528717261354746001),(61,1427379737884518933288799112719225127109320714),(75,66801121396443998319747208),(76,8117414157133615882380),(94,1116998822741934174),(98,1841985993033531402),(109,118477903405421912725274630),(119,117659959230615),(120,12618009843415447429145),(128,136353267695736),(148,74962330121229603585056975),(154,27202970889757340920266758),(162,118207567044691),(163,119859250954395),(164,123709286916303),(171,8302030241399372595339),(196,123708011454511),(201,7084234350619175419937),(210,1687726),(215,869295345544462493),(219,222104838832168),(226,31131758528153741401669642),(227,13208413748962376736809),(229,111829918476942290041921591),(242,8523413684433464967302),(250,599232499111764944048062873734),(251,1035923583015133318),(252,1414163272303001629),(267,17531121683048928624328710),(289,544755278406032920444406988938),(314,131954281660560),(315,8154447284910453022918),(325,207996898847108949220239237138),(327,34456525915544701768908806),(329,7121267441558950232111),(335,7121280982050149761170),(344,1819518574713471015),(389,36269877760486248263516184),(391,9150666047630171045977),(394,8892371098751414575151),(395,1085494518890553551),(397,1094492919233421465),(406,136901614207129),(414,1414163272303001642),(415,1414163272303001626),(416,1414163272302936090),(417,1414162721943142426),(429,9150593984536695742522),(431,2250764014361208225820),(441,17979372730643944007965138660545620027434573257322845438214168),(443,96718788228419618550841369),(447,7505377983709173572520184189345890),(450,1396163716999209010),(459,1053944579131260967),(463,220457719136328),(469,26297235985448724523532298),(472,1540279456911450119),(480,8302003221998886633617),(499,136905439715529),(513,32039965665507386935296006),(514,56831271429371022594851252093598687308),(524,21270102386402158194595728658384011311),(535,130306356682952),(538,968376736571383955),(539,1085496168627699853),(556,34155512103393492074094668),(563,12987016787982040104977),(566,33853022367048455967801360),(571,1121528814205788361),(577,7505377983709173572521833456820327),(583,1008923428546789520),(585,1080987069898670224),(586,10470228001),(589,27506272503542194532073478),(602,1094495120404390089),(616,931043344366741608341088698420),(641,8080646800015084404883),(660,36271058496239748084465688),(671,1085491220019675289),(676,1121523314298642585),(678,74054971570132142487961751),(680,316949224232528776009641082936),(682,316941969976580766388065665049),(689,66801232180508277658476745),(691,133055739748507),(693,128657693171867),(703,1837521980522823709),(704,3431499767861029175324),(710,121510733349021),(714,123160135155868),(715,1094492919300546707),(717,4908912642393988647186809716457519),(718,12618090910408166268998),(719,12987052816778052313120),(720,316941969902744236751417720854),(721,856757874586225719177231654945),(722,12765628834750780792858),(724,284758853980834210783664201807),(725,3247018808627060539418),(730,105563586043937),(733,614090803521051997115515674718),(744,7504788693721075031186426613301288),(761,986407080079843475),(769,1612398074985767010),(771,14462751814677760114728),(772,36271648864101102147436584),(773,891425031574052344718489354278),(776,1085494518957400233),(791,599232500034174211926862971030),(794,299615645461891771488432029721),(795,83571004416057),(803,4021867631414115401768),(808,74962293200719307437859016),(809,8855495627750747005067),(812,911193692718559914615343013959),(828,986402131471908998),(830,134704335896755),(839,4132561606655254822952),(840,112443752355270242096021554),(843,8929061902373466005673),(851,5801338663746843256998559864307744),(855,1639371844329496620),(867,1121523865061097589),(878,237503102304318),(885,213856219643910),(886,1035945575932575878),(887,216055242899462),(888,218254266155014),(889,213308745809960),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,3449143),(894,31435871654542306642878486),(895,3514655),(896,3547451),(897,227057741840446),(899,11585037213481465954351),(900,3547417),(901,1687599),(902,3547421),(903,3383583),(907,1121530462063755417),(908,8929264565456276480169),(909,216057524879400),(910,220455571390504),(911,129205167055014),(912,216059672625224),(913,3187043),(914,12953485487),(915,6125540258811161372207884248891432),(918,3186987),(920,111226488643366392764883041),(921,18740416487086828525240342),(922,3481903),(924,3547439),(925,69521167570066619963170950),(926,17531416866987303042629638),(928,134705007132872),(929,3383607),(930,2974007),(931,15637840044),(932,129206509420683),(934,3547447),(936,8634085096041432768608),(938,316932297389292601654840131610),(939,3416379),(941,2842939),(942,13208332681418425950255),(944,131951059804241),(946,1288077325875019802),(949,240188780772721979184090939424),(950,3547457),(951,3187015),(952,3099395317538511470598),(953,218258695880776),(954,222656742391880),(955,3394610777814538125334),(956,64685206127272410331078795),(957,224306009833544),(958,3210003717241516040217),(962,2842959),(963,3481935),(964,3514703),(965,9150639005139001606187),(967,34457559077345613054541842),(970,3383639),(972,3449175),(974,3514711),(976,11585037196439035723823),(977,3383643),(978,2842911),(981,3514715),(984,869298643475431581),(986,576509136654090295),(988,299616551934922587820161171488),(989,34155991763781452579471377),(990,4722789854223926706202),(992,1544791853705740358),(995,34155991790803599562948646),(997,3449191),(998,11585073225236054728730),(1000,299615645461891771489036132384),(1003,3383659),(1004,3416427),(1005,3481963),(1006,200662080110598),(1007,1783487032405360684),(1009,1013428677374484683),(1011,3481969),(1012,1103514963975757970),(1014,3416435),(1015,3449203),(1021,316940156329556390618482655294),(1023,12987084341976047943712),(1024,127008023109834),(1026,100949254004974105169363023),(1027,74962293200719307437867208),(1028,114363102503051),(1029,4169401060405654708286),(1030,118211460325511),(1031,228707009282110),(1032,230906032537662),(1033,233105055793214),(1034,316947410474810426097557692478),(1035,792320313167227029267520159773),(1042,74962256293718160435380270),(1052,1116992773347090489),(1069,1035929081647349934),(1078,100067236249654),(1079,12483674175),(1080,12886327359),(1082,9150593984535890436142),(1083,9150422813659485626426),(1084,7084387477404552478753),(1089,117659959230487),(1099,5801363422547628964604058517880864),(1105,16174817326),(1132,329429556983175502753003077510905947611168),(1153,329432214262717984281660011362979900940320),(1156,1116993321492529215),(1162,100949475365906288218857546),(1163,14832836817),(1164,12886425663),(1165,13893189833),(1166,126453501706287),(1167,3383655),(1168,2629919),(1169,11843233067773513121814),(1170,9150621011627119288416),(1171,9150621011629736509529),(1172,4722789856972907184160),(1173,129206509478033),(1174,3449209),(1175,70428415458710187276583046),(1176,1008908577555570715),(1177,113257281757265),(1178,119311441690777),(1179,1585320401054597185),(1180,13872496542763753201752),(1181,1035947773545725979),(1182,316941969755170284161741307926),(1183,3088695),(1184,1013428677374058641),(1185,38690090862203211029659704),(1186,9187568547373482696854),(1187,38689205319405182097276960),(1188,3099395317540793450536),(1189,3481959),(1190,316947410622438425180156444710),(1191,38690090808160015501213752),(1192,475424290009419273973805875263),(1193,13893189703),(1194,100615380738099),(1195,9150666051479267770566),(1196,127008023109782),(1197,119311240388806),(1198,113813212455110),(1199,17833685210871661313736710),(1200,38690090848697360352673854),(1201,116562259992721),(1202,3547423),(1203,11142297325370740170794),(1204,13893156945),(1205,235304079048766),(1206,38689094494807957900247062),(1207,8855139778499468304443),(1208,13960339527),(1209,105565599940671),(1210,968386083359498375),(1211,120410416398475),(1212,123158188392481),(1213,9150422830704533159999),(1214,111225898316026437010325561),(1215,8356652372349728772538716756885536),(1216,123708951281809),(1217,136355885252793),(1218,1657391190910009385),(1219,118211527385238),(1220,29017319088589939268976656),(1221,1044962122311065775),(1222,1121523864993988761),(1223,1085491219751624864),(1224,55314591967526261657600136),(1225,11806492703664571375648),(1226,3514721),(1227,29319919527915765428084765),(1228,9187564039926302974112),(1229,544987236320862240),(1230,986374640459989126),(1231,2596388618048186549767876729454651),(1232,2580767),(1233,126453501706319),(1234,102814874558598),(1235,1013431426891784399),(1236,1040449725382910154),(1237,1753183),(1238,14362984543),(1239,2629943),(1240,86744670587742212663328790),(1241,2810143),(1242,232759326963731768409264963606),(1243,2547999),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,9150593972441799458873),(1247,1121496924475826326),(1248,106114953109672),(1249,106114953052206),(1250,12953395246),(1251,12953485358),(1252,213310893555784),(1253,4908882913094548020078119125114904),(1254,8671005662968670707846),(1255,3416411),(1256,27506309415048039130251290),(1257,34760011924706101771681818),(1258,136904834941030),(1259,127008023118031),(1260,118211460325577),(1261,123709084794958),(1262,190773858123838),(1263,1544791853705510950),(1264,8929174493463661822102),(1265,1121520015226888345),(1266,68009899709672679297040544),(1267,12885696545),(1268,1013423729370775712),(1269,113261375381550),(1270,14631485535),(1271,127005875364010),(1272,38689574245281106435366974),(1273,85766269542459),(1274,8929206021953145167936),(1275,13208413754460270542886),(1276,65289927187904618030137497),(1277,1008926173768187931),(1278,972895731307430035),(1279,118211795427475),(1280,134702658117778),(1281,1035930179346415643),(1282,842274297670213779),(1283,123159664599129),(1284,8855446081008020537488),(1285,1080987070167130256),(1286,8486484158686758821927),(1287,136353267449976),(1288,1918659564040838266886),(1289,32340684347767820887670790),(1290,1008892084880678937),(1291,1630414672786972770),(1292,824250001340702771),(1293,114363102060679),(1294,128655344099466),(1295,1116998270905163831),(1296,4169387534761620635680),(1297,132505379938511),(1298,129207314800838),(1299,123154966773807),(1300,132505044328583),(1301,13355960682153647882282),(1302,38689574254271261716135983),(1303,1013430327178813600),(1304,1085491220020134095),(1305,83568722632727),(1306,127007553347785),(1307,8302003220902328230038),(1308,972895730905194646),(1309,1013428127551529110),(1310,1013431426891849928),(1311,1040450825364340943),(1312,121510599164104),(1313,936862535503896711),(1314,1085485721589465289),(1315,118761685573767),(1316,1080969475833266320),(1317,9150670557827942711496),(1318,123709622509772),(1319,968389382498336903),(1320,136904298930380),(1321,13208904651218371526694),(1322,4422075381112023131038135575904278),(1323,7084387452663326171179),(1324,121510196502728),(1325,1121529363693240532),(1326,123709890977992),(1327,8634112159971199967296),(1328,986402681496641734),(1329,114363102093451),(1330,9187577558973267247304),(1331,136903694680233),(1332,129204361674891),(1333,74961702814824861489430680),(1334,1085491219147604166),(1335,8486326530506415587462),(1336,58337054090517623562469515),(1337,55616380669045303061651592),(1338,132506252378321),(1339,123709555318944),(1340,9150598488137598763160),(1341,945838393240854617),(1342,869295894763380881),(1343,123709823721632),(1344,12885958753),(1345,977398780709625990),(1346,113812742299787),(1347,4722789855321626198038),(1348,136905573990569),(1349,100065222246447),(1350,8265123232005697019962),(1351,10551929457416452915225),(1352,828762948898070675),(1353,1013430876196315281),(1354,38689205319407381657403424),(1355,38689094629935189986885658),(1356,36573880323514957748928556),(1357,27506161805062804009533446),(1358,127007620407462),(1359,1035943925054292115),(1360,1121520016703504534),(1361,8855450584058294812829),(1362,1085496168627806416),(1363,7505387856700126030729720984199195),(1364,7674741838960152158348),(1365,1288079525166710806),(1366,869298094524833945),(1367,123709622419609),(1368,11806461178467313778713),(1369,616567288431679147526644490420),(1370,128652524994639),(1371,10551960980964577091606),(1372,15052930516600733884422),(1373,1040449725517127830),(1374,11745444009),(1375,13960339531),(1376,6937153602757642903437406078885910),(1377,900821639964467334),(1378,3209985700644520198170),(1379,4722789853673566847002),(1380,842273747645841542),(1381,85222285721734),(1382,126455515504774),(1383,53330676514872),(1384,38689094625415645897162774),(1385,869297544769020057),(1386,55616491349509745386070151),(1387,132506252337354),(1388,47524931426699291824819364668900057120),(1389,4722789854223926640666),(1390,316949223531480426020239458329),(1391,56825306493165181198278796),(1392,118761685926023),(1393,1121530462130856089),(1394,113813010702471),(1395,1013416031648391321),(1396,15975159621249294188566),(1397,136904768421977),(1398,8486475169637500305608),(1399,109413756493959),(1400,75264635363109005894017224),(1401,1121520017039089872),(1402,8486331036855090659496),(1403,104879037654952797627088928),(1404,10469253145),(1405,130307229155533),(1406,4317051569790144544820),(1407,13208413754460270772294),(1408,927847082864787489),(1409,1040455771153162409),(1410,8560329705974331457736),(1411,1040455772629557383),(1412,1121530463808970968),(1413,129206576603275),(1414,129206576603341),(1415,1058469621718966472),(1416,11437229051170372501531),(1417,1080992019110232231),(1418,75264561576132708304060583),(1419,1121496924475826311),(1420,1558296054712582203),(1421,132506923425997),(1422,75264118786712700272099528),(1423,1085496717041328328),(1424,1121530461929537689),(1425,4462635249165255837419295248351370),(1426,73752592536779443454320793),(1427,38689205319407381120532512),(1428,1035933474257379361),(1429,123709354016928),(1430,11806492703664235683872),(1431,1040450275608510671),(1432,1121528814205984976),(1433,1121530462130938039),(1434,7018293144695921616952871096942618),(1435,120410483581133),(1436,10551947485560401297437),(1437,284757342233196325944452268058),(1439,1842020077893926918),(1440,9187573055923462799573),(1441,8966158070098450620623),(1442,121509995208909),(1443,119861331779735),(1444,1013430326641533073),(1445,123708816728209),(1446,4722789856972907151392),(1447,186368428949510),(1449,38689094629935189450014779),(1450,9187564044875917402320),(1451,9187573055923462873301),(1452,106115489857593),(1453,2170475350252355925755882562535503),(1454,8486466158589753491590),(1455,8486466158589753491595),(1456,5571493222693795528730),(1457,534855084482297588466084741146),(1458,9187568539678377894089),(1459,1666466560019808338),(1460,69521315274641193637101768),(1463,72542670448848202592682128),(1464,30830486416546749686562822),(1466,108203104088588605979287631),(1467,1121523865061171383),(1468,544757697290793403921059741836),(1470,85772108693537),(1471,1837530227933806636),(1472,96718530118121073832067097),(1473,8929206035155875692742),(1474,1085494518957662409),(1475,1121523315976626377),(1476,1558304301049856011),(1477,972895730301067417),(1478,12322848430735546228806),(1479,1012735900909727103666564030482),(1480,7674768884197953249416),(1481,13577380165530571038800),(1483,1630361895557636173),(1484,1121529361075724457),(1485,869289296619839633),(1486,127008761258150),(1487,1040450275608019079),(1488,63475173277808086433841299),(1489,1085491220020101280),(1490,8892384605151780503753),(1491,7626502960197297506168624367894600),(1492,1085491220020125856),(1493,1089990971021205705),(1494,119310837670039),(1495,1085496168560591049),(1496,118761684885527),(1497,1666466566462398514),(1498,1094477526137757862),(1499,136904767873081),(1500,13651113095329265180691),(1501,8560329705972183711912),(1502,8929061901822569136274),(1503,11806749443478283337760),(1504,1540294300318351379),(1505,1121528814004502732),(1506,136903762043084),(1507,1121523315976560841),(1508,1035937327380496551),(1509,8560329705974532849870),(1510,136903761952921),(1511,2596388616234613303351303098023961),(1512,1121523862913589427),(1513,1121529363693281496),(1514,9187568552323835470040),(1515,1121529364297220297),(1516,8892389116998885998797),(1517,74055635715979087561023695),(1518,1121523865061171353),(1519,69823804979456082334638231),(1521,17531343052985563827470346),(1522,38689906390261073732845630),(1523,1121529913448792245),(1524,1612416766616059942),(1525,108208048433055081739894822),(1526,1121529912375042229),(1527,972895730300797011),(1528,134706416484541),(1529,1121520016703463627),(1530,75264561576132710451806408),(1531,240187873930720264126225162266),(1532,1085496168560664777),(1533,10551960978765352484889),(1534,108207753172555520635887714),(1535,1044962122311327951),(1536,1121515068766748853),(1537,13893156939),(1538,9187564044322335940742),(1539,13208918209852317950050),(1540,569517707961641409315949715604),(1541,8929206035155875651785),(1543,1121502422705299616),(1544,121510599155912),(1545,127006881923177),(1546,8855486620551492485288),(1547,1094493471136735379),(1548,1085496168627699915),(1549,9187564043225576104141),(1550,74962293182692814233379016),(1551,1058460275534569670),(1552,9187564044874642219212),(1553,1117015867454570701),(1554,10551947485560669921312),(1555,132506856317129),(1556,133606837706953),(1557,132505044304017),(1558,1013430876330262673),(1559,120410684907718),(1561,1396163716999208998),(1562,1044962121035997319),(1563,127007553347719),(1564,1089990971155439762),(1566,1058472920455176331),(1567,1040450275608486035),(1568,1040449725315375251),(1569,9187577545775973195927),(1570,510074822237886183625181347872),(1571,1121523315305160857),(1572,114363102470279),(1573,12618090910408166268950),(1574,968382784086392978),(1575,27808651550416138681237526),(1576,232760536037143348928926007322),(1577,8302021240799134089423),(1578,12987016787981905813536),(1579,126457662799974),(1580,8892375600151817486536),(1581,1121528813870399686),(1582,1121520016837714127),(1583,1121523315305357481),(1584,75264561490556619406639264),(1585,1103514964042612871),(1586,11437499272096421175318),(1587,1121523863249158325),(1588,136355549880537),(1589,111611974123661),(1590,104575551798932480008347677),(1591,116008611299462),(1592,116009685147786),(1593,972895730904776839),(1594,32038674276311596202786826),(1595,1121530462130839705),(1596,14905514207039975825465),(1597,70730204169238078947467402),(1598,968389932254544022),(1599,118211392749703),(1600,113261911916591),(1601,132505044336785),(1602,224854087524358),(1603,75263602219316446341030067),(1604,123709890822301),(1605,1013428677374443677),(1606,28723388481),(1608,113261912653878),(1609,981904030141407378),(1610,1035927981598785670),(1611,3911061066183835009030),(1612,109413152407687),(1613,1053944579131490442),(1614,9187564045425740357849),(1615,1044962122311000233),(1616,8634058125027915120778),(1617,106115020071065),(1619,34760011924705551143452694),(1620,106115557032093),(1621,128106460790951),(1622,1040448076048335047),(1623,11745443879),(1624,968388282987135111),(1625,614091105900292571479078961355),(1626,119311441748175),(1627,1103514961828012178),(1628,972895730300936330),(1629,1835103),(1630,118211393175753),(1632,98416425255046),(1633,70730646787499311108415622),(1634,8486470663288824971398),(1635,69521315270132641979064454),(1636,6125441223305713277384093356670982),(1637,8633913996643820191879),(1638,1040432681274695830),(1639,968391031765778567),(1640,8892339564757392293904),(1641,5801308944721869864794707848331286),(1642,1040455773166624934),(1643,1612398074918617126),(1644,69823804979453883109982342),(1645,1657391190909968464),(1646,5050919226832315711663304863244487),(1647,8855446083207043825808),(1648,1878064824006098994),(1649,4722789855322632962086),(1650,11437499272096421175334),(1651,128107534688406),(1652,968374535333232778),(1653,8486511180284925698087),(1654,1121528813870399654),(1655,8302030247448095752349),(1656,1022436975872401546),(1657,1053963823470960778),(1658,1049465171377447046),(1659,1035947225669755014),(1660,1121528814205796553),(1661,131951059927119),(1662,102264245706810),(1663,13825605679),(1664,136903761969247),(1665,13577380161131920351249),(1666,1540279456911474743),(1667,1121502422637977753),(1668,981868288160776225),(1669,927843788289327131),(1670,1080966175620202523),(1671,16107184193),(1672,13825851536),(1673,113262583087151),(1675,164378196393990),(1677,56826413423925238221193362),(1678,1572927),(1679,8523328107792261324935),(1680,8523413693231168536710),(1681,1094503917571063974),(1682,995415378779332754),(1683,837765749569536138),(1684,1080977169931051089),(1685,119857237205085),(1688,833266548525547670),(1689,16174817327),(1690,224308023312483),(1691,12322906976431257542726),(1693,968374537145409671),(1694,136902151184556),(1695,9187577554024525258919),(1697,69517699266891400625094700),(1698,8302016736649549185180),(1699,6936818040514165268627),(1700,56826413423925238221193367),(1701,8486321992267675230262),(1703,869297544769216672),(1704,27506272503543844001349638),(1705,102816082608283),(1706,127005338452103),(1707,842269349062525062),(1708,1058448728514551943),(1709,121510666248348),(1710,123159933321309),(1711,1013429776415981724),(1712,123705796304985),(1713,1491007),(1714,7969961829223346929810),(1715,127558852501670),(1716,123709286916241),(1717,1062978720112394410),(1718,1080992019110371495),(1719,9187577558973266985127),(1720,1657391190910009447),(1721,1121514518809747640),(1722,1085496168560730313),(1724,1085491220020134100),(1726,9039918025895102906524),(1727,4908912642396202648349303235002568),(1728,131957033476281),(1729,13355929156955920621615),(1730,1121523315976298665),(1731,981896331680506002),(1732,123708951314577),(1733,16644833409),(1734,15033958529),(1735,1121502422369714342),(1736,2877899250978227568646),(1737,1117024664621293736),(1738,995415928669397190),(1739,1117015863091470423),(1740,1117015867252736089),(1741,128108541386920),(1742,1080981022584717456),(1743,128648968003659),(1744,1040450275608486038),(1745,1103483076057931942),(1746,75263602232830543892242582),(1747,8486466127797655748697),(1748,8597218685024632193230),(1749,8929061902373466046630),(1750,4564077006535383658608659358941318),(1751,1085491218744606873),(1752,132506252353583),(1754,15033663521),(1755,1053962173465305226),(1756,1121520015226929305),(1757,73146875099735434166681735),(1758,13208386729564038815782),(1759,4381532844222440085561630317002896),(1760,8302025744398761451680),(1761,1013428127618662560),(1762,65288783476248604570755208),(1763,11806425149669892284448),(1764,75263159357832243644145800),(1765,113259362132049),(1766,7600761199081552486428),(1767,70428415458710739180142726),(1769,9187577550725185020087),(1772,126457662332999),(1773,69521204589668203077222534),(1774,75264635363083714307678375),(1775,579425459663930110100766802054),(1776,8486466158037581258886),(1778,75264635363083714307678358),(1779,515045625596097268704669745178),(1780,9150666051479267508390),(1781,136354877808745),(1782,8855450582408893153424),(1783,1121530463808970936),(1784,12080996520),(1785,114363102445643),(1786,4543799540227452726747481758023706),(1787,8265069165717538734161),(1788,1121523862846480534),(1790,1058472370632253579),(1791,1062225701984066208323351543830),(1793,13355924648408021327914),(1794,74962293200719307169398865),(1795,981870491076845706),(1796,106115557089437),(1797,1523775),(1798,10552501464048964206621),(1799,106115557187752),(1800,16242204859),(1802,16174817343),(1804,968375087236792473),(1805,132504104632492),(1806,16174817460),(1808,74962256293718160435437736),(1809,842273747646120104),(1810,134706416476340),(1811,18438258805648117498970122),(1812,12618090910408166268953),(1813,616568195199875894981376540872),(1814,1013429227063165089),(1815,13872496542763753201720),(1817,6899906541816393212043),(1818,869297544702091409),(1820,1094477526137757831),(1821,6899911046515666509959),(1822,8006783227888810475654),(1823,103367622207080622914215958),(1824,136903225057464),(1825,9187491977930661314694),(1826,1103498469489172659),(1827,6936818046012461760659),(1828,968375087236792467),(1829,1040432681274720431),(1830,114363102224523),(1831,8523238036351483216022),(1832,1121529363692978356),(1833,1121529363625943209),(1834,1013428676367556761),(1835,11437526291494759424041),(1836,8486430115490425069607),(1837,828762948898177171),(1838,119857236893723),(1839,75264524642109965081100456),(1840,8265123242997524987979),(1841,32342160285471893740584982),(1842,123154966257689),(1843,8633913996085943459883),(1844,544755279439118145865691332752),(1845,36573585135079581041541152),(1846,837755298705260571),(1847,963872585039691799),(1848,93695994235173915207327791),(1849,102264245534767),(1850,91282533105683433922093094),(1852,9150269686874108518416),(1853,129205167055017),(1854,1058448729051619463),(1855,136355885293753),(1856,123159127523375),(1857,11806492703664571342873),(1858,93694038682141518159069203),(1859,968358042658816138),(1860,1121498024188764299),(1861,136355885498585),(1862,4543799557155107736773363735101585),(1863,1035911484024561697),(1865,6936696433977169379421),(1866,117657408553007),(1867,828762947891437703),(1868,6863017558368784269427),(1869,40047740014005548009729766421291196582),(1870,1117024664487215270),(1871,1914089222441812010),(1872,869295894427836569),(1873,120410483581067),(1874,213858971246598),(1875,1085496717913841871),(1877,1121530462734844057),(1878,129206979223647),(1879,1013428677307007121),(1880,1013428674152865937),(1881,123705595469969),(1882,1085491219952951501),(1883,9187573055923462873297),(1884,9187564043225643098295),(1885,123709756661965),(1886,117655865139289),(1887,106114617417881),(1888,1121529912375124149),(1889,1013428677642551441),(1890,213858702778378),(1891,1013429227197423769),(1892,16309207135),(1893,1013430876934668495),(1894,1121528813467697312),(1895,981868291314892833),(1896,123709823328401),(1897,38689869402176441069002778),(1898,9187564045425673085073),(1899,130306960687304),(1900,869289297358069913),(1901,837748698682466331),(1903,2176950012070290743302),(1904,9187491972433707245713),(1905,1121502422705283232),(1906,9187491980133442781341),(1907,1121520016233332893),(1908,6936745975222539288715),(1909,1675403390463221812),(1910,27179474962),(1911,11142112676136213651494),(1912,12765570287405264748555),(1913,1085491220019650705),(1914,1013430876330533009),(1915,1121530462734917785),(1916,616568195199875894978893209767),(1917,75264561576132708304052391),(1918,13651108587333000773682),(1919,824242854582894726),(1920,316947410622438425180424880170),(1921,103916131229862),(1922,1121520016166199441),(1924,1121520017038999712),(1925,101167352037399),(1926,9187564039927443488925),(1927,65591900280288359054712972),(1928,86441664482177448709169177),(1929,9150404801458388541468),(1930,1687569),(1932,14314966166514163875880),(1933,3320769749525998034962),(1934,131951059927087),(1935,1179695),(1936,85771571027996),(1937,113260167823388),(1938,1687696),(1939,1049431081818857606),(1940,1103503417291497651),(1941,8043708210992957235217),(1942,75264635291046463315312792),(1943,105562780467247),(1944,1094475326778867880),(1945,10588949062300115591190),(1946,8560329705972183711911),(1947,132503232151697),(1948,16174710929),(1949,86446239585475346231984150),(1950,316946805790553200696800821280),(1951,9150404794861318774800),(1952,134702188167317),(1953,123155772473377),(1954,2596388618048186549767325765558304),(1956,113262180384815),(1957,510087516992149416944947429398),(1958,1425487),(1959,8043708243427744768027),(1961,123154966773839),(1962,299606879753503327853501440057),(1963,1121528813870317752),(1964,981902378725490711),(1965,316941969976580760890507526170),(1966,127008761110697),(1968,4381530368342877992106098368331910),(1969,119859250946183),(1970,837769592356388891),(1971,7674750846159474008204),(1972,66498483964537087903039633),(1974,55617266144289887205113992),(1975,702640713217089569),(1977,1121529912375025817),(1978,8154420235271450837128),(1979,1121515068766724249),(1980,1121515067156136117),(1981,9150512902143969075257),(1982,75263491412736369298186390),(1984,111829881506892948957519927),(1985,111834677736913307106238519),(1986,9187573055923462537397),(1987,284752506234715910802440798214),(1988,21269615559050441725917057987010289682),(1989,837755299107913761),(1990,108203104088588605979025455),(1991,126457662455855),(1994,837748702038147105),(1995,16107184225),(1996,8855491099955487432747),(1997,1121502422638190752),(1998,131953543463056),(1999,118209782145162),(2000,1179727),(2002,837755302261776400),(2004,105563317608481),(2005,8855401009271242760281),(2008,106114953052305),(2009,85772108308513),(2010,128655343083563),(2011,9150512885652569923662),(2012,7896044216647773003834),(2013,1117012566838542363),(2014,9150422813660022513722),(2015,136349643186265),(2016,8486466158036507517062),(2017,539789009958194154110284447776),(2018,5801279234161369998748403662045216),(2019,1085473625619226784),(2020,7140022261010161706786314215211040),(2021,117657945514073),(2022,8356966837229261932223149292372000),(2023,83572548182049),(2024,8929075414271926919334),(2025,465519862336850895076083253388),(2026,12953485457),(2027,21270102386405180730519206564052058144),(2028,74961702814824861019668632),(2029,8117553796212875042955),(2030,5030631862442428786982154953801784),(2031,9150548933144977547322),(2032,8117553800061904306330),(2035,10551960980964375732246),(2036,1013424279059169433),(2037,1058472921260548303),(2038,1013430323420274833),(2039,14630215707),(2040,14631256091),(2044,1058459725509836934),(2046,1085494518957662415),(2054,1058460275534086278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc4a783551531 0x1c0c3b383091702 0x2cf67aa83948e0b 0x1c0c3b384651252) (w 0x16ee2dd891296a3 0x1be2185c5ff0615 0x5142ae4b6b86aa 0x5164b587ab152a)) (q (w 0x75415f81110661 0x165c60b82ef0152 0x446073829d0972 0x51654380c10289) (w 0x25523c2c7851a6d 0x2a1c56787bd0182 0x39fc34349558702 0x2db62738160959f))) (q (q (w 0x2d325b9c3af1191 0x13546ed4b7b86f6 0x1dc25c0c4c30746 0x167406a80cf075a) (w 0x23fc46e8b959896 0x2a542bb85791222 0xdf44b5879d006a 0x2f445d85af140e)) (q (w 0x219a5f0c8e90d9a 0x149c09389cb0906 0x34ac54a81450a1a 0x166c48187cb0fde) (w 0x2f4438887b1022 0x19623880648b37 0x112c026825f04a6 0x88c1fa83f91152)))) (q (q (q (w 0xdfc072883c9207 0x1434293894b0fde 0x157c5fb87a90f4e 0x173c2bd81271206) (w 0x22c445b88571166 0x218a481c6d106fa 0x20dc43088670906 0x5142868527024e)) (q (w 0x1f2c3f78d2b152a 0x166c36889031022 0x2f842dd80bd0da2 0x112c1dd86509207) (w 0x82c3ef49cb889a 0x167c313862d0ee6 0x173c4e588cd07f2 0x1f644b589950caa))) (q (q (w 0x241c48888ff101e 0x39ac2bb857908a2 0x2f4438887b152a 0x3edc23f89ca8ee7) (w 0xdfc07280791032 0x20443f787cb0b9e 0x149c483806b0a1a 0xdac26b816086ff)) (q (w 0xac71184c309b6 0x3940cc8a6f0a0a 0x20c442687df809e 0x1f7c41549cb8012) (w 0x1ac4e5837f124e 0x21ec3b9850d0a4e 0x16ec2d780bd10e2 0xdfe4818be10012))))) (q (q (q (q (w 0x2af43b9c253037d 0x20f23efc2231c66 0x22c445b88b30906 0xdfc3ef85ba9397) (w 0x23a436686d11206 0x357475e8a9486ff 0x1cec00547df8b5e 0xf4c346828a8e77)) (q (w 0x13c40468be50cea 0x23fc00585cf0942 0x15e448388dd1222 0x1e7454a8e6b0aee) (w 0x281c40887ef12d6 0x240e2508efc8517 0x1b4448485af0515 0xa2e165833306fe))) (q (q (w 0x22ca5f0cb4d1175 0x2fde45888b7129a 0x2c21a82f117c1 0xdfc05e89090516) (w 0x23ea145c8e90d9a 0xdfe62584f516e6 0xea42268b951f1d 0x23ea484c0350b3a)) (q (w 0x15dc3ce89090832 0x25ac73584510af2 0x21ec46e8515152a 0x2b6a484c28b12f6) (w 0x18b434782370aae 0xc0c18385cf1b06 0x2f8448388bb11fe 0x1f644538fb51222)))) (q (q (q (w 0x2dce54a8579101e 0x20ea606cad11125 0x30345588b610266 0x1c0c3b380c101ca) (w 0x2405e81f5181b 0x2426145897b1212 0x13cc1da83d30935 0xed662588fb09ea)) (q (w 0x7d445380c115a1 0x23ee5c08cc48937 0xed224dc0090935 0x1e742bb857900f6) (w 0xd44b58a951cd6 0x1ee46e8515048a 0x218c433894d10c1 0xba415182b902c2))) (q (q (w 0x24a41ca835105e2 0x113402283a917ee 0x23ec5de81c10896 0x15d42bd8451181a) (w 0x1ec0048a951cd6 0xe52151c7030ece 0x20443e585e70d56 0xe521dac7030ece)) (q (w 0x2cf44aa46ab860e 0xed444e81331eb6 0x272c5de83a90382 0x147c2918ad90a12) (w 0x1d9c151850d0a4e 0x1c0c37f87cb0fde 0x1ec004896b1022 0x242405e828b12f6)))))) (q (q (q (q (q (w 0xa8e0d9815c80f7 0x237428a8dfd1889 0x15dc2bc8b50876b 0x39ac45d88a7106a) (w 0x198c31e4867952a 0x18f611384110896 0x23ec0728fbf10cd 0x1ec12f83b50c7a)) (q (w 0x2f42ed897b1212 0x1ee004828b0b76 0x23744b986690831 0x241a1dac8ff10f6) (w 0x2f41da46638e0e 0x29bc13d86628e0f 0x22ec382885101ca 0x2a5445385790aee))) (q (q (w 0x25cc43d86dd0e02 0x29ba484c0bd0516 0x1c1c56c8a7b0d06 0x25cc4b586ff00f6) (w 0x23fa4bdc0bd0516 0x1ec383897b1212 0x23c7c447078516 0x1b74380866315a2)) (q (w 0x242612f88668cc7 0xc1c268497b8702 0xd4c3fa8a990df2 0x25541cf877b06aa) (w 0x2044099892d1eb6 0x147c29188ff1176 0x2f4453838112f6 0xa2c2dd87070cd2)))) (q (q (q (w 0x1ee03d86c900f6 0x25cc2dd865516e5 0xe7e145887b017a 0x2b64284862f14f5) (w 0x143428a88dd09a3 0x25cc4b586ff073e 0x23fa1cfc28b017a 0xed41cf44198832)) (q (w 0x305a1dac0bd0516 0x165c14e8a9f159e 0x1ec1da862f8016 0x37621cfc39f0bb2) (w 0x24442ce83a9089a 0x25ac4a3879d08a2 0x29cc43343b58a2a 0x16bc6ae82ed03ee))) (q (q (w 0x15e4453870510a2 0x22ec47f8a950aee 0x39c5a682f112e6 0xed446e800b1176) (w 0x1bfc26841f792e6 0x25cc1da88dd12d6 0x1ec0fb850d017a 0xe7c36480bd0516)) (q (w 0x237448c83b483ef 0x24221cfc0bd0516 0x1aca1dac0bd1c16 0x1a346a186f9060e) (w 0x7dc1da85ba89a3 0xc443b943b58516 0xe045f0468d9f7a 0x75434682f1017a))))) (q (q (q (q (w 0x29ec05389e11c92 0xe7c00580e7076a 0x16ec0fb807b0516 0xe7e13281be8517) (w 0xed2088c1110015 0xa2c08888dd0a2a 0x23a405e807b03ee 0x44627988dc80f7)) (q (w 0x244448384831f7d 0x1b4c03d41f791fe 0x3ed451589068517 0x1c2a1dac8ff1222) (w 0x30408884ff088e 0x15cc24c8a9f03ea 0x15d44b5879d10f6 0x4464a38451152a))) (q (q (w 0x1f6408883f50769 0x21ec03d86cf101e 0x44605e828b12e6 0x7d41dac0e51f7d) (w 0x143428a88dd0be6 0x446145807b0222 0x1bb422584af1445 0xa2c12f8dca8517)) (q (w 0x2dfa145c5750ae6 0x17e411a86ad09a2 0xfd460c86270c5a 0x1f64228841f0516) (w 0x2a544a385cf0ffa 0x24444838703101e 0x19543678d1d11fe 0x16ec03d81111176)))) (q (q (q (w 0x1fbc0fb4111817a 0x22ec1be88110f96 0x143428a88dd0d9e 0x44603d80bd0222) (w 0x2f920faca9f03e9 0x21241b985cf0d4a 0x16bc7de8927109a 0x20443e5896b0dfe)) (q (w 0x288c22641f78a4e 0xf841f281188517 0xf961ab834086e7 0x1ee03d86cb0221) (w 0x143428a8b6311b1 0x21c4695887b152a 0x44608f80bd0276 0x2c09b88711f85))) (q (q (w 0x22ac1bd87de8907 0x120c28a8875134a 0x1ec2d780bd0e76 0x13142cd88e88907) (w 0x120c004813b0222 0x2b6446e411180f6 0x23a2241c51514f6 0x2b640fa44d196e6)) (q (w 0x134428a848311ba 0x25cc43d896b0dfe 0x16ec32a80bd0222 0x265464688ba8223) (w 0x4ec241cd2b0b6e 0x120a268c07b017a 0x2f4268800b026e 0xed4282448380f6))))))) (q (q (q (q (q (q (w 0xed6241850d1d7a 0x23a2268c37d12a1 0x388c2688d2b028a 0x2c09d825904a6) (w 0x120c1da80a5098a 0x44403d811f017a 0x3f32088c6d50b76 0x23ec56c80e50e1e)) (q (w 0xed61788e48828b 0x120e0a081430015 0x22ec4f98fb515b5 0x114453144d1914e) (w 0x21ec12f8947188a 0x47c09e891909a2 0x22ec4f989288b37 0x24640058139114e))) (q (q (w 0x27e22cdc4830b36 0x97c4e581b1177e 0x12640fb84d110f6 0x1d9c3e587ef14f6) (w 0x47c381881116c2 0x145446e85270a1a 0x4f405e89190b5e 0x145446e85f30016)) (q (w 0x444241859b0a1a 0x44603d85bb017a 0x126c47441b18da2 0x23a20fbc1b11c16) (w 0x7dc12f848390ce 0x16ec0d880bd1c16 0x97c31e81448937 0x126c28a88dd03ee)))) (q (q (q (w 0x16ec08885db0012 0x128477841458362 0x15dc47f8911172a 0x1e743d5841f11d2) (w 0x47c4b58a95128e 0x1ec0d888dd1c16 0x22ec1da8b4c83ef 0x2c0fb80a31c16)) (q (w 0x1ec05e81b1028a 0x29ec052800a8363 0x1ec0a281b11596 0x209a088c1110d9e) (w 0xdcc1e741459e56 0x7de36681108363 0x21ec47486690831 0x31121b9c8dd12e6))) (q (q (w 0x2464005825f1f82 0xe8c1d28e04876b 0x1a2417889830f72 0x274052868705d2) (w 0x14541b983b50146 0x1ec2dd80bd11ba 0xdce0fb85d90222 0x22c0b1810f05d5)) (q (w 0xd4413d8199159a 0x2b1c433885116c2 0x15d42bb87050682 0x10445388ff1f6a) (w 0x134445d870108a2 0x251c7ad800b152a 0x21ec4b9811f0dba 0x2f403d81f711d2))))) (q (q (q (q (w 0x25cc33188a680f7 0x7dc43d88e9017a 0x1ee03d85230a3e 0x44403d80090c5d) (w 0x3efa03dc3730bb2 0x246424181bf0636 0xdcc12c825f04a6 0x7dc2dd811100f6)) (q (w 0x2b3c724407b817a 0x444365807a821f 0x206203dc1110d92 0x279a088c197032a) (w 0x2c2a03dc07b017a 0x11fc4b841f788fe 0x215c0c688208637 0x12947c3418d9ede))) (q (q (w 0xed603d891286e7 0x142a20cc47f1d45 0x1b5c3aa448398fa 0x28bc65d449b8db6) (w 0x1134237841489a3 0x101c5284527889e 0x169c2d688be8b37 0x16240d185c68c5f)) (q (w 0x198e5268cba8c7b 0x32ec331846f14c1 0x26ac07483c50a12 0x16b62d688cc8cc7) (w 0x16b2346c17b107d 0x17742fb46638cc6 0x126e4f9849a8d4b 0x23a2356c66313d9)))) (q (q (q (w 0x3a463f45a78b4e 0x198c31786ad0db7 0x333c2618a4e8cc7 0x360417546ad800e) (w 0xbae66a86850bea 0x2bc2342c4ff0899 0x1b2c2d347058d26 0x1cee331800a8e0f)) (q (w 0x302a3aacb6917e9 0x314c65d47b98a62 0x26ac65d852b0292 0x247c3f2865e8fbf) (w 0x1b5c48885cf15fe 0x1ac43d46d78bf6 0x1f1c0e0824d10cf 0x1b3c2fd86d7105a))) (q (q (w 0x15cc39d8047121a 0x12bc28083a9088a 0x11444d585f30e0e 0x1f7c65d85c308fa) (w 0x1f7c65d85c30292 0x1cee1dd83a68daf 0x161c2c285650a02 0x1b5c48947c79976)) (q (w 0x23fc4d587df0f8e 0x26740d646d78b5a 0x39422283190ae6 0x1a6428285011566) (w 0x11d40a48af1095e 0x2bcc2f984d108fa 0x198c65d89ab0a66 0x134636b86d30e0e)))))) (q (q (q (q (q (w 0x5245288dcf14b5 0x337428045f39976 0x15942b485f30a66 0x32ec26885870b0a) (w 0x134636b87070cc6 0x296c2e185651b51 0x34043aa83a307ce 0x32ec36b84d1135a)) (q (w 0x112a268c5a70e0e 0x3ab4659456594b2 0x11ec59b8a511c5a 0x2e922f9c9ed1976) (w 0x171c2258a3d1d5a 0x32ec23d8b37131e 0x309c1d346d793da 0x1b5c2f98a310b0a))) (q (q (w 0x27b465d847b166e 0x27b42688663139a 0x292c21988068be7 0x112a36bc44d0776) (w 0x1d561d3870797e6 0x14cc29886510895 0x17cc2688cbb08f6 0x29141d347c78d9e)) (q (w 0x28c42c385850ad2 0x17cc2688cbb0f8e 0x14c460e8a4c8f8f 0x134465d847b0a66) (w 0xe7c0d648718be6 0x1b046e980e50626 0x166426b84e30a0a 0x185c6458619131e)))) (q (q (q (w 0x32ec23d8a31154a 0x17cc23d86d70e0e 0x13444388a310f8e 0x39c80646d79976) (w 0x1b243dc85650a0a 0x1f1c4388a310dae 0x32ec23d86630be6 0x39c66344d189a2)) (q (w 0x134626885ac8be7 0x1342331cc3f0015 0x371a36bc9ab13ae 0x1b5c2d647078612) (w 0x77c6d889ea8daf 0x1b5c65d847b09a2 0x1ee433285f08f73 0x18bc26886cf0bba))) (q (q (w 0x1b2c36b8cbb08f6 0x1b5c65d847b0c5e 0x2cbc25781488c5f 0x1b3c2ee81290a66) (w 0x134431786d71976 0x2f7c36047b98b5a 0x17723e3cb2f0252 0x2f6c28487c71fd6)) (q (w 0x18bc1e187b9149a 0x1b5c2d6846f09a2 0x1772317c9ab1976 0x29345a147b9987a) (w 0x16b423784d10292 0x3b243178cbb0dae 0x2c0c38c44d18c5e 0x1b5e3ef85ac8c5f))))) (q (q (q (q (w 0x134424d828510d9 0x67445d88a71222 0x2746618d650352 0x14042228573023e) (w 0x12bc5708b2f0a0a 0x1b3c36984d10292 0x5bc2d685c308fa 0x26ac65d86d70b8a)) (q (w 0x1d1431344458b4e 0x126e0e085cd05b2 0x11162d386cb0889 0x2932268c563074d) (w 0x158e65d84450b0e 0x158c2c2858709a1 0x134665d84450b5a 0xe9c1ef85bd1b29))) (q (q (w 0x32ec22285850b0e 0x11162d389ab09a2 0x17a268ce2b14c9 0x147441f45638082) (w 0x16b64f988a68b4f 0xbe1f981fd005d 0x18e045823f00c5 0x2f2a13bc2770b85)) (q (w 0x7cc2f843f38c1a 0x2c7236bce5f0c1a 0x1c662998b410962 0x113a3a2c2231929) (w 0xf7c28047c7882a 0x83c104895e8fbf 0x46c15f80be90e3 0x111438140bf822a)))) (q (q (q (w 0x227c3c285a48e07 0x21fa43ac899112a 0x1b7c48648d9943e 0x23342d288e89213) (w 0x27742d24919920e 0x2546036881a923f 0x31c4aac1a710a1 0xfe40368777106a)) (q (w 0x224448388cd11d2 0x229c0b786c90aea 0x291c17749738d9a 0x33a4282800b0d06) (w 0x26e41e6497b982e 0x1414284887b0d06 0xfe43bb80c10e16 0x1448388cd11d2))) (q (q (w 0x356c364857512f6 0x1b34453897302de 0x5fc0ba881a8d07 0x39743c289188eef) (w 0x15d448388cd11d2 0xea42e484510d92 0x1a0c6a284d70a02 0x215409388748f0b)) (q (w 0x122c79248759132 0xea43c2887492e7 0x351422884d70a02 0x1b242ba86830b92) (w 0x1b441346838d9a 0x111452a844515a2 0x21d60d08fa08f0b 0x21d42e48d691f41)))))))) (q (q (q (q (q (q (q (w 0x163e341858f119a 0x1a0e7e78e651089 0x230243ac25d1a21 0x60c459497b9602) (w 0x22b24cec8ed1307 0x97c43d49ab8306 0x23344e5c079135b 0xfe45a949cd9e4a)) (q (w 0x241c46688e91f2e 0x15d41c089cd11ea 0x229c222858f0d92 0x1b8c4c9458f8d9a) (w 0x21ac45d891306ae 0x4cc2d287ad0eda 0x14c464488e9120e 0x233447a85750a66))) (q (q (w 0x27724f5c6c90b1e 0x5d442e49dd888a 0x215c0b8883c93db 0x287e0bd883693f3) (w 0x14d42988c890929 0x163c4f5849591ea 0x187c18a887a93d7 0x14c4552826904ba)) (q (w 0x163c36485bd0a66 0x9b47a9431593d6 0xc564f583151182 0x242406380bd1121) (w 0x23a448988511cc6 0x14d44668907088a 0xc5447a85750a66 0x12544f5858f0d92)))) (q (q (q (w 0x14ec42843158b1e 0xc1c1828913092b 0x246419c862b0d1e 0x1db43d187d7072a) (w 0x1efc3db835506a6 0xe0428685b70ed6 0xfe40c18445120e 0x233448388e91176)) (q (w 0x105c36485750caa 0x163c26e85af0b26 0x267a315c3151502 0x23a448683f908b6) (w 0x18ac46687a3920e 0x143436485751502 0x18ae22283150b1e 0x1f5e2228f971529))) (q (q (w 0x18ac43ac26d10e9 0x14342ba87d6933f 0x9845cd47d78702 0x5f4411883f13d7) (w 0x16bc2ca87d70302 0x18ac4cf8f970f46 0x14343648575062a 0x1b3445384450b1e)) (q (w 0x3a0c0638922862b 0x1b4410458f888a 0xe841d185928c57 0x1f5e34a8b088f47) (w 0x44442281911051 0x64631588a88223 0x23b241fc9ab11bd 0x247e22288c1123e))))) (q (q (q (q (w 0x2bfa491c4890b91 0xc7c70c499f8882 0x293e0d18ee6948f 0x2c6252ac32914cd) (w 0x2986222818315ee 0x2c9a533c9091225 0x5d450f4a6f888a 0x29ee15a839c943f)) (q (w 0x208a4a0c4891281 0x217a540c8a902fe 0x16d62da88af02ea 0x4460888193115d) (w 0x248a0c9c9a10685 0x4cc19f49238356 0x25be4b788b49533 0x24a254fc8390729))) (q (q (w 0x1b8c45d4929888a 0x287c4fc4acb9226 0x21ac0ba88ba93f3 0x2b3e1bd8392959b) (w 0x2b6641581c91039 0x2b8644981831135 0x17da57bc5350b91 0x22ea1e4c3c903c2)) (q (w 0x13745764b019a1e 0x7244464b0389ae 0x3e5c47a4b0b91f2 0x2cf60be883a964f) (w 0x266a408c4451021 0x60c479499b888a 0x2a5e2228a969683 0xba25a1c6190ccd)))) (q (q (q (w 0x2c0c6bf4b47968e 0xe52581c31515da 0x39c0054b518eda 0x5b25a9c2ef1a76) (w 0x1114278416d888a 0x16de22285b689e3 0x15722afc4450abd 0x11142ad455d888a)) (q (w 0x16e622285b88ab7 0x13da27ac44509e9 0x111427944f7888a 0x1586222856089e7) (w 0x110a4bfc44512fd 0x111454a4443888a 0x1dae222876a952b 0x25b255bc445156d))) (q (q (w 0x111456e496d888a 0x250e222894295bb 0x203a36ec4450db9 0x11144b5480f888a) (w 0x204e222881292d7 0x2b1a5b0c445171d 0x11145434ac7888a 0x2d8e2228b8c950f)) (q (w 0x251a00ac4450029 0x11146364947888a 0x2536222894c96d3 0x265a5b9c44517c9) (w 0x11145fd4997888a 0x1eee22287ba96ff 0x31423dec4450f79 0x11147354b81888a)))))) (q (q (q (q (q (w 0x28b62228a2c971b 0x338a5c7c4451e01 0x11147a24b95888a 0x2e962228f5a9737) (w 0x155256dc44515b5 0x11145104555888a 0x2efe2228ed29443 0xa4a5edc4451fad)) (q (w 0x11147ee4293888a 0x1546222855097bf 0x3cea560c4451581 0x111444b4be1888a) (w 0x2f962228cd2912f 0x3f9a353c4450d4d 0x11147884bf7888a 0x302e2228fc897f7))) (q (q (w 0x3d2a4a7c445129d 0x111405e4c0d888a 0x1ee222807a817b 0x2cd25bdc44516f5) (w 0x11141bf4b35888a 0x16ee22285ba86ff 0x2d3260ec4451e79 0x11144b04b4d888a)) (q (w 0x26d622289b492c3 0x119a568c44515a1 0x11141da4467888a 0x1116171824c876b) (w 0x3043d6896502d9 0xfd45f98a370abe 0x3244da4c318db2 0x297458149b58db2)))) (q (q (q (w 0x30ee1918c009607 0x13c261ec79d09e9 0x1f066ec88ff0f82 0x30fe23d859b0895) (w 0x20c11f81510ac5 0x277c27841518872 0x277e5a386868ac7 0x171a5a3c39b1745)) (q (w 0x3c7c4514c458cca 0x2d1c35f8c450356 0x311678f887a968f 0x2c628caef0899) (w 0x259a629c9df053a 0x1e7c43d87390422 0xf3c01184f5049a 0x32c22686d90752))) (q (q (w 0xfcc24d85f498db 0x58472e449b8db2 0x126464989d1014a 0x126c2ec8dd90d0e) (w 0xafc18988910196 0x19340df82bd056a 0x7ec33384370c7e 0x237428682f10d76)) (q (w 0x23341fc86cd114e 0x1b2c47486c9120e 0x3ec03f8804886f 0x97c3848787106a) (w 0x13d443d879f0f36 0x1fe06582f90dfa 0x94c41a806f10f5 0x277c14a81bf1e72))))) (q (q (q (q (w 0x17646ec807f1122 0x37bc2fc861913aa 0x143432a84370d7e 0x1b2c474853311ba) (w 0x1b24483816f14a2 0x233445d854710a2 0x3ee14a89de80df 0x8c0028c9b1e99)) (q (w 0x14cc466806f1506 0x2d1c5d186c914ea 0x3064225406f8d9a 0x29d424dc60d086f) (w 0x314c63688908e13 0x2d7c60c8a1d0d76 0x1c242ec88ff0896 0x241c42888a700de))) (q (q (w 0x1b2436688dd14ea 0x151c299850d0d96 0xbe4399406f8a86 0x23fc44881c90196) (w 0x17c417388bb0422 0x9640f9826910f6 0x2944333864d037e 0x237442888a714ea)) (q (w 0x151c29986d9120e 0x1b24366867b0cee 0x1bc35c86b50d2a 0xc7c428406f9af2) (w 0x193606b80c91122 0x170a33bcac51121 0x13da384c06f0a7a 0x9ec34384991bb2)))) (q (q (q (w 0x397438986770f32 0x233467e85d917c2 0x1b2436586cd11ba 0x17140b781a31106) (w 0xbc45ab8ef71666 0xe8c51887190d82 0x14f434987090916 0x2ce44a8467780de)) (q (w 0x126427b879f12ca 0x5bc0d6810d09d2 0x1cc03b828e821b 0x1d34555816d070a) (w 0x126427b879f12ca 0xcbc15382bf09d2 0x1b64448810d033a 0x4360b783af05e2))) (q (q (w 0x2a6a399caab19f9 0x110c251851b0022 0x1e1c27b84f50bce 0x1c4c38a87990f96) (w 0xc7c36688510e66 0x2a24263864d021a 0x1a4c35e85f90d82 0x14f42e2816f075e)) (q (w 0x2d5c47f848b08a2 0x1c2433b88dd119a 0x14f41d18a310e32 0x23a2037c91100de) (w 0x1be488806f0d96 0x3b5a086c1791041 0x131e35e86670d26 0xe3636c85ad0719))))))) (q (q (q (q (q (q (w 0x2d74225800519e5 0x21ec65785e68a37 0x1ea41038fb51296 0xfe41ab89191702) (w 0x241c43588a71cba 0x146c46688bb075e 0x131c5aa85f911fe 0x244464486c90d9a)) (q (w 0x2374474806f0aea 0x185c3648aa4898f 0x131e0378911098e 0x241c07d807f1121) (w 0x94c0df86c90bb2 0xebc428850d11d2 0x69446e88ff119a 0x1aec45d886b030e))) (q (q (w 0x112c2fc86190d6a 0x21442198b310cce 0x151c6088a511912 0x1bc48884c70a86) (w 0x185c1dd802e80ff 0x14cc64481a1033a 0x29b452c8500805f 0x15d40938c3081f7)) (q (w 0x2034017886b02de 0x244418a85330b92 0x112c037807f11d2 0x1bc03f8911062a) (w 0x1fe33286bc805f 0xbc2de8a750d26 0x13da017c06f1222 0x9040df44c79366)))) (q (q (q (w 0x1a542438cf903f6 0x150c30b86bd0d8a 0x1bc488802f14ba 0x1be52e85c2805f) (w 0x121e0b68aab1cd9 0x351a33bc0c910a1 0x3b40df836304ba 0x388c1748d8f1c76)) (q (w 0x1ad618c826304d2 0x14342e18c3b0291 0x1e642ae8c4b0aea 0x1c4438988cd139e) (w 0x23a454784a100da 0x2444428883511ba 0x6ac0d4816f0db2 0x1b4c43588e9024e))) (q (q (w 0x1b340d488830346 0x101c4d446bb8e4a 0x3d5c1608e248e13 0x13c0ad47159612) (w 0x1484292877a8e33 0xcbe160832e8a43 0x1cce30681f31acd 0x1ea61898da30d81)) (q (w 0xf1c352c6d10d49 0x39c4fe495183c6 0x16e4211865c9367 0x274623087b70fca) (w 0x16e24fec0e918e5 0x9e250ec4530af2 0x339c30e4a6d810a 0x2d1e06186f69507))))) (q (q (q (q (w 0x37ba5aec1fb0d2d 0x3b25afc3131b46 0x1dc25c0c0050012 0x9225d1c4cb012a) (w 0x12dc55d4c3183de 0x9061208b3098a7 0x1c9a304c1f10c11 0x2c4c17647279862)) (q (w 0xc7c28486c507c6 0xc840df4c318a76 0x2140b14327864e 0x31ce5bb80bc98db) (w 0x1d9a63ec5451245 0xdec5104c8f8e06 0x32961088ac69443 0x20f2657cc4b1159))) (q (q (w 0x32842274cb382f2 0x111611184449977 0x13265fc07b1171 0x17da032c44b00ca) (w 0x8c65d4cc383be 0x331e2508a96998b 0x1582669c79d0b39 0x173c4824cdd8942)) (q (w 0x1e963d2856099c7 0x2c225adc5cf16b5 0x2a3a673c60d193a 0x21440bd80c91e66) (w 0x2f2a674c50d0a8e 0x180a5e5cc9d0bba 0x173c3cd895b1296 0x23a42fc89d51896)))) (q (q (q (w 0x10242cd89071832 0x2d2c0648f250896 0x14f4286802f0caa 0x151c428853311ba) (w 0x2c045658a510902 0x49c67446039b1a 0x1b64225859b11d2 0x120429988dd005e)) (q (w 0x180c4358b0114a2 0x1e6e45d8d8d1596 0x173c45386d1120d 0x17e44e987c11cba) (w 0x199c25088ff1bb2 0x28f421988e91662 0x150c286802f0aea 0x2944240853311ba))) (q (q (w 0x180c6c68b011596 0x12842b144338f36 0x9342b981c111d2 0x9bc00480430982) (w 0x186411f808300be 0x199c0a884390bf2 0x14f4286802f0cd2 0x12042e3853311ba)) (q (w 0x36345808acb14a2 0x17c3308b0080bf 0x2b2c29988dd1bb2 0x1e6c21988ff1b1a) (w 0x47c4da40838c06 0x2144301886b030e 0x14cc46e88bb0a8e 0x5462868d8d1596)))))) (q (q (q (q (q (w 0x1fb41c68bb70cdd 0x13c43cf87970eda 0x20c0a885730932 0x16a42e788e90da6) (w 0x17c31f864b120e 0x143401788ff1bb2 0x21ac0c3853311ba 0x22ec2a388510c06)) (q (w 0x2944219879b119a 0x17e6c68b011596 0x19a402f860d1795 0x2b2c2998b01005e) (w 0x192202fc79b1b1a 0x18b411a80390fba 0x1e743ec83b10c4e 0x178c25287cf0f92))) (q (q (w 0x173c33385f90f82 0x143432a802f120e 0x23fc1fa88cd082e 0x17c2148b311bb2) (w 0x23745808a510902 0x1e6c6c68acb0a66 0x23a40938b3a8107 0x2cc447f80830d9e)) (q (w 0x233402f83f50852 0xbc301886b0f36 0x120429988dd0a1a 0x36345808acb14a2) (w 0x17c5e98a3080bf 0x2b2c580802f0cd2 0x32465340839b1a 0x69c22688510752)))) (q (q (q (w 0x15d423d898f005e 0x20c30b8a5d11d2 0x2c046c68a311596 0x1934604415180be) (w 0x1394645898f035a 0xea46538427074e 0xfd42ba8a5d11d2 0x237404186170896)) (q (w 0x19a45188bd508f6 0x2b2c02f8d8d005e 0xfd40a8844d1602 0x363446e847b0896) (w 0x109c20940839602 0x61e72e88a682a3 0x13dc3cb89cf0aba 0x92c3d4889101ae))) (q (q (w 0x35ac11c81bf0452 0x15d457d8b430da2 0x19a402f85c317aa 0x2c0401788e90942) (w 0x2142137cd8d1596 0x13dc07b889115c6 0x1c043cc814f0f9a 0x274c3d687a70e1a)) (q (w 0x27cc4358e5d16d2 0x23a4250805f1176 0x36345658b01005e 0x3dc36888a681ef) (w 0x54413783a709c6 0xebc2ba85c902de 0x23343348bd511fe 0x17c2e18d5b0106))))) (q (q (q (q (w 0x2b2c580802f11ba 0x3e0c07b414f9b1a 0x1e5c3f686d1114e 0x12840b780d709ee) (w 0x2b2c580802f11d2 0x89c42d41519b1a 0x2bec21382bb1ad6 0x138c35b83a70d3e)) (q (w 0x1b445e988a701ee 0x356c0a781511122 0xebc2ba85c902de 0x19a42e18bd511fe) (w 0x2c0402f8d8d005e 0x237404188cd1596 0x3dc5eb8a5c81ef 0x363401786690b86))) (q (q (w 0x3de5658b0100be 0x170c07b8bd71911 0x17c6c6802f0cd2 0x241a07bcacb1602) (w 0x297447484a116b6 0x237455285f90c2e 0x23fc2ba8083119a 0xbc33485c317aa)) (q (w 0x2b2c580805f1b1a 0x2c04041897301ee 0x11ec4b940839b1a 0xe7a07bcd8d1602) (w 0x6b45e986190626 0x172426b85050206 0x322c2e184e30d82 0x19a40418bd701ee)))) (q (q (q (w 0x2c04565805f005e 0x1bf44d6414f9b1a 0xbc40d6814f1122 0x141436080c10206) (w 0x322c2e484d709c6 0xea45e985f911fe 0x2f5c5ea8b0301f6 0x2b2c01786690106)) (q (w 0x363407b85c31602 0x2f54581875500be 0x20c5eb80f70b86 0x2b2c017866900be) (w 0x6fa017cd8d1602 0x1b0415e8a890476 0x20e0028de080bf 0x20c11640f7845e))) (q (q (w 0x3ee19281be8107 0x2ce20a7c477163d 0x1320a8c1270f4a 0xea465d422d9c9a) (w 0xe3641c88d884df 0xec6021804b0871 0x1af2209cd690c55 0x35fc25e44339b52)) (q (w 0x15840b584f68903 0x16a63068b048ac7 0x1572115c6d30455 0x128427b46038942) (w 0x19361788b4c8c93 0x198653789fb150d 0x121e5f084871131 0x221c42289fb0b1d))))))))) (q (q (q (q (q (q (q (q (w 0xe422c7c02f115e 0x1c0c3f24667991e 0xf7c2f7466f8cbe 0x3dec45446b7960a) (w 0x147406484f28dfb 0x2d343f3897c8e1b 0x5ec54747559026 0x1e6e3ce84f68f2f)) (q (w 0x203a3e0c17510b1 0x68c0d747c999c2 0x158422084f68f9f 0x1f760938b7e8883) (w 0x1f9e6d78c890a7d 0x264246ccca31a35 0x235a014c02901c2 0xaf463348d79b8e))) (q (q (w 0x25f61918be692e7 0xcbe35e832f0d89 0x32b24c8c7db1025 0x258c225844d080e) (w 0x29e05382a0936b 0x25024e9c4690b71 0x1b9c5a649418a8a 0x27ce22d87fe93ab)) (q (w 0x182a3f3c19d0fcd 0x1e244b542cd859a 0x250e17f8942947b 0x2a262f287cb1021) (w 0x2b2e1b58369037d 0x15824fac9f51669 0x222c2508afb87f2 0x72a440c8851102)))) (q (q (q (w 0x35c6828c650d52 0x1fbc3cc87ad0e9a 0x17120e5c4a10f4e 0xec3b846a994ba) (w 0x2da458c80910992 0x25ac00787ab174a 0x2a541ec8125150e 0x2bfc45843d994de)) (q (w 0x3c1068a108f4f 0x1d5c54383410072 0x1dea3d6c381101e 0x2012580c50f0a26) (w 0x1d9c5584805947a 0x2c7e0fd8df09563 0xbc4944b39873a 0x2cee1c4818b06ae))) (q (q (w 0xebc5a1cc3d12d5 0x11341f08c1096b7 0x14cc58143e18896 0x5d440b4b6995e6) (w 0x5d44324b7f86fa 0x2ede53380bc90cb 0x2f2e0178d1d101d 0x3aba4f6c9ed1159)) (q (w 0x26443164be187c2 0x218c0ba88b29323 0x16747ac84f497cf 0x229417d88929813) (w 0x323e1f085c698cf 0x329e2a28c111859 0x2c6642e8b1910a9 0x21a2653cca71d5d))))) (q (q (q (q (w 0x3622670c8b902ea 0x4cc4504ca7994e 0x3ea44574ce991ca 0x2ba657486dc99e7) (w 0x2b1a67cc03b0dd5 0xbfc4194cfd850a 0xfb430e4d019032 0x2acc35f81bb1a1f)) (q (w 0x53e325814e9a2b 0x1bca68cc353036d 0x5ac762833f06a6 0x25b47528f189a57) (w 0x1c044af8d2b150e 0x34ae1c4802f0dba 0xd5417b807300ee 0x1c0c3b38393072a))) (q (q (w 0x263a696c389005e 0x10945c84c8f991e 0x1236551848c9723 0x2902697c0e11dfd) (w 0x2906089811707de 0x277a636c08918d9 0x3aac0764d398d96 0xfb46434d418a66)) (q (w 0xa6c728861d0746 0x9643b94c878522 0x9326a6c2911a87 0xa4c5134d658692) (w 0x230c48188bc9aef 0x35ee45f88c9118a 0x3ea4422817b19e5 0x35fe3418e3519e7)))) (q (q (q (w 0x2f2a3a8c75111d5 0x32ec6bd4d81939e 0x17dc03c88110fde 0x347401786d10bba) (w 0x2e643528c869b1b 0x384171829b0d6a 0xb7c564802101d2 0x2d2c0d08f088d4b)) (q (w 0xebc32446b59912 0x35946c6887a8c93 0x3a4171827b0da6 0xa6c56486a50042) (w 0x2e6665788aa8d4b 0x32be5e28bcd01d9 0x18640df82651e3d 0xa6c148887b1ca2))) (q (q (w 0x39126a6c2df1a9a 0x22ea5b6cf2916da 0x1545b64d8d86f6 0x1704504405586d6) (w 0x36344b54d95889a 0x3eac4774da3805e 0x237461e8da29b63 0x36ce56088be987b)) (q (w 0x29ba222c4450d49 0x13642614dcb8af6 0x3746222887a9b9f 0x37426eacf290b89) (w 0x373c3604dd18e16 0x35043604dd79872 0x34a46fb88ee9a83 0x35047218dd49a53)))))) (q (q (q (q (q (w 0x1a9400282df0532 0x56407f86c09bab 0x25e409d804f16da 0xe746ea8d7f0b6a) (w 0xd140b782df0d4a 0x1ee63dc8cd496db 0x2c9c43d829311e9 0x1ee407689e31aff)) (q (w 0xa6c72881ff190e 0x1c946e88d4d000a 0xa4416f82e30d4a 0x10c42244dd58532) (w 0x39440ff8c869bb7 0x353414d829105be 0x20c42508826990f 0x1e7474a84f700d6))) (q (q (w 0x1bdc58048319b46 0x27ec27b89d1012a 0x2a1c486879d00ea 0x30f446e8da30e06) (w 0x1b0427180551da2 0x1342058caf074e 0xd2c1d4883100a2 0x17dc0df80ed0692)) (q (w 0x185430987b90da6 0xa6436885dd190e 0xd400282e30182 0x2db46e88d4d0d4a) (w 0xb7c14d8e51005e 0x3474222887b0522 0x186472840519baa 0x393c77d4055863a)))) (q (q (q (w 0x6fc18e805505da 0x15602882910536 0x2a6214dc38115a1 0x217c46f8bfb1342) (w 0xb7e44d884511a2 0x304174827b0f79 0x1a96017865e888b 0x1f1a418c3db0c11)) (q (w 0xc4c7c247c7874a 0x1a544ef8bec91a3 0x2a4d0c313052a 0x10342078c9b003e) (w 0x5246248b0e93bf 0x290e52182ec9533 0x3f02568ca510d89 0x3652587c04713de))) (q (q (w 0x24ba5b6c1051c7a 0x2db46398bf516ca 0x2f400f81df04b6 0x21ec6ee869917db) (w 0x1b34369839d017a 0xb8470a86d906c6 0x77c43d4c3d9a3a 0x2c5605e8b151893)) (q (w 0x1b6404e8c3d0d9a 0x233468e8e15070e 0xd8c58a4c3d85c2 0x1b6461e86cd069e) (w 0xb8c68e8e15070e 0x30f61a38b1585c2 0x9cc00580891c99 0x92c11c88731a8e))))) (q (q (q (q (w 0x2c5461e839d03e6 0x38541c3801f05c2 0x363c05e42399a3a 0x2f2139cd1d0db2) (w 0x21ce68e86d900a2 0x8e6439823904e5 0x390c439cc5d1435 0x5bc3dd889b162b)) (q (w 0x207c607850d0bf2 0x96c78187a90d7e 0x9cc04f87251402 0xe0444a8e151142) (w 0x2f418c823910de 0x2fb2139cd1d0db2 0x303c34c869513be 0xc646ee82c50496))) (q (q (w 0x1b6468e80bd1c2a 0x33dc63947bb90de 0x11343dd80e7125e 0x92c0ef801f0896) (w 0x1eee43786d91a3a 0x2fd450484fd19ed 0x96c3dd8e410292 0x77c00f86950d32)) (q (w 0x1b6405e83191bba 0x270468e8e1510de 0xe0444a827303aa 0x358c68e823910de) (w 0xbb477c82e88473 0x2f418c8de5199a 0x75471142738d9a 0x1eee17682e9049e)))) (q (q (q (w 0x358c11c8e1504e5 0xe1c43d86d91a3a 0xaec33d8ab284e7 0xc646f28ccd05d2) (w 0x358c139886f017a 0x1b6468e8e150472 0x333433d8efa8473 0xc6417682e91bca)) (q (w 0x33dc4ad4273817a 0x305233dc92f18e6 0x2db46398bed0cf2 0x1a64607867b1c92) (w 0x37741258ab3058a 0xc6400f82e303be 0x19ee12a825b017a 0x1ea46ca802116d9))) (q (q (w 0x3f446d5809f181e 0x2f418c867b1b1e 0x1a54392467b84b6 0x19ec7988d8f1bba) (w 0x9cc4668255049e 0x113a139c0bd0632 0x17b46ca467b92ba 0xc6459986bf10df)) (q (w 0x2d0c74a495d817a 0x137c6ca8a3f0752 0x2706060887b0a1a 0x1f9437f865f112d) (w 0x2cbc44bc70312d6 0x125c26c81a313c6 0x113433d8451074e 0x31cc2fc86130bda))))))) (q (q (q (q (q (q (w 0x303c0b7895d1382 0x7cc0df823d04c2 0xb8c05e831910b6 0x27060d58c4492bb) (w 0x226c42f8125150d 0x277e0b781ab033e 0x17b422684510cdd 0x2f460789730bf2)) (q (w 0x3bd251fc29313be 0x6ac5b6c47d17c2 0x3e7451f88ef17c3 0xa4c4ae81bb03ce) (w 0x257600f80c110f6 0x99c51fc23d037d 0x3f4411e8f30982b 0x363c18c8267181e))) (q (q (w 0x30414989df187b 0x21cc6a049df817a 0xc646bb8a011666 0x277c05e8d8f013e) (w 0x922439c87b12ba 0x229c19e87590e6a 0x9ec0e083511f6a 0x2f42998da48eb3)) (q (w 0x1bfc7068f2092bb 0x68c7398e750e6e 0x278c607816f0356 0xbb40e0887b0eb2) (w 0x257405e831905d2 0x7cc5b7473790e6 0x113422888968eb3 0x5bc0d185f90bda)))) (q (q (q (w 0x25144ae89e30eb2 0x1cdc17486c91df6 0x2f418c887305da 0x11f459589e4912f) (w 0x17b444b895d8356 0x1b2477d89450c26 0x21cc17482ed0e6e 0x28fa309c0bd0632)) (q (w 0xade6078267056e 0x21ec149861311e9 0x9cc43d8cff0c27 0x3d3c66347378472) (w 0x22f42ba8587117e 0x34e42998a931192 0x25cc5998dd30bd6 0x216c0df81af058a))) (q (q (w 0x30f413382b7047a 0x230439b81ab181e 0x21ec1498613112a 0x8e405e831904e6) (w 0x25cc2f6895c835f 0x3abc60a885b0a86 0xc6412d81ab181e 0x6bc4668b271b1e)) (q (w 0xadc0d58b2684e7 0x9ce0d78a6704e6 0xe9a149ca67035d 0xe8420a42b78cf6) (w 0x25f46b68d8e8bd7 0x2942309c2951d82 0x17e44838b770812 0x1f2c2f485e70b9e))))) (q (q (q (q (w 0x112c1d48ab70e26 0xba40a480c1089a 0x7046b78efb0d32 0x1f3c43588ff0632) (w 0x34522f4c6131222 0x17a46c787a90576 0x1f3c43581850c26 0x214445383190e4a)) (q (w 0x1ea20c2cb2713c6 0x363c4e3809f162a 0x9140c281df199a 0x20d44338b270632) (w 0x6bc1398293119a 0x323a0d7cd33030b 0x6bc43d427388f6 0xa4e5e4844c835f))) (q (q (w 0x17a60358e791d29 0x2a1a05ecd8b0179 0x9740d74445888a 0x2fb44664185830a) (w 0x1a6412586d31c8e 0x77c0df83630c26 0x15417381d51bba 0x3e6c6bf824f0f76)) (q (w 0x61405e8b270632 0x3b46b98bf4835f 0x1b4c7238e431bae 0xd8c30986990496) (w 0x37740ee81df037e 0x1eec02882e703aa 0x2edc18c89e3049e 0x2c4a309c1af030a)))) (q (q (q (w 0x27047cd47378bda 0x6140d78bb70c26 0x184e02882ec835f 0x6123ddc3191b1e) (w 0x4142a647cf8d9a 0x37bc62d8bf91c86 0x216c2ee8d471d72 0x6fc1b186d104ba)) (q (w 0x38ec17487cf04d2 0x3e6c3dd826300aa 0x2f40d781850632 0x270412e81ae80ab) (w 0x6bc0c28fc700aa 0x2f624c84f080ab 0xf0c25c80e70a15 0x22dc48188ac820b))) (q (q (w 0x61645988b11156 0x6be1e28407089d 0x1ffa18cc5150b6d 0x184c173450b8a2a) (w 0x184e0ec831d0a9b 0x20823ddc1d90525 0x1f3e3bb885702e6 0x28d242dc3a517b1)) (q (w 0x5c45fd486788ea 0x225e1888a9090e7 0x2b3a2f9c0070be5 0x34f401748b78dce) (w 0x240e1c189669193 0x1e5a4a2c6e513a5 0x1b944f9437d86fa 0x1ee370807a8f2f)))))) (q (q (q (q (q (w 0x329a4aec6e513a1 0xe0440b4967834e 0xdee1bd8248902f 0x2f92355c6e30d55) (w 0xe8c3824387870e 0x1c163748a608dc7 0xba4e0c02f197d 0xe0459d46bb8d76)) (q (w 0x274e1c08b9a93a3 0x25822aac17d0aa9 0x1b9c1c949618dbe 0x277e2758c088dcf) (w 0x2d32246c3a30919 0xbac55d46e98dd2 0x1cc6370873085d7 0x2d42484c90917bd))) (q (q (w 0xe041ec437986f2 0xe2401783928703 0x23264648a6687b3 0x154203dc6a300f5) (w 0x1458745518dbe 0x1b963728c1c8dbf 0x3f12246c3a50919 0xf0c17549e38472)) (q (w 0x27960728c3085d7 0x13da484c6a31211 0xefc1d349f38752 0x29864b1880c946b) (w 0x2a46651819b1671 0x10be48d842f0895 0x299a549c1a30b89 0x96c41a4a679146)))) (q (q (q (w 0x2b3e03c806d10f6 0x5cc42e405580aa 0x156c08f8e92961f 0xf8c39b4b158ac2) (w 0x2cae7e589468e6f 0x23ac47887511511 0x13ac7e587fe9513 0x21e643c889a9667)) (q (w 0x28567d98a151089 0x2cee68e80551ac5 0x23cc17f80c712d9 0x24625a8c887108a) (w 0x1040b14b6f9fe2 0x2292020c14b028e 0x5720a3c83b0612 0x327a5bbc3510336))) (q (q (w 0x4cc44a41ff83fe 0x4cc57d4b9b917e 0x2ede17f88e695f7 0x22b25e4cd9f11d1) (w 0x24a437f88931556 0x22e25eccd1d12d6 0x319c43e4bdf9682 0x22d417d890a97cb)) (q (w 0x15ec1c04bed911a 0x2fee12a8d108703 0x2a2604c0df14e5 0xc9438b4c0f81be) (w 0x106020815c982b 0x13c260ecab110a1 0x10b45a24c31875e 0x24ce499865e968b))))) (q (q (q (q (w 0x30f63418ca31e85 0x392c0ef8a691981 0x11ec7264a69999a 0x219c3a085c298cf) (w 0x11ec42d8ce7193a 0x9ec4dc47418c1a 0x19a42e685db0cea 0x137448b8c588bb7)) (q (w 0x22bc0c5882890b7 0x22820c5c18d10be 0xeec145418d88b6 0x3b9c24486b490cf) (w 0x250452e85c68913 0x35a4245848c98b3 0x2d2c6e18a4d08fa 0x2d2e52381ac891b))) (q (q (w 0x1a1a037cc3f00dd 0x305c14e85970d72 0x12e408285d9021e 0x2f52082cc17053a) (w 0x3aba087c60d10b6 0x5bc3bb89f90a8e 0x165e18f8eaa8973 0x12842ce80f909ed)) (q (w 0x22c45c988b881f3 0x21ea5c9c02f116a 0x173c57f4bd59ce6 0xafc08a4c17875e) (w 0x5d41ca4c738236 0x49c0998854990f 0x20b40b98862993f 0x21641ab88a8994f)))) (q (q (q (w 0x32fe10888c4995f 0x27d2660c4a115f5 0x2b6a4eec02f13ba 0x26c45fb49f58422) (w 0x22b40bf88269363 0x34567b2888499cf 0x76c5da82030be9 0x233c60b88e083b7)) (q (w 0x9d25dac8e711c6 0x22a213ac23f0116 0x144c2bf468d8d1a 0x51260bc5b9126e) (w 0x2a544a38dcd0af6 0x34763348bd6828b 0x1bca69cc3231a9d 0x34f617982f71dde))) (q (q (w 0x1792068c0d11d09 0x25e26a0c1f103de 0x53a6a3c16f0b8e 0x14bc282414f874a) (w 0x173c44e4d4d8962 0x352c4454d4f913e 0x358e28a89469a97 0x29726b6c2111205)) (q (w 0x388c1774d739282 0x35fe1028f269aef 0x32ca6c5c31f1d2d 0x2062659c8210fce) (w 0x32cc0bd817f0fce 0x363e36788ac9967 0x158a6cac0551175 0x15467945638942)))))))) (q (q (q (q (q (q (w 0x128409985609b4b 0x373602a8f2e9b57 0x37465438071167d 0x9c10082910661) (w 0x15401282ef05da 0x23bc1878b8c8403 0x135408a43319216 0x11240108a429ba7)) (q (w 0x375625088e89487 0x263a4a8c6cd12a1 0x186e30d861f07da 0x25e230fc6d10829) (w 0x5fc41a4ddd80aa 0x3b9462e85c49bc3 0x37fa6f2cee71bc7 0x23aa6fbc96b128e))) (q (q (w 0x142e46988fd0a16 0x32ec0108d6505dd 0x1462281dd1cfa 0x80c71148d38da6) (w 0x23ba6b2c2ed05de 0x21123e8c8f30fa2 0xcc447588f30c6a 0x11f46d28d99128e)) (q (w 0x154017845108fe 0x8e443d88d31b2a 0xc243e84dfb8876 0x2d323e8c8f3108a) (w 0x15544734dff8612 0xbc6ca8dff11b6 0x10ec11c86d300aa 0x118c3ba8c789c03)))) (q (q (q (w 0x15dc5108d710dd2 0x3804421884f1096 0x1f444a38a95083e 0x8e438187e51b2a) (w 0x1b4c02a802f0876 0x1ba23bacd991b4a 0x23f447588470612 0x10ec11c8da50eea)) (q (w 0x1c1c42347759b2a 0x2432383c8fd11f2 0x1b743b687070c6a 0x10ec11c8055005e) (w 0x38a442746359b2a 0x1f4646d890f11ce 0xeb4210868b1311 0x16744b08d711272))) (q (q (w 0x2104426884b1273 0x1f43e886351086 0x1ff43f28da30f3a 0x234c3ba85af0e06) (w 0x1b4c36e876d0e0e 0x10ec11c8055005e 0x10844c446359b2a 0x146428889611ae2)) (q (w 0x1f4611c88411096 0x1f4428e830911ad 0x1cf42f0867491af 0x3e401b812d1992) (w 0x371c1be82af060a 0x213c48584a11442 0x235c46d890f11ce 0x3416587070c6a))))) (q (q (q (q (w 0x1bfc03e83331b2a 0x1ce43b68da30f3a 0x1fb438187e50dba 0xbc21d8239101e) (w 0x1dd42d786d300aa 0x5ec42740f991a6 0x212c3e8893886fb 0x3a3c1be817b1086)) (q (w 0x16bc07c88dd1222 0x1e743f287fd0eea 0x1540178da30e06 0x21ec469807d1b2a) (w 0x1b4c366843b0472 0x5bc6478da481f3 0x68409388368bc3 0x28a41fa8fd919ba))) (q (q (w 0x1b4c42188d315ae 0x15dc23646359082 0x251c54a83ad083e 0x18d46cc88450b3a) (w 0x368c3ce87ab0bc2 0x210c4208847109a 0x154017843b0472 0x195436988d300fa)) (q (w 0x8e46d28dfe88db 0x11b402a802f0876 0x10a430f45e19b2a 0x1456b8a291496) (w 0x1554479461f8da6 0x187c2f088db11ce 0xbc6fd80f908da 0x10ec11c887b00aa)))) (q (q (q (w 0x158a07cc6cd0da6 0x23cc646879d0f56 0x11b646d890f11ce 0x24422aac56311e1) (w 0x1eac2aa85150b3a 0xfd42368da30f3a 0x15423f844d0752 0x1b4c469847f0896)) (q (w 0xa4479c446d9b2a 0x26ac5a682f105ca 0x154017846d11be 0x11fc226802301c2) (w 0x8e46ca86d311a6 0x1b3443d88dd0876 0x2e44031446d81f2 0x11b40d38ad70fce))) (q (q (w 0x3e4013800508fe 0x138451a446d91a6 0xa401580251846 0x38413a827103e6) (w 0x7ce02a802712ce 0x1b4420a8aef0cf5 0xe541788a43000a 0x1b4c36e876d1b2a)) (q (w 0x15421d8239005e 0x234c23681f302de 0xabc18541f381f2 0x28846e389610cde) (w 0x2654165850b0662 0xbc36e876d1b46 0x2ca4492427180aa 0x2d04017866f12c2)))))) (q (q (q (q (q (w 0x9d40c188ee84eb 0x288411b865c84eb 0x114413a833104e2 0x1c0c3f2896703e6) (w 0xbc07c80f508da 0x21ec4698d9500aa 0x37da07ac43b0472 0x364c6d28d9903b6)) (q (w 0xbc228847f08fa 0x10ec11c86d300aa 0x8040608d1f186a 0x234c07a83c703c6) (w 0xb9a07ac0f5186e 0x36945a682f11c46 0x15401782511b2a 0x234c07a81dd04ae))) (q (q (w 0x35da07cc43b0472 0x77412b847d1436 0x234c07c81db84a2 0xc4417240f981ea) (w 0x3e40708df11c46 0x774126825704a2 0x1b0207ac8d301ea 0x46c08c81991e82)) (q (w 0x3e42a0895a81f3 0x38417488d3004e 0x3e607a831f15de 0x3bea0f9c9630899) (w 0x153457a82911e72 0x3d430988d31c72 0x369477089f88403 0x802138c05502de)))) (q (q (q (w 0x365402a802f0c9a 0x3e4138843b0472 0x3842100c8d301ea 0x254410042718d9a) (w 0x15346d2864c8403 0x3e410081dd03b6 0x10ec11c88d301ea 0x3d66ca8055005e)) (q (w 0x1407a8d27037d 0x1dac16f40f983ba 0x24a20edcd5d0b5a 0x182100c02f0b5a) (w 0x8047e98c6b1bb6 0x6cc51283711ec6 0x3e40fd825715de 0x365402a843b0472))) (q (q (w 0x3d464d8d27000e 0x1866d281dd000a 0x1841898bd105cd 0x2140ac40f983ba) (w 0x2c1c68740858112 0x21422486390f52 0x6ec126805504f2 0xb9c15c8aef1e06)) (q (w 0xa8a100c1dd0626 0x154100825f1e5a 0xae415d8f031a4e 0x2bbc5128f6305ce) (w 0x18418981dd1936 0xb7a100c0f5000a 0x8042d681db1f96 0x365421d823901f2))))) (q (q (q (q (w 0x2894173827b1b4a 0x326c030831315de 0x362c00281dd01ea 0x4cc563406183ba) (w 0x3ce47398fb511d2 0xe9a07cc27b005e 0x46472086c109ce 0x384149867b179a)) (q (w 0x7640f18061063e 0x6e6c5801b0046 0x76e02a802f1699 0x1144628420185e2) (w 0x226c7dc8275928e 0x10ec11c801b005e 0x2a3a151c0f500aa 0x28841aa86f31d4a))) (q (q (w 0x21144778377060a 0x154017843b0472 0x37443bd42df801a 0x143c2898db112ba) (w 0x8e413a42e58e06 0x9d602a802f0876 0xb944ae8c851601 0xbc13a87031b62)) (q (w 0x21ec46e800d00aa 0x6c21d823900c2 0x365415181db05be 0x368c37f801b11ba) (w 0x1b743b6806110f6 0x10ec11c8055005e 0x10ec11c8d950402 0x9d63068c3483b7)))) (q (q (q (w 0x154017864d1b29 0x13ca151c43b0472 0x2f3c42542df8f3a 0x28942ee42e591de) (w 0xc2e58383c70d96 0x3e7c5cf82eb0d59 0x23d2175c1e3000a 0x197c3f589951666)) (q (w 0x237461a85f9005e 0xbac00d805519e6 0xb92198c2750616 0xcc4172cdb119d2) (w 0xbc21d823919e6 0x6c07a88dd00aa 0xcc613a830b05d6 0x149c1988451186d))) (q (q (w 0x141e381e31a46 0x19bc78e43318616 0x17e421d823910f6 0x8843d481be88db) (w 0x30d430a81e3049a 0x11b458383310bba 0x1540178c5d08fa 0x78e2288275186a)) (q (w 0x33cc33782e511b9 0x8e422881e30036 0x17e402a802f0876 0xc2c17580f5186a) (w 0xf1cc3704ea 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,846849518089030855946956030024),(12,900812294585450633),(13,75263897376239819997520007),(20,6752269527285920596103),(21,65288746528717261354746001),(23,1572993),(32,544759510679549847462585991314),(40,1121499123834839191),(42,1581239),(47,1121530462130905259),(48,75263897376239819997700231),(49,62871669612204502599942280),(50,4888573282713417055802934101672075),(55,75264524615084520771281096),(61,1035928528602734689),(63,1121530463808848081),(65,70730646913613844503167147),(66,7711585785862536986769),(75,66801121396443998319747208),(76,8117414157133615882380),(83,1089987120515678387),(94,1540347076943732806),(95,534854175943384603354314457224),(98,1841985993033531402),(104,93694961032858202682998803),(109,118477903405421912725274630),(119,117659959230615),(120,12618009843415447429145),(122,963884132261617799),(123,70730646913613845308473515),(124,596757829139645957840580272175),(125,1121498023584923801),(128,136353267695736),(130,8966171580347039801491),(134,864770297587572761),(135,9187568552323835470024),(136,1008911879848984609),(148,74962330121229603585056975),(154,27202970889757340920266758),(162,4422075372045669932871609907396640),(163,9150422813657874776121),(164,123709286916303),(167,1121528814138679501),(168,27506272499037494252404765),(171,8302030241399372595339),(182,1288063580436119574),(194,7505090787060779112545626662371378),(195,119859250954267),(196,123708011454511),(197,1008911880117420065),(198,8855274878243026100282),(200,113262583742528),(201,1292565532004139034),(210,1687726),(215,986406529787338887),(216,569517102945257196904988704902),(219,222104838832168),(226,31131758528153741401669642),(227,13208413748962376736809),(229,104878779481598909382877239),(237,616566683378401483804118147104),(241,1121523314701295751),(242,8523413684433464967302),(249,116562125701265),(250,599232500034115663481835536518),(251,1085496716705276043),(252,1414163272303001629),(255,127008761045161),(256,833266540740067360),(267,17531121683048928624328710),(277,1053962721006289067),(278,7674777890847049482379),(284,639039),(288,1121528813870252205),(289,544755278406032920444406988938),(311,1053962173464789063),(312,1859771),(313,132506252337312),(315,68010158000120707809927366),(325,132505379922118),(327,34456525915544701768908806),(329,8486439136440018600103),(333,576510784042172438),(335,7121280982050149761170),(337,113811870113824),(344,1819518574713471015),(347,116562125717702),(358,59822521210098784730594229708680224808),(367,1932092624492707862),(391,9150666047630171045977),(394,1094496220117393614),(395,1085494518890553551),(396,106390195037559124419862560),(397,132505043869767),(403,106115288629401),(406,136901614207129),(407,75264192533143952200892568),(414,1414163272303001642),(415,1414163272303001626),(416,1414163272302936090),(417,1414162721943142426),(429,9150593984536695742522),(431,2250764014361208225820),(441,34759827421229969580310534),(443,96718788228419618550841369),(444,15975456864322661572640),(445,1360122824748253222),(446,1116976278525190177),(447,846824135369716858559388114966),(448,4722803382065238900765),(450,1396163716999209010),(451,86446239720610822038487062),(454,1116998272919207993),(459,1053944579131260967),(463,132503232118929),(469,26297235985448724523532298),(472,8707854109071897878667),(474,9150620989088540393569),(480,8302003221998886633617),(484,1040455773166362759),(492,1441187619047702560),(496,121510599196879),(498,11584848044703789326362),(499,136905439715529),(505,75264524642109967430238414),(513,32039965665507386935296006),(514,56831271429371022594851252093598687308),(521,8301989711202151424064),(524,1085487920612253835),(535,130306356666570),(537,75264635318065312367788238),(538,968376736571383955),(539,1085496168627699919),(544,856757873700759480692629520406),(545,1504246261309063238),(546,455617247535913049483471224858),(556,34155512103393492074094668),(563,1585329197751664657),(571,1121528814205788361),(576,599232500292505204447992463560),(577,118211393142934),(579,86446239720617420114886678),(580,1121520013012082833),(582,1013428124397052049),(583,1008923428546789520),(585,1080987069898670224),(586,136903762042904),(589,9187564044875917295823),(602,1094495120404390089),(604,75263934238194521875161121),(611,1292580927314640918),(616,75264561576132710787383496),(632,1540279456911474758),(633,1540279456911474710),(634,1540279456911376406),(635,1540278906820018198),(641,8080646800015084404883),(653,579425459774628592790428836040),(656,1837521980254421017),(660,36271058496239748084465688),(671,1085491220019675289),(676,1121523314298642585),(678,1121499123901980838),(680,4464621029226359275576),(685,1558296054712647754),(686,1558296054712647706),(687,1558296054712582170),(688,1558295504352788506),(690,995411530085949640),(691,133055739748507),(693,128657693171867),(703,1837521980522823709),(704,3431499767861029175324),(710,121510733349021),(711,37222805922695227471906260298802626592),(714,123160135155868),(715,1121530462734835865),(717,9187491979034602627275),(718,12618090910408166268998),(719,12987052816778052313120),(720,316941969902744236751417720854),(721,856757874586225719177231654945),(722,12765628834750780792858),(723,7600743172038122463310),(724,75264524642109967228846280),(725,3247018808627060539418),(726,102265050898493),(730,123158188490785),(731,12987084341976316444704),(732,12987084341976316379168),(733,9150666050926625685601),(744,7504788693721075031186426613301288),(749,111834013960417611940257874),(756,9150548914452743004207),(757,1053962173196869770),(761,8486488680436113793171),(769,12765664863547799822362),(771,14462751814677760114728),(772,36271648864101102483046444),(773,891425031574052344718489354278),(776,1085494518957400233),(781,74961998034796980729086112),(789,105562780590144),(791,8929264587446643253417),(795,83571004416057),(798,1013430326641827997),(803,4021867631414115401768),(804,103367400792108542871592982),(808,74962293200719307437859016),(809,8855495627750747005067),(812,911193692718559914615343013959),(816,4543799540227932346592598109192214),(817,8523368657784717525126),(819,4722659250934311747616),(823,576522881690370110),(827,10201260055),(828,986402131471908998),(829,13893214406),(830,134704335896755),(833,123155504037921),(834,968389932321726615),(838,927847086555775009),(839,4132561606655254822952),(840,112443752355270242096021554),(843,8929061902373466005673),(850,1657430223572762704),(851,708171223601909577270332014624),(852,1013430327178756256),(853,11806461178467313852448),(854,8929206034605582499975),(855,1639371844329496620),(858,1121520015696437393),(859,8560329705974331482318),(861,616562149537521436536150958209),(867,1121523865061097589),(875,9187564043226314096814),(877,118211393020039),(878,28992077886),(879,7896138809287613046923),(881,75264598469620858474914005),(882,4169401058206027333664),(883,11806425149670295044128),(884,436884902144049184),(885,213856219643910),(886,1035945575932575878),(887,216055242899462),(888,218254266155014),(889,213308745809960),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,3449143),(894,9150512907648506642489),(895,3514655),(896,3547451),(897,27717009470),(898,29319845736435871566536763),(900,8523382168583667310797),(901,1687599),(902,1540297598853333017),(903,3383583),(906,9187568552323835429075),(907,1121530462063755417),(908,66496823744058005491163275),(909,216057524879400),(910,220455571390504),(911,129205167055014),(912,216059672625224),(913,3187043),(914,12953485487),(915,6125540258811272061682274741354538),(918,3186987),(920,13577452223124608966753),(921,1121528813870080169),(922,3481903),(923,131957033328807),(924,3547439),(925,968390482010407111),(926,17531416866987303042629638),(928,9187564045425673248975),(929,3383607),(930,8486344547104015343750),(931,15637840044),(932,129206509420683),(934,3547447),(936,8634112177563386011744),(938,316949224232465717916732997664),(939,3416379),(940,72542670448848202525573264),(941,2842939),(942,13208332681418425950255),(944,131951059804241),(946,1288077325875019802),(949,29319845722916825541869600),(950,3547457),(951,3187015),(952,3099395317538511470598),(953,132503232176296),(955,85771571175457),(956,64685206127272410331078795),(957,224306009833544),(958,3210003717241516040217),(962,4422075381112613579962085317804054),(963,3481935),(964,3514703),(965,9150639005139001606187),(967,34457559077345613054541842),(970,3383639),(971,12987016787981637378080),(972,3449175),(973,1932092074401251350),(974,3514711),(976,11585037196439035723823),(977,123160135155913),(978,1292583126337929242),(979,886434588447054839993682411584),(981,3514715),(982,2596413366571885129873384928395282),(984,869298643475431581),(986,576509136654090295),(988,8929264581400738447499),(989,69520909405721580577022087),(990,576493741612089370),(992,927827290380312609),(995,8634058128326718439562),(996,4722888963653842223154),(997,3449191),(998,11585073225236054728730),(999,105563586428961),(1003,9187573055923462799541),(1004,3416427),(1005,3481963),(1006,1288079524898250777),(1007,972895731106586825),(1009,1013428677374484683),(1011,132506251927705),(1012,1103514963975757970),(1014,3416435),(1015,3449203),(1021,316940156329556390618482655294),(1023,12987084341976047943712),(1024,127008023109834),(1026,316944992623171196288982704190),(1027,74962293200719307437867208),(1028,114363102503051),(1029,4169401060405654708286),(1030,118211460325511),(1031,27918336062),(1032,28186771518),(1033,28455206974),(1034,316947410474810426097557692478),(1035,96718788228419618752167965),(1042,74962256293718160435380270),(1048,36271648864106050285371436),(1052,1116992773347090489),(1055,1008926176184057889),(1069,1085495068377948360),(1074,1080949679992610849),(1075,1085485721925050569),(1078,100067236249654),(1079,594281647309348241084620480656),(1080,17833685210873310782750726),(1081,1288077326143430681),(1082,16174923969),(1083,9150422813659485626426),(1084,8265006138415116664865),(1088,7018293144695921571928420030791706),(1089,117659959230487),(1099,100617461899411),(1105,16174817326),(1115,11806425149670160719904),(1124,131953811882113),(1128,9187573055923462529205),(1132,3914970575483541142330184414994578),(1149,599232500292500697545736077446),(1153,1360143716006092842),(1156,8855473049821239558200),(1162,100949475365906288218857546),(1163,14832836817),(1164,12766200861180407021594),(1165,13893189833),(1166,126453501706287),(1167,4746638506656493238599231621021722),(1168,2629919),(1169,1013428676904624273),(1171,9150621011629736509529),(1172,576496490592567328),(1173,129206509478033),(1174,3449209),(1175,70428415458710187276583046),(1176,1008908577555570715),(1177,13577731450149796642913),(1178,119311441690777),(1179,1585320401054597185),(1181,1035947773545725979),(1182,316941969755170284161741307926),(1183,3088695),(1184,123708548259985),(1185,38690090862199910749888537),(1186,12987016787981905428497),(1187,4722803380417380991008),(1188,3099395317540793450536),(1189,3481959),(1190,38689869460746876463071270),(1191,4722911475605067776056),(1193,13893189703),(1194,123705863839768),(1195,9150666051479267770566),(1196,127008023109782),(1197,119311240388806),(1198,1855545175393804320),(1199,17833685210871661313736710),(1200,544997684231667774),(1201,116562259992721),(1202,3547423),(1203,123708950913169),(1204,13893156945),(1205,28723642430),(1206,4722645736836559159318),(1207,8855301932278463569979),(1208,13960339527),(1209,136904768463029),(1210,968386083359498375),(1211,120410416398475),(1212,123158188392481),(1213,1008919579114192929),(1214,1121529913448865973),(1215,1020099166546597742856454520864),(1216,123708951281809),(1217,1053947873035296801),(1218,1657391190910009385),(1219,118211527385238),(1220,29017319088589939268976656),(1221,1044962122311065775),(1222,1121523864993988761),(1223,1085491219751624864),(1224,4722848421910810181674),(1225,11806492703664571375648),(1226,3514721),(1227,3579082725450198769693),(1228,9187564039926302974112),(1229,66524816007200),(1230,1053965470992777249),(1231,108203325476538538166706251),(1232,9187573047676252905653),(1233,126453501706319),(1234,102814874558598),(1235,1013431426891784399),(1236,1040449725382910154),(1238,16174424110),(1239,2629943),(1240,284744949562805009548906274838),(1241,972895731307700371),(1242,1040451924674601105),(1243,2547999),(1244,1040432131183337622),(1245,9150593984536427307062),(1246,9150593972441799458873),(1247,1121496924475826326),(1248,74961887183172657987985472),(1249,106114953052206),(1250,12953395246),(1251,12953485358),(1252,213310893555784),(1253,16174424143),(1254,1974478),(1255,3416411),(1256,35738087563281),(1257,38689205310399632579715104),(1258,508942496181977120),(1259,127008023118031),(1260,118211460325577),(1261,123709084794958),(1262,4908922545916147892858507464523802),(1263,103371201177185291808202822),(1264,8929174493463661822102),(1265,708163969013839111175342243872),(1266,9187559539076192723097),(1267,12885696545),(1268,1013423729370775712),(1269,106113409425553),(1270,981890282352754721),(1271,127005875364010),(1272,38689574245281106435366974),(1273,1540340479806816278),(1274,4722848401019082498074),(1275,13208413754460270542886),(1276,105563586494497),(1277,1008926173768187931),(1278,972895730905047175),(1279,118211795427475),(1280,134702658117778),(1281,1035930179346415643),(1282,842274297670213779),(1283,123159664599129),(1284,8855446081008020537488),(1285,1080987070167130256),(1286,8486484158686758821927),(1287,136353267449976),(1288,1918659564040838266886),(1289,32340684347767820887670790),(1290,123155772538913),(1291,1630414672786972770),(1292,824250001340702771),(1293,114363102060679),(1294,106390194929469433955590176),(1295,85772108046369),(1296,508942496047685664),(1297,132505379938511),(1298,129207314800838),(1299,123154966773807),(1301,13355960682153647882282),(1302,4722848401019082522671),(1303,1013430327178813600),(1304,1085491220020134095),(1305,83568722632727),(1307,8302003220902328230038),(1308,972895730905194646),(1309,1013428127551529110),(1310,22482518078),(1311,12685050024),(1312,66800678634040638034854036),(1313,7674777890849063100551),(1314,1085485721589465289),(1315,1121514516997619865),(1316,1080969475833266320),(1318,123709622509772),(1319,1121520016233603229),(1320,136904298930380),(1321,13208904651218371526694),(1322,136903694753961),(1323,7084387452663326171179),(1324,121510196502728),(1325,1121529363693240532),(1326,123709890977992),(1327,8634112159971199967296),(1328,968390482009923719),(1329,114363102093451),(1330,9187577558973267247304),(1331,136352394911790),(1332,8671010147324763955334),(1333,74961702814824861489430680),(1334,8855378513267365576845),(1335,4722803382616404246560),(1336,58337054090517623562469515),(1337,55616380669045303061651592),(1338,132506252378321),(1339,123709555318944),(1340,9150598488137598763160),(1341,869298094323687584),(1342,869295894763380881),(1343,123709823721632),(1344,927847086018904097),(1345,8855486620552029077654),(1346,113812742299787),(1347,576494839311581206),(1348,4908922549543589146268020377108518),(1349,100065222246447),(1350,8265123232005697019962),(1351,10551929457416452915225),(1352,869298093652418713),(1353,1013430876934512797),(1354,4722803382616941117472),(1355,4722780864068645797914),(1356,1058469621718966407),(1357,27506161805062804009533446),(1358,127007620407462),(1359,792356585258758943291015151648),(1360,1121520016703504534),(1361,8855450584058294812829),(1362,1085496168627806416),(1363,7505387856700126030729720984199195),(1364,7674741838960152158348),(1365,1288079525166710806),(1366,869298094524833945),(1367,123709622419609),(1368,15200662088029871276057),(1369,616567288431679147526644490420),(1370,128652524994639),(1371,1288061931168702486),(1372,15052930516600733884422),(1373,1040449725517127830),(1374,11745444009),(1375,13960339531),(1376,846820508149126327687409426454),(1377,900821639964467334),(1378,3209985700644520198170),(1380,842273747645841542),(1381,103916399558813),(1382,12886179873),(1383,1581135),(1384,1121523865665241272),(1385,869297544769020057),(1386,55616491349509745386070151),(1387,132506252337354),(1388,8486322008206566809616),(1389,576493741612023834),(1390,38690090731581227435180057),(1391,56825306493165181198278796),(1392,1008911882129981473),(1393,1121530462130856089),(1394,113813010702471),(1395,1013416031648391321),(1396,4722645736286467702806),(1397,136904768421977),(1398,8486475169637500305608),(1399,109413756493959),(1400,75264635363109005894017224),(1401,1121520017039089872),(1403,1013428127618302105),(1404,10469253145),(1405,12765628834200420999227),(1406,4317051569790144544820),(1407,13208413754460270772294),(1408,1837521980254511180),(1409,69521536658088626178605256),(1410,8560329705974331457736),(1411,1040455772629557383),(1412,1121530463808970968),(1413,8855473083357954695207),(1414,129206576603341),(1415,981870486713802769),(1416,11437229051170372501531),(1417,1080992019110232231),(1418,856711332602670283501880361034),(1419,1121496924475826311),(1420,104580127014836859749089308),(1421,132506923425997),(1422,75264118786712700272099528),(1423,12416614571),(1424,1121530461929537689),(1425,4462635249165255837419295248351370),(1426,73752592536779443454320793),(1427,16107962497),(1428,1035933474257379361),(1429,64683139736095152537059360),(1430,11806492703664235683872),(1431,1040450275608510671),(1432,1121528814205984976),(1434,856725237389638869256136818714),(1435,120410483581133),(1436,869298094256513184),(1437,63),(1438,837753100084658209),(1439,1842020077893926918),(1441,4722762847470307754006),(1442,14832754893),(1443,1841985993033465862),(1444,1013430326641533073),(1445,616559126411297644121521619088),(1446,576496490592534560),(1447,186368428949510),(1448,614085966046746495932573401138),(1449,7932924208295196278922),(1450,9187564044875917402320),(1451,9187573055923462873301),(1452,106115489857593),(1453,38689426653311919024750614),(1454,1089973376687399081),(1455,9187564043223428407462),(1456,123624987840968476690931730),(1457,1504253408134668358),(1458,9187568539678377894089),(1459,1666466560019808338),(1460,75264118786712700137881800),(1461,15089729419809256800296),(1462,1013423728565158033),(1463,12766200861180407791708),(1464,30830486416546749686562822),(1465,4722888963654916128830),(1466,108203104088588605979287631),(1467,66498041229166870657138749),(1468,544757697290793403921059741836),(1469,576496490189807648),(1470,85772108693537),(1471,11806492703664504242205),(1472,117657945956491),(1473,8929206035155875692742),(1474,1085494518957662409),(1475,1121523315976626377),(1476,1558304301049856011),(1477,972895730301067417),(1478,4464548963385447268384),(1479,38689869460746876731506730),(1480,923349534779777160),(1481,111230326070596811302240320),(1482,576494840318345254),(1483,1630361895557636173),(1484,846816881224440323224990384150),(1485,981897980947316763),(1486,127008761258150),(1488,63475173277808086433841299),(1489,28110587807869520008265734),(1490,38689205305888334693007386),(1491,7626502960197297506168624367894600),(1492,1085491220020125856),(1493,1089990971021205705),(1494,119310837670039),(1495,1085496168560591049),(1496,118761684885527),(1497,1666466566462398514),(1498,59487983428382150590640564383324520527),(1499,9150566894760553275417),(1500,13651113095329265180691),(1501,8560329705972183711912),(1502,8929061901822569136274),(1503,4722884429816101527578),(1504,1540294300318351379),(1505,1121528814004502732),(1506,136903762043084),(1507,1121523315976560841),(1508,128657490829387),(1509,3408064),(1510,136903761952921),(1513,1121529363693281496),(1514,102266259505210),(1515,1121529364297220297),(1516,65893541556461497951191062),(1517,2596448045215476163393457429659680),(1518,1121523865061171353),(1519,1117015865776078881),(1520,123708951240849),(1521,17531343052985563827470346),(1522,9150449853955188408377),(1523,1053947876390813729),(1524,1612416766616059942),(1525,108208048433055081739894822),(1526,9150666030035837517881),(1527,972895730300797011),(1528,134706416484541),(1529,1121520016703463627),(1530,75264561576132710451806408),(1531,1288061930967343126),(1532,1085496168560664777),(1533,113262651056272),(1534,108207753172555520635887714),(1535,1044962122311327951),(1536,1121515068766748853),(1537,13893156939),(1538,9187564044322335940742),(1539,13208918209852317950050),(1540,64986551913254707258335368),(1541,871584748658467005222938746912),(1542,62266542601580736218923030),(1543,64987511238522682488291475),(1544,121510599155912),(1545,127006881923177),(1546,1121530462063730841),(1547,8276094666766743728559593160441885),(1548,1085496168627699915),(1549,9187564043225576104141),(1550,15200801730404846911520),(1551,1058460275534569670),(1552,9187564044874642219212),(1553,1117015867454570701),(1554,10551947485560669921312),(1555,132506856317129),(1556,133606837706953),(1557,132505044304017),(1558,1013430876330262673),(1559,120410684907718),(1560,12618036865563303231567),(1561,1396163716999208998),(1563,127007553347719),(1564,1089990971155439762),(1565,1121515068766822581),(1566,1008912431550955553),(1567,9187564039927309738191),(1568,1040449725315375251),(1569,9187577545775973195927),(1570,1425552),(1571,1121523315305160857),(1572,127005875298350),(1573,12618090910408166268950),(1574,968382784086392978),(1575,27808651550416138681237526),(1576,936862534296068231),(1577,8523382168583599734931),(1578,12987016787981905813536),(1579,126457662799974),(1580,8302021235847640326289),(1581,1121528813870399686),(1583,1121523315305357481),(1584,75264561490556619406639264),(1585,1103514964042612871),(1586,11437499272096421175318),(1587,1085491219147350155),(1588,136355549880537),(1590,8117508748118953459857),(1591,116008611299462),(1592,116009685147786),(1593,7969808679346279465096),(1594,32038674276311596202786826),(1595,1121530462130839705),(1597,70730204169238078947467402),(1598,1013420430030217361),(1599,118211392749703),(1600,113261911916591),(1601,132505044336785),(1602,224854087524358),(1603,11806492703664705568797),(1604,123709890822301),(1605,1013428677374443677),(1606,28723388481),(1608,113261912653878),(1609,981904030141407378),(1610,1035927981598785670),(1611,3911061066183835009030),(1612,109413152407687),(1613,1053944579131490442),(1614,9187564045425740357849),(1615,102265051111451),(1616,8634058125027915120778),(1617,106115020071065),(1618,4722848400468722704410),(1619,1053928084376207393),(1620,106115557032093),(1621,128106460790951),(1622,1040448076048335047),(1623,7600923335263932358715),(1624,968388282987135111),(1625,8892344059007815778337),(1626,119311441748175),(1627,1103514961828012178),(1628,972895730300936330),(1629,1053962173465280650),(1630,118211393175753),(1631,8634004010904221769771),(1632,104576326629737570555781179),(1633,1040455772025577647),(1634,8634058125025498710151),(1635,38689869393186286123597850),(1636,6125441223305713277384093356670982),(1637,8633913996643820191879),(1638,1040432681274695830),(1639,968391031765778567),(1640,8892339564757392293904),(1641,15827824379233628250182),(1642,1040455773166624934),(1643,1612398074918617126),(1644,69823804979453883109982342),(1645,1657391190909968464),(1646,12765664862997775466522),(1647,8855446083207043825808),(1648,1116998271174115361),(1649,9150638968851158327395),(1650,11437499272096421175334),(1651,981890281547448353),(1652,1080983769819512859),(1653,8486511180284925698087),(1654,1121528813870399654),(1655,8302030247448095752349),(1656,1022436975872401546),(1657,123158188458017),(1658,1049465171377447046),(1659,1035947225669755014),(1660,213860044914694),(1661,131951059927119),(1662,4722884429266077171738),(1663,13825605679),(1664,9150269686871960772624),(1665,13577380161131920351249),(1666,1540279456911474743),(1667,1121502422637977753),(1668,981868288160776225),(1669,927843788289327131),(1670,1080966175620202523),(1672,13825851536),(1673,113262583087151),(1674,981886985562406939),(1675,164378196393990),(1676,14905261979072161218600),(1677,56826413423925238221193362),(1678,1121528812863561843),(1680,8523413693231168536710),(1682,995415378779332754),(1683,837765749569536138),(1684,1080987069696835665),(1685,1318510146635915144054923187011590),(1686,2914878331710708572192),(1687,100615582834826),(1688,833266548525547670),(1689,16174817327),(1690,224308023312483),(1691,12322906976431257542726),(1692,1121502422638174368),(1693,968374537145409671),(1694,7870322661647908724924154431004710),(1695,9187577554024525258919),(1696,1612345298024603689),(1697,16174710959),(1698,8302016736649549185180),(1699,990906280116879393),(1700,56826413423925238221193367),(1701,8634112154473641828406),(1702,1094492921246458006),(1703,8634112156672665083962),(1704,27506272503543844001349638),(1705,102816082608283),(1706,127005338452103),(1707,842269349062525062),(1708,1058448728514551943),(1709,121510666248348),(1710,123159933321309),(1711,1013429776415981724),(1712,123705796304985),(1713,38690090776630969282052128),(1714,8597025012095827361942),(1715,127558852501670),(1716,123709286916241),(1717,1062978720112394410),(1718,11142315362309506523183),(1719,9187577558973266985127),(1720,1657391190910009447),(1721,1013431426891325585),(1722,1085496168560730313),(1724,1085491220020134100),(1725,7505090787060779112545627602010162),(1726,9039918025895102906524),(1727,128102769434758),(1728,2842816),(1729,13355929156955920621615),(1730,1121523315976298665),(1731,981896331680506002),(1732,123708951314577),(1734,12885418031),(1735,129205501902912),(1736,2877899250978227568646),(1737,1117024664621293736),(1738,1499200),(1739,1117015863091470423),(1740,1117015867252736089),(1741,128108541386920),(1742,1080981022584717456),(1743,128648968003659),(1744,1040450275608486038),(1745,28724166703),(1746,123157584478241),(1747,8486466127797655748697),(1748,8597218685024632193230),(1749,12765664862997775466555),(1750,4564077006535383658608659358941318),(1751,1085491218744606873),(1753,6937153602761000305435512970862614),(1754,15033663521),(1755,1053962173465305226),(1756,1121520015226929305),(1757,73146875099735434166681735),(1758,13208386729564038815782),(1759,4381532844222440085561630317002896),(1760,8302025744398761451680),(1761,1013428127618662560),(1762,65288783476248604570755208),(1763,11806425149669892284448),(1764,75263159357832243644145800),(1765,38689205305889983960449053),(1766,100614978142255),(1767,1103514964244193426),(1769,64383085141138172070232200),(1770,119854485659731),(1771,9187568539678109270162),(1772,126457662332999),(1774,123157584412705),(1775,579425459663930110100766802054),(1776,9664208929),(1777,9187491973536373014685),(1778,1121520016166224029),(1779,515045625596097268704669745178),(1780,9150666051479267508390),(1781,136354877808745),(1782,8855450582408893153424),(1783,1121530463808970936),(1784,12080996520),(1785,114363102445643),(1786,4543799540227452726747481758023706),(1787,40213690672051462512053153896113373206),(1788,1121523862846480534),(1790,1058472370632253579),(1793,13355924648408021327914),(1795,981870491076845706),(1796,106115557089437),(1797,1523775),(1799,106115557187752),(1804,968375087236792473),(1805,132504104632492),(1806,16174817460),(1808,74962256293718160435437736),(1809,842273747646120104),(1810,134706416476340),(1811,18438258805648117498970122),(1815,13872496542763753201720),(1823,103367622207080622914215958),(1824,136903225057464),(1827,6936818046012461760659),(1829,1040432681274720431),(1830,114363102224523),(1832,1121529363692978356),(1833,1121529363625943209),(1834,1013428676367556761),(1835,11437526291494759424041),(1836,8486430115490425069607),(1837,828762948898177171),(1838,119857236893723),(1839,75264524642109965081100456),(1840,8265123242997524987979),(1843,8633913996085943459883),(1844,544755279439118145865691332752),(1847,963872585039691799),(1848,93695994235173915207327791),(1853,129205167055017),(1856,123159127523375),(1857,11806492703664571342873),(1859,968358042658816138),(1860,1121498024188764299),(1861,136355885498585),(1862,4543799557155107736773363735101585),(1868,6863017558368784269427),(1869,40047740014005548009729766421291196582),(1870,1117024664487215270),(1871,1914089222441812010),(1872,869295894427836569),(1874,213858971246598),(1875,1085496717913841871),(1877,1121530462734844057),(1879,1013428677307007121),(1880,1013428674152865937),(1881,123705595469969),(1882,1085491219952951501),(1883,9187573055923462873297),(1885,123709756661965),(1887,106114617417881),(1888,1121529912375124149),(1889,1013428677642551441),(1890,213858702778378),(1891,1013429227197423769),(1893,1013430876934668495),(1894,1121528813467697312),(1895,981868291314892833),(1896,123709823328401),(1898,9187564045425673085073),(1900,869289297358069913),(1901,837748698682466331),(1903,2176950012070290743302),(1905,1121502422705283232),(1906,9187491980133442781341),(1907,1121520016233332893),(1908,6936745975222539288715),(1909,1675403390463221812),(1910,27179474962),(1913,1085491220019650705),(1914,1013430876330533009),(1915,1121530462734917785),(1917,75264561576132708304052391),(1921,103916131229862),(1922,1121520016166199441),(1925,101167352037399),(1926,9187564039927443488925),(1927,65591900280288359054712972),(1929,9150404801458388541468),(1930,1687569),(1933,3320769749525998034962),(1935,1179695),(1936,85771571027996),(1937,113260167823388),(1938,1687696),(1943,105562780467247),(1946,8560329705972183711911),(1947,132503232151697),(1948,16174710929),(1951,9150404794861318774800),(1953,123155772473377),(1956,113262180384815),(1958,1425487),(1963,1121528813870317752),(1964,981902378725490711),(1966,127008761110697),(1968,4381530368342877992106098368331910),(1971,7674750846159474008204),(1972,66498483964537087903039633),(1974,55617266144289887205113992),(1977,1121529912375025817),(1978,8154420235271450837128),(1979,1121515068766724249),(1980,1121515067156136117),(1982,75263491412736369298186390),(1984,111829881506892948957519927),(1989,837755299107913761),(1990,108203104088588605979025455),(1994,837748702038147105),(1996,8855491099955487432747),(1998,131953543463056),(2000,1179727),(2002,837755302261776400),(2008,106114953052305),(2009,85772108308513),(2010,128655343083563),(2012,7896044216647773003834),(2013,1117012566838542363),(2015,136349643186265),(2021,117657945514073),(2026,12953485457),(2028,74961702814824861019668632),(2029,8117553796212875042955),(2031,9150548933144977547322),(2032,8117553800061904306330),(2036,1013424279059169433),(2038,1013430323420274833),(2039,14630215707),(2040,14631256091),(2044,1058459725509836934),(2046,1085494518957662415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c7558a01162d 0x5246284221800e 0x36dc28d42758d26 0x170c54c82e5800a) (w 0x1a4c0a482750d72 0x5bc100427583c6 0xb9422685c715de 0x78c21d82391532)) (q (w 0x1052100c1491b2a 0x14f45328ad70d92 0x1410083a3074a 0x36ea100c27503c6) (w 0x6842444275800e 0x326c31d8ae485cb 0x140ee824d04ea 0x21447f88a8e85d7))) (q (q (w 0x1546d186ff0617 0xbac43d822111ba 0x80621d82390402 0x8040b78de513f1) (w 0x27f2100c22100aa 0x80610082218a66 0xe4c0b78c5913f1 0x10ec11c85ad005e)) (q (w 0xbae23e8b4908fa 0x2d34178859b1485 0x1db41758d470b86 0x10ec11c802f0dba) (w 0x8846ca80f50402 0xbc4559433180aa 0x5bc3498699169a 0x29441d385c514ca)))) (q (q (q (w 0x154017843b0472 0x11b64d3846f08ea 0x16242d687770725 0x1db4175846d0662) (w 0x78c1008d950dba 0x10ec11c8055005e 0x3082175c22101ea 0x30fc5188ebb0b0a)) (q (w 0x8041758ea70663 0xbb2100c22101ea 0x306430c82931436 0x1840f1844b081a) (w 0x6c6d282a30402 0x1b2407c42218402 0xc741498bbd05de 0x1c0f180550626))) (q (q (w 0x804030887b01ea 0xbb207cca1b0442 0x78c50d80f90f76 0x3e636d820100c2) (w 0x3e42388bc513f9 0x8867e588f483c7 0x3694110894711e9 0x3e422881e30036)) (q (w 0x154017843b0472 0x8040ed40f98402 0x333c53041db81f2 0x76e78f81db01d2) (w 0x282401280870899 0x1844fe80e9078a 0x18607c820103ba 0x18603081db10f5))))) (q (q (q (q (w 0x369400d853b13f9 0x32c200dc20100c2 0xf144ba89631722 0x384667816f004e) (w 0x3e61888f6c80c3 0x2dc08a84dd18d9 0x16411e808b12c6 0x2dc1df854a822b)) (q (w 0x764014802b004a 0x16d407c8115037e 0x5bc6ee802700c2 0xa6070801b00aa) (w 0x332a015c4db1ba5 0xa46d24061800a 0x45626584aa8053 0x1f3a0ecc0050e89))) (q (q (w 0x76e4fc85b512ce 0x14c11641e380aa 0x1aa2029ca630816 0x259c3bb42019282) (w 0x21641c485b5143e 0x8b60dd8a488443 0xe246c687551719 0xa8e0f08e9c8527)) (q (w 0x8161f882050c41 0xbae2e38ec70b89 0x335466c801f18fd 0xe4e29985c885df) (w 0xefe30c81fb0d89 0xada1f8c7df15d9 0x2cbc25882b78786 0x11b60d0848c881b)))) (q (q (q (w 0xd3a1bbc3771dbd 0x2ce2246c3671522 0xf842e444dd9dc6 0x146e1a88b588a17) (w 0x149e6d78a5d0a7d 0x3b342c3899914b9 0x14fe1828b4c8a7b 0x4b454380910ac1)) (q (w 0x191a2a5c96b0f56 0xcdc16b44218842 0x1b743a680c7150e 0x158e17f82d88aab) (w 0xbaa2c2c3250591 0x33c22045e18352 0xad44dc44418946 0x63e0c78dca8947))) (q (q (w 0x184e227804b1975 0x1ea30ccb470a41 0x25b230fc1dd03be 0xbc5438667066e) (w 0x6a47f446358712 0x191e2c485c48c73 0x193672582951a85 0x24421b8c23d06e1)) (q (w 0x1b3448846a98d96 0x1b2e1d188668d73 0x34da366c6c91221 0x12d452e4707947a) (w 0x354422144b5862a 0x2d6c27b85130b66 0x25ac3ce8789075e 0x1d1604986748b67)))))) (q (q (q (q (q (w 0x1dd62bb85791391 0x11cc33d805b1551 0x1dde0c1884488e7 0x239a370c6e10ffd) (w 0x13dc25088430a3a 0x3b6c54344f589ea 0xfb455247a99e42 0xa1c13f8a1287db)) (q (w 0x1f4602a88908f77 0x19a436a47df805e 0xbc0c48b268dab 0x1fae0d488508313) (w 0xba420c0c710a1 0x28cc3ef484b9a66 0x213e79a85f0909b 0x6220c9c1250325))) (q (q (w 0x2db446641899096 0xbc035883500f2 0x6260c4884b164e 0x11ec4c78b0d14a1) (w 0xd64140833e9097 0x30ec5eb83a686b3 0x312c46e48599d82 0x542433c50d0a66)) (q (w 0x62453341518942 0x62445148d3805e 0x26c445348d7805e 0x21040d186bb10d6) (w 0xe74299891110a2 0x25cc362897d1b72 0x1f7c59388d300aa 0x235c12781bf1192)))) (q (q (q (w 0x62443d802f04aa 0x19ec78a48f18db2 0x96c41a8b2714a2 0x32ac0c4887b11ae) (w 0x704478802f00aa 0x1b644d8490f91a6 0x1b4c5c146d98fbe 0x21ac36c88a70d76)) (q (w 0xe7442888410346 0x30ec4888bf11b72 0x32ac4878ec10d82 0x2c9c02a81c111e2) (w 0x93c0df88c90fbe 0x21ec017825511ae 0x21ec12688d30312 0x3de46f846d98312))) (q (q (w 0xbc0c4887b04aa 0x1b6411d88c911a6 0xa140c98bf68477 0x3c520c9c6d9040e) (w 0x356c5c1861d0786 0x20d461d86c50da6 0x229c02a86bb0356 0x37c476089110326)) (q (w 0x68c435884104aa 0x2c9c3ef8db910a2 0x1b64469823b09ba 0x23c6017818910f6) (w 0x23c42e181491e29 0x20d412a8df11876 0x8ec36c84dd0356 0x62443d88d3164e))))) (q (q (q (q (w 0xe6c26e48f1805e 0x23c401788d30476 0x229a11dc8d70db2 0xdb41b1886b0efa) (w 0x237436c820706a2 0x2c9c2a38851005e 0xec23bec8d30476 0x1aec364822f0c9e)) (q (w 0x1df426e85bf0b82 0x93c59381bf14a2 0x21ec02a825d04aa 0x1b64469802f0312) (w 0x974593422f8476 0x62443d822f0a66 0x8be11d88d3005e 0x24440d1819310d5))) (q (q (w 0x213442887df045e 0x2c9c29988dd0a8e 0x21ec12e88d30476 0xe720c9c02f0312) (w 0x6fc45381930efa 0x14cc12788c904aa 0x974469823b164e 0x64e017818910f6)) (q (w 0x64c1b186bb09b9 0x93c59381bf0a66 0x1b6411d825d04aa 0x1540c4887b11a6) (w 0x62636e802f805e 0x24a20c9c2db0e9a 0x228445a896f10ca 0xc54768422f805e)))) (q (q (q (w 0x80629a8eaf0402 0x27e43e7816f1fd9 0x9043eb81be8477 0x1884101811c8763) (w 0x1f044544203840a 0x13763bb883c840b 0x16fe1288257037d 0x170619286991d55)) (q (w 0x19ba1c7c02f071d 0x5ec40c4621805e 0xfec2b0466f82fe 0x4b422043fb8262) (w 0x1aee3d388b48883 0x1b26207858d1fb5 0x33f4142824715d1 0x24421c1c02f0706))) (q (q (w 0x1a544884295852a 0x1a1e34389108d2b 0x1a6a2ebc5d71221 0x19a434f469b8cd2) (w 0x177633485dc8d3f 0x244233fc67f1221 0xbc1ca46818d02 0xa8633482a0872b)) (q (w 0x1ffa261c6690985 0xbc2db46d9805e 0x1ac601786b08b6f 0x2442359c02f0d65) (w 0x19a425e44b18962 0x130633484c0897b 0x2442262c6690989 0xbc32e44bb8976))))))) (q (q (q (q (q (q (w 0x196e017865a8cbb 0xa922dcc02f0b71 0x19a434e42a58cd2 0x1a4e34989108d3b) (w 0xe4214ec29d1221 0xbc32f4391805e 0x1b7601789928cbf 0x296a3bbc6690fd1)) (q (w 0xbc54a477d8cd2 0x1f06017896c8f4f 0x24f23ebc02f15b9 0xbc3da47df805e) (w 0x1fa63348b828f6b 0x1fea3ffcb571221 0xbc38147fb805e 0x204601788108e07))) (q (q (w 0x25aa407c02f101d 0xbc409484d805e 0x219601789f09027 0xf9a464c02f150d) (w 0x19a45d543e78cd2 0x2056017881491a7 0x244246bc66916c9 0x19a463048f19852)) (q (w 0x24963348bbc921f 0x2fd249cc02f128d 0xbc5d3493d8cd2 0x251e3348bd29283) (w 0x25322b3c6690acd 0xbc5b9494d805e 0x25ae0178d0292a3 0x16824b6c02f14dd)))) (q (q (q (w 0x19a463145a1805e 0x25d63348e5292df 0x3a0a3dec02f0f79 0xbc516497d805e) (w 0x24a601789289327 0x2e3a4ccc6691df5 0xbc5ca49ab805e 0x274e01789d29363)) (q (w 0x2b6a4f8c02f1749 0xbc5964a01805e 0x28a60178bbe943f 0x4a2516c02f17b5) (w 0xbc60541298cd2 0x253e017894e9467 0x1a5a51ac02f1819 0xbc5bd46978cd2))) (q (q (w 0xdfe334837e947b 0x16ea371c6e31221 0x19a40fa45bb805e 0xa6e017829a83eb) (w 0x1ab24f0c66913c1 0x19a447d46ad8cd2 0xed601783b491f7 0x2442317c6690c5d)) (q (w 0xbc54f4315862a 0xde601783789487 0x1e12524c02f152d 0x19a42684785805e) (w 0x1c56334871489a3 0x331a50ec02f1439 0x19a45ae4a4b805e 0x299e0178b4c94b7))))) (q (q (q (q (w 0x2442240c6690901 0xbc3304a6f9d82 0x2a1e3348cb68cc3 0x2dfa54ac6691c49) (w 0xbc67e4a97805e 0x1eb601787ac9533 0x1d5240bc02f102d 0xbc5ad4755805e)) (q (w 0x26460178990953f 0x20121c0c02f0701 0xbc18c4805805e 0x2aa60178b428633) (w 0x612468c8d11221 0x19a474541858cd2 0x2b1e3348e509567 0x111256dc6691bad))) (q (q (w 0x19a46bd4445805e 0x2b960178b2a95bb 0x2a22574c6691871 0x1f22544c02f0cd2) (w 0x19a43dc47c9805e 0x2bd63348dce8f73 0x5124d0c9a11221 0x19a44ee4145805e)) (q (w 0x2c360178c8693bb 0x3292333c02f0ccd 0xbc4a14b17805e 0x2c9e0178b509287) (w 0x305a595c02f17b1 0x4144884b2d805e 0x24ce0178932820b 0x43a29fc02f0a7d)))) (q (q (q (w 0xbc4fa410f8cd2 0x247e017891e93eb 0x9d2149c02f0525 0x3adc48842758cd2) (w 0x103620689109667 0xdda59ccd4d1221 0x19a40534377805e 0xbc3348df6814f)) (q (w 0x155601785548cd3 0x63a2a5c02f0a95 0x1934488418f805e 0x2d060178d628c9b) (w 0x2442383c02f0e0d 0xbc2d944b5896a 0xbe01787a88b67 0x24421d8c3b11221))) (q (q (w 0x80448847a99ee6 0x244679f88208403 0xf625a1cd731da1 0xbdc17986f306aa) (w 0x37b42614b478eda 0x2d367df88f48987 0x203a5a8c96d11e9 0x299a5abc561139e)) (q (w 0xa143e04b599072 0x204c2e78e9e96b7 0x237c28a88e696bb 0x2dce2e788fe96cb) (w 0x33b2240c48115d9 0x92c2f84b7b8496 0x2e0e05d816096ff 0x234646885d91341)))))) (q (q (q (q (q (w 0x26e606089b91eb1 0x2e3e44f894d1139 0xa043d082b30f91 0x21023d0c1890e02) (w 0x17ec6de4b918352 0x1974418865a972b 0x22747c6887c8cb7 0x5dc4314831913e)) (q (w 0x2e961428b16973f 0x20425d3c07306e5 0x33725d5cc4b0f32 0x1bac0988bbd8076) (w 0x2e343d383d30eea 0x1eac5d580cf01aa 0x13945204b8d909a 0x151c3d44bbf874a))) (q (q (w 0x2f3e0d08eb08f53 0x2f460d18dc11525 0x32242c884751b85 0x17122c8c1a317a2) (w 0x378c5274bd199de 0x162418a4a4f8346 0x2f5e29a85c497a7 0x397a5ecc8d30901)) (q (w 0x1a420dcc1b904a6 0x1be43fa87d5059a 0xb3617982f70e3a 0x139408b8ac31ee9) (w 0x1fd661e89788e3b 0x2f6e19380270239 0x7ec5f8c2bf037d 0x5dc46f4bf5873a)))) (q (q (q (w 0x59c1c14bf790ba 0x11c459b4c0b82d2 0x12742698950981b 0x1dbc250801489a7) (w 0xf6c2c040158eea 0x30a626a84bc982f 0x174261ac4d70979 0x1e8c01845d186aa)) (q (w 0x6fc05a8dc502b6 0x6fa3d1c043043e 0x94c7ab8b090582 0x128407842c184b2) (w 0x2c264ea88ee81e3 0xe4221fc43f1271 0x1e6c4264c3985f6 0x16a41f98d1c8f37))) (q (q (w 0x16a62d688ba87e7 0x11ae035807908d5 0x11122d6c1331451 0x18403d444585e2) (w 0x31461788e98987b 0x9d262cc2fb0dd1 0x3a4356427581d2 0x1976234865c81d3)) (q (w 0x2df2323c1a10c8d 0x1312356c7cf0c72 0x13da62ec6b90da6 0x310c3dc495392a6) (w 0x258c2244c4394ca 0x1e9609987a498c3 0x318e413881f070e 0x1d9c50983010729))))) (q (q (q (q (w 0x14fc2a5899100ea 0x20b435c85cf0e06 0x103c208882718c6 0x8e440c800b1056) (w 0x126403583f50876 0x2142180c0551e5e 0x1032086c66f021a 0x199a206c7b9153a)) (q (w 0xd4456d88330612 0x206463186b9069e 0x1034171806b05c2 0x103c02580491b9a) (w 0x10ec11c83010cc6 0x15408683f50932 0x27f4072844f089a 0xc0606080a109f6))) (q (q (w 0x15441082391251 0x198e3d28aaa8a7f 0x14fc1a8834f103e 0x1546c0453f904e) (w 0x6cc26d81488f4b 0x61c2ba8b1502c2 0x1e9424c85610ab6 0x1a41bb47a580aa)) (q (w 0x25941ca816d060a 0x22641aa81890eda 0xd3c3d28843115a 0x43421d823906a2) (w 0x43459547a580aa 0x28c447a4a9d80aa 0x135c3618279076a 0xd3c3f48af5047a)))) (q (q (q (w 0x1143d28a9d0d72 0x14fc2268abd1b36 0x27bc12682e305c2 0x2c207804b0092) (w 0x21ec05084fb13fa 0x154072810d0602 0x30424c844f07ea 0x27f400543018876)) (q (w 0x224a29fc0a109f6 0x22ba3d2c8a113aa 0x136453283b51612 0x11fc23c840d19e6) (w 0x8e4226847d12c6 0x13ec4fe80550876 0xc0417082f101ca 0x17e4352453f8a7e))) (q (q (w 0x16ec02886c319d2 0x1f943f786750ea2 0x9ec38188111192 0x10ec11c840d05ce) (w 0x13ec02a84990182 0x14626c84b108a2 0x23bc47585fb1511 0x2c4c36183b511e6)) (q (w 0x310c09442e78382 0x10ec11c805105ce 0x177426c84fb13fa 0x11fc23c8cf30962) (w 0x154226847d12c6 0x103c180853f01ca 0x2322028c44f0822 0x14400542e7830e)))))))) (q (q (q (q (q (q (q (w 0x14605084fb13fa 0x13cc2f4847d1b31 0x18443d88110f32 0x3d450d88dd144a) (w 0x10ec11c80ed0036 0x14405084990182 0x11f42e143019a5e 0x1bfc27983871b32)) (q (w 0x8e4408884d0f32 0x103643d88dd0876 0x3d420686cd00c1 0x126406080ed0036) (w 0x2842628d251926 0x2a076c0510602 0x284076830181c2 0x11f45a48c9281db))) (q (q (w 0x33cc4fc866f179e 0x365407683010142 0x3b602880550142 0x25e40278a8502b5) (w 0xc0602a8acd02de 0x1036022804902b5 0x136c0b785c50601 0x25dc6498d25097e)) (q (w 0x237c331889a8603 0x17140ce82e688f3 0xb8436183b508f2 0x27bc1268abd1b36) (w 0x30421d82390ef2 0x2e0418080050932 0x13641d18d251926 0x2840288c5d097e)))) (q (q (q (w 0x14fe076804b07ea 0xf92352c19d0819 0x238c44c885d0422 0x1d5c4e78561115a) (w 0xf9624381870e22 0x10340cc806b18c5 0x104429f887b07ca 0x30421d823907ea)) (q (w 0x2e0418080550932 0x317425f84db1a4a 0x113c050805101da 0x1e6a028c0ed12ee) (w 0xea424c843b0472 0x14427f80c111ba 0x3b60cc871880a3 0x1ac5c9891114cd))) (q (q (w 0x1f9423d847d08a2 0xc0621d82390e06 0x2840798021185d 0x3e3441643e580a2) (w 0x244a208c81d1056 0x1b3420a453f940e 0x3cc0108005089e 0x12fc1d284c500a2)) (q (w 0x7ca1f2c0a107ca 0x7ce1f284b109fe 0x113a388c181104d 0x28438cc0e31ff2) (w 0x311240ec3e509fe 0x3fc4464485d83e6 0x25de060843b0472 0x21746ac81f30d06))))) (q (q (q (q (w 0x284028881d01d6 0x11e40c385a083e7 0x9740d982431aba 0x12640608d590296) (w 0xfd407580050d06 0x11445058c450142 0x8e4075880d089e 0xe9405080510876)) (q (w 0x7cc3f484d709b6 0x52e1f284fb09fe 0x52a0adc19b02b5 0xf9427f80a10e32) (w 0xf940508e868297 0x1686368897688f3 0xccc2d683510081 0x16b66848fb302de))) (q (q (w 0x16b459e836718d9 0x203467984db1f66 0x135c0a5847901d6 0x168402888910142) (w 0x7cc27d84ff0fd2 0x47c5ab414b87ca 0x15822d6c36702ba 0xd4409987cd0eb6)) (q (w 0x28542d680411136 0x113c1fa814b11be 0x5bc448847919e6 0x126421d82390b42) (w 0x135c26d80510142 0x13ec27f81f30fd2 0xf9427f874907ca 0x52e1f284ff144a)))) (q (q (q (w 0x15bc1f284ff089d 0x11e627f8cba83e7 0x9322d0c3e503e6 0x300c2ad45ad8c26) (w 0x2214331887c8e33 0x20762ee8ffc8eb7 0x239c45682fb0c69 0xde40c446638cc6)) (q (w 0x1d6c3318be51126 0x198e3098c9486f3 0x7aa3adc81d03d6 0x3a2438b41eb99b2) (w 0x75c1288129037e 0x75e00f81eb03b2 0x75c173825b0b69 0x113c02480ed03d6))) (q (q (w 0x3ac226875b1416 0x10ec11c8cb9003e 0x28457a80510182 0x135c26d814b0bba) (w 0xf9427d84ff0fd2 0x3b424341d783e6 0x103422741eb870e 0x15741c18a8c85cf)) (q (w 0x2244173818717ee 0x10ec11c81eb02de 0x213437f87ab150a 0x1407585ad10f6) (w 0x1264060843b0472 0x1fa426b84db0142 0x75c0f984fb09fe 0x7ae028814b07ca)))))) (q (q (q (q (q (w 0x7ac0a5847907c9 0x1f1c3f441eb83e6 0x7cc1f284fb09fe 0x357438c455d8296) (w 0x1eac0b782e717ee 0x16b621d8239109a 0x8e46ae89690cc1 0x1b0c48846618876)) (q (w 0x40c0cd82d90bf2 0xb9c4368ad90822 0x47c035866101da 0x1d343e585ad1192) (w 0x3ac43d81891022 0x7ac2ae800503b2 0x136c26b81d719aa 0x8e43f48af50bba))) (q (q (w 0x28424c80c10876 0x7cc27f84fb00a2 0x1ae40ebc14b07ca 0xe1c331887a83d7) (w 0x10ec11c884d0dfe 0x19fc5ff42e7800a 0x258c17382b707d2 0x3040f5844d0962)) (q (w 0x13fc0eb814b03e6 0x1c920f5c05107ca 0x3114227840d016a 0x258c173c9791e86) (w 0xf9427f81d70962 0x5bc050800501d6 0xb9a1f4c05103d6 0x3d9c1d342e782de)))) (q (q (q (w 0xb9c630840b008a 0x13fc0eb84b107d2 0x28400280eb07ca 0x7ae02881eb02de) (w 0x7ac227840b0b25 0x13fc0eb84b103e6 0x52c23c41d787ca 0x52e1f281d703e6)) (q (w 0x75e257814904ed 0x9320f5c7e30829 0x33520f9c44f0c76 0x19bc521427799e2) (w 0x114421d82391726 0xba173c47b08fa 0x171454986d102de 0x1c0c3b387e505ce))) (q (q (w 0x7cc43d827715e2 0x296426c8c6f01c6 0x11d423e814908f6 0x2894226844f0cf6) (w 0x10ec11c8c710b42 0x13fc27d80510182 0x5220f9c14b07ca 0x6a42f085c909ae)) (q (w 0x177466c830084ef 0x17140b7874910f6 0x140a484b109ae 0x3ac13b84ff089a) (w 0x28402881f3000a 0xb9e1f284fb0296 0x1712180c68507c9 0x12c426b8adb0206))))) (q (q (q (q (w 0xb9c1808149095e 0x3ac0a583e509f6 0x28402881f3000a 0x1f3c352844e85cf) (w 0x4a40ec83788603 0xc042e281030e2e 0x136c26c85e10bba 0x52423d8a590962)) (q (w 0x11341fa847508fa 0xb9c3a4844f03ae 0x52c0f9800501d6 0x1441f284fb09fe) (w 0x1264060843b0472 0x130435440518142 0x98476c40a1897e 0xd9c54888d88207))) (q (q (w 0x96c12a87a28297 0x3254023821f064e 0x66c0028055165e 0x256a0ebc59100a2) (w 0x75a0f9c4fd0a5e 0x3254025891b0d92 0x1402a81f3165e 0x14e428041d780a2)) (q (w 0x1402173c6c90776 0x3e5444d430180a2 0x22440e482db050a 0x213437f891d070e) (w 0xe0a1bcc8110df6 0x2224470889d0266 0x22844fb88a487cb 0xb6c2fc828517ba)))) (q (q (q (w 0xf9444881c90bce 0x15440887cb0df6 0x58c1318cde87cb 0x3f4193823f04c2) (w 0x1a1a1f4c19b155a 0xa7c1f286cd0bb2 0x1a841b3829f80aa 0x9a40fe811d016e)) (q (w 0xdbc19381bf14aa 0xc041d48ca307d2 0x21ec2c8819b0182 0xb9c21d823903ae) (w 0x3cc0288b2f01d6 0x56a1b3c055000a 0xa7c1d384e3016e 0x52c28083a90776))) (q (q (w 0x10ec11c819b00aa 0x12417380c1165e 0x75c43d80450816 0x3cc028836701d6) (w 0x386a0a5c055000a 0x2dc0ac836d06de 0x1140a586cb074e 0x66c1b380490816)) (q (w 0x15400280f301d6 0x1407580f303e6 0x1ec4020414b80aa 0x29f4045842d04ce) (w 0x56e09d813d00ae 0x10421c836f0c9d 0x17d41bc86cc8083 0x55443d87590082))))))) (q (q (q (q (q (q (w 0x328c5568c690e4a 0x4ec705815b0926 0x66c02a8049027a 0x24d402b85350a76) (w 0xdbc5fd81be8083 0x15c0cd815906da 0xdbc0df8267126a 0x15c020815906da)) (q (w 0x3fc0858109126a 0x66c07980c1175a 0x52c02a800501d6 0x41c0fe8ea08083) (w 0x3fe02a800501d6 0x3fc08e8a71064d 0x15400280eb0336 0x29f468840ff8082))) (q (q (w 0x99c5fd4107849e 0x52c08381bf0213 0x3ac07f80b501fa 0x47207ec055000a) (w 0x32a40a9832703fa 0x2ab207fc19b06de 0x3fc688824f064e 0x3ac02080fd0296)) (q (w 0x4240818055000a 0x15400280eb0296 0x3a8413183268083 0x14075804104d2) (w 0x14fc359404180aa 0x3fe05a815881fb 0x12b2081c0cb0ac5 0x1e6c2648095169e)))) (q (q (q (w 0xdc03b83af153e 0x13e467b40959192 0x4261688a66820f 0x42e59780511b41) (w 0x5720a5cc1b178a 0x31d20a9c58d0272 0x14cc08541558466 0xf0c33d8bc482b7)) (q (w 0xd5c0fc41d78216 0x8e63b6839483f3 0xf0c085852b12b5 0x31606180c4853f) (w 0xe42173cd6915e5 0x22aa1b3c16d1242 0x5fc533436f93ba 0x19d41d48bee86f3))) (q (q (w 0x8f413c43e58bc6 0x1c7c73d81e887d3 0x18e1f780628823 0x19ba1f7cbc50d89) (w 0x10b667989f908da 0x1b6221ccba309e5 0x11e638187b70ec2 0x124e2bc857715f9)) (q (w 0xea41e187b511b9 0x12fe0738c52895b 0x5e447a846d1069 0x2232264caf902fa) (w 0x13ee48584f99336 0x2dc227ec0c112b1 0x144c01b812d0026 0x12845d588c90f36))))) (q (q (q (q (w 0xdc5b187708a57 0x144454d855b0ac2 0x1b82297c4a10a32 0x111433345398a2a) (w 0x2cec42644459676 0x62659d81888ab7 0x1b622aecb3b0e05 0x2cec49c45638a2e)) (q (w 0x168609284448b27 0x1cc2d6cec50ee9 0x2cec49c87a708ae 0x1dd41ea87068beb) (w 0x3a622d8cb3b0b62 0x26dc0b6464f9cb6 0x2002330cb3b05ae 0x14ec09446639942))) (q (q (w 0x2cec117467b8216 0x19fe59d87c0845f 0x2aa2342c05b15bd 0x326a21fcb3b087e) (w 0x16242f0468783be 0x1a962e789008d43 0x1e9a2a2c5451911 0x2cec52546cb9676)) (q (w 0x2f442a282ea8db3 0x2cc1214545833a 0x1b861d489e88167 0x124a381cb3b1191) (w 0x1edc35885b7055a 0x1c4c38783d3125a 0x1d942d587df158a 0x2fb40c18b3b01ae)))) (q (q (q (w 0x1c66485888d116a 0x16dc15683db0925 0x24b43db86b10d66 0x1f7c33087130e1e) (w 0x14121edcb3b02da 0x2cec124466181be 0xe5659d83948493 0x5b21eccb3b07b1)) (q (w 0x2cec16b416d9676 0xb6659d82d885af 0x25fa1c8cb3b0721 0x2cec16a47139676) (w 0xb6e59d82da85ab 0x1daa3a4cb3b151d 0x2cec3eb47599676 0x1d8659d87de8eb7))) (q (q (w 0x202a3b5cb3b0ff5 0x2cec40847a39676 0x1ec659d880e8f4f 0x21923e0cb3b1025) (w 0x2cec40a47c79676 0x1f7e59d894c8faf 0x25b23f1cb3b12a1 0x2cec66447fb9676)) (q (w 0x203e59d89289017 0x26c2408cb3b1355 0x2cec4f848139676 0x207659d8a2c902b) (w 0x1542426cb3b1211 0x2cec4a745519676 0x1b9659d86e490bb 0x2582374cb3b0dd1)))))) (q (q (q (q (q (w 0x2cec52448659676 0x1e1659d87849193 0x1c9a243cb3b090d 0x2cec37347279676) (w 0x236659d8a668dcf 0x34aa2c7cb3b0b1d 0x2cec55848e19676 0x1d5659d87549213)) (q (w 0x2a7a355cb3b0d55 0x2cec696490b9676 0x248659d8990923b 0x2aa2402cb3b1009) (w 0x2cec57249299676 0x253659d8a889273 0x5123e4cb3b0f91 0x2cec60e41459676))) (q (q (w 0x254659d8b0c929f 0x250a333cb3b0ccd 0x2cec59349439676 0x34659d80d092c3) (w 0xc2a4b6cb3b1a79 0x2cec48f430b9676 0x25de59d89d4923f 0x19a2310cb3b0c41)) (q (w 0x2cec2aa46699676 0x152e59d854a8aab 0x16ca0c7cb3b031d 0x2cec01745b39676) (w 0x25fe59d8b46805f 0x1c1a31acb3b0c69 0x2cec5a047079676 0xe3e59d838e9323)))) (q (q (q (w 0x31624d5cb3b16b1 0x2cec61c49b19676 0x1e6e59d879a936f 0x2eaa4eacb3b16b5) (w 0x2cec5ae49dd9676 0x27c659d8b8e93d3 0x1e820c9cb3b0325 0x2cec5c647a19676)) (q (w 0x281e59d8b5093fb 0x1e92269cb3b09a5 0x2cec08147a59676 0x25659d80948207) (w 0x8e2084cb3b0211 0x2cec1b342399676 0xdbe59d836e86cf 0x11e21bccb3b06f1))) (q (q (w 0x2cec29544799676 0x10600480408a57 0x163a50dcf0d1d99 0x5dc1c0458f942a) (w 0x1e1619987848703 0x2aea50ac2f10729 0x2cfa512c10b15d2 0x19942254a2d801e)) (q (w 0x10645ea4a439316 0x103c35485dd1486 0xea405e86c89493 0x33b456b88dd0a7e) (w 0x7043dc85f7173a 0x22ec4e8881310d6 0x154108855b0f3a 0x103c521887b0d52))))) (q (q (q (q (w 0x292435485dd120e 0x1ee624c879a817b 0x1b4c20c80bd1069 0x1427586ec817b) (w 0x32cc3e749d1881e 0x22ea524c9791487 0x16a402a8a4b901e 0x1b240c58a5580aa)) (q (w 0x2b5c2258a23095e 0x2374522841900aa 0x1b4c20780bd13a2 0x76c52a40bd8d9e) (w 0x296c13c418b80aa 0x49450049d180aa 0x103c00286ec948b 0x24f42dd88f494ab))) (q (q (w 0x295408384af1d96 0x163402889e103be 0x14227891b0d92 0x62c05e86a9081e) (w 0x103c65e86c894b3 0x296c02881f494b7 0x296e52a86a9000a 0x2f1c2238d930bdd)) (q (w 0x1d543c545ef877a 0x22ec40985450cde 0x19be228887b1416 0x19bc5e780ed1b2d) (w 0xea42f684f10d7a 0x13540e0844f0896 0x13043bb89e109b6 0x1b242c6849900a2)))) (q (q (q (w 0x24342ad879d0bde 0x237436785dd0c5e 0x1aa402a840f0012 0x62c52c8a5b027a) (w 0x296452d8801017a 0x2f6369840f0316 0x203c4498a2910fd 0x140238c9481db)) (q (w 0x62e05e840f1002 0x12bc2b98575140d 0x1064511825d12f2 0x103c0c5844b08a2) (w 0x17be2d4880e8983 0x134412d8b9303b6 0x246c2c6891719be 0x1f94207844b08a2))) (q (q (w 0x19be05e81d90aba 0x1f944868deb0cbd 0x12bc083893d0aba 0x14260866f0ae6) (w 0x112c228891b089e 0x103c0c588010d52 0x5242578572820f 0x103c225891b14ba)) (q (w 0x1d92083c18b020e 0x45a0c5c0d7098e 0x135426d802b1586 0x76c2d480ec8057) (w 0x1aa40a1813d023e 0x1d9444840ed817a 0x2374260c55b0dfe 0x1fd41758b7c898f))))))))) (q (q (q (q (q (q (q (q (w 0x96c39284c702de 0x47c09e856d01da 0x1c92076c107017a 0x15ca26dc25b0fea) (w 0x245058cdf0142 0x3b4083840f0896 0x220c3dc40a184b6 0x28452e85e10ae6)) (q (w 0x3b422783a91236 0x2f408388dd081e 0x30cc43f40a184ba 0x15b63b6874d072a) (w 0x23743cf853f09e1 0xbc408c838c8cdf 0x135438a866f0ada 0x1b2405d849900a2))) (q (q (w 0x2dfc2f880650382 0x113c1d481bf0cca 0x1aa42ee80bd11ba 0xc42258a230d9e) (w 0x246c08386ed04b2 0x28456b8979000a 0x94c20780ed0832 0x87c11f804c8063)) (q (w 0x13455e8a6c80cb 0x245c7f0404d80ca 0x27e42d48a4a8177 0x1b0463982bf02b2) (w 0x1a6407980bb00be 0x9e44b18089010e 0x17c474e86150e8e 0x19402680430496)))) (q (q (q (w 0x14376844b0012 0x177405e81070da6 0x3b4367840f0d52 0x1e6a018c0310142) (w 0x245c224404381ae 0xc4622404d99ee 0x23d46da87fa80bf 0x15d452e844b08a2)) (q (w 0x28620785730d92 0x12bc46e80d709ed 0x113c22583a912c6 0x103c448855b0f3a) (w 0x28424c805f017a 0x1ab2050c40f1236 0x2ee2c489a70b0e 0x20b456c87df1055))) (q (q (w 0x113c1d486a900d6 0x1b3c05e840f0832 0x1002076c03110f6 0x360c49087830c82) (w 0x2234733887d0dee 0x35c0678d4b1116 0x2242079c7b10fb2 0x2ae43ef4107817a)) (q (w 0x20c40e486f70bfa 0x8fe5d288a1113a 0x395c541898d1209 0xbc4459880b04ce) (w 0xa14514835706b2 0x218c42481c919ca 0x31c11f88f7113e 0x3cc46e8107019a))))) (q (q (q (q (w 0x1c043e580c1001e 0x1e9c38187390e9a 0x10ec02f86a90312 0x4f408f80350aa6) (w 0x1b3c076803110f6 0x17e05e80a10286 0x8fc079c28705b5 0x227444f80750392)) (q (w 0x1f2c0c4874d0706 0x295427581690f4e 0x3b402f88910d52 0x2f401a843b0d9e) (w 0x50c08f803110f6 0x11f444d405f8142 0x1ac42a881f02ee 0x112c0a1811f0706))) (q (q (w 0x35c018887b027a 0x17c40088dd1122 0x1aa405e80a1081e 0x3b63f687b08063) (w 0x2374018811f0981 0x284207805f1002 0x143c2c04031817a 0x1fec49b8b630a26)) (q (w 0x15743db87c10f0e 0x2861338ca880bf 0x380c3138235042d 0x326c43d40bd87f2) (w 0x85e0ef8b5e820f 0x19fc2ad866b05bd 0x8d617f80cb1286 0xbec358866b05ad)))) (q (q (q (w 0x24a403983aa847f 0x129424e850d082e 0x143421f42df919a 0x156a1acc17b119a) (w 0xb7c27984018f3a 0x21441ac88f514a2 0x60c21f42df8a1a 0x233416f854711ea)) (q (w 0x142c2e342df8a1a 0x103e21d89db06b3 0x195420781a10bdd 0x259c428817b0d72) (w 0x28da207c0551176 0x113432883cf17e6 0x276c03088f115ae 0x2aac03680c1119a))) (q (q (w 0x229c02a88bb02fe 0x1bfc47486550d72 0x20d220cc6cd0ab6 0x69420cc41904be) (w 0x10fc2078f1e887f 0xcfa207c41910f6 0x6fa20cc3911432 0x349c69882ed03f6)) (q (w 0x1c7c17681dd000a 0xc141bb443f83ba 0x229c1aa885102da 0x25946ca880f11b2) (w 0x342ae81890ece 0x1c7c21f80e10182 0x5ec428430583ba 0x10fc07083051b2a)))))) (q (q (q (q (q (w 0x1ef41678702860b 0xdde4ac88dc859f 0x1b6221fca571165 0xbc446c44a58aea) (w 0xabc1ee86088983 0x1edc1ec83950f2e 0x128c66643dd8ece 0x1cc2cf85ac8947)) (q (w 0x94443d44d5932a 0x22b409988928a1f 0x1dc37780da8adb 0x21ea06dc0731556) (w 0x93c4bc45ad9d02 0x146c33f425184a2 0x224228dc2851452 0x2842304c0551816))) (q (q (w 0x6fa30ac209041e 0x26a430d4627856a 0x14cc42d8c1104d2 0x11ec4c78ba90a62) (w 0x14c617f855084d3 0x1c0419f88711401 0x3bb40db45518312 0x64e67581928c37)) (q (w 0xdb40278bf502b1 0x132626488508cd7 0x2f4a337c6ef0efd 0x1644356cc8911a6) (w 0x14d42e285890b92 0x21ac0b988348d7b 0x1b260b784c90d7a 0x154138825b1775)))) (q (q (q (w 0xe0e1c18f488e2b 0xe0c38fc25b10f5 0x80472a8715030e 0x3047578b031686) (w 0x138c77b82030782 0x122c2e28d6909ca 0x80663e85350b92 0x22440b784c90d92)) (q (w 0x13243648eb300aa 0x38e0718ad48407 0x38c005813b0cd5 0x5bc7ea8321016a) (w 0x12321c1c4c904c2 0xe0c09b81bf052e 0xe0e13082670992 0xb2455983e10629))) (q (q (w 0x54c04c81590146 0xb404080870a76 0x2d406f8c09022e 0x245c53183148103) (w 0xa9455982c88783 0x58c29d813d0782 0x104027811702b2 0x2d407180810016)) (q (w 0xe0c0df80550642 0x984133816f0992 0x36d2020c2671952 0xb6a020c0410406) (w 0x7cc08540818382 0x60441a40e392b2 0x746bf413d91ea 0x4f200ec11b0a12))))) (q (q (q (q (w 0x23aa020c2030082 0x11b4086411b9652 0x7ce58f824c827b 0x104101c9e711e9) (w 0x16240b78bd6854b 0xa94020813d054a 0x4f4020823a827b 0x7f4019413d854a)) (q (w 0x1ab42e240338116 0x28a2045ca4d17a2 0x5d442a43839cba 0x1042368acc8783) (w 0x12360208acc87c3 0x5bc272ca770921 0x2752335c9870a6a 0x1712356ca290716))) (q (q (w 0x19ac06086ad062a 0x5bc0bf881f0266 0x1f9c29a813d19ce 0x1041f0810d0f9e) (w 0x1041f08a810c56 0x3944c384e4827b 0x14d43f3813d1122 0x5bc1f0810d0f9e)) (q (w 0x4f602082030082 0x11f408685450f9d 0x4f6020813d054a 0xf8651d83bb0601) (w 0x2bda1bec37d1171 0x80c264813d02de 0x2947b4413d8082 0x2ac4ff8505074e)))) (q (q (q (w 0x1cdc49240df81be 0x3945c5831f0d8a 0x13962df887a8993 0x56605a836902b1) (w 0x22a335c0411175 0x172453b848d0da6 0x1040b7842d0a6a 0x10633582a5027a)) (q (w 0x370a09ec17f1221 0xf1c63d408b8116 0x260a152c005186e 0x16476c40a18142) (w 0x113202cc98304ce 0x44c013804d095a 0x15ac02a888b1e1e 0x1545ed8f60809b))) (q (q (w 0x1e8c46243c794fa 0xf1c2868917009a 0x240456f81630aea 0x29f40df826d016a) (w 0x284133804102de 0x3ec2026c0591306 0x99c02680b58642 0x99c05a404d9306)) (q (w 0xb244ee8694816b 0x45c0df850d1846 0x35c05a8a7d1482 0x4e4051809d11c6) (w 0x134055809915be 0x16bc050826700b2 0x222c02088dd02de 0x2122026c98300aa))))))) (q (q (q (q (q (q (w 0x20b2026c04d02fa 0x1365cf804d0302 0x1663818bb11191 0xee204cc0d70535) (w 0x3212050c9c90ede 0xe5c16d40a380ee 0xb5a05ac1890e9a 0x4b438141178e9a)) (q (w 0x4400987de82fb 0xf401f8920872f 0xfe06b82da807b 0x9221dcc28505b5) (w 0x13bc5b0424983de 0x94c43d43c7819e 0x87610e887a84a7 0x10b62b686d91159))) (q (q (w 0x1c9a246cc4b11cd 0xd5436e44ef86aa 0xa8e151887a8ad7 0x1bec3cc823f09e5) (w 0x27f4669423f925a 0x107c21c44f3991a 0x1e741e98013006e 0x156c49487030d96)) (q (w 0x10e64ee866911be 0x52334cff10e05 0x164c3ce859d07a6 0x36ca00ac55b0d96) (w 0x96443d466b93ba 0x1b26228859284b3 0x2d8c22b8ba71861 0x164c06a87990f0e)))) (q (q (q (w 0x242c3d387c10d96 0x128c0f94457875e 0x1caa251c1df199a 0x237a0e8c1d10dea) (w 0x325c66e46dd9262 0x1c562ad87ab102a 0x2e643cc823f0919 0x18bc710448d8f32)) (q (w 0x1acc49f8ce48e6f 0x35c1dc47478bf2 0xebc5b184048773 0x13ca202cc5508b6) (w 0x28b458044f38a2a 0x1d5600a852b102a 0x1dbe46186e511f1 0x1dc23bbc6890fc5))) (q (q (w 0x2d8c5e083fd00ee 0x31541d78915080a 0xdce4ae837287fb 0x229a202c4630b25) (w 0x1dc64748891184a 0x14340b284a50b95 0x1e740b7859d0f36 0x172a0b2c4a10ab6)) (q (w 0x2ef43aa44a59912 0x156c3d588871a2a 0x1d9429586dc8b97 0x156c37f85cb01ae) (w 0x1d9444045cb91ba 0x1e2e28a881c8f07 0xf6e06b82fb07b5 0xa7406e81391741))))) (q (q (q (q (w 0xf1c58041398976 0x1bdc3e2429d8f12 0x185c64443c78baa 0x1fec21e855e8977) (w 0x185e06084a2887b 0x1e5e17885a90ccd 0x229a30bc6170e05 0x1e6647486170266)) (q (w 0x17d62fa8ec50b61 0x10f448984d51121 0x3fc447a855b0e06 0x3d343cc8bcb139e) (w 0x237221ec8e90406 0x210226ac81f08da 0x22423d1c8910fce 0xa6c3d185a90706))) (q (q (w 0x1e4060887b0946 0x1e8e21e88a70536 0x1e742ba850d0b45 0x156c2e385c9139e) (w 0x2374524848b1796 0x10f43d1816f0082 0x1e443b884aa8f47 0x16942a584cb0006)) (q (w 0x128c48383f915f6 0x1e4060807710f6 0x1cc45381330536 0x2f2c2ad89cf0dfe) (w 0x32223dcc7a30d9a 0x122c2e385c917f2 0x1ee40b78a49159a 0x23a421e87a30d9a)))) (q (q (q (w 0x33c2018cdc887b 0x1d44ac88dd0db2 0xa6c3d580c100e2 0x112a201c1330ab6) (w 0x33741fa875519a2 0x1c4035895911ba 0x2f2c14d89cf0182 0x6923d1c1330bbe)) (q (w 0x1ee621e8b9b0c2e 0x1e6443d87a3114d 0x20ea3f1c7b9087a 0x1c34400c81f12ce) (w 0x156c3ce88a500d6 0x12843cc887b0806 0x188c3f1831711ba 0xc5e36a87b9087a))) (q (q (w 0x229c386c4fd0535 0x1ee63b888dc8f33 0x156c37f88cd0f32 0x113218bc43d062e) (w 0xd5468c47999bce 0x1aae37a83d90d56 0xa361468eed0e7d 0x23c146473f8556)) (q (w 0x27d414d828d8556 0x10f446642ab962e 0x20c630989ee8fc7 0x289a438cd751d35) (w 0x12c455d80c10ec2 0x275c228847f1446 0xa7c085850d0266 0x1b341e1883110f6)))))) (q (q (q (q (q (w 0x220645383170fc6 0x124c39081b50c0d 0x14e42bb857908ca 0x23d435886b30b6e) (w 0x200c43889130a7e 0xbc411c88350f7e 0x97c0ef864d1b2a 0x6d646e86550bbe)) (q (w 0x2c5c2a5873f13e9 0x11fc22583f50266 0x241c165806b106a 0x229c44081b510f6) (w 0x6d618b87e30d9a 0x2aec060876111e9 0x275c2288a230962 0xa7c099810b0a1a))) (q (q (w 0x97e3f18317114e 0xd9e0c385a906cd 0x14fc47a83db1121 0xf6e45d81331226) (w 0x24241b387e710a1 0x224438782fb01ae 0xf6c45d89130ee2 0x97c45381b511ba)) (q (w 0xf0c41841b5862e 0x14340e0874684bf 0xc5e0858cd517fe 0x8120dac1b511d1) (w 0x816346897b0fce 0x80c23f896714d5 0x104524843d040a 0x21ea0dac1b502de)))) (q (q (q (w 0x4cc30b42058c2e 0xf6e03c820486cf 0x233403c836710f5 0x10f676286f286cf) (w 0x229a232c91d111d 0x266c448436786ce 0xd9c45384650927 0x14e60ce8bd68963)) (q (w 0x12c647484b11199 0xe52303c4690e25 0x14ac46e80e3028e 0x6243b6843b0bbe) (w 0x1d5446e468d82d6 0x21ec060807112b2 0x1a3430b87030d63 0xd6a346c43b0bbe))) (q (q (w 0x226a387c50d0216 0x8b474c468d8d1a 0xde443d82f103be 0x51a389c81f00d6) (w 0x2284389897712ce 0x12c40da88990d1a 0xa6c30b86b0828f 0x1a36099843b0bbe)) (q (w 0xd54358c2110e4d 0x371c45b84030606 0x185c3b6873910f6 0xb2c21d85df0312) (w 0x68461644038266 0x243420189128343 0x23a40da84b1028e 0x2f94374889a828f))))) (q (q (q (q (w 0x10ec2ef85cb0e1a 0x2212201c1470962 0x100c47388df1362 0x15d40d04403828e) (w 0x35c0c58c4f030e 0xfd41d488dd0942 0x11f46c4844d053e 0x21f45f28379103e)) (q (w 0x62e25881470806 0xa7c46e8c251121 0x62c0d0c18912ca 0x23a420181470962) (w 0x3041d5879a828f 0x1cdc2e685db09a6 0x16b40c5c04111ba 0x35c35644038306))) (q (q (w 0xfdc20188910963 0x1fb4220856107f6 0x2f2c36c879d0f56 0x20fc36e84a10ab6) (w 0x23740da897b15c2 0xfde0a380410306 0x11041fd818b1e99 0x2f2c3f6879d1502)) (q (w 0x156c3d585610836 0x10446e86d90942 0x3acc1be418b8266 0x4c67c437d99c2) (w 0x160c144879b0f5e 0x176c26986750182 0x158420d87370b9a 0x1b64250855b0f56)))) (q (q (q (w 0x144405043fb8266 0x1e6c4ee83d50026 0x1eac2b0841b00f2 0x5a436c84a10ab6) (w 0xdf4050c3fb10f6 0x6d45e587ed0316 0x229c09981750306 0x51c02088dd07ee)) (q (w 0x3acc421418b8bbe 0x62c4f6837d99ce 0x62e1fb814702f6 0x35c45381330d59) (w 0x27521fbc04111ba 0xfdc44c88e705f6 0x23740c5889101ae 0x2820c5c1470082))) (q (q (w 0x60c2ef8bcb0fda 0x2b8402088dd02ea 0x1e744a940a197be 0x31942b0874b07ea) (w 0x22444de80d70396 0x20fc36e84a10142 0x23740da8ae117be 0x62c0a380410306)) (q (w 0x14341de84a48143 0x20d423e8799089a 0x128411088010266 0x5d40bf88dd02de) (w 0x10ec0a3804102f6 0x210a0e5c0a10316 0x2840e58ce712ce 0x22ec0a3817b0316)))))))) (q (q (q (q (q (q (q (w 0x51e251887a8143 0x62e22d83dd0cbd 0x21f20e5c36711d1 0xd9e45282219336) (w 0x1e4c25580d71121 0x16942a584cb0dee 0x1dc48383f915f6 0x1cc1b381330536)) (q (w 0x23a4466855b0f56 0xf7605086cd0396 0x18a21fbc0a10d99 0x1be432b85d30466) (w 0x1dec4a086e70e46 0x1db43fe87d91392 0xc1c23084630aee 0x6242ae8bcb0606))) (q (q (w 0x227c37485930d96 0x177c452889b0e1e 0x23740678a1087f7 0xc1c1aa80c112b2) (w 0x1d4038829b0606 0x185c43d89771442 0x1b341fd81331226 0xf7405081b5121a)) (q (w 0x2374067861a87f7 0xc0c1838355053e 0x21ec4bb8a210536 0x229c09989130c2e) (w 0xf740da83fb121a 0x2407543fb91d2 0xa944ac80e30cc6 0x129637488868807)))) (q (q (q (w 0x28221b3c3fb06cd 0x134e08583c30806 0x134c46e830f0e31 0xf7405081b511de) (w 0xd9c09983f707f6 0x30406b8376861f 0x223c269c29b06ef 0x38e07188388b5b)) (q (w 0x1ba420183791051 0x1eb2071c3c301c6 0x118c067877b16d6 0x264414d88150aee) (w 0xc0c183888b13a6 0x100e09982fb137a 0x237420180990949 0xf7418785ad01c6))) (q (q (w 0x6841b383f707f6 0x2661fd83dd06ce 0x18d406089591eb1 0x2264473888505f6) (w 0x2661ee83fb0132 0x2cd42d287930229 0x33406b89070dee 0x1eac03b80730d9a)) (q (w 0x365443f855b0536 0x15b445680a11152 0x3652071c0991126 0x134c43f41158132) (w 0x22b444980e3022a 0x3c0c07f40998132 0x16fc023804f1702 0x77c64d89ef0946))))) (q (q (q (q (w 0x160c2e98b96808f 0x1bdc26587c30f66 0x1dc57d80730dea 0x1b744ce891f0882) (w 0x2b340a6897b15c2 0x156c3d5879d11ba 0x38e0208bcb0fb2 0x38c7928eb310a1)) (q (w 0x5ec0508acd0bbe 0x38e04c818307ee 0x2b34071837d107d 0x2622071c09902f6) (w 0x188432085190a22 0x4302898510ba 0x204c1c5835506a6 0x21ec1088b1713ea))) (q (q (w 0x26742ae87e5008e 0x2f7c4bc88ef0dba 0x5bc0da85df15c2 0x284566804111ba) (w 0x10ec04c817f0306 0x61fb80e30596 0xef401980450829 0x26044b384730896)) (q (w 0xce6f0847d186e 0x2b340b783f70002 0x326a000c0e30132 0x2861228d91006a) (w 0x1c40e1835512bd 0x44050887b071e 0x1d341418c330382 0x26f40c4867f0eda)))) (q (q (q (w 0x35c0bf818315c2 0x28602088dd1122 0x284566816f0065 0x38c21d800107ee) (w 0x862000c8bb0132 0x1f940c540339a2e 0x2443458bb88133 0x3a94375877b0e06)) (q (w 0xd543f686f30df2 0x1184231807500e2 0x28845e58303060e 0x2050c9770526) (w 0x15ac04c40e38d9e 0x8fa07fc7670133 0xa1c78d411581ae 0x26f406b89d48317))) (q (q (w 0x122c2e341a19122 0x207a0dac16f1492 0x4f6448813d13aa 0x3c4c09287cd1121) (w 0x16a40c486670e02 0xc6447a41c3914e 0x23742ae87b71226 0x86607185dd170a)) (q (w 0x23d211fccc310f5 0x1edc466890d18aa 0x17bc2c682190aba 0x23d210cc5750002) (w 0x278210cc2190306 0x12c64d430f89fe 0xc3c2b9836793de 0x185c66181df023e)))))) (q (q (q (q (q (w 0x8642ee870b10f6 0xf2a10cc0e30002 0x21ec1788cc315de 0x17e4489870b01fa) (w 0x15743fe8219160a 0x2eba10cc0e30bba 0x8645c2860f0d6e 0x7e210cc0e30bba)) (q (w 0x22944478869050a 0xc3e4db889083f3 0x8641bec4931225 0x228422d82928433) (w 0x231a149c8951136 0xa4c74080790142 0x177439b887b0202 0x2292050c21901c6))) (q (q (w 0x2d8a080c8cb08ca 0x1602149c4230cb2 0x133c14981c3029a 0x154c2cf8c550dca) (w 0x1f943db85dd0002 0x13e42ad87890aba 0x1bf41ca41c381c6 0x70e2ae87670386)) (q (w 0x4040e1899b110d 0x2372050c2190142 0x4060208ae10342 0x4044e587371e99) (w 0x2844bc897b0306 0x28645d80e30bba 0x74a080c20d0679 0x1d4776880b0e56)))) (q (q (q (w 0x12fc00541c3901e 0x1a1a0e9cb070062 0xc0c0e142198062 0x305c07e41c3860e) (w 0x12740e1841f102e 0x11341d48bc109e2 0xc64228821910f6 0x154c2ef85151322)) (q (w 0x1edc0c487390eda 0x156c3ce855d0ffa 0x237448988a70596 0x38c2ee80a103a6) (w 0xc5a0e1c8f50002 0x224210cc89105f6 0x23743d38515022a 0x23740d085dd0432))) (q (q (w 0x244c0e182210432 0x28605080e30bba 0x16041d4849d09e1 0x25742288463089a) (w 0x1edc4c883190a2a 0x4562ad879d0aba 0x6860ef864f0015 0x28645d82030141)) (q (w 0x28605086a90001 0x4941ab82cf152d 0x2a0e1c55d0ece 0x28c38141398272) (w 0x2842c485ee8147 0x12bc53a41df8002 0x14d407285c30a0a 0x214418488d88433))))) (q (q (q (q (w 0x170a10cc2190443 0x21aa149c50d0cca 0x21441ed87e7024a 0x217418488cd114e) (w 0x86458285f90526 0x17744898d7503be 0x77e00080e30142 0x86651a846d19fd)) (q (w 0x17740ef87370349 0x43548d9501c6 0x6d46ba8a5c83bf 0x1e465f8812836b) (w 0x18bc6f442939e92 0x1cdc43d82930382 0x38c00081b50bba 0x435481df0142))) (q (q (w 0x244c557894e836b 0x29745188eb50aba 0x2840da80e31aea 0x2d220efc8bb0002) (w 0x28842d48f1f08fa 0x21ec000890d0142 0x38c0da85dd0e6e 0x20d20efc8bb03be)) (q (w 0x16240bf85c708fa 0x77c45d816f03c6 0x1aa40da80010142 0x62c44a41b58002) (w 0x5344ea867f0e06 0x16a418781f88317 0x210429c88dc83bf 0x244c17d818b01ae)))) (q (q (q (w 0x1c040ef85891122 0x154c2ae81890ece 0x1aa40da80a10002 0xe420c5c8bb0002) (w 0xe3442082d7135e 0xea409285aa83bf 0x101c46e844710d6 0x16a40ef8aaf0a6a)) (q (w 0x229c142850d08f6 0x35d452e8a311122 0x2840c5800101c6 0x253c48941df836a) (w 0xe3442082d70e86 0x229c14281df0fce 0x77e0da80a11122 0x244a0fcc1b51121))) (q (q (w 0x229c31a829385f6 0x4a446e81f901ae 0x38c0c585dd03be 0x62e45d80010d52) (w 0x4f44ea8b431075 0x5fc0bd88910526 0x224402088dd01ae 0x4050818b036a)) (q (w 0x30b408640a19176 0x1aa209ec16f0a8a 0x237a000c0010142 0x1b6c03d40a1923e) (w 0x6d606787148317 0x27dc0e084c105d9 0x1e9c3e584830752 0x33c20d8c9683bf))))))) (q (q (q (q (w 0x7e600786d91b56 0x3642167c45b19b5 0x113c01a83f50a96 0xb5e21d82451976) (w 0x3e82187c6b111ed 0xe2e03c8317935a 0x13cc46e818b0925 0x244c1c6c6cf11d2)) (q (w 0xe3e4e688f50002 0x1f94167838d1199 0x23fc489890d0aba 0xb3e47a838f0002) (w 0xfd403c8c831199 0x3ed40358921106a 0x241c2e78c3d10f6 0xb3c489849311fe))) (q (q (w 0x2e2c5a6438d8002 0x921c7c50d0a7e 0xc24428802701c2 0x244c03d838f0d66) (w 0x26c444840259bd6 0x20d40e083a9004a 0x173c3038b9515fe 0x23fc4898907121a)) (q (w 0x1e9c3e5855d0ffa 0x23d41678001071a 0x18a43578920804b 0x1f843fc8691066a) (w 0x1fbc1a983550df2 0xec37a40e18f4e 0xcd43818921001e 0x1fe43488289066e)))) (q (q (q (w 0xd4c1aa86f9036e 0x2f3a167c7a70fde 0x88219ac8350a1a 0x244c40785a90fce) (w 0x8dc2104221804a 0xc0c1838d710cbe 0xde419a43038bf6 0x1f942d48303109a)) (q (w 0x188c48688ff0aba 0x44898025101e 0x11ac0e743038442 0x1e34394864107a6) (w 0x1be438d8d710cbe 0x15743f282fb060e 0xd4c00b8907121a 0x2e5446c88a706aa))) (q (w 0x23fc48385cf15fe 0x203c48687a70f96 0x44868deb0606 0x88448980250b5e) (w 0x2f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945564858),(1,220453289410566),(10,284757040223115862520848039968),(11,9150449853950692171808),(12,900812294585450633),(13,136903090692231),(14,576945348234175100076168495248),(20,1008920128266493985),(21,527426234951974958342899630214),(23,6862891436129814577174),(24,14698537099),(25,32038231518424478720802822),(30,58830448975883),(31,1396163716932059174),(32,1761313),(33,47834259308599),(35,4746655840237035087323690811236497),(38,128649974784033),(40,14161666199),(41,936862535705043083),(42,1581239),(44,7969961764346053001242),(47,1967616587058371811065201126801436),(48,1053944579668435079),(49,537328848719651893593303556234),(50,909823343607365771),(55,75264524615084520771281096),(61,1035928528602734689),(63,1121530463808848081),(64,1396207697397170198),(65,70730646913613844503167147),(66,7711585785862536986769),(69,8302016736099256500381),(74,34458186293667916167774230),(75,66801121396443998319747208),(76,68461732451136101335549789610499858464),(80,70730425570698803507068954),(81,1842015682263515158),(83,950359589014364275),(89,4462657536921223530864991035064458),(90,70729023424457031457062934),(93,8302030249097363062817),(94,60149737269758787654810196241998233606),(95,534854175943384603354314457224),(98,224851805790218),(104,11437373171306787553299),(109,5800994477726347653479185850236946),(111,4462664967887481000125215976611985),(112,60150000983179944355979436267078639656),(113,1117021915707867322),(116,8043748803868984664179),(118,371),(119,117659959230615),(120,103367400765086945107173401),(121,11437499269896189689875),(122,963884132261617799),(123,70730646913613845308473515),(124,55315034689386229911437448),(125,1121498023584923801),(126,113648177637759674756169784),(127,8356649896469834682729153180426272),(128,11585037196439035723821),(129,11437526309087280939033),(130,8634044614227690414194),(131,1053944578527281198),(132,292764214966353943),(133,127008090284239),(134,105563317993505),(135,9187564043225978699891),(136,1008911879848984609),(138,4198758404206189554763501452656668),(139,1950089428668399638),(141,1035951072483262497),(148,74962256293718162583183475),(154,27202970889757340920266758),(156,66195440839381188409868402),(158,8302025738899659399201),(162,65894057930196371574030368),(163,127005875159086),(164,123709286916303),(165,1121528813870309583),(167,1121528814138679501),(168,34759975013195857113907229),(169,66196068168295132548989075),(170,32038784983802034270830602),(171,8302030241399372595339),(172,56523960509000859153277068),(173,1121523315909517519),(178,68009751716821545016410145),(182,157232310468630),(190,50029926727699),(194,7505070978810781986962331767668786),(195,119859250954267),(196,432),(197,8486470661638013788257),(198,8855274878243026100282),(199,436899197003243549),(200,113262583742528),(201,569520124632220564321810636822),(208,571984519989683841333472575603),(210,1687726),(215,986406529787338887),(216,569517102945257196904988704902),(218,19109802615014026643901938234648879110),(219,222104838832168),(220,9187564043226314096813),(225,292766415063351325),(226,31131758528153741401669642),(227,13208413748962376736809),(229,8523377660034761023520),(232,30829305680793252013359110),(233,8523413695980551921847),(235,136904701567183),(236,1035930730847658123),(237,113812339654689),(239,4361230627275264104171549103759392),(241,113811735674913),(242,8523413684433464967302),(245,70730462464192456001413258),(249,101716906598566),(250,569516195771272647961903939699),(251,1085496716705276043),(252,7017998481112405523214116505993239),(255,127008761045161),(256,557138004562389284187188371511),(257,15033958433),(258,1040432122323795994),(267,9187564043223428407471),(268,68010010381118367158501398),(270,102815948431406),(277,1053962721006289067),(278,131954281717904),(279,1080969476168712304),(282,4464630028179209642009),(284,238048629948448),(285,1013430325567782945),(287,1040455772025577518),(288,1121528813870252205),(289,544755278406032920444406988938),(292,1360118426701742121),(296,123157047779361),(297,16174653486),(300,16174620718),(303,70730683825120790692946095),(308,8892344071655555342496),(311,1053962173464789063),(312,1859771),(313,132506252337312),(314,7932937721842857205875),(315,8302007726701180100761),(325,132505379922118),(326,4206132398073284255767),(327,34456525915544701768908806),(329,136343804387383),(330,100617462112370),(333,50031738748950),(334,1062181873441894232894583963671),(335,127008694264015),(336,819754100241612915),(337,9150666051479267237934),(338,8634116677870652891271),(341,282282671080314557490545295386),(344,1819518574713471015),(347,1040449725651345608),(352,1121528813870317743),(358,503677388429974213412066372579163946541100),(359,2434173910989617617634189291880480),(362,1396146674501828646),(363,4746623651680836168893726309089286),(364,1396146674501730326),(365,1396146124410372118),(367,75263639085743407066783766),(370,136904298438801),(371,9187491979584224264337),(373,1013430876330262681),(375,8523413693780991590574),(384,972895730905170071),(386,129204898619527),(389,10552519497145412935712),(391,50183103494211076549645555246727290924),(394,995415378846400626),(395,16173883438),(396,12987052816778924843040),(397,132505043869767),(403,106115288629401),(406,136901614207129),(407,75264192533143952200892568),(408,9187564044875514732751),(414,1414163272303001642),(415,1414163272303001626),(416,1414163272302936090),(417,1414162721943142426),(428,123709018464416),(429,9150593984536695742522),(431,2250764014361208225820),(435,70730683757550851753107622),(439,579421832738861276574572347418),(440,105565801365684),(441,68457574539831355936373721602124234758),(443,127007484993559),(444,4362534929),(445,1360122824748253222),(446,136351656189984),(447,846820507706404471567714803734),(448,53332421337117),(449,8043483040905179914295),(450,1396163716999209010),(451,86446239720610822038487062),(453,1974351),(457,1121520016703488160),(458,175926222979104),(459,63229100089351),(463,132503232118929),(469,26297235985448724523532298),(472,75264524642104469267742834),(474,1117019163707097185),(476,11437499287489785290790),(479,136905372663977),(480,837755296960430113),(483,4206335084793312657414),(484,1040455773166362759),(492,175926223011872),(496,1013428677844263113),(498,61484056442545548688442607980019204146),(499,136903225057395),(500,1080969476370137232),(502,8892384607351407771849),(503,1121523864994152632),(504,8486475169637500330190),(505,75264524642109967228846195),(510,32156849903345165088018794460827794747628091670560),(512,343),(514,508960090112991264),(518,8117481711128026448011),(519,8892366595151988449394),(520,8671005645374336917638),(521,8301989711202151424064),(524,53175488961148411874944578649900449818),(534,65893541556454353273544768),(535,130306356666570),(537,75264635318065312367788238),(538,968376736571383955),(539,1085496168627699919),(540,554663031952743786334015193110),(542,2029376059480614297610),(543,8633941019883402027051),(544,12766687180113188610067),(545,1504246261309063238),(546,6751801097942783492122),(555,34760417780097321146114080),(556,34155512103393492074094668),(563,1585329197751664657),(566,123709487816849),(571,1121528814205788361),(572,1080943081916399648),(576,569518312498405754068088193139),(577,118211393142934),(579,10552519497145680920598),(580,1121520013012082833),(582,69955653855569445169670854628402978838),(583,1008923428546789520),(585,100063678832672),(586,136903762042904),(589,9187564044875917295823),(598,1040445326731444279),(600,34759827340155829298143258),(602,8302030246898474532978),(604,75263934238194521875161121),(605,9187564044325758935197),(606,981902380739747955),(608,12415672352),(609,594279228978066643760893263987),(610,981902380672106611),(611,117659958247450),(612,5050914267818050115006633964879987),(616,75264487744115471537471603),(618,8301872589017423757328),(621,123158255755297),(622,1008911879848075288),(626,12080783406),(631,50180425807610790075323053543805804586),(632,1540279456911474758),(633,36574249231378683204739104),(634,846825948315481241548315213846),(635,1540278906820018198),(637,9150666024533581373472),(638,127008023109655),(641,8080646800015084404883),(645,1013431426153570464),(647,11611021358),(653,58336574272455841167917078),(656,1837521980254421017),(659,1085491219952566425),(660,36271058496239748084465688),(661,284757040223115861970487869462),(663,471006293541859169428238257925715126272006),(664,4464621029226359218201),(670,1121528813467689120),(671,136354475982937),(674,123708950945945),(676,1121523314298642585),(677,50032745381907),(678,1121499123901980838),(680,18136064257743956060880902),(682,2250768520160596983833),(685,428),(686,413),(687,1558296054712582170),(688,1558295504352788506),(689,12986944724889504055321),(690,995411530085949640),(691,121510196109427),(694,981890284365807643),(703,1837521980522823709),(706,75264635128894884081246356),(711,554663031141388825653586690108),(712,1013428127551463581),(713,53332220182560),(714,123160135155868),(715,1121530462734835865),(717,9187491979034602627275),(718,12618090910408166268998),(719,12987052816778052313120),(720,6751801097942783492125),(721,856757874586225719177231654945),(722,12765628834750780792858),(723,7600743172038122463310),(724,105565599793213),(728,117269752542751101043810383),(729,255044967901613269402349912070),(730,123158188490785),(731,1585320401323098144),(732,1585320401323032608),(733,1117024664419754081),(736,1121520016569049241),(741,37222805977165799085346668970703962144),(744,503637843795665278202165327131776219758632),(747,129208120270962),(750,15705333875),(752,1013430876330533017),(756,9150548914452743004207),(757,1053962173196869770),(761,8486488680436113793171),(762,2170458016069233068411839047720970),(769,12765664863547799822362),(772,869257953960910881),(773,891425031574052344718489354278),(776,1085494518957400233),(777,1053962173465280683),(778,17833574512392270791196678),(780,29319734988387194905903110),(783,824254950284402785),(784,7584153680),(787,101716839465128),(789,105562780590144),(795,83571004416057),(796,1013424279059439769),(798,1013430326641827997),(803,1013430327178403985),(804,103367400792108542871592982),(806,8892371076209278574706),(808,74962293200719307437859016),(809,8855495627750747005067),(813,911160140858078926698029940780),(814,1657386792527863825),(815,202317723664464),(816,972895731106128019),(819,35738154893344),(820,119859249938454),(821,846820508149536170096974290966),(823,179771359182854),(827,10201260055),(828,986402131471908998),(829,72544072590571531473723507),(830,134704335896755),(832,15235178610),(833,123155504037921),(834,61964384938171274156474513),(838,571990866813037042330451271712),(839,4132561606655254822952),(840,112443752355270242096021554),(841,136905641074802),(842,136905640812658),(843,6863017558368448749683),(845,136355885252723),(846,136355884990579),(847,134704402956403),(848,8302021235300099137689),(850,8855491060922825105507),(851,708171223601909577270332014624),(852,1794162),(853,792318197547029178021625020422),(858,1121520015696437393),(860,1532018),(861,886437612163876186140134916160),(862,8302003213202793668761),(867,1121523865061097589),(868,114905475383328),(869,53332488683552),(870,1925234),(874,128657491705971),(875,9187564043226314096814),(876,517964540790104090),(877,118211393020039),(878,1008926175781453851),(879,7896138809287613046923),(880,1013423729370464327),(881,75264487744117670493724786),(882,508960090113040416),(883,1441214007528095776),(885,213856219643910),(886,1035945575932575878),(887,216055242899462),(888,218254266155014),(889,213308745809960),(890,222652312666118),(891,224851335921670),(893,3449143),(895,3514655),(896,3547451),(897,2147696662),(898,29319845736435871566536763),(899,481935193277063238),(900,8523382168583667310797),(901,1687599),(903,74961924220789191112073274),(904,981863890114265121),(905,4868350291209853101969868407185466),(906,19109802615014026643901938234648838150),(907,1121530462063755417),(910,4482947376886669760739649415938182),(911,12953198638),(914,12953485487),(918,3186987),(920,13577452223124608966753),(921,1121528813870080169),(922,3481903),(924,3547439),(925,968390482010407111),(926,17531416866987303042629638),(928,9187564045425673248975),(930,13651108582383788711955),(932,1288077324331466777),(934,3547447),(936,8634112177563386011744),(938,2332729673507765141262236626665482),(939,3416379),(940,3579082729848245288992),(941,544983387359035417),(942,13208332681418425950255),(946,1288077325875019802),(949,3357699279667998572614),(950,3547457),(951,72544035606949261717733408),(952,10552519497147426201632),(953,132503232176296),(954,1747449987975569480),(955,134697892724818),(956,64685206127272410331078795),(957,224306009833544),(958,1121523865061326963),(961,57494912166266088324436146942078353434),(962,8043708236829399711766),(963,3481935),(964,3514703),(965,36574212409954727564599328),(967,34457559077345613054541842),(970,3383639),(971,7084387495550453817376),(973,47834259308566),(974,3514711),(976,4243233067197262110767),(977,328070587713935284651444043900687263064096),(978,8855301948767514066976),(979,420),(980,1121520014421336178),(981,3514715),(984,416),(986,48384350666807),(988,10552519512540858204192),(989,284758549830683712087677796358),(990,32989308665882),(992,424),(995,481935743771099215),(996,63779392602162),(997,3449191),(999,105563586428961),(1000,1581110),(1003,4243215057748501389391),(1004,3416427),(1005,3481963),(1006,1288079524898250777),(1007,517972787932479526),(1011,132506251927705),(1012,8043753311868605218931),(1013,123708011454488),(1014,3416435),(1015,3449203),(1018,123157450194977),(1021,53332488618016),(1023,9187564043226247241842),(1026,3948067152569081397327),(1027,74962293200719307437867208),(1028,114363102503051),(1029,747734221765791883975047921670),(1030,118211460325511),(1031,4362567712),(1032,517972787932512298),(1033,3154460710),(1034,436899196801646618),(1038,36574212409954727564607520),(1042,74962256293718160435380270),(1055,1008926176184057889),(1056,10200997911),(1061,9187564045425270448288),(1062,1080990362527006776),(1063,1044962122311057582),(1068,9187564034978500583605),(1069,1085495068377948360),(1070,66527433523256),(1074,66528037625936),(1075,103372345069028722682322966),(1078,100067236249654),(1079,594281647309348241084620480656),(1081,1288077326143430681),(1082,16174923969),(1083,9150422813659485626426),(1084,8265006138415116664865),(1089,117659959230487),(1099,100617461899411),(1105,16174817326),(1115,11806425149670160719904),(1128,75264524655616365983866994),(1129,981902930294153331),(1131,9187460451637516640371),(1132,4362534944),(1136,160950038792278780001248165894),(1149,569518312461471699435135221875),(1153,1360143716006092842),(1156,1855549571292463129),(1157,463919145969901590),(1159,75263786704774880480723059),(1164,12766200861180407021594),(1165,13893189833),(1166,355820108650045472),(1167,70730425516595134570651674),(1168,58830449360938),(1169,1013428676904624273),(1171,9150621011629736509529),(1172,48384350666774),(1173,129206509478033),(1174,3449209),(1175,70428415458710187276583046),(1177,1657437920154157153),(1178,119311441690777),(1180,963853889651212320),(1181,1035947773545725979),(1182,75264487744112722489966707),(1185,544999332492271641),(1186,12987016787981905428497),(1187,1121523865396904051),(1188,3099395317540793450536),(1189,3481959),(1190,70730646958599258543751206),(1192,175926222979101),(1194,123705863839768),(1195,9150666051479267770566),(1197,119311240388806),(1198,1855545175393804320),(1199,17833685210871661313736710),(1200,9150593966942228054066),(1201,116562259992721),(1202,3547423),(1203,123708950913169),(1204,13893156945),(1205,1657386792259280913),(1206,960732746783178471124440047654),(1207,1103500118286458995),(1208,13960339527),(1209,136904768463029),(1210,1121523313761656947),(1211,62126769504288),(1212,123158188392481),(1213,1008919579114192929),(1214,1441187618913443865),(1215,130880534939451221971755040),(1216,123708951281809),(1221,1044962122311065775),(1222,1121523864993988761),(1224,544988887064903712),(1225,481918149437308975),(1226,3514721),(1227,3579082725450198769693),(1228,75264487744095128089059443),(1229,66524816007200),(1230,1053965470992777249),(1231,108203325476538538166706251),(1232,9187496482082192269426),(1233,126453501706319),(1234,102814874558598),(1235,1013431426891784399),(1237,1116992773347090464),(1238,16174424110),(1241,972895731307700371),(1242,1040451924674601105),(1244,69823509827029160740732951),(1245,9150593984536427307062),(1247,1121496924475826326),(1248,74961887183172657987985472),(1249,106114953052206),(1250,12953395246),(1251,12953485358),(1252,213310893555784),(1254,1974478),(1255,3416411),(1256,72542412189928121055707251),(1257,3579082731498989117472),(1260,118211460325577),(1262,517963990832963606),(1263,103371201177185291808202822),(1265,708163969013839111175342243872),(1266,9187559539076192723097),(1268,517973337956999210),(1269,106113409425553),(1270,981890282352754721),(1271,127005875364010),(1272,70730646787462470421659686),(1273,1540340479806816278),(1274,481918149437284378),(1275,13208413754460270542886),(1276,105563586494497),(1277,1008926173768187931),(1281,1035930179346415643),(1282,842274297670213779),(1285,1080987070167130256),(1286,8486484158686758821927),(1287,136353267449976),(1288,1918659564040838266886),(1289,32340684347767820887670790),(1290,175934276116512),(1291,1630414672786972770),(1293,1121528813467205789),(1294,12986944727088460570656),(1295,1441187618577784864),(1296,508942496047685664),(1297,132505379938511),(1298,69823509831548701609443443),(1300,517946946456313882),(1301,13355960682153647882282),(1303,1013430327178813600),(1304,1085491220020134095),(1305,106394622638973023098249248),(1307,8302003220902328230038),(1308,972895730905194646),(1310,35737886384160),(1311,12685050024),(1313,1085491218140495905),(1314,32989308600349),(1315,1121514516997619865),(1316,132504037228577),(1317,12885393440),(1319,1121520016166494365),(1320,136904298930380),(1321,13208904651218371526694),(1326,123709890977992),(1327,8634112159971199967296),(1328,968390482009923719),(1330,9187577558973267247304),(1332,8671010147324763955334),(1333,74961702814824861489430680),(1335,1121515067424546930),(1337,55616380669045303061651592),(1338,132506252378321),(1339,123709555318944),(1340,9150598488137598763160),(1341,869298094323687584),(1342,869295894763380881),(1343,123709823721632),(1345,8855486620552029077654),(1347,1103481976277581939),(1349,100065222246447),(1353,1013430876934512797),(1354,134704335847539),(1356,517946396431958042),(1360,1121520016703504534),(1361,8855450584058294812829),(1362,1085496168627806416),(1363,7505387856700126030729720984199195),(1367,123709622419609),(1370,128652524994639),(1371,1288061931168702486),(1374,11745444009),(1375,13960339531),(1376,846820508149126327687409426454),(1379,1121523862913581171),(1380,842273747645841542),(1381,103916399558813),(1382,12886179873),(1383,1581135),(1384,1121523865665241272),(1385,869297544769020057),(1387,132506252337354),(1388,8486322008206566809616),(1390,7505070978810781986970028349177906),(1392,1008911882129981473),(1393,1121530462130856089),(1395,1013416031648391321),(1397,136904768421977),(1398,8486475169637500305608),(1400,75264635363109005894017224),(1401,1121520017039089872),(1402,1103501769634365555),(1405,12765628834200420999227),(1407,13208413754460270772294),(1408,1837521980254511180),(1411,1040455772629557383),(1413,8855473083357954695207),(1415,981870486713802769),(1416,11437229051170372501531),(1417,1080992019110232231),(1419,481917599077490714),(1420,104580127014836859749089308),(1421,132506923425997),(1422,75264118786712700272099528),(1424,1121530461929537689),(1425,4462635249165255837419295248351370),(1426,73752592536779443454320793),(1430,1010265461108056599137121206301),(1432,1121528814205984976),(1433,9187564043226247209074),(1434,856725237389638869256136818714),(1435,120410483581133),(1436,968391028141899890),(1438,837753100084658209),(1441,123709756219537),(1442,14832754893),(1445,616559126411297644121521619088),(1447,186368428949510),(1449,7932924208295196278922),(1450,9187564044875917402320),(1458,9150593986729276547159),(1459,1666466560019808338),(1460,75264118786712700137881800),(1462,1013423728565158033),(1463,12766200861180407791708),(1464,30830486416546749686562822),(1465,126451555590243),(1466,108203104088588605979287631),(1467,66498041229166870657138749),(1468,544757697290793403921059741836),(1469,9187564043226314039467),(1470,85772108693537),(1472,117657945956491),(1473,66498779238556251163148428),(1475,1121523315976626377),(1476,1558304301049856011),(1480,1013416029835419671),(1482,108203325485551235583762470),(1483,1630361895557636173),(1485,981897980947316763),(1486,127008761258150),(1489,28110587807869520008265734),(1490,4243233054552609906714),(1497,1666466566462398514),(1498,59487983428382150590640564383324520527),(1499,9150566894760553275417),(1503,8154420248466060157078),(1504,1540294300318351379),(1505,1121528814004502732),(1506,136903762043084),(1507,1121523315976560841),(1508,128657490829387),(1509,3408064),(1510,136903761952921),(1511,123709554925713),(1512,1013428677307007133),(1516,569518312498405754068289568883),(1518,1121523865061171353),(1520,123708951240849),(1521,17531343052985563827470346),(1523,1053947876390813729),(1524,1612416766616059942),(1525,108208048433055081739894822),(1526,9150666030035837517881),(1528,101716369670293),(1530,869298093719552149),(1532,1085496168560664777),(1534,108207753172555520635887714),(1535,1044962122311327951),(1536,1121515068766748853),(1537,13893156939),(1538,9187564044322335940742),(1539,13208918209852317950050),(1542,132505849684173),(1543,64987511238522682488291475),(1544,121510599155912),(1545,127006881923177),(1546,1121530462063730841),(1548,1085496168627699915),(1551,1058460275534569670),(1552,9187564044874642219212),(1555,132506856317129),(1556,981904030141407347),(1557,132505044304017),(1558,1013430876330262673),(1561,1396163716999208998),(1562,995415378779332723),(1565,1121515068766822581),(1567,9187564039927309738191),(1568,1040449725315375251),(1571,1121523315305160857),(1572,127005875298350),(1573,12618090910408166268950),(1574,968382784086392978),(1576,6863013053118949515321),(1578,12987016787981905813536),(1579,126457662799974),(1581,1121528813870399686),(1583,1121523315305357481),(1586,11437499272096421175318),(1587,1085491219147350155),(1593,7969808679346279465096),(1595,1121530462130839705),(1599,118211392749703),(1600,113261911916591),(1601,132505044336785),(1602,224854087524358),(1604,123709890822301),(1605,1013428677374443677),(1608,113261912653878),(1610,1035927981598785670),(1612,109413152407687),(1613,1053944579131490442),(1614,9187564045425740357849),(1615,102265051111451),(1619,1053928084376207393),(1622,1040448076048335047),(1623,7600923335263932358715),(1626,119311441748175),(1629,1053962173465280650),(1632,104576326629737570555781179),(1634,8634058125025498710151),(1642,1040455773166624934),(1643,1612398074918617126),(1646,12765664862997775466522),(1647,8855446083207043825808),(1649,9150638968851158327395),(1650,11437499272096421175334),(1652,1080983769819512859),(1653,8486511180284925698087),(1654,1121528813870399654),(1657,123158188458017),(1658,1049465171377447046),(1659,1035947225669755014),(1661,131951059927119),(1663,13825605679),(1664,9150269686871960772624),(1666,1540279456911474743),(1667,1121502422637977753),(1669,927843788289327131),(1670,1080966175620202523),(1673,113262583087151),(1674,981886985562406939),(1677,56826413423925238221193362),(1678,1121528812863561843),(1680,8523413693231168536710),(1684,1080987069696835665),(1690,224308023312483),(1692,1121502422638174368),(1693,968374537145409671),(1695,9187577554024525258919),(1696,1612345298024603689),(1697,16174710959),(1698,8302016736649549185180),(1700,56826413423925238221193367),(1701,8634112154473641828406),(1703,8634112156672665083962),(1705,102816082608283),(1706,127005338452103),(1707,842269349062525062),(1710,123159933321309),(1711,1013429776415981724),(1712,123705796304985),(1714,8597025012095827361942),(1715,127558852501670),(1717,1062978720112394410),(1718,11142315362309506523183),(1719,9187577558973266985127),(1722,1085496168560730313),(1724,1085491220020134100),(1726,9039918025895102906524),(1727,128102769434758),(1729,13355929156955920621615),(1730,1121523315976298665),(1731,981896331680506002),(1732,123708951314577),(1735,129205501902912),(1736,2877899250978227568646),(1738,1499200),(1740,1117015867252736089),(1742,1080981022584717456),(1743,128648968003659),(1747,8486466127797655748697),(1748,8597218685024632193230),(1749,12765664862997775466555),(1750,4564077006535383658608659358941318),(1754,15033663521),(1755,1053962173465305226),(1756,1121520015226929305),(1758,13208386729564038815782),(1759,4381532844222440085561630317002896),(1763,11806425149669892284448),(1764,75263159357832243644145800),(1770,119854485659731),(1772,126457662332999),(1775,579425459663930110100766802054),(1780,9150666051479267508390),(1781,136354877808745),(1783,1121530463808970936),(1784,12080996520),(1785,114363102445643),(1786,4543799540227452726747481758023706),(1788,1121523862846480534),(1790,1058472370632253579),(1795,981870491076845706),(1796,106115557089437),(1799,106115557187752),(1804,968375087236792473),(1806,16174817460),(1809,842273747646120104),(1811,18438258805648117498970122),(1815,13872496542763753201720),(1823,103367622207080622914215958),(1824,136903225057464),(1827,6936818046012461760659),(1829,1040432681274720431),(1830,114363102224523),(1835,11437526291494759424041),(1836,8486430115490425069607),(1838,119857236893723),(1840,8265123242997524987979),(1844,544755279439118145865691332752),(1847,963872585039691799),(1848,93695994235173915207327791),(1862,4543799557155107736773363735101585),(1870,1117024664487215270),(1874,213858971246598),(1877,1121530462734844057),(1879,1013428677307007121),(1881,123705595469969),(1885,123709756661965),(1887,106114617417881),(1889,1013428677642551441),(1890,213858702778378),(1891,1013429227197423769),(1893,1013430876934668495),(1894,1121528813467697312),(1895,981868291314892833),(1896,123709823328401),(1898,9187564045425673085073),(1903,2176950012070290743302),(1906,9187491980133442781341),(1907,1121520016233332893),(1908,6936745975222539288715),(1909,1675403390463221812),(1910,27179474962),(1913,1085491220019650705),(1914,1013430876330533009),(1922,1121520016166199441),(1925,101167352037399),(1935,1179695),(1937,113260167823388),(1938,1687696),(1947,132503232151697),(1948,16174710929),(1953,123155772473377),(1956,113262180384815),(1958,1425487),(1963,1121528813870317752),(1964,981902378725490711),(1966,127008761110697),(1979,1121515068766724249),(1982,75263491412736369298186390),(1984,111829881506892948957519927),(1989,837755299107913761),(1990,108203104088588605979025455),(1996,8855491099955487432747),(1998,131953543463056),(2000,1179727),(2002,837755302261776400),(2008,106114953052305),(2010,128655343083563),(2012,7896044216647773003834),(2013,1117012566838542363),(2021,117657945514073),(2026,12953485457),(2028,74961702814824861019668632),(2031,9150548933144977547322),(2039,14630215707),(2040,14631256091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea012c6cf0ad9 0x5c45d4221849a 0xbee30f82ec802f 0xc0e00b86a91fe1) (w 0xcd64b189d9074d 0xde40338ec512fd 0x1aaa19bc7030312 0x130417d438d80ce)) (q (w 0xc1c0e789f685f7 0x17aa0e7ce2f075e 0x364437683cf006a 0x10ec122806105ae) (w 0x211c59c8334871f 0x222441580c71256 0x62c38543358182 0x1c0c06082fb10f6))) (q (q (w 0x99407c8f368317 0xe3441a8199004e 0x62c46e830b019e 0x23d403d838110d6) (w 0x1d9c474800f081e 0x3042ad86ff0aba 0x2d3c25540f98e06 0x2f2457d854b0996)) (q (w 0x1cc366890716de 0x1eac474800f119a 0x62e27587030ab6 0x62a17dc96710a1) (w 0x23fc38180c103be 0x229c48980f9121a 0x62e00080170606 0x73c1a98eeb0b49)))) (q (q (q (w 0x1fe439484190baa 0x1bdc37781c10f8a 0x376403989f715fe 0x23fc474870b119a) (w 0x23d441a89670596 0xc2c067878b071a 0x3e4486818b11ba 0x1d9c453800f002e)) (q (w 0x1eac37f855d0ffa 0x1c043d387cb0ab6 0x23fc38180c10312 0x124c18189130002) (w 0x5e00b86a91226 0x2b5a030c06110f5 0x3e623d8c270ca2 0x3042418b390e75))) (q (q (w 0xe9a0c5cff102da 0x3b120e7c9351472 0x5c45d41df9712 0xc0e768883c802f) (w 0x1bdc3c984ab0192 0x1cc04884cb0aea 0x22a40c88b350b4a 0xa6c00788b30ada)) (q (w 0x156c3d58893115a 0x192406a852e8617 0x1e243eb83af0882 0xe362ad87ab0f3a) (w 0x110a1c8c203002d 0xf2e1d7856108b2 0x20d44288eb31599 0xe4400b817b02fe))))) (q (q (q (q (w 0xe4652f86ba802f 0xec200bc0171175 0xc9435f43b1877e 0x247444843bf8d2a) (w 0x72c1edc8cd114e 0x6360c688948397 0x142429483d10799 0x15dc060800f0c32)) (q (w 0xa6c40a80730a1a 0x243422d85930ff6 0x4cc27586a304ea 0x2334453807910f6) (w 0x152c03986ea879b 0x1fec1fc85b10766 0x63444f85930e0e 0xf321e8c89d112a))) (q (q (w 0xf364e680170396 0xeac37b8b010b39 0xec00780cf03f2 0x36ac14d88150aee) (w 0x188c453813313a6 0xeae2ad87ab0f3a 0x2c043b783ad0b39 0x3c06786f70ef6)) (q (w 0xa6c40a85770076 0xf4409989d31b56 0x156c3ce87ab0756 0x27340e583cd11ba) (w 0x237428983fc8757 0xeae1d588e8875b 0x156c14d829d0dc9 0x274c2bc890d08b6)))) (q (q (q (w 0xeae1d586cc853b 0x152c37f861901b5 0x1dc2ad829b0dca 0x116c382857900e6) (w 0xb2c2758bc9121a 0x233206dc8cd114e 0x229c06d88dd053a 0x23d447489cd0756)) (q (w 0x1cc2fa40db87b6 0x241c44888cd16de 0x229c2ad829b0f56 0x262c7a6429d91d2) (w 0x36c30686cf0bba 0x24321d5c8cd002e 0x229c2ef86a30132 0x5c2ae87670756))) (q (q (w 0x26606d86a9119a 0x115a1d5c5371a39 0x1d1437b43cd9602 0x31438180771746) (w 0x227c6a78b970a42 0x20ec01a86cf0a4a 0x17cc13a84c90016 0x6342c9850d0ff6)) (q (w 0x1f641d687a70fde 0x133c3db87890f3a 0x15742ad8bcb10f6 0x6347a487fb0b26) (w 0x154c00b889d1142 0x63618e8696818b 0x157435180ff11f1 0x1edc62a890c81ff)))))) (q (q (q (q (q (w 0x28c29043ad8aba 0x173c5cb88510c32 0x1b9428684c9120e 0x1cc36783ad121a) (w 0x2f2c3ec85f300ee 0x2641c580c501fe 0x17a051c01701b6 0x8bc1e6814d08a6)) (q (w 0x2cb402f40c5875e 0x15743db80c508b6 0x1dc03986f7075e 0x156c3ce83af1782) (w 0xe2c05188dd11fe 0x233404c80db0aa6 0x17e47a80db0d52 0x4bc03a835511c1))) (q (q (w 0x1d9c50f8ba51442 0x12645b340998aba 0x3392051caed14ca 0x17c44840c592da) (w 0x3fc48e88a681ff 0x1aa406d40ff919a 0x22c26b8598829b 0x2e4428285c514ee)) (q (w 0x96c3c2408b8182 0xeb612d881e8717 0xeb20e8c1ef03a1 0xf3643d83ad80da) (w 0x6ac2e2892314b9 0xf6e244881e87a3 0x21421d6c3ad1129 0x19cc34486c10656)))) (q (q (q (w 0x1fbc24a85050932 0xf321eec0c10f4e 0x23321e6c89500f2 0x2ecc28243f7959e) (w 0xa14195853b0e2e 0xb6a1fdc89b108a 0xa14632812b03a2 0xff6215816083a3)) (q (w 0x1b72201c37707ed 0xa7c286844d0d92 0x20ea203c10b0786 0x1434009823503a2) (w 0x68c2a28bd109ea 0x1e9c37d855b0f3a 0x8d67dd8187006e 0x1c0c36e85150871))) (q (q (w 0xea44c0441991ba 0x8d42a2838709ea 0x3eec20388dd0832 0x1c0c37f879d030e) (w 0x100c1fb85df0ab6 0x113436488f4846b 0x42c28683c3053e 0xf0e4b48592853f)) (q (w 0x142a14fc29f07ed 0x20ec0d482eb134e 0xa140e088a50206 0x1b3c47a80b51936) (w 0x237401887a70df6 0xf0e25683c285d7 0x1b3c05a82850e1e 0xfdc17585af0062))))) (q (q (q (q (w 0xbae2018235053e 0x217c2c580b716ed 0x4944da899312c2 0x226c41488ed050a) (w 0x106608f86cf00aa 0xf4451781a90bd1 0x260441a441b8a1a 0x106420d841f895a)) (q (w 0xa7c1fb870300d6 0xbac43d8403046a 0xabc3a9830c8833 0x8444c982491dda) (w 0x145c1428c650256 0x16bc46e835b0a2a 0x1ce436789070786 0x1e9c0c487030df6))) (q (q (w 0x8d414f83f70712 0x1064175887b0806 0x23944ae8b00846b 0xbc40088f57190a) (w 0x22642868c650772 0x293c2e584390dba 0x1c0c243840711ba 0x10ec2ef805506ee)) (q (w 0x156c37f855d07ee 0xa7e11a87a70df6 0x2f141fd86c90e11 0x2374085850d0a66) (w 0xfdc06080d7018e 0xa7c11a87a70fde 0x42c29682b685d7 0x2d414288a6856f)))) (q (q (q (w 0x3bd4017887b06b7 0x2f1c0188a4f14ba 0xbac14f86cf0bba 0xd6a1fdc3f7046a) (w 0xbac14f86cf0062 0x1d3c186435b87ee 0x264c0f782af0dd6 0xa14632812b0772)) (q (w 0x26d461d8fb083df 0x1d403581ef103e 0x145c62f835b10f6 0x241c47a83c30a1a) (w 0x2f1c15b88dd07f6 0x1c0c01b86cf0bba 0x1e9c37d829f05d6 0xfdc1c482350d46))) (q (q (w 0x8d60d48a2e83df 0x2c820f7c1ef0fa1 0x7bc354429f8d26 0xfdc28a83c285d7) (w 0x21721adc7d1061b 0xbfc25681c11826 0x1514421851d0206 0x1e9c38186fb030e)) (q (w 0xa6c473835b11be 0x237406b82eb07ee 0xc3446e42ff8fa2 0xc3617f88a50fa2) (w 0x40c1568011051d 0x20ec43b875b1286 0x1bec01b8c9f0a8a 0xc3444d87a70e06))))))) (q (q (q (q (q (q (w 0x35c17f88a51132 0x1f440f783f711ba 0x101c38142ad85d6 0xfdc17582ad09fa) (w 0x248437b8d34855b 0xe1c43d42ff8422 0x6fc195824f14fa 0x3ee21adc843061b)) (q (w 0x317c1ad8133061a 0xf0c286851714de 0x61c37f8a4f0dba 0x237406b87030ab6) (w 0xab43e881ef07ee 0xfdc15681d705d6 0x6a60d4852683df 0x29aa156c5a71195))) (q (q (w 0xbae23d87e70346 0x22e04585351081 0x2374186c8d7056d 0x5bc0b3851a86b7) (w 0x224402088dd01ae 0xf0e453805503de 0x21aa1fbcdd50f35 0x3b3c413854502e6)) (q (w 0x100e0b78bd087f7 0x5cc41d854510a9 0x2c3a203c81f02f2 0x124220cc827149e) (w 0x228a20dc5c714fe 0x13447644218c12 0x12b420e8b00809b 0x174c22788f51b06)))) (q (q (q (w 0x1bdc17f87c307ea 0x177c58b82831dda 0x1c403a87b10fb2 0x10446e889102ce) (w 0x13402a83c310f6 0x10761e186cd03de 0x108e09987110db9 0x1074215c4db03dd)) (q (w 0x1076215887b0e16 0x2cf40c089eb103d 0x7bc20e889b1f16 0x10ae2868eae883b) (w 0x5bc035841f106a 0x1540f7887b1122 0x107e43d870b083a 0x3b1c04b8019177d))) (q (q (w 0x1c9428583210292 0x151412a8d5f0bc2 0x10745b683c30d52 0x103200cc1ef02de) (w 0x113c1b685bd17ea 0x12b439289711976 0x93c201850d0f6a 0x2374448801916fa)) (q (w 0xf0c35480550082 0x5bc20f841d16da 0x4c4af401983de 0x36b417e850d0f6a) (w 0x9340e081e105b2 0x1ef41038215041a 0x283c1a882c30682 0x1ea41908ae7194e))))) (q (q (q (q (w 0x61c12781bf04b6 0x35c0b782551d7e 0x1e9c37d83c30d52 0x10446e81890e02) (w 0x107402a81ef1122 0x93415f8ee88027 0x30cc0e081bf1936 0x954704839d05e2)) (q (w 0x1e9c37d816f049e 0x7bc448804111ba 0x96c5be425580aa 0x107c00c801304aa) (w 0x229c1e186cd03de 0x2c440e488fe8027 0x224400cc285174a 0x15400987a70df6))) (q (q (w 0x1bd43b141ef920e 0xafe5068b1084ab 0xbf643d81ef0d51 0x1ce41b6cd6d11fd) (w 0xf0e02a88910312 0x15468a82ab1109 0xbf443d81ef120e 0xb4c10888128557)) (q (w 0xaac7f88703162e 0xaae17e887b120e 0x5dc6c1864306c1 0x1d8c47588f90ba6) (w 0x1f647768d6d0f86 0x1ec413e82830e72 0x59c58b89f50312 0x21ec0f782ab1122)))) (q (q (q (w 0x241c00980550712 0x113c64c8c9483df 0xacc2ff8a108557 0x19d433883e50122) (w 0x1e9c3f787cb067e 0xbf606081890e02 0x96c29d801d1319 0x3afc423433f8656)) (q (w 0x12a21f2c0131406 0x103633a8671099a 0x32143c983e50b9e 0x1fbc06b80d3018e) (w 0xa1409581330f4e 0x190c10689e887cb 0x7442e786710562 0x319416d80110dea))) (q (q (w 0x1fbc37d824507ca 0xa14095812f0f4e 0x7bc48386a9121a 0x1032158cff10fa2) (w 0x854001879116e6 0x154c35482851532 0x244a001c7a70fde 0xbf43798495038e)) (q (w 0x8543388ec50566 0xa1454c85cf0466 0x1e9c3f787cb1452 0x85638180c701a6) (w 0xcac12d801d17b9 0x272200ec0c1092a 0x148c28f878f03be 0x66c00e8913103a)))))) (q (q (q (q (q (w 0x214440a838110d6 0x23d4483821511d2 0x156c37f87650f56 0x243438180c7019a) (w 0x334069800311fe 0xac43b2870311ba 0x156c37f81ef120e 0x146a001c0130fa2)) (q (w 0x136c001401d81ae 0x77e367800383de 0x7be14280c707b9 0xca158c1df1fe1) (w 0x2a6406680390466 0x2244019c00f1452 0x15431182450e06 0xc36682b10006))) (q (q (w 0x1e472c82da8563 0x15409982be8567 0x4c3d386fb10f6 0x395c37942bf850a) (w 0x239c1c0836085fb 0xf7472b861487bb 0x33943af82af03de 0x237410482470dd6)) (q (w 0x2a6406680d300e2 0xafc38187651452 0x21ec1c4828503be 0x1e9c37d855b0dfe) (w 0xcec48143898562 0x24ec506816b05b6 0x1e9c37d80550266 0xcee00981890e72)))) (q (q (q (w 0xcd424181c919ad 0x1c446e83c70e16 0x1d9406080cd01a6 0x1aa419d806b0e06) (w 0xc31180550712 0x1f2c2ad86ff10f6 0xcd600982b10f4e 0x21ec67582851621)) (q (w 0x4c3d386fb00aa 0x1bcc72b88f28677 0xabc1048ec503de 0xcec5148a9900e2) (w 0xee4672819311ba 0x33ac3d386fb050a 0x4c158887b066a 0x64e00186cd00aa))) (q (q (w 0x1f42158c5230809 0x47c00e41938326 0x7412d8422866b 0x23740b7860910f6) (w 0x64c02081df1122 0x1dc2d9419380aa 0xc0c986cc83bf 0x620c9c25d0007)) (q (w 0x6600987a70df6 0x1bfc0b586a9070d 0x6643d80190ab6 0x2c5c38182d31025) (w 0x9b443d82110032 0x154136886c8033 0xa3438140198032 0x62146cb1713ea))))) (q (q (q (q (w 0x6600189070326 0x21ec16d86cf1419 0x4cc3d386fb02d6 0xbf441942d3850a) (w 0x91c67282af04da 0x83c104806b1d8a 0x1e9c54c8a290df6 0x35c46e81ef050a)) (q (w 0x64c169800310f6 0x1c0c02a80130032 0x64c00c805505a6 0x224400c86cd0026) (w 0xc210801980aa 0x230c1fa8c828327 0x1c46b682ff1056 0x2c5c03c828300ea))) (q (q (w 0x21ec0c4873902ce 0x4c001890704ba 0x640c080551122 0x59c00c41ef8326) (w 0x83e136882a8413 0x9f46a0880b0aa1 0x34416d82d9078e 0x1d4038820f0392)) (q (w 0x62437d87cb0e72 0x10446e80d70f4e 0x21ec10480551122 0x64c0f7862304ba) (w 0x6400180130302 0x15fa001c8a711ea 0x27c46de894507ae 0x7046c886f7026a)))) (q (q (q (w 0xc405a8c9b050e 0x1f2c2ae87b70aa6 0x353c01e82450f4e 0x10ec44e889f072e) (w 0x33433783b68033 0x1eea01ec0d701a6 0x1e9c37d82db00ea 0x24d418081ce81a3)) (q (w 0x1c72069c3a70776 0x9dc2838d5f078a 0x80429a8a2f1a8a 0x2e4446e85450bc2) (w 0xc06080d71082 0x60602a887d026b 0x22947ef85311075 0x121c52785910a8a))) (q (q (w 0x227400181810d9e 0x1542ad86ff10fa 0x64e45083cd0026 0x73e02a81351121) (w 0x1b3c0c9829b11d1 0x14d411a41cf839e 0xc06b884111ba 0xf7c28180be83df)) (q (w 0x29dc6ce849107d6 0x2d0c29a86bd0b92 0x35c4208b9111ba 0x237205fc0c10006) (w 0x1b3c00180d70116 0x3c8a100c0551122 0xcf41a8839d0346 0xbc40e0824d040e)))))))) (q (q (q (q (q (q (q (w 0xa1463282db04b6 0x62438087a70df6 0xafa092c703024a 0x1543818d150716) (w 0x64c0e782010d9e 0x11b404a88dc8413 0x1e140c3893b1736 0xc00987030536)) (q (w 0x73c10086cf0412 0x142c77940958326 0x1bfc0c383870346 0x97443d855b0e06) (w 0xc23d86cf0302 0x21043e84181812a 0xc04a847b0c72 0x1b3c0c08fef0e06))) (q (q (w 0x98c63382288303 0x192c204825d1ad6 0x25400180130302 0x21ea0c9c3cd0303) (w 0x22c00181250432 0x9b43c241cf8006 0x22440e788dd01ae 0x60436780550326)) (q (w 0x277204ac6cd012a 0x5bc44c84070856 0xfea0c0c04111ba 0x6040b7813316da) (w 0x224402088dd01ae 0x146c001809500aa 0x5bc00186cf0302 0x224402088dd01ae)))) (q (q (q (w 0x207a0c0c055012a 0x242c036850d07a2 0x35c001889d112a 0x154020889111ba) (w 0x192444a41938026 0x720e7c89d1132 0x1e7436781cf02ce 0x4c0b781810ab6)) (q (w 0x224402088dd01ae 0x763668055012a 0xfac5be8327012d 0x171453b84910b12) (w 0x90a04ac16f0b92 0x25e2708703023e 0xc45b6813508de 0x16242e385c50292))) (q (q (w 0x13520c0c0030346 0x225405f806d1216 0x16242e2850d0302 0x4c44e80030346) (w 0x285a0c0c05510fa 0xea40db844f0c86 0xa3c6a789f11a82 0x96c40f80690dea)) (q (w 0x326c0e082d90552 0x2d438180930246 0x6243a68031026a 0x1ec43ec87a70f96) (w 0x15443e8013113a 0x21541d6801d113e 0x1aa2034c8a10302 0x1aa2049c0bf024a))))) (q (q (q (q (w 0x4d405a8123850a 0x1544488031003a 0x24c001412580d2 0x3242034c12500d2) (w 0x154092806904b6 0x13847048e6880d3 0x171c5be8149049e 0x28bc75d80bb155e)) (q (w 0x1aa2049c16f17c2 0x106c2128573066a 0x1434682849904b6 0x156c3ce85c50b8e) (w 0x2abc12780948177 0x161c2c4825b16fa 0x224404981930176 0x1a40b7804111ba))) (q (q (w 0x153a034c0550006 0x29fc77a8a79012e 0x293c5e8859103de 0x22440d185890d42) (w 0x24e01880550006 0x2560018b6d005d 0x15404a81ef1121 0x7bc54540958126)) (q (w 0x24c04a81ab005e 0x1a443d80550006 0x20d40bc8848812b 0x7400184070786) (w 0x1ed41d489810026 0x28bc75d850d155e 0x5bc02088dd1122 0x21ec02a8003012a)))) (q (q (q (w 0x48c7a4409580d2 0x6243a680bf0566 0x1a443d801300aa 0x21ec02a8c81012a) (w 0x2972034c09500d2 0x3abc77a858700c6 0xc01781ab08fa 0x3f62017c0930062)) (q (w 0x28bc29e85c707da 0x18e23d81a904d2 0x6ac01781ef10d9 0x1a412e887b00c6) (w 0x2df40018055003a 0x11ec31e80630356 0xc03481a9003a 0xbc43a8068805f))) (q (q (w 0x342c0368fa4805f 0x11f453540638e06 0x1464a40698346 0x24e02a8cbb0c26) (w 0x1ac56c8d0105b1 0xea4034809310f6 0x23740c487b50e9a 0x2f442c888410a1a)) (q (w 0x22440d18a4f0a8a 0x4c017800300aa 0x4d43814069803a 0xbc0c380551122) (w 0x5c4421409380d2 0x109c2af8b19155e 0x1ed41d4844907ea 0x3abc77a850d0aea)))))) (q (q (q (q (q (w 0xbc0c3816f08fa 0x156c3d588dd1122 0x25600180550082 0x93c1fa80f70555) (w 0xf0c2ba887b0abe 0x2df465384070bc2 0x156c3d5809507f6 0x1a40c380930082)) (q (w 0x4c017800300aa 0x96c0d24003803a 0xe0018f250006 0x68c50d859105d5) (w 0x1e842ac83428027 0x760c487010502 0x249a017c4b70cc1 0x23a2034c50d0216))) (q (q (w 0x3662049c85101e2 0x117c383406980d2 0x20d44668dd911d2 0x75443d4095921a) (w 0x2ee113887a812f 0x21ea05fc22510f5 0x78443d40f183ba 0x48e111887a81ef)) (q (w 0x21ea092c25710f5 0x93c43d41358496 0x60610f887a82f3 0x21ea0c9c24503cd) (w 0x2af443d41a58ef2 0x6ae64a887a8353 0x21ea0eac24503c9 0x34ec43d41dd9aa6)))) (q (q (q (w 0x7961228c0483c3 0x21ea0f3c9ef10f5 0x9147ce41ef925e 0x7d612281f48403) (w 0x1b5a104c65310f5 0x361443d420f848a 0x87e1e4887a8433 0x21ea111cb5310f5)) (q (w 0x91404142258ee6 0x89e122822a8107 0x21ea114cd5510f5 0x392c43d422b8dbe) (w 0x90e534887a846b 0x21ea125cd4310f5 0x91417741ff83fe 0x7660ec887a849b))) (q (q (w 0x21ea122c245109d 0x355c43d424f8c9a 0x96e4dc887a84af 0x21ea12ec2c110f5) (w 0x104443d426396f6 0x9de4e8887a84d3 0x21ea10bc21710f5 0x7cc43d406580ca)) (q (w 0x2d605a887a83e7 0x21ea128c25110f5 0x6443d427d860a 0xa0619f887a8033) (w 0x21ea0c6c18d10f5 0xb5c43d4283871e 0xaa61b3887a851f 0x21ea0d0c1a110f5))))) (q (q (q (q (w 0x97c43d42ab89b6 0x9d613a887a84bf 0x2372023c04710f5 0x3e042eb42b38082) (w 0xc00b42bf8b9a 0xb4e0e082208583 0x9600180250ec9 0x33a458086450cb9)) (q (w 0x364436e84391dbe 0x4ac00886cf190a 0x1d9406b83b9006e 0x55216bc8dd0876) (w 0x55644e89030072 0x552175c0031a25 0x1e945108a1f05e6 0x1d9c00188931142))) (q (q (w 0x5560c487390aba 0x179c3e485f90d8d 0x142428283a90932 0x6243a682db0182) (w 0x22ea177c7a70f96 0xa6c6c742fd8006 0xbbc29d883c85ff 0x237417f82d1018e)) (q (w 0x6244b28285004a 0xbc400188b10582 0x7347528702804b 0xd5417786f305a2) (w 0x214416b880f0a76 0x236417882f905e6 0xbf447f80ff143e 0x1d9c3f289650e9a)))) (q (q (q (w 0xb04001855d0312 0x39c20e6c8a7050a 0x1d3400188b1004a 0x1d447040258312) (w 0x22dc50f835500e2 0xb46486855d0ece 0x963118155004a 0xc1014155839a)) (q (w 0x13420aac155039b 0xe4c2e282d787ce 0xcc38143018a66 0x188c36780339fe2) (w 0x20d2193c8a7060b 0x5fc1ed4335979e 0x12c219dc16f0782 0x4f219ec2b31fe2))) (q (q (w 0xcea19fc16f1dca 0xb040aa86cf067a 0x94193815585fa 0xc19d8892804b) (w 0x960aa80248677 0x1b320aac5451085 0x35c0ef4025804a 0x8e20efc2b3115e)) (q (w 0x3b14062423985f2 0x23a414d81c900e2 0x229c18286cf11fe 0xbf40c4874d0e72) (w 0x18c422540c58d9a 0xbe40658116860b 0x24e04988510f3e 0x2f3414f8bc30d89))))))) (q (q (q (q (q (q (w 0x45e0138dc88197 0xcba14fc1cd0189 0x212a1a1c1ad0976 0x15544be436782de) (w 0x15743b3885105f2 0xe260018ae0870f 0x31414f833b0581 0xe2c2d483828717)) (q (w 0x5bc50d80030d9e 0x94160829f018a 0x145400a40258d9a 0x5645c88af115a) (w 0x31600180e30049 0x314012830d0395 0x224c15f88ac81c7 0xca14fc0250006))) (q (q (w 0x2f347bb40338c46 0x31da186c843037e 0x24c47a4383979a 0xce01988a68127) (w 0x172a1c5c1cd064d 0xc449889901c6 0x38e01285df0596 0x94001837705fd)) (q (w 0x38e21d80e305a2 0x288450f82f30ba1 0xb46142890d12ee 0x22ea071c1cd01c5) (w 0x188c00188a705a2 0x1d9c35180250bbe 0x3143d387ef0aba 0xbfe1c581cd05a3)))) (q (q (q (w 0x2f347ab8c4701f5 0x3ec04988ba81f7 0x53c45388dd050a 0xbfc36780030296) (w 0x22ea1bbc025018a 0x1b3c01280030396 0xc1459841cb86ee 0x3ec088847f048a)) (q (w 0xa7a088c60d029e 0x3b5440f424581da 0x226c43c819701f6 0x3b415f429f8006) (w 0x91414f818311be 0x104159811107e6 0x1b3c17f838b0396 0x31401282cb0006))) (q (q (w 0xc9c36780e281db 0x3d5c3b68a1481c7 0x24c15f8bcd0fe2 0x229c17e828511d2) (w 0x52c0a781b911ba 0x31416580e30d9e 0xca049c0ed004a 0xbf2019c6cf05a2)) (q (w 0x44617880e391b2 0x994247869f1bde 0x31404980330482 0x73407681bd004a) (w 0x3b619f81da8127 0x3d5c1788a3d064d 0x314049860d193a 0x9617e80250066))))) (q (q (q (q (w 0x1b3c019c33d05f9 0x9406280930676 0x643b240258d9a 0x2594450889b01ae) (w 0x6646e80250312 0x6bc0288bc50a01 0xba028cc7f078a 0x31c05a402f8a76)) (q (w 0x2c0178387107a 0xc02888a7050a 0xbe01882c1004a 0x83451540198032) (w 0x1bb447081d107ea 0x1d941dc812f0022 0x6243a6896501ae 0x14646e87b10fb2))) (q (q (w 0xbcc3f985cf0d21 0xe14752812f03a2 0x1d344b280d70eca 0x1e9c3f782850312) (w 0x22ec062c9070127 0x53c06c80b4829f 0xbc46e8019050a 0x1a8c01280030062)) (q (w 0xc07f40198582 0xc00c88bb005f 0x22cc10a81848033 0xc45888b50ada) (w 0xa1401287a70fde 0x23fc7f88214816b 0x14400680c481b3 0x243450f80d911ba)))) (q (q (q (w 0x15743b380b5120e 0x6416086a3004a 0x36c17e4051914e 0x80c001801900a2) (w 0x1a9447c40198006 0x15142d483d880a3 0xe1c2ae87670006 0x2d645382fd0032)) (q (w 0x3162e7891d1185 0x23741dc80110125 0x1d341c385470866 0x1a2433a84990312) (w 0x22ec48380c50ce2 0x1a8c14287a70fde 0x6401280030582 0x5a049c0b5114e))) (q (q (w 0x31600180b581da 0x2f9c0bf84891059 0xb7c19a40d982de 0xacc0bf80d70476) (w 0x6406282c11176 0x229a00cc0030126 0x6604980190066 0xce453836d120d)) (q (w 0x940c487390032 0x4bc00881d08033 0xee406b87650023 0x600180008127) (w 0x237206dcb87056d 0xbc06d80938126 0x6243a689650bba 0xbf400085df004a)))))) (q (q (q (q (q (w 0x1c0a017c019114e 0x1d3414282db0022 0x126455080c10312 0x214475586890f92) (w 0x236417c82f1050a 0xbf4000802f0126 0x259400c85df114e 0x5a008c1890e9a)) (q (w 0x5e00183890676 0x62017c1cd0021 0x122441a40018002 0x660b78acd02fe) (w 0xc01782fd0002 0x26448340018022 0x9400088a7121a 0x94483401185fa))) (q (q (w 0xbc0b38ba4805f 0x600088a70022 0x2a008c429085d 0x29840cc805301be) (w 0xe9441a857512c6 0x62c19b80590742 0x1aa429d8ff111d2 0x6244b280010582)) (q (w 0xbf41c381c310d6 0x1aa43b8402f914e 0x4165802f11ba 0xc0a6818912ca) (w 0xbe0e682fd0002 0x171425a85890f71 0x151c2a2819d1dce 0x416581c310d6)))) (q (q (q (w 0xb0417e802f114e 0xbf41c3818912ca 0x36742094001914e 0x5bc4548ee70912) (w 0x2b3416080ed0032 0x6000802f0006 0x173c07081010599 0x1f643e581890e02)) (q (w 0x1e9c3f782850f62 0x724409402f85ee 0x236401788fe80b3 0x1a8c32a88bb120e) (w 0x9400082c1114e 0x24e0e6802f8006 0x24c00180190581 0xca017c02f05fa))) (q (q (w 0xce01281890e72 0x237459b80d70cd1 0xa72049c6950e2e 0x2fa460c40998d52) (w 0x288c145844b0752 0x94c04981be81b7 0x4065847104b2 0x23641788099005e)) (q (w 0x9416588f5070e 0x229c17e82c1005e 0xe1c3f3886a805f 0x229c17e80010386) (w 0xbe019802f0127 0x286c1604033839a 0xbc0b78003159a 0x25e2017c0010066))))) (q (q (q (q (w 0x2cdc36a4033935a 0x2f342c983f308a2 0x3d5c428850d131a 0x236447a82f105f2) (w 0x942ee82fd0c1a 0xcc160802f0002 0x92a04cc0010006 0x38c1788def0d2a)) (q (w 0x26401780010582 0xce00080030066 0x241c1aa868f1b05 0x1a4c1d38417101e) (w 0xbdc7ab8def17f2 0x229c46c82f105e6 0xbf432a87b10fb2 0xcc10785dd0b9a))) (q (q (w 0xb04165802f0002 0x3ce440f4099804a 0x226c43c8197077e 0x177417e860d0006) (w 0xbc0008033041e 0x26401282c10596 0x121407d84dc8197 0x23d44bc819504ca)) (q (w 0x32c6c1863f1662 0x26402687b10fb2 0xc019820f0b9a 0xbc01280010596) (w 0x24c019c2fd0582 0x2d540878b328127 0x35d4049816f1d9a 0xbc01282c10066)))) (q (q (q (w 0x306456b40018002 0xfcc299825c804b 0x4448402f8bba 0x37e42608ac68067) (w 0x187400d800b01ce 0x24e10486cf11ae 0x1bb41fa8dab11d1 0xbf4453809311ba)) (q (w 0x6c0018bcb139e 0xcc16086cf031a 0x17fc167880e8127 0x1eac5538cdc8133) (w 0x1f643d387ef0ab6 0xb3a065c4a10f62 0x173c04c40df9a82 0x22ec48388ff1b7a))) (q (q (w 0xc448681070382 0x1e9c3e586a30006 0xb0404988a70daa 0x21aa04cc6cd0127) (w 0x34a070cd5d132e 0x57c0b081b3016e 0x11420587050aea 0x2de00183f51b0e)) (q (w 0x1414589867d0d85 0xc7c072853b05da 0x6cc5bc40d3948e 0x282c24b843101a6) (w 0x2dc48d844b19be 0x23a441a846901c2 0x23d448680031176 0x2c1b884e5114e))))))))) (q (q (q (q (q (q (q (q (w 0x1aa44d08003020a 0x24c04c85d90036 0xa0a05bc0330582 0x152c00784ed08ce) (w 0x3fc447487030ac2 0x1eac2ae87b711ba 0xfd447a890d0ab6 0x26435480b70dda)) (q (w 0xb0404980330036 0x37c418981a08127 0x2de0c681e70176 0xb0404980330036) (w 0x2242a0811c8177 0x258c18f80b9010e 0x39345c08df104ee 0x51c0f381070302))) (q (q (w 0x31242ee8cd5031a 0xb0404980330176 0x6fc3408218810f 0x2e0418f8235052a) (w 0x51c0f381070302 0x312436686a904be 0xb0404380930066 0x2c44b84e4810f)) (q (w 0x37f4014897919e6 0x224402080030127 0x6fa05cc001010e 0x19e444b80bb84a2) (w 0x1bb41fa80cb107e 0x104679811b0b9e 0x2ea065c2b30052 0x49406586a91342)))) (q (q (q (w 0x13416085d912f2 0x22441c480030172 0x90a05cc001010e 0x25e467984e50622) (w 0x11c2da40298052 0xa4020816f12f2 0x2e400180011122 0xd5c4074029810e)) (q (w 0x235c4d9893c808f 0x31404c40878a66 0x12dc55040998052 0xb8405440b981ce) (w 0x299456884e705ba 0x170c76583e70c3a 0x166c2b8856f0ad2 0x2c05c86ed1d76))) (q (q (w 0x18436a8031020e 0xb04014818d0132 0x39340ab40b98066 0x2c7658149074e) (w 0x14cc08286e307c2 0xcc05c809900c2 0x32ea05dc0290582 0x44456840c59bbe)) (q (w 0x314025840b03de 0x1aa403080bb0dda 0x2e416080990052 0xa400180b50066) (w 0xb0405b86cc8097 0x266025803304fa 0x3d740fd86810469 0x6046c4827704f2))))) (q (q (q (q (w 0x26411081070552 0xa400180331892 0x30041d340298096 0xe9a025c3ab178a) (w 0x2661d58bc51366 0x1afc36284df074d 0x18ec31981ef08ee 0x894189804b0dda)) (q (w 0x46205acb1b0036 0x2b1c34f8d7f015e 0x2f34571889701ba 0x63405a40af863e) (w 0x2d601980290582 0x2de44d8fb90b25 0x24e442f85a1115d 0x6cc05b80b30b52))) (q (q (w 0x1134228847f015e 0x1bb41e785690ae2 0x309c0018c210132 0xb0436a80310016) (w 0xcc05a80610052 0xa405a86d5181a 0x2d416086d50662 0x92c01440618052)) (q (w 0x1aa4468824a815f 0x234405740b38d9a 0x18416086cd0d52 0x892030c0330052) (w 0xa41608217031a 0x7ca057c03300c2 0x2bc12782c1042e 0xa401980611892)))) (q (q (q (w 0x1041b3809280c3 0x3b4065899c8127 0xa40018093002e 0x18444882c1031a) (w 0x85c11240178002 0xa4160818d002e 0xb0200bc0011122 0xa444880170166)) (q (w 0xc21f40178002 0x1ce41a984ee8053 0x1860c48a2112ee 0x24e4ab84750899) (w 0x23745e281f50a09 0x20d406081f91256 0x3fc4474806b0e06 0x10ec0018bcb139e))) (q (q (w 0x188c16080330036 0x1b3445380170d9e 0x1d40b581b4815f 0x10ec44d88990a56) (w 0x188c160835b002e 0x2ce36780af0bbe 0xcc47a868d11d1 0x1b3405986cf015e)) (q (w 0x2d678285a88167 0x2de035880f103e 0x5c16080031126 0x5c00180b68173) (w 0x2d438940b78582 0x5c00188a11442 0x7e205ac2c10066 0x23a43818bcb139e)))))) (q (q (q (q (q (w 0xc17e80b51fe2 0x56c46e86230876 0x2cc05786cf0582 0x307c1d340af8d9a) (w 0x3df401681b112c6 0x2c06e8a730156 0x1040b7801b1bfa 0x33cc18f89790b6a)) (q (w 0xc10180ae805b 0xbf419f84b88157 0xc05780ab0177 0x1fdc34840ab8582) (w 0x1d40388eed0e7a 0x3ed40e28812815f 0xd54187808d00e2 0x1ce415788a70016))) (q (q (w 0x40c48a2112ee 0x243405582fd002e 0xc401982c10036 0xd8403a82548197) (w 0xe041ff86430512 0x27a44fa8b17003a 0x297c2b688ad1242 0x22c44598029115e)) (q (w 0x2ac0018893116a 0x19d200ec0cb002e 0x2bc0be84a7011e 0x2f2c51087ed055e) (w 0x22846a787a51132 0xb0435180010006 0xeda069c0170156 0x1884471871507a6)))) (q (q (q (w 0x84419c894d0bce 0x7140db88130bfe 0x1bbc3bf87a70f96 0x38603880751dda) (w 0x30c46e89e51091 0x4ac58b8703019e 0x30e00b82c10512 0xabc1aa80e1061d)) (q (w 0x10ec0008a2112ee 0x3860c48739002e 0x236412482cf0681 0x3e64480805119d2) (w 0x1d5c39c80c301c2 0x1a8c0018bcb0312 0x5c05580330582 0x76065801d01a6))) (q (q (w 0x30e7f8828d120d 0x5c00086a9114e 0x14aa00ec01d0156 0x182065c75502d6) (w 0x448680619f6a 0xbf445380170bbe 0x32b200ec0ab003a 0x14e4b1844d00a6)) (q (w 0x8442e78249059d 0x8ba069c1890e72 0xc035882f1e0a 0x38600e80170582) (w 0x25dc48380d311fd 0xb0435182fd1442 0x38405c80170156 0x291442b40b9803a))))) (q (q (q (q (w 0x1ac4108f050b52 0x5c00188930052 0x18405a40298582 0x38405c85df0052) (w 0x7400b80ab0002 0x7205ac6a900c3 0xa32014c0ab0052 0x30c05b40b99fe2)) (q (w 0x7403080170002 0x7601480b50156 0x4e2014c0030406 0xa2030ccf30062) (w 0xcc00181e3067e 0x2a00ec01d0582 0x7dc49588dd0132 0x1ac4e7883503f2))) (q (q (w 0x3fc4474829b1796 0xcc00d843b0006 0x7400b86cf0c46 0x27d2014c8a70582) (w 0x2ff2055c8d901a6 0x353c035881f08fe 0x1e9c3e5801d113a 0x1bb205ac0170052)) (q (w 0x2de00d84710132 0x2dc1fa881111fd 0x2de108801b0016 0x1e9c3e585cf17f9) (w 0x2d448380b711fe 0xa4160801d0066 0x23fa05ac031002e 0x1a8c00b8ff10156)))) (q (q (q (w 0xbf445389070582 0x204a014c029016a 0x33b40e080171f6a 0xa436782c10bba) (w 0x1e8c47440ab803a 0x5c05588a70876 0x2ae00e80290006 0x2e205ac4711011)) (q (w 0x1aa448380170002 0x2ae45380ab0166 0x11ec61f8d1d00dd 0x18343a0802480df) (w 0x2ac23d82c10052 0xcc42074025803a 0x2ac16080330d9a 0x2942014c025003a))) (q (q (w 0xec459887ff0022 0x11ec16080250052 0x2042008c01d0156 0x23441cf4025957e) (w 0x2674108802500c2 0x16d400d811b005a 0x964bc826b08fe 0xb1c02d897302c5)) (q (w 0x37bc42d80fb037e 0x183412085491eae 0xc7c23f826b004a 0x33cc2da897915c2) (w 0x7400b80330006 0x2ec008816f0582 0x4616080030022 0x400180ff10fd))))))) (q (q (q (q (q (q (w 0xc02f40178022 0x5e17e80170022 0xdfa00ec31303e5 0x1df2012c8bf055a) (w 0x14cc5508a83095e 0xb600888cc8053 0x21aa023c04710c5 0x6244b2846d156e)) (q (w 0x28c1f385c280b7 0x17e3d387ef0a66 0x173c02f858900c5 0x229c016805b156a) (w 0x1b3c0c680290182 0xb0400b80110066 0x280c236882a80b7 0x44461870300da))) (q (q (w 0xa4060805b002e 0x5c1608033031a 0x23ec259877c8053 0x14cc0c68aa11506) (w 0x44160803304ea 0x1df202dc029002e 0x11b455184c31b52 0x4400b8533090e)) (q (w 0x259402d80c101ce 0xa416080330312 0x215c28686468053 0x20f406488731216) (w 0x224c454862b1686 0x278a02dc0110006 0xbb202fc0111686 0x199a030c0030f2e)))) (q (q (q (w 0x143436282f1059e 0x17fc03080c11216 0x1f7c2f181c10bf2 0x11c2e7805f075e) (w 0x1f044a586a305ca 0xcc367818912ca 0x173c06f880e808f 0x252c41188c506f2)) (q (w 0x447d0805f8f82 0x16c45380470d46 0xa40c4896511ba 0x11e00b82c10d9e) (w 0x268c1728b430d4d 0x259400b80471186 0x4416080290312 0x26fc4cc82ec808f))) (q (q (w 0x73c0608e6f063e 0x442ad879d11ba 0x1d242ba830280b7 0x186001856d085a) (w 0xb9472e85a90889 0x184031c0170006 0x259446e80170066 0x11c16080290312)) (q (w 0x4cc7d081f880c3 0x156c3d5862311d2 0x20b2051c0110f0a 0x17c03688271982) (w 0x1eac35180110146 0x16c03081910ab6 0xa446e80330006 0xa602380110582))))) (q (q (q (q (w 0x22c444e806318ad 0xc01980470052 0xa648682c10022 0xc5417340478d52) (w 0x5c0088f250dc6 0xc2a02dc0470052 0xf2a02fc0110006 0xfe4402818708aa)) (q (w 0x225444c889f05ca 0x1eac3e087870022 0x11c03140618ab6 0x17c03080638066) (w 0xb04366805b11ba 0x17e00b8029008e 0x237402f8095120d 0x1b34023801100b6))) (q (q (w 0x33ea014c0290582 0x22d445088c700c6 0x4400182c10052 0x447a4402991fe) (w 0x16e00882ea808f 0x17e014801119fd 0x8bc03c8caf1441 0x5c001805f05ca)) (q (w 0xb04008805b008e 0xb942d440298052 0x2362023c0170006 0x3124001822d18a2) (w 0x16e01480331b2a 0x1d9c37380471e49 0xcc6ca80110aba 0xb9402d40478582)))) (q (q (q (w 0x8146748d0d0d52 0xb0401980170052 0x5e008870b008e 0x3b0a014c0030406) (w 0x151c2cb8ed109c6 0xc014848913f2 0x5c44882c102de 0x29dc1d340298002)) (q (w 0x151c18f8d9d1c82 0x25e43e7810d1dce 0xb040b780110006 0xa400080171122) (w 0xe2ba85c48003 0xb2008c0110e15 0x60088001062e 0x2642008c9ad1491))) (q (q (w 0x2314416801788ba 0xebc6d34029920a 0x9601284f51582 0xb62ad879d0cd5) (w 0x2019c2e103e5 0x9a400040478666 0x17e368800080b7 0x2e52030c6d30001)) (q (w 0x267c490406385a6 0x1f044a585cf119a 0x204ac90d11fe 0xa5c00040a38522) (w 0x2ce1b180008157 0x205bc3690001 0xd2c00040b9817e 0x2fe0a180008177)))))) (q (q (q (q (q (w 0x2061c1410001 0x4ec00040c9827e 0x37e1a6800081a7 0x2070c1370001) (w 0x11c10d40e3869e 0x3ee35c800081cf 0x207fc3470001 0x48c0004101843a)) (q (w 0x41e1b28000820b 0x2087c3490001 0xd1400041118532 0x4761b580008233) (w 0x2091ca050001 0x3134000412b83ba 0x4ce6a48000825f 0x209bcd1b0001))) (q (q (w 0x388c00041399ace 0x4fe68380008277 0x389a0a0c04717c5 0x383c0004143808e) (w 0x5367238000828f 0x20a7c04706bd 0x2b4c0004157934a 0x57e21a800082b7)) (q (w 0x20b1c7330001 0x153400041819596 0x61e6b28000830b 0x20c5c1d90001) (w 0x34e400040f581ea 0x64612b8000831b 0x20cacac90001 0x11c05e419784e2)))) (q (q (q (w 0x60ac8000817b 0x6fa023c047015d 0x1b6c07a40af8352 0x1d9c1ca88ba82b3) (w 0x25c0c241998aba 0x338c47e419d863a 0x6a615589788343 0x1c7c486873111fd)) (q (w 0x23d42ae87e51226 0x6c61be88ba835f 0x9bc4ef41af835e 0x6bc15989130a2a) (w 0x414030855b0f3a 0x28ca0d7c05f11ea 0x244a0cdc19b033e 0x81c0d78907012a))) (q (q (w 0x18c47f409580be 0x244c02f8907121a 0x3ec04a87c11296 0x4241d487de80c7) (w 0x4261d48612812b 0x23920cfccc50441 0x31ca0d7c8bf176a 0x33747ac41b38a1a)) (q (w 0x23742ad87030f56 0x12841b988e4836b 0x32ec00683a90f36 0x10e401b8513018a) (w 0x119a01bc55d01ae 0x364437b88151602 0x3d6406780d5111a 0x6d40b687650076))))) (q (q (q (q (w 0x1edc0c4896511ba 0x1dc05e403b8aba 0x22ec04a850881ab 0x21ac428813f0a76) (w 0x251204ac0c1120e 0xe5c4908d910aae 0x15743db89070b9e 0x32ec1e281ab040e)) (q (w 0x4b402f818b0876 0x243447f88e90262 0x15ec32b87fa825b 0x81c04a85e313d2) (w 0x6ac06385cf0752 0x24344838c7f1976 0x5b447f80c11122 0x6244b2818b025a))) (q (q (w 0x23a402f87c11296 0xec01b8890812b 0x62c21d809511ba 0x3ec031806100be) (w 0xee2a580bc806f 0x173c04ac07300ee 0x241c4668bc9017b 0x1f6c02f88e911fe)) (q (w 0xdc096c0fb0f82 0x45c057403780c2 0x143c05c892b00b6 0x16c0ef897a80b7) (w 0x20fc67985b512f2 0x18415581830236 0xdc448816f00c6 0x13940d987b480b7)))) (q (q (q (w 0x32ec01383a90042 0x77c4bd818b018a 0x46c41f8cf312f2 0x2244155818300b6) (w 0xdc0b780410566 0x22ea013c8f500c2 0x9c45189131336 0x8dc40740379122)) (q (w 0x19544f488d9059a 0x1fbc3e0894b0d46 0x16e48385cf0f4e 0x203c46c82f30285) (w 0x20d450f806700b6 0x26b40c4876d11fe 0x17c01b88a31176 0xde07d8891004e))) (q (q (w 0x26b401b88a312f1 0x173c01d4027804e 0x1f6c47f89071792 0x1dc01bc0730f82) (w 0x5641da403b919a 0x18e0ac80c480b7 0x16e013805b11e9 0x233a014c02911a9)) (q (w 0x5e45f8827002e 0x19e45484f31179 0x1dec3ba849f0f8d 0x167c2a586f70dd6) (w 0x19c1fc8a1d00e6 0x15743db8029002e 0x78412c813a802f 0x26b4006801704a6)))))))) (q (q (q (q (q (w 0x26b44bc805500f6 0x15403085bb1226 0x3602d805f004e 0x23041c682b30129) (w 0x23b447987511cc2 0x1f6c00688eb11be 0x18402f805b0f82 0x17c483400d81f6)) (q (w 0xea41cb828e802f 0xc4c0c281c10fbe 0x67403e850f037e 0x3504157814e8053) (w 0xde4407818f0c86 0x22ec41a84690cba 0x1f044a5855d0fca 0xa602a80290b9e))) (q (q (w 0x8ac07181ef12e5 0x6fc062813b020a 0x16e00d819d0a1e 0x17c486802911d1) (w 0x25e2014c8ff002e 0x19e02a804100b6 0x6fc18980b50095 0x10da025c19d04a6)) (q (w 0x12c0054077980e 0x1f600d84710132 0x23fc03bc5cf00ed 0x17c3e0894b00fa) (w 0x94c186407d8052 0x11442388a230ac6 0x1edc4678077033a 0x2563e0894b0aba)))) (q (q (q (w 0x237457184a10eed 0x2662c9850d1f96 0x25404c845100ed 0x252c014805f0b9e) (w 0x5c47f807d0f82 0x9c006805f00ce 0xda006c8f500c2 0x233422d87070766)) (q (w 0x243447f890711d2 0x5e02f800d00c2 0x22fc03689ad104d 0x19e2e780d48053) (w 0x241c1fc854b11fe 0x1f6c01488cd00e6 0x18400b805f0f82 0xfe43b54017801a))) (q (q (w 0x20fc4bd83af0942 0xa6159804d0236 0x1f043ed807300cd 0x23b473088c10a96) (w 0xa400b88eb11be 0x154030805f001a 0x1b62006c0fb004e 0x2edc16c40178af6)) (q (w 0x3b2a013cb910fba 0x12cc65a81490aca 0x1c0c04588908053 0x1362c8886b024e) (w 0x184c1d4899b0721 0x224448987c11296 0x31400688e9009a 0x136030805f020a))))) (q (q (q (q (w 0x19e46e888309e9 0x271c036c0b315cd 0x244c249839080e7 0xea41e2806700e6) (w 0x1e744a5804d0c26 0x18402f855b0f82 0x3402f80f9001a 0x18402f88e90076)) (q (w 0x62c0cf81aa8077 0x27140f48220809b 0x2374441802480fb 0x7c0118073025e) (w 0x13403e80070442 0x156c3ce803b1226 0x6c4030800d00be 0x29457a401f81f6))) (q (q (w 0x962a2810c8047 0x35c250826f09ed 0x1e7408484f68077 0x23a42ad80d70942) (w 0x17c03088910566 0x17c030804d003e 0x26606f804c812b 0x2f442a285bd14d5)) (q (w 0x2d6020816f027a 0x1b6204ac09501f5 0x15d415988e902ce 0x184016850d0b8a) (w 0xacc0b7800d01ae 0x7e04a801f1122 0x8ea04ac9ad1485 0x7c07d40c98192)))) (q (q (q (w 0x1ce0398b7c803f 0x4040c689c5037d 0x1c0c093886a81ab 0x68c47488911722) (w 0x42600f800d01aa 0x1c0df8107026d 0x1e0c689c500fa 0xe641cd899901c5)) (q (w 0x42445180070442 0x1e07d801f00c2 0x3044208b910501 0x344488703098e) (w 0x1e00f8007023e 0x1e74474803b1121 0xee46e818b0ab6 0x303c23e8b230359))) (q (q (w 0xe9426c8af30322 0x134434c84e712de 0x235c1808af1127a 0x43c07f803b0a66) (w 0x1c02f818b0202 0x134006801f00c2 0x2bc201dc06100be 0x234c1f88bd909b2)) (q (w 0xf8c3f4407d8a66 0x2da457983a3128e 0x23fa03ec53300fa 0x42647488cd0c92) (w 0x156c3ce889101ae 0x7c01d807d11ba 0x1dc061001a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6678442016945235763340),(1,123709554950237),(3,1035934029381484576),(6,15436873774),(8,132504036425761),(9,1085491219147530397),(10,41210611668883499845170837058562293792),(11,4243188036150669582362),(12,1121520015158812705),(13,136903090692231),(14,1121498024323104814),(15,136354878373934),(17,1103501769634439283),(18,8301967183855817457697),(19,421997659913407726053911847899941564555289),(20,8302003223101552787603),(21,527426234951974958342899630214),(22,69521278336062065973321750),(23,616566985978867840026416144430),(24,14698537099),(25,833266548458315822),(27,4746653365563262484135353503711238),(29,72544035498891459170779168),(30,2878016373708214689802),(31,1396163716932059174),(32,1761313),(33,47834259308599),(35,916111901088962361707576287250),(37,616566985277783455740155813934),(38,70730646931628243549503534),(40,8855491124144945102947),(41,1040448076047851659),(42,1581239),(44,56628540203050),(45,5050899416768929865672965263335470),(47,235),(48,219),(49,70730646931632093518028938),(50,909822242820546606),(51,846825948315760501563214159942),(52,9150593980686123450457),(54,123708011618457),(55,9187564039927309656179),(57,8301904113668951752737),(59,886437914542977147261284081767),(61,1035928528602734689),(62,616566683599811958333995860083),(63,1121530463808848081),(64,1396207697397170198),(65,70730646913613844368941103),(66,7711585785862536986769),(67,41377089716630811137409795305193496691),(69,8302016736098517442583),(73,74962256293718163254272198),(74,1085491218139693089),(75,100616656707630),(76,70730646931628243549380654),(80,70730425570698803507068954),(81,12282405043),(83,950359589014364275),(85,12148170899),(87,98967590617134),(89,12953559221),(90,9150598484288435626017),(91,12685058205),(92,15771983918),(93,1466523),(94,7342517035073506444773648121577504),(95,14698111115),(97,14698111123),(98,70730646931632093517660294),(100,1013430325567774753),(101,284757040223115861970487869450),(104,284758549830665695489943715862),(105,10537361547),(106,1121502421564260398),(108,75264266360652638584315937),(109,108207753240111714069700646),(111,1400987),(112,10537361555),(113,103366039781530),(115,1342130966025822218),(116,8043748803868984664179),(118,1121520016166486049),(119,117659959230615),(120,100616522227758),(121,11437499269896189689875),(122,117661637206151),(123,127004801294382),(124,9150670556728431222991),(125,114),(126,113648177637759674756169784),(127,1548459),(128,11611234350),(129,11437526309087280939033),(130,11476754478),(131,12953559213),(132,103371644061222677013782550),(133,127008090284239),(134,105563317993505),(135,1466539),(136,12282388627),(138,4198758404206189554763501452656668),(140,1548467),(142,12684992669),(145,101167351931027),(146,11342585902),(148,74962256293718162583183475),(149,11141341230),(150,1035947774887444512),(153,6936795525814429106327),(154,11476983854),(155,6936795525814429106322),(156,15571148966),(157,100617327837352),(159,136902150955161),(160,1918668573440794230794),(162,65894057930196371574030368),(163,12953559208),(164,123709286916303),(165,1121528813870309583),(166,846777897297723539),(167,274748167525040156),(168,34759975013195857113907229),(169,66196068168295132548989075),(170,8302016731698055299096),(171,10537361542),(172,13893034119),(173,106115221397657),(175,118209849516179),(177,136905372786857),(178,68009751716821545016410145),(188,12953428014),(190,50029926727699),(192,12684951709),(194,136901547188390),(195,1049439330035351702),(196,432),(197,126456052146222),(198,136902151151776),(200,94018043166766),(201,1035920284480225327),(202,100617327558790),(203,227),(204,12885360672),(205,871584748658651662155455930400),(206,136901479964718),(208,9150639029324633497699),(210,64685206127272410330783790),(212,123154966364193),(215,59487983443238640430624668910894342234),(216,136352328237088),(227,13208413748962376736809),(233,8523413695980551921847),(234,8523413684433464639535),(235,136904701567183),(237,113812339654689),(241,113811735674913),(242,9187564044321865908271),(243,127005875322926),(245,70730462464192456001413258),(255,127008760995886),(256,131953543217199),(257,15033958433),(263,9187564043226314096687),(268,1121523315976249390),(271,1040455773166034990),(272,11409866798),(273,7932924208294592069678),(274,132503232118830),(275,1053962720872063023),(276,127005002620974),(277,7896138809286270738478),(278,131954281717904),(282,1040432681274720302),(284,1950094376470577177),(287,1040455772025577518),(293,16174710830),(294,8523413693780991590447),(297,16174653486),(300,16174620718),(301,69823509827029155036119063),(302,1121528813870317614),(305,9187564043226314006574),(311,1053962173464789063),(313,132506252337312),(329,136343804387383),(336,819754100241612915),(337,9150666051479267237934),(338,8634116677870652891271),(341,123158254698529),(344,544997683828957216),(345,704545),(362,1396146674501828646),(363,75264487744115471537545331),(364,1396146674501730326),(365,1396146124410372118),(370,136904298438801),(375,5050854846392788943917650935169062),(381,123708950847512),(396,12987052816778924843040),(397,132505043869767),(406,136901614207129),(407,75264192533143952200892568),(417,338961285010717125808260948321150902141072),(428,123709018464416),(439,579421832738861276574572347418),(445,1360122824748253222),(449,1121530461325533337),(457,1121520016703488160),(458,175926222979104),(463,132503232118929),(492,175926223011872),(500,1080969476370137232),(503,1121523864994152632),(507,981847946524409878),(510,66498484158208914511577236),(512,343),(513,1013428677306982433),(524,616562149685185467163607777313),(539,1085496168627699919),(540,554663031952743786334015193110),(542,2029376059480614297610),(566,123709487816849),(572,1080943081916399648),(576,569518312498405754068088193139),(582,69955653855569445169670854628402978838),(589,9187564044875917295823),(606,981902380739747955),(608,12415672352),(610,981902380672106611),(611,117659958247450),(632,1540279456911474758),(633,36574249231378683204739104),(634,846825948315481241548315213846),(637,9150666024533581373472),(647,11611021358),(671,136354475982937),(674,123708950945945),(685,428),(686,413),(688,1558295504352788506),(691,121510196109427),(706,75264635128894884081246356),(711,554663031141388825653586690108),(713,53332220182560),(714,123160135155868),(718,12618090910408166268998),(721,856757874586225719177231654945),(730,123158188490785),(731,1585320401323098144),(732,1585320401323032608),(733,1117024664419754081),(736,1121520016569049241),(750,15705333875),(752,1013430876330533017),(769,12765664863547799822362),(773,891425031574052344718489354278),(776,1085494518957400233),(787,101716839465128),(795,83571004416057),(813,911160140858078926698029940780),(815,202317723664464),(819,35738154893344),(827,10201260055),(829,72544072590571531473723507),(833,123155504037921),(834,61964384938171274156474513),(845,136355885252723),(846,136355884990579),(858,1121520015696437393),(869,53332488683552),(880,1013423729370464327),(886,1035945575932575878),(888,218254266155014),(889,213308745809960),(891,224851335921670),(893,3449143),(895,3514655),(897,2147696662),(901,1687599),(911,12953198638),(918,3186987),(922,3481903),(924,3547439),(934,3547447),(936,8634112177563386011744),(940,3579082729848245288992),(942,13208332681418425950255),(946,1288077325875019802),(950,3547457),(961,57494912166266088324436146942078353434),(970,3383639),(973,47834259308566),(974,3514711),(979,420),(981,3514715),(986,48384350666807),(992,424),(996,63779392602162),(1005,3481963),(1006,1288079524898250777),(1007,517972787932479526),(1013,123708011454488),(1015,3449203),(1018,123157450194977),(1027,74962293200719307437867208),(1029,747734221765791883975047921670),(1030,118211460325511),(1031,4362567712),(1032,517972787932512298),(1033,3154460710),(1042,74962256293718160435380270),(1062,1080990362527006776),(1068,9187564034978500583605),(1070,66527433523256),(1074,66528037625936),(1075,103372345069028722682322966),(1079,594281647309348241084620480656),(1089,117659959230487),(1105,16174817326),(1131,9187460451637516640371),(1132,4362534944),(1149,569518312461471699435135221875),(1153,1360143716006092842),(1156,1855549571292463129),(1159,75263786704774880480723059),(1164,12766200861180407021594),(1167,70730425516595134570651674),(1168,58830449360938),(1172,48384350666774),(1174,3449209),(1177,1657437920154157153),(1182,75264487744112722489966707),(1187,1121523865396904051),(1188,3099395317540793450536),(1189,3481959),(1192,175926222979101),(1194,123705863839768),(1195,9150666051479267770566),(1197,119311240388806),(1198,1855545175393804320),(1203,123708950913169),(1205,1657386792259280913),(1208,13960339527),(1209,136904768463029),(1210,1121523313761656947),(1211,62126769504288),(1212,123158188392481),(1216,123708951281809),(1226,3514721),(1228,75264487744095128089059443),(1230,1053965470992777249),(1233,126453501706319),(1237,1116992773347090464),(1238,16174424110),(1245,9150593984536427307062),(1248,74961887183172657987985472),(1249,106114953052206),(1250,12953395246),(1251,12953485358),(1262,517963990832963606),(1263,103371201177185291808202822),(1270,981890282352754721),(1273,1540340479806816278),(1276,105563586494497),(1277,1008926173768187931),(1286,8486484158686758821927),(1289,32340684347767820887670790),(1290,175934276116512),(1295,1441187618577784864),(1296,508942496047685664),(1298,69823509831548701609443443),(1304,1085491220020134095),(1305,106394622638973023098249248),(1307,8302003220902328230038),(1311,12685050024),(1317,12885393440),(1319,1121520016166494365),(1320,136904298930380),(1321,13208904651218371526694),(1327,8634112159971199967296),(1338,132506252378321),(1341,869298094323687584),(1347,1103481976277581939),(1349,100065222246447),(1353,1013430876934512797),(1354,134704335847539),(1360,1121520016703504534),(1362,1085496168627806416),(1370,128652524994639),(1382,12886179873),(1387,132506252337354),(1388,8486322008206566809616),(1390,7505070978810781986970028349177906),(1395,1013416031648391321),(1397,136904768421977),(1400,75264635363109005894017224),(1401,1121520017039089872),(1402,1103501769634365555),(1407,13208413754460270772294),(1411,1040455772629557383),(1413,8855473083357954695207),(1422,75264118786712700272099528),(1426,73752592536779443454320793),(1442,14832754893),(1445,616559126411297644121521619088),(1458,9150593986729276547159),(1460,75264118786712700137881800),(1464,30830486416546749686562822),(1466,108203104088588605979287631),(1470,85772108693537),(1473,66498779238556251163148428),(1482,108203325485551235583762470),(1486,127008761258150),(1506,136903762043084),(1507,1121523315976560841),(1508,128657490829387),(1512,1013428677307007133),(1520,123708951240849),(1525,108208048433055081739894822),(1526,9150666030035837517881),(1528,101716369670293),(1535,1044962122311327951),(1537,13893156939),(1543,64987511238522682488291475),(1544,121510599155912),(1546,1121530462063730841),(1555,132506856317129),(1556,981904030141407347),(1557,132505044304017),(1558,1013430876330262673),(1561,1396163716999208998),(1562,995415378779332723),(1568,1040449725315375251),(1572,127005875298350),(1573,12618090910408166268950),(1581,1121528813870399686),(1600,113261911916591),(1604,123709890822301),(1605,1013428677374443677),(1608,113261912653878),(1629,1053962173465280650),(1646,12765664862997775466522),(1653,8486511180284925698087),(1657,123158188458017),(1658,1049465171377447046),(1659,1035947225669755014),(1678,1121528812863561843),(1680,8523413693231168536710),(1684,1080987069696835665),(1695,9187577554024525258919),(1701,8634112154473641828406),(1710,123159933321309),(1712,123705796304985),(1719,9187577558973266985127),(1724,1085491220020134100),(1726,9039918025895102906524),(1738,1499200),(1743,128648968003659),(1754,15033663521),(1755,1053962173465305226),(1756,1121520015226929305),(1759,4381532844222440085561630317002896),(1763,11806425149669892284448),(1780,9150666051479267508390),(1781,136354877808745),(1783,1121530463808970936),(1785,114363102445643),(1786,4543799540227452726747481758023706),(1795,981870491076845706),(1804,968375087236792473),(1806,16174817460),(1823,103367622207080622914215958),(1862,4543799557155107736773363735101585),(1870,1117024664487215270),(1877,1121530462734844057),(1879,1013428677307007121),(1910,27179474962),(1925,101167352037399),(1935,1179695),(1938,1687696),(1953,123155772473377),(1966,127008761110697),(1990,108203104088588605979025455),(2008,106114953052305),(2026,12953485457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x47c04c807d098d 0x7c006805f0076 0xa4607403b80c2 0x6fc0c8810f015a) (w 0x13602f800d009a 0x1342b38e071541 0xe4c40683431916 0x1c29988d715e6)) (q (w 0x26b40c5825300c2 0x7c006847b04b2 0x2d1420a404d8076 0x1f623d8a310896) (w 0x62c46e826f0f69 0x18403e88910a1a 0x13401d800d0316 0x136403f404d80be))) (q (q (w 0x34745b48b1d0902 0x1704197407d8a66 0x94c12c8665037e 0xb4286800d14ea) (w 0x268c5ba8ab480ff 0x251c4d688cd0bf2 0x1f044a5807f0b86 0x5ac016850d000e)) (q (w 0x1f446e805f098e 0x3400f80610076 0x1722003c0fb009a 0xee0b785c505ae) (w 0x1c01d88a30129 0x24a2026c00d003e 0x2944441802d0dc2 0x134030850d0a8e)))) (q (q (q (w 0xacc0b7800d003e 0x1e07d80070082 0x292a00fcd9f19b9 0x18dc1ca402d86a2) (w 0x342a289131176 0x1c0c4876d00aa 0x25c5f880a8809b 0x304111815f0052)) (q (w 0x49c38180c51b6e 0x414087819111d2 0x17c0ac800d0202 0x1c026886b00c2) (w 0xc2470c88508053 0xd4445d866705e2 0x28da026c05501c6 0xb8c05780650816))) (q (q (w 0x13405181950442 0x244c0038159001a 0x15401680e2809b 0xc1c0a08810805b) (w 0xfd4157890711fe 0x1bb440783950462 0x65445d8035015e 0x244c026802d0146)) (q (w 0x1540c4876d0052 0x17c00380fb02b2 0x64404380c48053 0x3ec0ac800d020a) (w 0xcc550402d800e 0x24f457a86c50d32 0x21c46b8af10c3a 0xce0ce80fb0a66))))) (q (q (q (q (w 0x67402a83e901c5 0x34019805b005a 0x1c014805f00c2 0x88416e89988067) (w 0x17c014802d0066 0xa6030800701f6 0xa407680b503c5 0xa60038055001a)) (q (w 0x2d2a016c0f90019 0x12c1c98c8b032a 0x56402a853311ae 0x3403789ad08f6) (w 0x18a019c00701f6 0x1c07d800d00de 0xd461381a4806b 0xa423d802d0066))) (q (q (w 0xa602f8007001a 0x1e7415981690211 0x3c4005402d8ab6 0x3ec016812c8067) (w 0x20da014c02900c2 0x150c2a388190d6a 0xec0bd817502fe 0xfe405e402d801a)) (q (w 0x22c445988a9115a 0x92a01ac7c10fb6 0x3c381403b8146 0x12e06f8028801f) (w 0x12422783a914a5 0x1c0ac890d0016 0x312024c1c11226 0xbc4426850d0a0a)))) (q (q (q (w 0x2404e80a5029a 0x292c1a8812b0092 0x1f044a5802900aa 0x1c0ac806100be) (w 0x312024c04b1226 0x56402480410456 0x18402f80070052 0x30450a82e88093)) (q (w 0x1db4014811f0e06 0x1c02a88bb0312 0x34c019812a8097 0x12c0ba886b01c2) (w 0x1c01480551176 0xbc478587028067 0x13602a80f10332 0x23ec0d780371199))) (q (q (w 0x3040268195017e 0x252c08f8703001e 0x12401481110f82 0x3e003805f0066) (w 0x6bc56e8bc919b9 0x3c02082b30192 0x1fbc019827b0092 0x1f043d387ab1296)) (q (w 0x1c02a800d0ab6 0x3ec02f8029023e 0xbc41ca8034801f 0x1c0c06082e901f2) (w 0x3ec0c4876d00aa 0x254014811f00c2 0x1c02f8055001e 0x1c007803b001a)))))) (q (q (q (q (q (w 0x184016836e801f 0x34025804101da 0x47c02f800700aa 0x2ec07d800f0052) (w 0xc4c0df402d8052 0x1c0c06082e904a6 0x25405d819d023e 0x34014800f005a)) (q (w 0x3a72003c00700aa 0x3602f85dd026a 0x2d944dd84a10085 0x156c3ce88dd13be) (w 0x3ec0068006801f 0xa608381be801b 0x203c0c0817510d5 0xd440ff81471176))) (q (q (w 0x1c00680e3032e 0xb6089810c801b 0x19a019c51508f1 0x2b9c04983a90802) (w 0xa8438f803311ea 0x244c006811900c2 0x17c2ee812911ba 0x2ac4e14033800e)) (q (w 0x344e28033006b 0x16e40cd8d5c8067 0x224201bc8f51a52 0x68c43587eb004e) (w 0xad438f839d006e 0x156c4ca86ff0542 0xcc01a81890e9a 0x704006811900c2)))) (q (q (q (w 0x271402f85dd1bd2 0x5e43134027800e 0x464013816f073a 0x2242013c00d138a) (w 0x9c0d84033807e 0x37a40e0803e806b 0x17c2ee81890e9a 0xacc006827b000e)) (q (w 0xb201dc0351122 0xa84092809b013e 0xec0dd81fb03fa 0x34013803502de) (w 0x9e451800d81f6 0xb647484f311e9 0x42013c0270361 0x3401380119146))) (q (q (w 0x221a013c0df001b 0x35c12d8853002e 0x224200bc8dd0e06 0xd60c488bb0472) (w 0x30c05f82290015 0xee013800d000e 0x47c0038129098d 0xfe02f85dd001a)) (q (w 0x164c190850d1b7d 0x23d401b8d291466 0x1c7c4e38c910116 0xde060855b132a) (w 0x21ac45d829312a1 0x7fc01b81571122 0x1e0c46e821f0442 0x3408f80070e06))))) (q (q (q (q (w 0x1bfc01d85dd004e 0x6243b6855b0f56 0x6c201bc05f007e 0x55a01bc0371146) (w 0x1ca01dc0070546 0x21ac0bb88f50e3e 0x17c01b85dd0076 0x55c566403b801a)) (q (w 0x34003803b0452 0x25e2006c037004e 0x440064027812a 0x2092006c0fb006e) (w 0x1c00681971eba 0x35e407e88da8023 0xe9421384f50a9e 0x1da420a8795125a))) (q (q (w 0x19941ca844b0ece 0xbc44d68061004e 0x88c0608d2101ba 0xea4010800b046a) (w 0x2e7409d85f9030e 0x177430885f1047e 0x15405c8101020a 0x340088c491b2a)) (q (w 0x1c00681e7000e 0x10044ef400d81f6 0x1a6425e40118a1a 0x8605582c90152) (w 0x8b2008c01111b9 0x1a6409f83a70d0a 0x2ac01082c901de 0xff420a40218162)))) (q (q (q (w 0x214054844b186a 0xc8c196822d01de 0x18405580b10042 0x49c474402181fe) (w 0x5e030801710d6 0x143422881eb0895 0x1e743f289df0cbe 0x5c486855b0aba)) (q (w 0x2ac08280610042 0x40410c81bf0322 0xea42f885f9173a 0x2e42ee81350bee) (w 0x1c00681d711ba 0x1f94499890c802f 0x9e2010c55d11ea 0x9e2368c891526))) (q (q (w 0x1fac40d87dd104d 0xd44aa40378e3e 0xe4c4b58037045a 0x1f9432f8451119a) (w 0x156c2ae88910dfe 0x844868533004e 0x17e400b8d2100c2 0x6fc09a85f1173a)) (q (w 0x3405c85dd0432 0xfda00bc101000e 0x23741d4889101ae 0x3dc10f85f700c2) (w 0x8605c85dd000e 0x54c74686990b09 0x33cc4bc80b1016e 0x340768bc70b6a))))))) (q (q (q (q (q (q (w 0x9e0b780ab000e 0x22ec0c1801911e9 0x8400b816f01aa 0x3aa00bc0df001a) (w 0x4da00cca250cf6 0x5c0cb81ff147e 0x30445c14021800e 0x17b4227895b008a)) (q (w 0x2a1c15a86bf0d82 0x2f1c0ff818101c6 0x1b0201ac221032e 0x38c54386bf10de) (w 0x63405983230e3e 0x14343ac40378442 0xd44161858f09d2 0x13a428684388077))) (q (q (w 0x22ec01d80e30572 0x1a6446e85951aba 0x294469f403b9106 0x1a641c1803b1302) (w 0xdc13c8053074a 0x6f40058221006a 0x7fc00c84c50042 0x5c003800d032e)) (q (w 0x75c006402180c2 0x2bac4ef4035800e 0x156c46c879d05e2 0x88465d83a90bda) (w 0xd446e81791176 0x17c2ee81ff037e 0x18400b8007001a 0x256a004c0210012)))) (q (q (q (w 0x3bc2a080110752 0x1b0401a8c290152 0x38c16182bd058a 0x3401080090156) (w 0x4da004c061002e 0x1b2c47a40118302 0x174010c1610aea 0x14145e285330a1a)) (q (w 0xca01ac11d001a 0x34840e081890e9a 0x29c04d803511ba 0x474071813304f6) (w 0x17740ff8011037e 0x2400b800700be 0xa411e83748023 0xd64fd80a08053))) (q (q (w 0x29c282850d0b6e 0x357401480e30266 0x1c2ee81ff0022 0x17c2ad8995002e) (w 0xa201bc0610012 0xee00385dd03fe 0x38c09980a71541 0x5c00680370076)) (q (w 0x38a01bc05f0022 0x17740ff80110052 0x4600b800700be 0x44014c27b0065) (w 0x1d3446e8d210382 0x17c2ee8189006e 0x82008c009000e 0x2c5e2853300ae))))) (q (q (q (q (w 0x8600686c10a1a 0x237469081c10065 0xad40c4874d0042 0x9ec05582b90576) (w 0x65c00380b701c6 0x8600480170022 0xce1a880b31495 0xd66ae86cb0069)) (q (w 0x3aac69088830101 0x1b0428680350a66 0x38c13d82bb056a 0x22440c4874d0066) (w 0x44010805f032e 0x1c00680610012 0x310400c4009802e 0x17c2ee8061098e))) (q (q (w 0x46004811f000e 0x7fc0df850f1e49 0x44003805f0bba 0x1eac6ae89188033) (w 0x8c60a40218ab6 0x31c0108aa110a2 0x237408f87030182 0x22442ad86ff0eca)) (q (w 0x640ab805f023e 0x34004801100c2 0x4628780ae8013 0xcac2f08547121d) (w 0x6a40768a4f16fa 0x460b7800d0022 0x60400cc02901c5 0xacc0c4874d0382)))) (q (q (q (w 0x8e15585b48043 0x9840a38db916f9 0x840118acd0053 0x7fc0088d21037e) (w 0x24020805f0bba 0x1c00680170452 0x7c01489ec8043 0x1eac0ab88cd0046)) (q (w 0x440ff855b037e 0x47c030805f0bba 0x8a400482b30042 0x46003800d002e) (w 0x33cc4bc804f0001 0x9c07681db0016 0x6006816f031a 0x70415980b70031))) (q (q (w 0x177402080011a42 0x6243a68acd000e 0x240b78011031a 0x3400380170452) (w 0x35f4755400180be 0x8c4fc83250a8e 0x634000806102ae 0x8a4004816f0022)) (q (w 0x3ec003800d002e 0x1c0b182248003 0xaec15a8dee8013 0x23746fa88e88023) (w 0x5e0a5849b08f6 0x1fd46ae8145123d 0x55c00b802f11d2 0x143400880e3023e)))))) (q (q (q (q (q (w 0x244b9825d135a 0x4e413183a901ee 0x17c2ee806118b6 0x3400080fb0c1a) (w 0x740c24001800e 0x1c00680011892 0x3e32003c70b0003 0x2647f89071bd6)) (q (w 0x2242006c891121a 0x252c00640098012 0x3f5478f400d8f82 0x13ec45a40118002) (w 0x2c2c5f68c32802f 0x252c00480168033 0x44000805f0f82 0x6402f8008802f))) (q (q (w 0x1bec00b82b31122 0x43e087a71296 0x1cb407340098022 0x81c0468136802f) (w 0x23fc0e489031016 0x287c1a882f300ea 0x1d9c45d8a2112ee 0x22443e087350aba)) (q (w 0x9fc17982d48033 0x400c890c803b 0xb9443040198022 0x40e48ad919d6) (w 0x284c06c899c803f 0xb6c17b828700ea 0x7c619801d06f6 0x22ec0c1817502fe)))) (q (q (q (w 0x2244159800101ae 0x1e9c37d87c10e6a 0x24008801900be 0x1ac135882a8013) (w 0x9fc17a82d48023 0x82c21e80d08033 0x173c0e388130426 0x643e0894b120e)) (q (w 0x663d386fb0392 0x232a00fc47f1069 0x20cc1d480791856 0x640d0806b0eba) (w 0x447f87c11296 0x2402f88910033 0x23745e282ee8043 0xb5416d82f101ae))) (q (q (w 0x43d386fb0392 0xedc0f88c328047 0x1d742f2860b07ae 0xea45f540278392) (w 0x2f142828509152a 0x72406080d711ba 0xfbc46e40298002 0x252c2f3879b0bf2)) (q (w 0x7c226402f8f82 0x20b418d802e8067 0x1e0401385cf0cda 0xbc477686f70fa6) (w 0xa401182d9050e 0x1a8c32a80db074a 0x1e9c37d87c11296 0x1c403c80750392))))) (q (q (q (q (w 0x1e4466800100d6 0xe7c41540238002 0x4011806b0022 0x46004802100be) (w 0x3204545847f00ed 0x1f044a5805f1116 0x2400080111112 0x4600b86f28013)) (q (w 0x7243ef89710e15 0x804044890711fe 0xf2006c00d031a 0xf4068401787ae) (w 0xf5c10985ff00f2 0x1f7c3e0894b1f1a 0x1c400840218392 0xbdc1bd82330042))) (q (q (w 0x1d9c45d8a211b8e 0x7243e087350aba 0x23fc153890d0023 0x37cc490400d801a) (w 0x219412383a908a2 0x1f044a58b9515fe 0x17c00688908043 0x3ca006c0090002)) (q (w 0xf644594029819a 0x20b4073826d0466 0x1e043ea80270b9e 0x1ac37886f70e5e) (w 0x1954014807500f2 0x16401c86a30392 0x1f044a5855d0ece 0x447f87a70df6)))) (q (q (q (w 0x3400cc05f0032 0x18b412387de804f 0x112c22683f50752 0x1f6c6408a8b08fe) (w 0x222c6a588890f82 0x4006805f004e 0x2cc53d80e2801b 0x35c0418108804f)) (q (w 0x9e0de8027044e 0x22ec17b8a13120d 0xa9c619802900ea 0x1e7401387a70df6) (w 0x5bc02082b30ab6 0x23fc02c81c90012 0x402f800d1122 0x20cc300803c8013))) (q (q (w 0x241c23f8f8d0fbe 0x3661381c9100e 0x340118bc510b1 0x1f044a580db074a) (w 0xf2006c0010392 0x8e7c687df0bfa 0x1443ae80170bc9 0x9e0e487c11296)) (q (w 0x9c0e48023120d 0x1e43e0894b001a 0x2374038870300d6 0x47c2ad86ff0eca) (w 0x4004805f11fe 0x3e3400b87de801b 0x23fc0e4800d118a 0x1c0c03c87c11296)))))))) (q (q (q (q (q (q (w 0x2408f805f00e2 0x74008400d8002 0x72400c80271176 0x1c0c038800d11fe) (w 0x1bec004811f00f2 0x2244000805f0f4e 0x460eb8128801b 0xa9425089f303a9)) (q (w 0x20d42ee806111d2 0x4446e80d700d6 0x156c3ce805f0bba 0x5f45b840118002) (w 0x10e40078b6507aa 0x44003401791ba 0x259c4d54011801a 0x312a00cc8bb106a))) (q (q (w 0x214200ec8e90a7e 0x8e47489131c7e 0x237406b843b002d 0x18400c807500e2) (w 0x4410785df00d6 0x1c02f85dd049a 0xca00bc001001a 0x83c007806b0752)) (q (w 0x209a00cc5dd049a 0x2f8440d83f502a2 0x64009806b15ae 0x93446e801700c2) (w 0x4008805f0bba 0x36448800d000e 0x4604780910f91 0x4e47780cb11c9)))) (q (q (q (w 0x53c09080110e05 0x1a240f682331016 0x7046b7819306f6 0x288417882af030a) (w 0x460c4873912ee 0x5f200bcd950019 0xc402388e9019e 0x53432d800b0c4a)) (q (w 0x7041bd82070416 0xbc41578351030a 0x241c46e89771442 0x6c35182cb121a) (w 0x1e9c3f7855d0fca 0x40eb81890e72 0x7c21b40198bbe 0x400c860d00d6))) (q (q (w 0x5c006800700be 0x1d4008890c8033 0x612008c0010036 0x7c21b81e50982) (w 0x5c00c801100d6 0x34003801b0002 0x15f44a4401180be 0xac44ae831906ba)) (q (w 0x239c46f8115060e 0xabc2ad89950aba 0x1e6c0b58cdc802f 0x260422583a907ea) (w 0x5441084a108fa 0x1eac21d88ab115a 0x30421c40158ab6 0x65409182e900d2))))) (q (q (q (q (w 0x25da005c5df0016 0x167200bca21002e 0xe8c4ab83a90a7e 0x156c3ce883500a6) (w 0xbc400580170252 0x1c421d801312ee 0x184035801511ba 0x4a402a85df160e)) (q (w 0x13d2005c0010bba 0x11f41ac81a70cee 0x2c04983a9106a 0x1ac46e855b0f3a) (w 0x42ee812900c2 0x44006800700be 0x22cc01088b88017 0x22c452f8055116a))) (q (q (w 0x1d44010401380aa 0x23ac47788ed11e6 0xc244b38846802b 0x8200bc8fd1056) (w 0x5c48989070b9e 0x4c00a806b12ee 0x243402f80010b76 0x3400380110016)) (q (w 0x4e01689128017 0x57c42880e51449 0x143442e82f10612 0x17e445d89130216) (w 0x177402a81d317fe 0x4c46e401580be 0x20d448482fa8027 0x184489806b0026)))) (q (q (q (w 0x42ae80151b2a 0x560038011001a 0x5e02a89c1115d 0x3e4489807b11e9) (w 0x54005806101d2 0x17c00680070022 0x3d400980168033 0x33dc5528a308027)) (q (w 0x4c23d844d19ea 0x17c00c80f500c2 0x1c006800b002a 0x3ec4341400b8022) (w 0x5bc0c68db5027e 0x9b43fa8e1c801b 0x4e133800c8023 0x156c3d58c030ac1))) (q (q (w 0x5e101800a802b 0x36da00cc9750019 0x17740ea8957000a 0x1c00783a900be) (w 0x184020801900aa 0x1600b80010016 0x100a007cacd0015 0x1043d3848d0a1a)) (q (w 0x184159889101ae 0x3c005800701da 0xac5924019800a 0x143423e8149021a) (w 0x13c40b28c890182 0x5bc1d483bd0f36 0x12842ad879d000e 0x57200dc00b0566)))))) (q (q (q (q (w 0x1a6c34e84e7016e 0x5bc1de801b1912 0x55c005800701da 0x17c2ee88e90126) (w 0x1400780ed00c2 0x2c020800701ea 0x3ec420c40198032 0x2df200dc16f031a)) (q (w 0x17144878eaf0656 0x25d4527801b10ce 0x224406b800702de 0x7e00582b300aa) (w 0x210c413806d1fa9 0x1e6c1d480148043 0x5cc01084a1024e 0x15444880d702e2))) (q (q (w 0x151401140158566 0x1e7400f801510d6 0x1400380610ab6 0x6402a889101ae) (w 0x552002c00b0566 0x30b200ac8ad02f6 0x2f4428685a30aea 0x156c3d5879d02de)) (q (w 0x3c00a80250566 0x1840058007002e 0x3d0c0ad8682801f 0x7400680130652) (w 0x35c020855b0f3a 0x3615980551122 0x4e20c82670035 0x4c30188670005)))) (q (q (w 0x15444880d702de 0x40c01040038566 0x22441598a0d11ce 0x3584301401380aa) (w 0x34001801313ba 0x2406b811f00d6 0x1d3400780551122 0x156c0c4879d0f56)) (q (w 0x5bc0008061000a 0x6003800b0566 0x400782730021 0x3ec005816f000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h62 h79 h88 h95 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1010 82),(R Z1874 u33 33),Z2655⟩,⟨⟨(R u88 Z391 88),Z4038,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1242,Z2051,(R u125 Z2956 125)⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,Z1406,(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨(R u15 Z786 15),(R u63 (R u15 Z1569 15) 63),(R Z2354 u62 62),Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u34 Z1917 34),(R Z2699 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4061,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1285 u81 81),Z2076,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u15 Z619 15),Z1432,Z2236,Z3493⟩,⟨Z818,(R u98 Z1735 98),(R u63 (R u15 Z2392 15) 63),Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 (R u82 Z1115 82) 88),(R u7 Z1971 7),Z2756⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,(R u82 Z1329 82),(R Z2114 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨Z663,(R Z1471 u61 61),Z2265,Z3561⟩,⟨Z917,Z1780,Z2479,Z3765⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3955,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1222 88),Z2025,(R u88 Z2898 88)⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,Z1375,(R u98 Z2158 98),(R u63 Z3270 63)⟩,⟨Z722,(R Z1526 u62 62),(R Z2302 u61 61),Z3602⟩,⟨Z962,(R u98 Z1827 98),Z2610,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,Z1881,(R Z2671 u50 50)⟩,⟨⟨(R u88 Z399 88),Z4044,(R u88 Z399 88),(R u88 Z399 88)⟩,Z1254,Z2055,Z2965⟩,⟨⟨Z600,Z4162,Z600,Z600⟩,Z1413,(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨Z790,Z1606,Z2359,Z3686⟩⟩,⟨⟨⟨Z175,Z3909,Z175,Z175⟩,(R Z1070 u81 81),(R u98 Z1937 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,(R u18 Z1290 18),(R Z2086 u33 33),Z3087⟩,⟨Z628,Z1438,Z2247,Z3500⟩,⟨Z822,Z1746,(R u63 Z2399 63),Z3738⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3935,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u24 24) u55 55),(R (R Z2006 u71 71) u111 111),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u15 Z519 15),Z4111,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1337,(R u34 Z2119 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z668 u79 79),(R u125 Z1491 125),Z2269,Z3577⟩,⟨Z935,Z1792,(R (R Z2486 u111 111) u128 128),Z3786⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z3959,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R u88 Z1226 88),Z2031,Z2912⟩,⟨⟨Z558,(R (R Z4132 u62 62) u126 126),Z558,Z558⟩,(R (R Z1390 u95 95) u123 123),Z2166,(R u63 Z3274 63)⟩,⟨(R u15 (R u7 Z729 7) 15),Z1532,(R u125 Z2310 125),Z3616⟩,⟨(R Z967 u81 81),(R u98 Z1837 98),(R (R Z2620 u55 55) u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1038,Z1894,Z2680⟩,⟨⟨(R u1 Z421 1),(R (R Z4049 u62 62) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,Z2060,(R (R Z2991 u50 50) u62 62)⟩,⟨⟨Z607,(R (R Z4166 u62 62) u126 126),Z607,Z607⟩,Z1423,Z2226,Z3462⟩,⟨Z794,Z1629,Z2370,Z3703⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3915,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R u98 Z1944 98),Z2732⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,(R u18 Z1303 18),Z2093,(R Z3094 u59 59)⟩,⟨(R u15 Z633 15),Z1446,Z2254,Z3524⟩,⟨(R Z827 u79 79),Z1764,Z2446,Z3745⟩⟩,⟨⟨⟨Z276,(R (R Z3939 u62 62) u126 126),Z276,Z276⟩,(R u88 Z1211 88),Z2011,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,Z1349,(R u34 Z2131 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z699,Z1500,Z2275,Z3582⟩,⟨(R Z940 u17 17),Z1799,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3794⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4019,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,(R u88 Z1230 88),Z2040,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z563 u79 79),Z4138,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1394,(R Z2191 u59 59),Z3321⟩,⟨(R u15 Z778 15),(R Z1548 u126 126),(R u125 Z2322 125),Z3632⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),(R (R Z2642 u119 119) u123 123),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1046 u17 17),(R u34 Z1906 34),Z2691⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,Z2064,Z3007⟩,⟨Z615,Z1427,Z2231,Z3467⟩,⟨Z814,(R u88 Z1646 88),(R Z2380 u126 126),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3923,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u88 (R u82 Z1103 82) 88),Z1955,Z2745⟩,⟨⟨Z501,Z4077,Z501,Z501⟩,(R u82 Z1322 82),Z2106,Z3113⟩,⟨Z651,Z1455,Z2258,Z3543⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),Z2459,Z3760⟩⟩,⟨⟨⟨Z287,Z3949,Z287,Z287⟩,(R u88 Z1215 88),Z2017,(R Z2880 u55 55)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,(R Z1366 u59 59),(R u98 Z2151 98),(R u63 Z3236 63)⟩,⟨Z718,Z1506,Z2294,Z3594⟩,⟨Z951,(R u34 Z1810 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3803⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4032,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,(R u88 Z1234 88),Z2044,(R u125 Z2944 125)⟩,⟨⟨Z575,Z4154,Z575,Z575⟩,Z1400,Z2198,Z3328⟩,⟨(R u15 Z782 15),(R u63 Z1560 63),Z2331,Z3639⟩,⟨(R u82 Z1000 82),Z1866,Z2647,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3864,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1011 82),(R Z1875 u33 33),Z2656⟩,⟨⟨(R u88 Z393 88),Z4039,(R u88 Z393 88),(R u88 Z393 88)⟩,Z1247,Z2052,(R u125 Z2957 125)⟩,⟨⟨Z597,Z4159,Z597,Z597⟩,Z1407,(R Z2218 u111 111),Z3341⟩,⟨(R u15 Z787 15),(R u63 Z1571 63),(R Z2355 u62 62),Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R u34 Z1922 34),Z2700⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1286 u81 81),Z2077,Z3071⟩,⟨(R u15 Z620 15),Z1433,Z2240,Z3495⟩,⟨Z819,(R u98 Z1736 98),(R u63 Z2394 63),Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),(R Z1979 u55 55),Z2757⟩,⟨⟨(R u15 Z513 15),Z4108,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1331 82),(R Z2115 u97 97),(R Z3121 u123 123)⟩,⟨Z664,(R Z1473 u61 61),Z2266,Z3572⟩,⟨Z922,Z1789,(R (R Z2482 u111 111) u128 128),Z3773⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3956,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u88 Z1223 88),Z2028,(R u88 Z2901 88)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,Z1381,(R u98 Z2160 98),(R u63 Z3271 63)⟩,⟨Z723,Z1527,Z2307,Z3603⟩,⟨Z963,(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3880,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1027,Z1882,(R Z2673 u50 50)⟩,⟨⟨(R Z401 u71 71),Z4045,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1256 u17 17),Z2057,Z2968⟩,⟨⟨Z601,Z4163,Z601,Z601⟩,Z1418,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨Z791,Z1618,Z2362,Z3691⟩⟩,⟨⟨⟨Z184,Z3912,Z184,Z184⟩,(R Z1071 u81 81),(R u98 Z1938 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,(R u18 Z1293 18),(R Z2088 u33 33),Z3091⟩,⟨(R u15 Z630 15),Z1439,Z2250,Z3505⟩,⟨Z823,Z1751,(R u63 (R u15 Z2401 15) 63),Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3936,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1156 88),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2782⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1341,(R u34 Z2122 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z670 u79 79),(R u125 Z1492 125),Z2270,Z3578⟩,⟨Z936,(R Z1794 u97 97),(R Z2487 u128 128),Z3787⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z3960 u62 62) u126 126),(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R u88 Z1227 88),Z2033,Z2922⟩,⟨⟨(R Z559 u79 79),Z4135,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1391 u123 123),Z2170,Z3317⟩,⟨(R u15 (R u7 Z735 7) 15),Z1534,Z2311,Z3618⟩,⟨(R Z969 u81 81),(R u98 Z1838 98),Z2624,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,(R Z1900 u97 97),Z2681⟩,⟨⟨(R u1 Z423 1),Z4050,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1264,Z2061,Z2994⟩,⟨⟨Z612,(R (R Z4167 u62 62) u126 126),Z612,Z612⟩,Z1424,Z2228,Z3463⟩,⟨Z795,(R Z1630 u24 24),(R Z2376 u126 126),Z3706⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3916,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R u125 Z2734 125)⟩,⟨⟨Z492,Z4074,Z492,Z492⟩,(R u18 Z1306 18),Z2094,(R Z3096 u59 59)⟩,⟨(R u15 Z634 15),Z1447,Z2255,Z3539⟩,⟨(R Z828 u79 79),Z1765,Z2453,Z3749⟩⟩,⟨⟨⟨Z277,Z3944,Z277,Z277⟩,(R u88 Z1212 88),Z2013,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u15 Z529 15),Z4118,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1355,(R u34 Z2134 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z703,Z1501,Z2276,Z3586⟩,⟨(R Z941 u17 17),(R u34 Z1800 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3799⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4022,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,(R u88 Z1231 88),Z2041,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z564 u79 79),Z4139,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1395,(R Z2193 u59 59),Z3323⟩,⟨(R u15 Z779 15),(R Z1551 u126 126),(R Z2324 u111 111),Z3633⟩,⟨(R u88 (R u82 Z997 82) 88),Z1850,(R Z2644 u123 123),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u17 17),(R u34 Z1910 34),(R Z2695 u114 114)⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2065,(R (R Z3012 u114 114) u126 126)⟩,⟨Z616,Z1428,Z2232,Z3488⟩,⟨Z815,(R u88 Z1649 88),(R u63 Z2385 63),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3924,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1107 82),Z1958,(R u125 Z2746 125)⟩,⟨⟨Z504,(R (R Z4078 u62 62) u126 126),Z504,Z504⟩,(R u82 Z1323 82),Z2109,Z3117⟩,⟨Z652,Z1464,Z2259,Z3553⟩,⟨(R u82 Z907 82),Z1777,Z2460,Z3762⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,(R u88 Z1216 88),Z2019,(R (R Z2881 u24 24) u55 55)⟩,⟨⟨Z536,Z4122,Z536,Z536⟩,(R Z1367 u59 59),(R u98 Z2152 98),(R u63 Z3246 63)⟩,⟨Z719,Z1508,(R Z2297 u61 61),Z3595⟩,⟨Z952,(R u34 Z1811 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩⟩,⟨⟨⟨(R u7 Z323 7),(R (R Z4033 u62 62) u126 126),(R u7 Z323 7),(R u7 Z323 7)⟩,Z1235,Z2045,(R u125 Z2945 125)⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,Z1401,Z2200,Z3333⟩,⟨(R u15 Z783 15),(R u63 Z1562 63),Z2333,Z3641⟩,⟨(R u88 (R u82 Z1007 82) 88),Z1867,Z2652,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R Z1877 u33 33),Z2665⟩,⟨⟨(R u88 Z395 88),Z4040,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1248,Z2053,Z2958⟩,⟨⟨Z598,Z4160,Z598,Z598⟩,Z1411,(R (R Z2219 u111 111) u123 123),Z3385⟩,⟨Z788,(R u63 (R u15 Z1572 15) 63),Z2356,Z3682⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3907,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1064,(R u98 Z1932 98),Z2707⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1287 u81 81),Z2080,Z3085⟩,⟨(R u15 Z621 15),Z1436,Z2241,Z3496⟩,⟨Z820,(R u98 Z1739 98),(R u63 Z2396 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,Z1985,Z2769⟩,⟨⟨(R u15 Z517 15),Z4109,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1332 82),(R Z2116 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z666 u79 79),(R u125 Z1480 125),Z2267,Z3574⟩,⟨Z924,Z1790,(R (R Z2484 u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3957,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u88 Z1224 88),Z2029,(R u88 Z2904 88)⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R Z1388 u95 95),(R u98 Z2161 98),(R u63 Z3272 63)⟩,⟨(R u15 Z725 15),Z1528,(R u125 Z2308 125),Z3613⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),(R (R Z2616 u55 55) u59 59),Z3826⟩⟩⟩,⟨⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z1032,Z1892,Z2678⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,(R Z1259 u17 17),Z2058,Z2969⟩,⟨⟨Z603,(R (R Z4164 u62 62) u126 126),Z603,Z603⟩,Z1420,Z2223,Z3458⟩,⟨Z792,(R Z1627 u24 24),Z2364,Z3696⟩⟩,⟨⟨⟨Z185,Z3913,Z185,Z185⟩,(R Z1072 u81 81),(R u98 Z1942 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z488,Z4069,Z488,Z488⟩,(R u18 Z1297 18),(R Z2089 u33 33),(R Z3092 u59 59)⟩,⟨(R u15 Z631 15),Z1440,Z2252,Z3517⟩,⟨(R Z824 u79 79),Z1754,(R u63 (R u15 Z2402 15) 63),Z3741⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3937,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2795⟩,⟨⟨(R u15 Z524 15),(R (R Z4113 u62 62) u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1343,(R u34 Z2125 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z671,(R u125 Z1493 125),Z2271,Z3579⟩,⟨Z937,(R Z1795 u97 97),Z2488,Z3789⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4017,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,(R u88 Z1228 88),Z2034,Z2932⟩,⟨⟨(R Z560 u79 79),Z4136,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2174,Z3318⟩,⟨(R u15 Z747 15),Z1538,(R u125 Z2312 125),Z3619⟩,⟨Z970,(R u98 Z1839 98),Z2630,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R Z1903 u97 97),Z2682⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,Z2062,Z2995⟩,⟨Z613,Z1425,Z2229,Z3464⟩,⟨Z796,(R Z1631 u24 24),(R Z2378 u126 126),Z3716⟩⟩,⟨⟨⟨Z194,(R (R Z3917 u62 62) u126 126),Z194,Z194⟩,(R u18 Z1083 18),(R u98 Z1949 98),(R u125 Z2743 125)⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,(R u82 Z1316 82),Z2102,Z3111⟩,⟨Z643,Z1452,Z2256,Z3540⟩,⟨(R u18 Z891 18),Z1766,Z2456,Z3756⟩⟩,⟨⟨⟨Z281,Z3945,Z281,Z281⟩,(R u88 Z1213 88),Z2014,Z2859⟩,⟨⟨(R u15 Z530 15),Z4119,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1363 u59 59),(R u98 Z2145 98),(R (R u125 Z3175 125) u126 126)⟩,⟨Z707,Z1502,Z2283,Z3589⟩,⟨Z948,(R u34 Z1801 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3800⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4023,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,(R u88 Z1232 88),Z2042,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z565,(R (R Z4140 u62 62) u126 126),Z565,Z565⟩,Z1398,(R Z2195 u59 59),Z3325⟩,⟨(R u15 Z780 15),(R Z1552 u126 126),Z2329,Z3635⟩,⟨(R u82 Z998 82),Z1852,(R (R Z2645 u119 119) u123 123),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u34 Z1911 34),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z443 65),Z4059,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,Z2067,(R (R Z3013 u114 114) u126 126)⟩,⟨Z617,Z1429,Z2233,Z3489⟩,⟨Z816,(R (R Z1655 u95 95) u128 128),(R u63 Z2388 63),Z3722⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3925,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 (R u82 Z1113 82) 88),(R u7 Z1962 7),(R Z2749 u119 119)⟩,⟨⟨(R Z509 u66 66),Z4103,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),(R Z2111 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z653,(R Z1469 u61 61),Z2261,Z3559⟩,⟨(R u82 Z910 82),Z1778,Z2472,Z3763⟩⟩,⟨⟨⟨Z293,Z3951,Z293,Z293⟩,(R u88 Z1217 88),Z2020,(R (R Z2883 u24 24) u55 55)⟩,⟨⟨Z541,(R (R Z4123 u62 62) u126 126),Z541,Z541⟩,Z1369,(R u98 Z2154 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z720,Z1514,(R Z2299 u61 61),Z3596⟩,⟨Z960,(R u34 Z1813 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3810⟩⟩,⟨⟨⟨Z353,Z4034,Z353,Z353⟩,Z1236,Z2046,Z2948⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,Z1403,Z2205,Z3335⟩,⟨(R u15 Z784 15),(R u63 (R u15 Z1563 15) 63),Z2342,Z3642⟩,⟨(R u88 (R u82 Z1008 82) 88),Z1868,Z2653,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1880,(R Z2670 u50 50)⟩,⟨⟨(R u88 Z398 88),Z4041,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1251,Z2054,(R Z2962 u123 123)⟩,⟨⟨Z599,(R (R Z4161 u62 62) u126 126),Z599,Z599⟩,Z1412,(R Z2220 u123 123),Z3424⟩,⟨Z789,(R u63 (R u15 Z1573 15) 63),Z2357,Z3684⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,Z1065,(R u98 Z1936 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z452 65),(R (R Z4064 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,Z2083,Z3086⟩,⟨(R u15 Z622 15),Z1437,Z2242,Z3498⟩,⟨Z821,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u15 Z2398 15) 63),Z3737⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3934,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u7 Z1141 7),(R (R Z2005 u111 111) u119 119),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u15 Z518 15),Z4110,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1334 82),Z2117,(R Z3123 u128 128)⟩,⟨(R Z667 u79 79),(R u125 Z1482 125),Z2268,Z3575⟩,⟨Z926,Z1791,(R (R Z2485 u111 111) u128 128),Z3784⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z3958,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R u88 Z1225 88),Z2030,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨(R u15 (R u7 Z726 7) 15),Z1529,Z2309,Z3614⟩,⟨(R Z966 u81 81),(R u98 Z1836 98),(R (R Z2619 u55 55) u59 59),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,Z1893,Z2679⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1260 u17 17),Z2059,(R (R Z2990 u50 50) u62 62)⟩,⟨⟨Z605,Z4165,Z605,Z605⟩,Z1421,Z2224,Z3460⟩,⟨Z793,(R Z1628 u24 24),Z2368,Z3697⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3914,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1074 u81 81),(R u98 Z1943 98),(R u125 Z2731 125)⟩,⟨⟨Z489,Z4070,Z489,Z489⟩,(R u18 Z1299 18),Z2091,(R Z3093 u59 59)⟩,⟨(R u15 Z632 15),Z1441,Z2253,Z3521⟩,⟨(R Z825 u79 79),Z1763,Z2435,Z3742⟩⟩,⟨⟨⟨Z275,Z3938,Z275,Z275⟩,(R u88 Z1210 88),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u15 Z525 15),Z4114,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1344,(R u34 Z2128 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z694,(R Z1494 u95 95),Z2273,Z3581⟩,⟨(R Z938 u17 17),(R Z1796 u97 97),Z2499,Z3791⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4018,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u88 Z1229 88),Z2039,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z561 u79 79),Z4137,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1393 u95 95) u123 123),Z2179,Z3319⟩,⟨Z777,Z1540,(R u125 Z2319 125),Z3620⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1044 u17 17),Z1905,Z2690⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1267,Z2063,Z3001⟩,⟨Z614,Z1426,Z2230,Z3465⟩,⟨Z797,(R u88 Z1643 88),(R Z2379 u126 126),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3918,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1094 18),(R u98 Z1950 98),(R u125 Z2744 125)⟩,⟨⟨Z498,Z4076,Z498,Z498⟩,(R u82 Z1319 82),Z2103,Z3112⟩,⟨Z650,Z1453,Z2257,Z3542⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),Z2458,Z3758⟩⟩,⟨⟨⟨Z282,Z3946,Z282,Z282⟩,(R u88 Z1214 88),Z2016,Z2871⟩,⟨⟨(R u15 Z531 15),Z4120,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1364 u59 59),(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨Z716,Z1503,Z2285,Z3591⟩,⟨Z950,(R u34 Z1802 34),Z2525,Z3801⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4025,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,(R u88 Z1233 88),Z2043,(R u125 Z2943 125)⟩,⟨⟨Z569,Z4153,Z569,Z569⟩,Z1399,(R Z2196 u59 59),Z3327⟩,⟨(R u15 Z781 15),(R u63 Z1557 63),Z2330,Z3637⟩,⟨(R u82 Z999 82),Z1854,(R (R Z2646 u119 119) u123 123),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u34 Z1916 34),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1282 u81 81),Z2070,(R (R Z3016 u114 114) u126 126)⟩,⟨Z618,Z1430,Z2235,Z3491⟩,⟨Z817,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2390 63),Z3724⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3928,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 (R u82 Z1114 82) 88),(R u7 Z1965 7),Z2753⟩,⟨⟨(R Z510 u66 66),Z4104,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨Z654,(R Z1470 u61 61),Z2262,Z3560⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,Z2474,Z3764⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3952,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u88 Z1218 88),Z2021,(R (R Z2884 u24 24) u55 55)⟩,⟨⟨Z542,Z4124,Z542,Z542⟩,Z1370,(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨Z721,(R Z1525 u62 62),(R Z2300 u61 61),Z3598⟩,⟨Z961,(R u98 Z1826 98),Z2594,Z3813⟩⟩,⟨⟨⟨(R u7 Z360 7),Z4035,(R u7 Z360 7),(R u7 Z360 7)⟩,Z1239,Z2047,(R u125 Z2955 125)⟩,⟨⟨Z595,(R (R Z4157 u62 62) u126 126),Z595,Z595⟩,Z1404,Z2211,Z3337⟩,⟨(R u15 Z785 15),(R u63 Z1568 63),Z2344,Z3644⟩,⟨(R u88 (R u82 Z1009 82) 88),Z1872,Z2654,Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
