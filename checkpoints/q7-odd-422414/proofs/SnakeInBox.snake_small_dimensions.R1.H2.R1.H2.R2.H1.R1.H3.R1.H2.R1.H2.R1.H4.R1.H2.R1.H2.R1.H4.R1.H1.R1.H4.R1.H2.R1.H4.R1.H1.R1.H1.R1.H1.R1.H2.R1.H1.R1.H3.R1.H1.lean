import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351119769646) (lf 155655) (lf 155655)) (lf 837765199746654346) (lf 44535523155985) (lf 2007157)) (node (lf 783705509597364358) (lf 32439284424723) (lf 16443416725) (lf 3408135)) (node (lf 13745439023113) (lf 12685107355) (lf 121510733389981) (lf 3440975)) (node (lf 10805813401) (lf 15638012103) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 132505178595529) (lf 66527500640313)) (node (lf 114908697059465) (lf 4094074931) (lf 118211594469526) (lf 3178789)) (node (lf 87971199107220) (lf 12685107357) (lf 53332555800609) (lf 3211615)) (node (lf 30239724216359) (lf 113813212455051) (lf 1630361895557480490) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 123159932829786) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 1728595) (lf 7852630109)) (node (lf 14161240211) (lf 30239992635415) (lf 1794139) (lf 3211569)) (node (lf 120407060603027) (lf 1679561) (lf 15705358563) (lf 3506535)) (node (lf 1035923583082487942) (lf 7315628109) (lf 132507057873069) (lf 117657945423896))) (node (node (node (lf 918828891648401546) (lf 133056611369066) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879702697) (lf 133605092909203) (lf 8658034785)) (node (lf 30238247673863) (lf 66524279119897) (lf 53332555817045) (lf 3547567)) (node (lf 103914654638235) (lf 127008023109831) (lf 127008761233574) (lf 3539313)) (node (lf 1400875) (lf 43435743043599) (lf 132506990543024) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 53331750412305) (lf 8121131093)) (node (lf 1187857) (lf 102816619602099) (lf 52232775721031) (lf 3490065)) (node (lf 48932092846103) (lf 846779546229620890) (lf 1008927827197329564) (lf 3277139)) (node (lf 15100813469) (lf 15638012041) (lf 132506789159081) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 123159127523406) (lf 22541666230281) (lf 22541666230281)) (lf 26941189349391) (lf 132505178595473) (lf 13872528070709319761976)) (node (lf 6493974569610265067656) (lf 93091568025198314593337364) (lf 48934106603545) (lf 3326245)) (node (lf 1269787) (lf 851282596235411612) (lf 106390194929471083827036192) (lf 3440993)) (node (lf 30239724199943) (lf 120410416439435) (lf 15772442827) (lf 117657408552976))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 63228026216531) (lf 1711438234930479196)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3408183)) (node (lf 120409073868939) (lf 1630279) (lf 57731273482311) (lf 3391851)) (node (lf 3288670247) (lf 15906480331) (lf 1974385) (lf 128653061865496))) (node (node (node (lf 43431850270727) (lf 136355683172466) (lf 43431850270727) (lf 43431850270727)) (lf 11879686289) (lf 1089990970954113170) (lf 3195139)) (node (lf 47832446984199) (lf 34638710399027) (lf 6241869909) (lf 3260741)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 62129454243881) (lf 3473779)) (node (lf 32438747488267) (lf 12322848423038629232654) (lf 64329148555347) (lf 1490998)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 62128917192777) (lf 134706483601589)) (node (lf 44533509398543) (lf 102816619585683) (lf 12617996333166656897094) (lf 3244315)) (node (lf 84628054144109948558278664) (lf 33539064438813) (lf 6510338135) (lf 3473751)) (node (lf 15100813457) (lf 58829979623499) (lf 1117020816129196200) (lf 3359103))) (node (node (node (lf 900812294115631238) (lf 136353267253326) (lf 900812294115631238) (lf 900812294115631238)) (lf 11142049619144025096206) (lf 132506252353737) (lf 2040040)) (node (lf 5570256915) (lf 12685058197) (lf 66526426882073) (lf 3326251)) (node (lf 50029725442059) (lf 1432179320012849198) (lf 15101296800) (lf 3539297)) (node (lf 127005338443943) (lf 1053962173263995018) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 131956428636256) (lf 13624369291) (lf 13624369291)) (lf 26941189333009) (lf 12470404365078758055954) (lf 1056863)) (node (lf 99516339626131) (lf 12282380438) (lf 14832853203) (lf 3359035)) (node (lf 981886983818403978) (lf 56630151012359) (lf 1612345848116068390) (lf 3309933)) (node (lf 7046897705) (lf 14027432077) (lf 13577380161132188794928) (lf 1277980))) (node (node (lf 9961593089371192508422) (lf 16174686377) (lf 6241853525) (lf 3326211)) (node (lf 118207768879239) (lf 32439015923739) (lf 6510321741) (lf 3424585)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 66528037642281) (lf 3375481)) (node (lf 10994520702001000833034) (lf 113813078204559) (lf 1666395641519685682) (lf 1785946)))) (node (node (node (node (lf 9597689991) (lf 123157785346106) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 123709085573325) (lf 136355885252788)) (node (lf 44533509529617) (lf 1089971177462849682) (lf 118211661586583) (lf 3490077)) (node (lf 88520954929301) (lf 4094009373) (lf 6376054863) (lf 3440987)) (node (lf 1482921) (lf 12175256455500821782538) (lf 59930564976683) (lf 3473791))) (node (node (node (lf 2885804043) (lf 128657222615126) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 8855378520966094717072) (lf 1925339)) (node (lf 10403111059) (lf 31339772796967) (lf 66526963769417) (lf 3440943)) (node (lf 10404224881745549475850) (lf 12617908384) (lf 63229100089443) (lf 3359079)) (node (lf 127005875364007) (lf 7315497035) (lf 7584194637) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 131956831289446) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 118211795902611) (lf 1056889)) (node (lf 954848893111279762) (lf 66524279136309) (lf 14698569931) (lf 3522875)) (node (lf 51129237069837) (lf 127007486189767) (lf 127558852821190) (lf 3441009)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 132507057660081) (lf 119857237147676))) (node (node (lf 113809185431687) (lf 1466419) (lf 16443416787) (lf 3482023)) (node (lf 819738705199775878) (lf 11584834533905444192282) (lf 123709890978005) (lf 3342667)) (node (lf 53328528777233) (lf 7047094345) (lf 136905372803303) (lf 3473785)) (node (lf 102815948431499) (lf 114363102445710) (lf 134706483585203) (lf 1966192))))) (node (node (node (node (node (lf 141838208024582) (lf 102266795671606) (lf 141838208024582) (lf 141838208024582)) (lf 1053944579064430763) (lf 53331750412361) (lf 8121131123)) (node (lf 927820697673220230) (lf 63225878470707) (lf 1098999269653364884) (lf 3424519)) (node (lf 31337759301653) (lf 12550824107) (lf 123709890928797) (lf 3457359)) (node (lf 123705863938201) (lf 13490512009) (lf 128108608430249) (lf 3375485))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 114912858284177) (lf 13872528070710125199448)) (node (lf 97317584773263) (lf 4094107701) (lf 14430027926) (lf 3195173)) (node (lf 84122707067016) (lf 103916399665309) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 56628003282983) (lf 120410282221707) (lf 130307900334251) (lf 1179664))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 96768768688294) (lf 50033618231379) (lf 7852630077)) (node (lf 14161436819) (lf 11437260579666835947558) (lf 51133398278171) (lf 3162419)) (node (lf 102814874558603) (lf 1745097) (lf 16242229475) (lf 3539303)) (node (lf 1035927981128999046) (lf 100344827939109294114947084) (lf 131957302050988) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 981902380739747986) (lf 8657969249)) (node (lf 47830433718279) (lf 66524279021593) (lf 53332555817037) (lf 3178821)) (node (lf 103914386186389) (lf 118211393151111) (lf 1908841) (lf 3359091)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 132506722107568) (lf 133051376877596)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 3288703019) (lf 62127843434513) (lf 8121131061)) (node (lf 26939175854093) (lf 100617462112403) (lf 52232775720983) (lf 3522833)) (node (lf 48929945329673) (lf 1548349) (lf 1008927827197264028) (lf 3359063)) (node (lf 10805780625) (lf 1044949476249747592) (lf 136904835670185) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 126457662455886) (lf 40133852274697) (lf 40133852274697)) (lf 34637770743847) (lf 132506252353741) (lf 16712106216)) (node (lf 1204243) (lf 12685058227) (lf 66526963769431) (lf 3457321)) (node (lf 32437539397651) (lf 4228341815) (lf 106390194929469984315408416) (lf 3473761)) (node (lf 56628540203047) (lf 129206509461643) (lf 15772442795) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 50033618214931) (lf 1711438234930479164)) (node (lf 29139004497941) (lf 100617327796375) (lf 12765570287955624935450) (lf 3424567)) (node (lf 837755303000948874) (lf 56630151028807) (lf 57731273252903) (lf 3441003)) (node (lf 3825541159) (lf 13758980237) (lf 62129454063665) (lf 131951596797976))) (node (node (lf 43433863553039) (lf 16174686381) (lf 5973385299) (lf 3227907)) (node (lf 100615582834835) (lf 33539064487979) (lf 6241869901) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 66527500755017) (lf 3506547)) (node (lf 58827831894059) (lf 114912858300615) (lf 64329148424243) (lf 1523770)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 53331750363153) (lf 136905641074869)) (node (lf 26939175837705) (lf 133603213631667) (lf 12617996333166656897046) (lf 3277083)) (node (lf 84628054252200188107210772) (lf 4094124077) (lf 6510338127) (lf 3490135)) (node (lf 1008894837687255184) (lf 58829979639883) (lf 1117024664621220008) (lf 3383707))) (node (node (node (lf 1138699) (lf 119861129461846) (lf 1138699) (lf 1138699)) (lf 11142112670088899674126) (lf 123709085524113) (lf 1990891)) (node (lf 5570453523) (lf 16443220149) (lf 66526963769429) (lf 3522861)) (node (lf 50031738724379) (lf 12685025441) (lf 123709823778976) (lf 3162467)) (node (lf 100616656707719) (lf 1679437) (lf 7584194667) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 62125695688745) (lf 12470512451469814947858) (lf 1056831)) (node (lf 117108525670547) (lf 12282282134) (lf 121510733439131) (lf 3391803)) (node (lf 1286173) (lf 56630687883271) (lf 1612345298024710182) (lf 3285391)) (node (lf 89464347826477860678582280) (lf 15906611405) (lf 13577380161131920359472) (lf 102265050841116))) (node (node (lf 9961593105863866925062) (lf 132503030800529) (lf 7852466261) (lf 3350935)) (node (lf 118209782161559) (lf 11584834534455804051498) (lf 6510321693) (lf 3162443)) (node (lf 1318945) (lf 5973286983) (lf 62129453998121) (lf 3408249)) (node (lf 102816082665643) (lf 114363102478534) (lf 1666395090623021106) (lf 1835104)))) (node (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 132505178595533) (lf 2039929)) (node (lf 82208726765350394861289480) (lf 1089973376486105234) (lf 14430126278) (lf 3522845)) (node (lf 84122774184073) (lf 11658617006051033448476) (lf 12913153249393756520526) (lf 3473755)) (node (lf 1482925) (lf 12175328513094859710474) (lf 1630362445917470794) (lf 3506559))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 8855446076609906966672) (lf 1925307)) (node (lf 12013723795) (lf 34638441930791) (lf 53332287234073) (lf 3457327)) (node (lf 10404368996933625331722) (lf 1441952) (lf 194620672491619) (lf 3408231)) (node (lf 127005338427527) (lf 6241787981) (lf 7584194605) (lf 1245208))) (node (node (node (lf 42333143965709) (lf 133056342933606) (lf 42333143965709) (lf 42333143965709)) (lf 11216124826914660876304) (lf 120410819158163) (lf 1056881)) (node (lf 954862087519248530) (lf 31339772715033) (lf 14698569883) (lf 3244349)) (node (lf 85837127663781805736280084) (lf 113812943986823) (lf 127558852821158) (lf 3457393)) (node (lf 11879653513) (lf 1695823) (lf 132506789224625) (lf 123155772080156))) (node (node (lf 113811198713999) (lf 32439284441139) (lf 14295916693) (lf 3514795)) (node (lf 963853893275631750) (lf 103916399648939) (lf 123709890977997) (lf 3457357)) (node (lf 53328528744465) (lf 7047159881) (lf 132506789404873) (lf 3506553)) (node (lf 102816082649227) (lf 113813011087502) (lf 16309313715) (lf 1982578))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 1053937981860438154) (lf 44535523123217) (lf 7852679253)) (node (lf 927837190414786698) (lf 63225610002451) (lf 1761367) (lf 3211535)) (node (lf 48929945346069) (lf 12550824091) (lf 123709890863261) (lf 3490127)) (node (lf 10805813393) (lf 15638077641) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 132506252353743) (lf 13872528070710125199416)) (node (lf 114909770817679) (lf 7852204085) (lf 118211594469526) (lf 3227941)) (node (lf 87971199107208) (lf 12685058205) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 30239321546759) (lf 129206375243915) (lf 15906726059) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 128657491050586) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 63227757764691) (lf 7852499005)) (node (lf 7748434236364146507923) (lf 11437260579666835947542) (lf 51133398212635) (lf 3522869)) (node (lf 120407060603019) (lf 1745101) (lf 16242262243) (lf 3342697)) (node (lf 1035927981531652230) (lf 14027432139) (lf 130307833036972) (lf 123155503644696))) (node (node (node (lf 25839664226315) (lf 133057014022256) (lf 25839664226315) (lf 25839664226315)) (lf 11879702673) (lf 1089988771796639890) (lf 3162371)) (node (lf 47832447000599) (lf 11511308765289616048152) (lf 6510321755) (lf 3195205)) (node (lf 103914386137229) (lf 127007486173319) (lf 66528037642343) (lf 3391859)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 53331750395921) (lf 136905641320661)) (node (lf 44531361898509) (lf 133602945179827) (lf 52232641470535) (lf 3490073)) (node (lf 48932092846101) (lf 33539064504349) (lf 995415378645057692) (lf 3408215)) (node (lf 123705863905425) (lf 1663051) (lf 1117024664621465768) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 128656685744206) (lf 92918464454791) (lf 92918464454791)) (lf 25841409253391) (lf 123709085556881) (lf 16712106216)) (node (lf 1812127763) (lf 12148170901) (lf 53332287348761) (lf 3244331)) (node (lf 50029725442067) (lf 4228341807) (lf 123709890896033) (lf 3490145)) (node (lf 56628003266567) (lf 1053962173398221003) (lf 15772246187) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 126458870415456) (lf 13624270987) (lf 13624270987)) (lf 26941189365777) (lf 63227757748243) (lf 1711438234930348092)) (node (lf 46731190542357) (lf 100617260679318) (lf 12765570287405265141786) (lf 3522871)) (node (lf 981870491076804746) (lf 56630687899719) (lf 1612345848116297798) (lf 3457387)) (node (lf 3825606697) (lf 14832771277) (lf 13577380161132188991568) (lf 133051108442136))) (node (node (lf 43433863536651) (lf 132503030833297) (lf 6241820755) (lf 3260675)) (node (lf 118207768879251) (lf 34638576115755) (lf 6241869853) (lf 3342661)) (node (lf 8117414157133615939724) (lf 1035945575462789254) (lf 66527500754985) (lf 3539315)) (node (lf 58827026554891) (lf 114912858300559) (lf 1666395641519816786) (lf 1687630)))) (node (node (node (node (lf 4765048839) (lf 117660227125306) (lf 4765048839) (lf 4765048839)) (lf 90673421238059478307651596) (lf 62127843385361) (lf 136355885498548)) (node (lf 44531361882121) (lf 133602945163411) (lf 12617996333166656798742) (lf 3293467)) (node (lf 84628054252200188107210760) (lf 4094124061) (lf 6376087639) (lf 3359067)) (node (lf 160532187676712) (lf 50033081278475) (lf 1925227) (lf 3408255))) (node (node (node (lf 1812045835) (lf 123159664394326) (lf 1812045835) (lf 1812045835)) (lf 11142112670088899641358) (lf 132506252353681) (lf 1990875)) (node (lf 10134659219) (lf 1098981675319574676) (lf 53332287332377) (lf 3359023)) (node (lf 50031738707987) (lf 1540272) (lf 15101198496) (lf 3309923)) (node (lf 127005875314855) (lf 5436448843) (lf 7315742797) (lf 133050571571216))) (node (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688721) (lf 120410953392339) (lf 778303)) (node (lf 99516339658901) (lf 100617260679318) (lf 14832853195) (lf 3473723)) (node (lf 33537319477275) (lf 12027664488512367419398) (lf 128108608643239) (lf 3375473)) (node (lf 11879653543) (lf 14832738445) (lf 132507057856721) (lf 113260167282716))) (node (node (lf 96216999387275) (lf 16174686353) (lf 7852499029) (lf 3416479)) (node (lf 118209782145171) (lf 11584834534455804051482) (lf 6241820701) (lf 3244363)) (node (lf 18143888220177) (lf 7047028807) (lf 13282196222757367775272) (lf 3424633)) (node (lf 96218878664843) (lf 936862535504150670) (lf 16443662547) (lf 1884262)))) (node (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 114912858316945) (lf 66528306077785)) (node (lf 82209907356971112272592904) (lf 1482805) (lf 118211594469526) (lf 3178785)) (node (lf 88520954929289) (lf 12685107381) (lf 1843297) (lf 3490139)) (node (lf 12081004712) (lf 120410416455883) (lf 1630362445917470762) (lf 3539327))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 8855446076609906933904) (lf 1794235)) (node (lf 14161207443) (lf 34638441930775) (lf 66526963769369) (lf 3506479)) (node (lf 10404369013426299748362) (lf 12617908384) (lf 194621209362531) (lf 3424615)) (node (lf 127005875298439) (lf 7315529805) (lf 13429734148749316948012) (lf 102264782405656))) (node (node (node (lf 86321394720907) (lf 136354877866086) (lf 86321394720907) (lf 86321394720907)) (lf 11879702701) (lf 133605361377491) (lf 1056865)) (node (lf 1237015) (lf 66524279136297) (lf 990912328639266970) (lf 3244351)) (node (lf 85837127663781805736280076) (lf 127008023060679) (lf 1044962122311188646) (lf 3482023)) (node (lf 15637815465) (lf 44535523139599) (lf 132506990739664) (lf 126454307012636))) (node (node (lf 113811198697611) (lf 63225610018867) (lf 16443482325) (lf 3547567)) (node (lf 963870385950048390) (lf 12685107379) (lf 123709890977949) (lf 3359055)) (node (lf 1297054836503805968) (lf 99135754527527676485877768) (lf 132506789404841) (lf 3539321)) (node (lf 129205167055019) (lf 1712209) (lf 16309182643) (lf 2031736))))) (node (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 1053944578930204810) (lf 62128917192783) (lf 7852679221)) (node (lf 927837190414786694) (lf 11289920815357093109778) (lf 52232775721043) (lf 3244303)) (node (lf 31338296188951) (lf 12550758555) (lf 1008927827197329612) (lf 3162451)) (node (lf 123705863938193) (lf 14027399305) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 119860592590926) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349415) (lf 123709085573265) (lf 13872528070710125068344)) (node (lf 114910844690577) (lf 7852236853) (lf 66526426882133) (lf 3309861)) (node (lf 87971199090824) (lf 12684992669) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 56628540153895) (lf 129207314800843) (lf 130307900137643) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 131956025983066) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 63228026200147) (lf 7315628093)) (node (lf 1220629) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3359031)) (node (lf 120409073868947) (lf 14228750536) (lf 1892455) (lf 3359083)) (node (lf 1384489) (lf 14832738507) (lf 131957301805228) (lf 126454038577176))) (node (node (node (lf 25839664226311) (lf 136355548954736) (lf 25839664226311) (lf 25839664226311)) (lf 16174686383) (lf 1089990970819895442) (lf 3187075)) (node (lf 47832446984211) (lf 1531963) (lf 53332555816989) (lf 3227973)) (node (lf 121508719730837) (lf 127008023044231) (lf 62129454243913) (lf 3424627)) (node (lf 58827831877675) (lf 12322848423588720590862) (lf 1990771) (lf 1425454)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 62127843418129) (lf 136905641320629)) (node (lf 44532435656719) (lf 102816485367955) (lf 52232641470487) (lf 3522841)) (node (lf 84626873552489231146975240) (lf 4094124085) (lf 6510338139) (lf 3424599)) (node (lf 15100813465) (lf 50033081294923) (lf 1080992019110232232) (lf 3539325))) (node (node (node (lf 110512261243017) (lf 131955220676686) (lf 110512261243017) (lf 110512261243017)) (lf 11142112670088899674150) (lf 132505178579089) (lf 2040052)) (node (lf 3422773267) (lf 16443154611) (lf 66526426882121) (lf 3309867)) (node (lf 32437539397643) (lf 4228309039) (lf 15101296848) (lf 3514795)) (node (lf 100617059377319) (lf 1053955576194228362) (lf 1062978719843958954) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 128657893703776) (lf 11476885643) (lf 11476885643)) (lf 62125695688749) (lf 63228026183699) (lf 1711438234393477180)) (node (lf 86321931657363) (lf 12282380454) (lf 121510733439179) (lf 3309881)) (node (lf 981886983818403986) (lf 56630687948871) (lf 1612345848116297766) (lf 3539307)) (node (lf 7046832169) (lf 15906513101) (lf 13577380161132188991536) (lf 136349643374616))) (node (node (lf 43433863536647) (lf 11879653521) (lf 5704933397) (lf 3293443)) (node (lf 100615582834823) (lf 34638576050203) (lf 6510321749) (lf 3211591)) (node (lf 8117414155484147122316) (lf 1646665) (lf 66528037642313) (lf 3252619)) (node (lf 58827831861259) (lf 114912858267791) (lf 1666395641519816754) (lf 1753174)))) (node (node (node (node (lf 79187223900077411688054791) (lf 119859250413626) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686315) (lf 62128917192721) (lf 134706416484532)) (node (lf 44533509398541) (lf 837769598330101906) (lf 12617996332616565440534) (lf 3391773)) (node (lf 84628054252200188107194376) (lf 4094074909) (lf 6376087631) (lf 3391835)) (node (lf 1417385) (lf 58829979607051) (lf 59930565173323) (lf 3441023))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 11142112669538808283150) (lf 8265082710607389065360) (lf 1990843)) (node (lf 12013707411) (lf 1499191) (lf 66526426865689) (lf 3408175)) (node (lf 50031738707979) (lf 1540256) (lf 1859683) (lf 3342691)) (node (lf 100617059360903) (lf 6241755211) (lf 7315742765) (lf 136349106503696))) (node (node (node (lf 15944059559947) (lf 128658296356966) (lf 15944059559947) (lf 15944059559947)) (lf 62125695672337) (lf 133605092925651) (lf 210015311609918)) (node (lf 117108525703317) (lf 31339772813337) (lf 14832853147) (lf 3506491)) (node (lf 15944730714125) (lf 118211393167559) (lf 128108608413863) (lf 3408241)) (node (lf 11342766217) (lf 15906480269) (lf 132507057856689) (lf 117658213859356))) (node (node (lf 113809185431691) (lf 8855234388183685070992) (lf 14832804051) (lf 3449251)) (node (lf 118209782145159) (lf 11584834534455803985946) (lf 6241755165) (lf 3293515)) (node (lf 53328528777241) (lf 5973352521) (lf 13282196226605859799080) (lf 3449251)) (node (lf 129204361732267) (lf 114363102478478) (lf 16443662515) (lf 1917034)))) (node (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 123709085573321) (lf 66528306077753)) (node (lf 82209907429036952849072140) (lf 3825639475) (lf 14430126230) (lf 3244321)) (node (lf 720660063086346376) (lf 12685107373) (lf 53332690018385) (lf 3539291)) (node (lf 1368103) (lf 129206509478091) (lf 1630362445917274154) (lf 83572547584016))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 8855446076609772716176) (lf 133056612221114)) (node (lf 12013756563) (lf 34638307680279) (lf 66526426767385) (lf 3522863)) (node (lf 102814874558611) (lf 178126521466952) (lf 194621209395299) (lf 3457383)) (node (lf 819750800968704134) (lf 5436448781) (lf 132507057873101) (lf 113259898847256))) (node (node (node (lf 95118293049483) (lf 131957099724906) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849709) (lf 120410953375891) (lf 8658034801)) (node (lf 47830433718291) (lf 66524279136281) (lf 1810525) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 118210990497927) (lf 127558852591782) (lf 3506545)) (node (lf 1044931881915957384) (lf 44535523106831) (lf 132506990739632) (lf 128653330300956))) (node (node (lf 113811198697607) (lf 63225878454323) (lf 14832803989) (lf 3383707)) (node (lf 1253401) (lf 12685107371) (lf 121510733455517) (lf 3408207)) (node (lf 88521223381137) (lf 14027399367) (lf 136904835915977) (lf 3187075)) (node (lf 129204361715851) (lf 53331750412365) (lf 1099011914909499570) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffa435c45d0935 0xfda3ffc7ad04aa 0x2a436c3fb06fe 0x1e4c39c486f81e2) (w 0x21ce2b287f490e3 0x21d639e87770d71 0x21de426856510a9 0x1f2a43cc4bd0f8d)) (q (w 0x21ee4338851097a 0xfda43ec04b0101 0x1eea43fc07b083a 0x220e3fe8881897a) (w 0x21e642e88791099 0x1d62442c7770ee9 0x174c443c7750eee 0x1ad63c986b49113))) (q (q (w 0x222e3ba87770e51 0x2a446c5650c45 0x1e4432b488f8036 0x1e4c3b848918cfe) (w 0x22563c987909127 0x14a444bc6570e4a 0x226e43887709133 0x22762b2888d0a9a)) (q (w 0x1eba368c7930da1 0x1e8a3d7c859082e 0x22863fc889f882e 0x65437587230d4d) (w 0x19e439f48a3867e 0x1dc2452c5530e7f 0x229e32b8895912a 0x1dc431248a9911a)))) (q (q (q (w 0x224e44986c69157 0x164a456c3850b25 0x6c1fc48af83b2 0x22ce3c987549163) (w 0x108c1a347918f22 0xe841a348b5883a 0x1a263978688916f 0x223245cc1ab045d)) (q (w 0x1ad43aa48899112 0x195a45ec22f1177 0xd241fc48bf8f36 0x105c0bd85289183) (w 0x231607884a29187 0x231e3f9850f0fe1 0x1fac464c1eb0465 0x1dfc36148cb8fce))) (q (q (w 0xe042ab85908d87 0x106c1d083f2919b 0x182c187864a919f 0xf3c2ef48d18cb2) (w 0x15c42e748d38bc6 0x22cc39c425384a6 0x15942a885cd0e73 0x173a46ac6590b66)) (q (w 0x106c1a348d7910e 0x14c246cc37f06d6 0x6e42ad48db831e 0x1e143c3872691bb) (w 0x14d2470c52711bf 0x19fc3c148e3884a 0x239e397872c91cb 0xcea381c75d0e05))))) (q (q (q (q (w 0x10c429a48e984e2 0x1c16397870491d7 0x1fc2365c6770d95 0xcac3f548ed8a2a) (w 0x23c60a2800a91df 0x23ce09f81430015 0x1c9438ac7930e29 0x23de33d86d691eb)) (q (w 0x1c72369c7870da5 0x1c543c148f791ee 0xcec10e832891f3 0x107c1a348fb866e) (w 0x23fe1b083f291fb 0x195a47ec4fb11f9 0x7ac3fb47978f2e 0x240e33c86ba9203))) (q (q (w 0x53e0a88009029d 0x1fba0a8c419068d 0x1b1a482c7ed0a32 0x1ddc38746c78f26) (w 0x1c2e3c9870a8e1f 0x1d743cc49078ee2 0x8d435dc6570d76 0x1afe33e86be9213)) (q (w 0xce2485c1f50489 0x12ac3fe490d84ba 0x24463858724921f 0x672489c7870f09) (w 0x1cb4293491583b2 0x9840ce467b8cf6 0x246612e819c922f 0x1fa248dc6e3067d)))) (q (q (q (w 0x247e3f3891d865e 0x19ce0ca86730d51 0x2462354c5110fe5 0x183c48a491984c2) (w 0x127a48ac62f0c62 0x7f4121492188be 0x249613383349247 0xb2417a86d30d91)) (q (w 0x24a61d4800a924f 0x1bf2495c8e50df9 0xf9c39286fd8f26 0x1c5e3c38716925b) (w 0xd841fc492f8e1a 0x19dc39e85509263 0x197432c88549267 0x1fec22487f0926b))) (q (q (w 0x154439f8710926f 0x7740ce4939892a 0x18bc31882b31277 0x9ac19c493d843a) (w 0xcdc49e833a927f 0x36a4a0c18f127b 0x250e158847f02ce 0xfe41f9804d0101)) (q (w 0x251e15582ce928b 0x1524a1c0b51285 0x25261e384fb029e 0x252e3f3832d0fd5) (w 0x24624a6c7770e01 0x1fba4a7c1b9128e 0x6e42af48ed91da 0x254e0dc824892a3)))))) (q (q (q (q (q (w 0xfe41fb836d00a6 0x18dc49b495580fa 0x86c12149378c7a 0x255e212825f0bc2) (w 0x1fe44acc5650aa1 0x1ce42e9495b8fea 0x1fd43fc856512b6 0x1aa635487ee92b7)) (q (w 0x1fec4aec5390fed 0x258629c884e92bf 0x1ff206dc2ad01b5 0xe142c8495b92b6) (w 0xa6a4b1c5e10bbe 0x91a4b2c2af0bee 0x1e6a4b3c1af04c2 0xf1421f479b8e5e))) (q (q (w 0x19e633c875a92d3 0x1d6e3ed84ed1081 0x10fa4b5c3cf0b8d 0x1d1a4b6c343068a) (w 0xd941fc496f8f26 0xc540f582f692e3 0x1d9e3bb876692e7 0x173c3a3c8b30e8d)) (q (w 0x1e4e3c987629167 0x178c2ef83cf0b89 0x25de2c885e292eb 0x258c2e28341079e) (w 0x1e403b800a92f3 0x25f64b7878292f7 0x1e4c3aa497f8b36 0x239647287629303)))) (q (q (q (w 0xa0c18a85ef0c9a 0x1dc431449838ca2 0x17443a3859e930b 0x193433b87888e8f) (w 0x244c3b946778eea 0x261e31286490eeb 0x1a844c4c77f0cc9 0x7b44c5c1950006)) (q (w 0x12f431341ed83ca 0x263e30187fc931b 0xb124c8c7870ec9 0x1dc436486270916) (w 0x1d8c3b2867f0cea 0x189a245c6550ca2 0x123c24382c51126 0x1954328848b0be2))) (q (q (w 0x123e12585e08917 0x1cea33ac1eb046d 0x166a33fc7650f0e 0x199400146c9871a) (w 0xdfc1b646658cce 0x14ae25e852a8ccf 0xfe23b1c9130ead 0x180c2f847658046)) (q (w 0xfec33383f69327 0x91c10b82068ccf 0xcd24cbc249132b 0x66413889998652) (w 0x7ac400499b832e 0x9243f348019046 0x267e2d987f8933b 0x2a4d0c421068d))))) (q (q (q (q (w 0x19f436c49a38172 0x13cc18a864c8cfb 0xb7c4c646d98ca2 0x26960d58552931b) (w 0x19224d3c6d10f05 0x16c432549a989e6 0x26b61d383fa9357 0x174a245c6030915)) (q (w 0x19444d7c41704aa 0x1fcc28987ec9363 0x26d646383a71367 0x1fe24dbc4170ba5) (w 0x1d743a649b984ce 0x9124ddc6d50e9b 0x9124dec219043a 0xa0c17a49bf83aa))) (q (q (w 0x270e0f5859e9383 0x16723a4c7870e91 0x11924ddc2f71376 0x10841fc49c588f2) (w 0x272633e82f2938f 0x1c1a45dc8bb0465 0x1bca383c6e30efe 0x13e447e46f38efe)) (q (w 0x272e298853511fb 0x77a4e6c4250a5d 0x193a4e7c3830702 0xd5c25149d18b66) (w 0x14bc1f584a293a7 0x274c24f834708ee 0x275e2d985d093ab 0xfea4ecc7770e79)))) (q (q (q (w 0x13ec1a349db86c2 0x277e27c852e93bb 0x16424f0c35707e5 0x278e2ee85e103ba) (w 0x123a4f2c3630949 0x11dc1a349e78b62 0x277627c89dc93d3 0x26ea4f5c4b10c4d)) (q (w 0x1b1c3aa49bb8caa 0x27b6300862a8d8f 0x1ce42a849ef8ac6 0x18c24f8c6510ba6) (w 0x25fc32749f383ba 0x1d342cf497f8ca2 0x54620f815093eb 0x1b8a4fbc42507e5))) (q (q (w 0x262619f80031312 0x334064802b004e 0xae0ba8113022a 0xd1a089c2ab066d) (w 0xe141a341158862 0x27ee0f589ba93f3 0x27f629a83cd0a61 0x142a4e7c9cf06d9)) (q (w 0x14a2284c509068a 0x1cbc3af450b882e 0x28061d383f293ff 0x280e07a80f70015) (w 0x2464502c28b05a1 0x28260dc82ce940f 0x282e0c8842d0a65 0x225632b88950c4d))))))) (q (q (q (q (q (q (w 0x225c2924a0d8c06 0x283e38b8794912f 0x1394508c657098e 0x2622509c50f0cba) (w 0x157a1c7c38f072a 0x6721cac38506fe 0x61c21c4a158446 0xd141a1852f0a62)) (q (w 0x28661e985c4942f 0x177a50dc4990905 0x16cc2cd4a1d84e2 0x28862bc85e2943f) (w 0x288e24a89110a51 0x2622512c181066d 0x178a221c44b0886 0x452513c24b0ac6))) (q (q (w 0x88450c41158856 0x119a514c5e30bba 0x1292515c6390c66 0x13942654a2d86c2) (w 0x26fe4df8248945f 0x28c6028804907ed 0xe6c33886df0df1 0x27fc3964a338006)) (q (w 0x100e20185288e5b 0x7024ffc26f0675 0x63c07d4a3583aa 0x195c3cd8712946f) (w 0x28e63ca86568f37 0x225a51dc4f3112d 0xc845124a3d89ca 0x1e143c38794947f)))) (q (q (q (w 0x1e5632487858cae 0x192a376c6ed067d 0x1ce42a64a418f06 0x1cbc38947398b9a) (w 0x290e33e879c8e27 0x2a17cc65705f2 0x1b843664a458756 0x195c162879d0d9b)) (q (w 0x126c011849e948f 0xd241fe83f29493 0xfdc00f83f29497 0xd8c00d83fa949b) (w 0xc5417a49e593ca 0x29462128a4c949f 0x126a529c18f066d 0xdb252aca4906d6))) (q (q (w 0x70252bc3f3149a 0x296616782d10042 0x14ba52dc8f50a4d 0x195a52ec3d3079e) (w 0x1dfc37147918f22 0x1532371c33f0e66 0x1c3c2494a5f8aca 0x2f41684a618e52)) (q (w 0x1b9e373833e94c7 0x1734532c7630c91 0x156c012836894cf 0xd942b04a698ab2) (w 0x29ae0b9852886cb 0x22be2ac88af0ac1 0x18aa536c5630b99 0x1c942934a6f8af2))))) (q (q (q (q (w 0xe7e1cf8a5694e3 0x148a539c1d90b1d 0xcfa53ac4951222 0x222c31146eb8dd6) (w 0x1c1e383833e9117 0x1c72496c92d0a51 0x290c32b471d8e5e 0x29de2b1854c9487)) (q (w 0x1cf2521ca4305e9 0x9ac0ce473d929a 0x195c50784c8929b 0x29e61a783e2941f) (w 0x126a53dc0bb0015 0x15e42ee4a7d86c2 0x2a060cf854e94ff 0x223205bc0b701b5))) (q (q (w 0x19844c640db8cbe 0x26362878a2e911b 0x94a461c6631185 0x197c44e42538cbe) (w 0x142e331850a913b 0x232a50bc503142d 0x14144a448cb9296 0x249e19589269293)) (q (w 0x28f2511c5111445 0x144453a4a2f8a1e 0x19be3378002947b 0xa338c6710005) (w 0x19ac00146698cd2 0xe33680028cd7 0x5a336c683002d 0x1a840ca40178d02)))) (q (q (q (w 0x1a0e35181948d03 0x652350c6a50329 0x1aac0e941958d4e 0x856359821483a7) (w 0xcc2154c6c50551 0x1b9419f43318dba 0xcfe374833e8d47 0xf0a1bec6f106f9)) (q (w 0x1c8428d43c38df6 0x1a963ce86568a37 0x1a5a32bc7990cad 0x1ddc33646978f0e) (w 0xdf63bb837c8cdb 0xf0a0e9c75d03a5 0x1cbc34643c38eba 0x1a6639786988d1b))) (q (q (w 0x1a3a345c6e10d15 0x1b8434d468f8dc2 0x85637082148d37 0x1cca154c6e10551) (w 0x1e0433446a78efe 0x1a0e3c086828cd3 0x19aa351c7810d45 0x1dbc350466b8ede)) (q (w 0x1aae3b786e68d43 0xcfa001c7530005 0x1c8c34a433f8ea6 0x1ace39186f68d2b) (w 0x1baa337c7230cdd 0x1b7c35846c58e46 0x19c636f86708d63 0x25ca36ec1d91199)))))) (q (q (q (q (q (w 0xf544a446df865a 0x1b86002895487ab 0x1b12372c65d145d 0x14ba253c4af094e) (w 0xd241f944af878e 0x1ba6012800a8dcf 0x1bfa375c39314f1 0x65c4bb46f18e2e)) (q (w 0x278c37bc5c50442 0x1c860998a4e8df7 0x1782391c21d0339 0xddc451472f87a6) (w 0x15ac2b688a28e67 0x1d763c885d08ea7 0x124a3b7c2710339 0x1dba3bbc627120e))) (q (q (w 0xe7452b476f84d6 0x1e0636682c48eff 0xfcc3c3c04d0761 0x8842e2479987f2) (w 0x132a3cec5dd0bc6 0x4cc32788cd91f2 0x29ba483c31509da 0xc9c19c49498c1a)) (q (w 0x25ce38b8a3892ab 0x192a4bbc6710e6d 0x67c2af4a2f8ec6 0x15e45144a4f8ac6) (w 0x1d762d9875c94eb 0xb3a53cc0f3093d 0xd9c2524a8383aa 0x125c15f85f0950b)))) (q (q (q (w 0x92c1858338950f 0x1d8e3b185cc9513 0xf9a545c7670e01 0xe3a034c06906a2) (w 0x244c39d438f889e 0x23e647c84c8951b 0x19323bbc0e50eed 0x23e618a813311f2)) (q (w 0x1922547c2df0c49 0x244c26385ed0b2e 0x2a4638183e88b2f 0x193439085eb0991) (w 0x2a562b888a29527 0x2a54bc0e50925 0xb7c3bb4a99803a 0x19de33b86268eef))) (q (q (w 0x84c2de86c50ea1 0x16f64bb853a8427 0x23e21dcc3b91465 0xc940ce475189da) (w 0x16ec2dc88a291f3 0xcdc10e827692ef 0x16dc4514a338676 0x9ac18f83389537)) (q (w 0x2a7e3c885cc953b 0x127a550c5b30b99 0x18043174aa38882 0x13b40998a92954b) (w 0x298e0618a629527 0x1772252c3490949 0x1c1c2294aa78ac6 0x28461c98a108e0f))))) (q (q (q (q (w 0x2aa62b1819f0ab5 0x672555c5370be5 0x1922136c27304da 0x16cc32442739226) (w 0xd24220849a955b 0x119a558c4c7155f 0x2ace251849b017a 0x17ba55ac2750671)) (q (w 0x1c242294ab78a76 0x17841c285de88a7 0x2aee146819c9573 0x17bc2f680b308a1) (w 0x114607b8a848167 0x9ac542c8f9066d 0x2afe19d8abd84e2 0xede1e083b70b35))) (q (q (w 0x14923a2c6730e89 0x2b0e3268ac191be 0x48a556c6031559 0xe042ad4ac5816e) (w 0x29842924ac78ac2 0x2a9e553854c94c3 0xa62564c3670945 0xd7c1a34acb8556)) (q (w 0x2b3e1a78490959b 0xcdc0928943024d 0xd0c1bf8ab29287 0xd0c1ae8ab295a3) (w 0xd042bd879c95a7 0x2a8e06e8aa28af7 0x149a56ac293059d 0x13fc1a34ad789e6)))) (q (q (q (w 0x9d419d45018a02 0x2b6e379891a95b3 0x101c56ec67b117d 0x237e46f864e95bf) (w 0x2b8627983150a4e 0x156c2ac8025037d 0x2b96027820095c7 0x185a573c0f71591)) (q (w 0x15e43184ae9855e 0x2bb62c2863095d7 0x18c2577c6170c5d 0x1d9c2f64af1870a) (w 0x27bc2e64af38f2e 0x244c39586790c92 0xacc30b4af58e4e 0x2be61e284ae95ef))) (q (q (w 0x2bee2c781990c2d 0x19ee3c683fd0cf5 0xe3a01ac0351311 0xa240ce438f888e) (w 0xb4c16881b51313 0x2bfe1fe85e295fb 0x1e6e3cd8449159d 0x18ba567c3fd0bc1)) (q (w 0x1cb42934b018c1e 0x1b8e371853c9607 0x2a82582c32711f1 0x15a44bb4aa1880e) (w 0x2c2618f8334960f 0x14fe29f86a70d01 0x2a4a373c38d0dcd 0x1b9c2634a93862a)))))))) (q (q (q (q (q (q (q (w 0x1b9e38587150922 0x672585c3610ab1 0x18ba586c21d0566 0x2c460ce8b0f8c26) (w 0x22c61b188b10945 0xd1a589c07707f5 0x1bcc1cd4b1588f2 0x15e40e04b179236)) (q (w 0x12b454b4b198b0e 0x105c0bc8526952f 0x2c7639685d09637 0x2c7e303827d0bdd) (w 0x2c861a183571565 0xd52591c6030c99 0x153c35180150dde 0x15b40d3854e802b))) (q (q (w 0x15b615c862486ab 0x1532351c4490dcd 0x92c2e746e78692 0x1bbe31683350ac6) (w 0x132a592c185066d 0xfca593c8bf0e3a 0x3d424f4b298702 0x1772596c4611657)) (q (w 0x106c4d04b2f8792 0x2cc621089e09343 0xfe21cfc341073d 0x1e1e1b088ff0f0e) (w 0x2cce1a083570f31 0xfda37bc3c90ded 0x2cbc3ce4b358102 0x1bde37b89e2965f)))) (q (q (q (w 0x27a250ec57d1439 0x1cb42944b37878e 0x12ac2944b398b9a 0x2cf62b1879c9677) (w 0xfdc1a4839d0a9a 0xde42a64b3f87f2 0xd960de83649683 0xd8425180bd14f9)) (q (w 0x222e44585289687 0x6fa3b5c7130ed5 0x19e42e64b4583aa 0x2d2639685d2968f) (w 0x6725a5c4170a16 0x11242494b4d864e 0x2d462248490969f 0x2d4e1ab84610935))) (q (q (w 0x1dde30184490eed 0xa1a5aac279059d 0x19f417b42878d86 0x2d5e23e8af68d87) (w 0xcd25acc62f066e 0x237c2924b5b8496 0x6725aec4f311bf 0x2c742854b5f863a)) (q (w 0x13cc5614b61882e 0x13cc0bc8ac296c7 0x2d9618c88a29587 0x25da444c5651111) (w 0x1825b3c60b0c12 0xa7c55b40618796 0x16cc48d89770d4e 0x192c27784f10ade))))) (q (q (q (q (w 0x1934313862301b6 0x1c943c986530c06 0x1ca444287271226 0x15c417186288797) (w 0x4cc26446a78ca6 0x8405e800a956f 0x2dae25e86e496d3 0x128a5b6c3150c9d)) (q (w 0x15c44bb4b6f86c6 0x140c1a34b718ade 0x2dce29785058a0a 0x2d1600e823d1689) (w 0x9122ecc5d90489 0x1f41fd4b7584be 0x26fc0e1824896ef 0x2dee0b9833896f3))) (q (q (w 0x17825bec1b10ab5 0x16c45674b7f8b4a 0x2e061e283b0959f 0x24be266892f0921) (w 0xcda5c1c4270a65 0x226c2a84b85864a 0x7640e1489b8c52 0x6c60d88242970f)) (q (w 0x1b7a5afc31f16bd 0x67c1244b898266 0x2e360bc87d09717 0x1ff25c7c2d50fd1) (w 0x2e4e2b28b918c62 0x1fd44af87390ac6 0x16cc24d8a7d0692 0x115431c86350fee)))) (q (q (q (w 0x108c21483470ff2 0x1aa432883fd083a 0x1372211c8c71366 0x11f403b89a39346) (w 0x26cc463862f07ee 0x2e56354849f1492 0x1ce25cbc47d0c5d 0x14e44c7889d0a3e)) (q (w 0x147e3fe85650ca2 0x147c5ccc6350ff5 0x18e43fb4b9b8b66 0x1fcc4638b9b173b) (w 0x108c4d988ff0fea 0x2e541a487f90d52 0xd1c21186a90936 0x2e6e18a87d0972b))) (q (q (w 0x7ac00589bb0282 0x28c43f5895f0b66 0x18d43fb8129149a 0x231c31c84dd0c7a) (w 0x1aa44d988ff0fea 0x27444be859c9377 0x257c18a85b303d6 0x18e431a87eb0fee)) (q (w 0x25f646386510c7a 0x27424fdc31513f5 0x2e7e18a86df134e 0x137c280897d0fa1) (w 0x2e5443f87e71376 0x1fe447f87f5118e 0x278435489b30846 0x21fe21189b30d52)))))) (q (q (q (q (q (w 0x108c4d9807707ed 0xd8c03c83f49377 0x8cc4f3859c93c3 0x1d0c39d86bf0e92) (w 0x257c2b181eb0a9a 0x18e451487eb0fee 0x195431a84dd0c7a 0x18c1a488ff0fea)) (q (w 0x1aa44d983f307ee 0x1cfc55349e7918e 0x1b7c4fd86d50b62 0x18e431a87f712be) (w 0x5043f587d1118e 0x1f9c4f38129028e 0xfcc1fb834900f6 0x1fd4463845f10fe))) (q (q (w 0x1aa421189b311fe 0x5044dd800a8283 0x108c4d986a913c2 0xd8c03c83f88283) (w 0x7840f5899c80f3 0x1d2407a85a1170e 0x2cfc3f5873b093e 0x18d44af863d0f3a)) (q (w 0xe341fc83610fea 0x117c4da87f7073a 0xea421180790016 0x1aa446389b30282) (w 0x21fc1f8849a90ff 0x108c03c800b08be 0x231c0a083a90d52 0x67c11a487f9366)))) (q (q (q (w 0x278650186a89377 0x1f9c31e899516f1 0x154c3f4819f0356 0x1d2c24f89d913c2) (w 0x117c31a895f143e 0xd8c1f887f50016 0xe34354834906c2 0x1fe44d988c70752)) (q (w 0x5044da87f710fe 0x265622f849a90ff 0x2a4f3c9d90a9d 0x108c354899500f2) (w 0x5044d988c70752 0x2d0c005407990fe 0x1aa44f289a28283 0x1aa2211c8c71366))) (q (q (w 0x99c2f0487f8936 0x268e317898e932b 0x1fac4c189e58c02 0x1f443fd895f0c7a) (w 0x1fa426f85010c6a 0x231c24f89e10846 0x1aa44d9887f06ae 0x244c4f286d88847)) (q (w 0x14ac3dd49e58e76 0x28a407988e707fa 0x1b643fc87e90f1a 0x1ff44c785651306) (w 0x27942a685630c62 0x5e426f83490ca2 0x26cc1ab85010fa2 0x1e8c3f988c70d52))))) (q (q (q (q (w 0x127c4af87fb00f2 0x21fc31a863d0fd6 0x286a295c8c70d52 0x1b6406389838c02) (w 0x236434c878302b6 0x1b7c3fc86d70da2 0x67c12487e712fa 0xd242a389e50aa6)) (q (w 0x1fec4d986a906c6 0x18f43f583150c6a 0x1e43d18179118e 0x1f4424f87f309e6) (w 0x28c4027804912be 0x137431a8129028a 0x26cc35484230a56 0x108e43f87f7118e))) (q (q (w 0x244c05a89830db1 0x1fe459f873b093e 0x13cc18a897f0b66 0xd1c1f883eb071a) (w 0x17ba05ac357073a 0x278430087e90506 0x1cec24f84831322 0xd1c1d486a9167e)) (q (w 0x120e46389b3073a 0x18c2295c2470fcd 0x1ce428f86d18ac6 0x120c3fc84170b66) (w 0x257c05a87d101a6 0x18d426a87eb0ff6 0xfc41a3800b0c7a 0x108c1ce83a907d6)))) (q (q (q (w 0x21fc1a4836306ae 0x231c4d986a90ca2 0x1fdc03c87a30fe6 0x18c457d862e816b) (w 0xfc64c085cc81a7 0x1ff44c785650bda 0x1fc00544238ca2 0x147e3f3848380fa)) (q (w 0x108c22a854701a5 0x1e8c20b87f70b66 0x257c3fc87f300f2 0x1aa4463845d0ff6) (w 0xfca36cc0b50882 0x108c36c835715e2 0x26cc3fc84170b66 0x1fdc03c87a30fe6))) (q (q (w 0x11744af87fb0882 0x2d446384d90d52 0x1b6621083f28847 0x27644658a270a99) (w 0x1d2e3a7874b0d7e 0x7ac3a585b10b39 0x1f402187e707b2 0x29341a480630016)) (q (w 0xd1c20d83f307ee 0x13643f584231662 0x1fdc4d9863d09a2 0x11744af845508be) (w 0x2d635488c7016a 0x2d2211c67f0bd9 0xa6205ac8c70c72 0x1a8437a467f855e))))))) (q (q (q (q (q (q (w 0x126c5b484a28e97 0xd842a285610e9f 0x26d435480b50fea 0x18d44d988c70752) (w 0xd843a7487f918e 0x2d43fa89b30d52 0x158431c854491b3 0x26cc1b088d912fb)) (q (w 0x231c05a87f50c6a 0x18d44be48d98d52 0x1fd43548361118e 0x1fe24bfc9b3016a) (w 0xd1c3aa88cf1362 0x8dc2b183850d6a 0x1fdc2a281eb0ab2 0x195431e86390fd6))) (q (q (w 0x18c47f80790f46 0x1f9c46387f30c6a 0x21fc1fd88d900fa 0x2d43fa86a906c2) (w 0x1e64bf819f1366 0x1fd403c845514f9 0x231c4d986a9016a 0x153c113859c80f3)) (q (w 0x19e439f874d0b9e 0x7ac45d40b58ca2 0x2d43c546a993ae 0x21fe5c083f8816b) (w 0x65245dc5b70c95 0xebc26e48c784ae 0x25fe0db899691b3 0x2de24c1c1b905a5)))) (q (q (q (w 0xfe41fb836100a6 0x15840ec81be9363 0xd842b049b38ab2 0x27861b089b2936b) (w 0x7040cc829b05a1 0x14e42f649e585a6 0x286e12a87a493f7 0x34a513c2830be1)) (q (w 0x28bc2e74a3186ae 0x18c431785630c02 0x10fe1e6843e945f 0x8ba553c9910be1) (w 0xa0c1614afb8d7e 0xa601481d29703 0x16820e9c26b1611 0xe042514b95871a))) (q (q (w 0x16843a4873a9743 0x2a942f845538aa6 0x741694ba38ece 0x7c2b04ba593ca) (w 0xa0c2454ba7803a 0xbcc0cf8b548917 0x2ea635f867d045e 0x21323bac7750c95)) (q (w 0xd6c4e34bab8356 0x1e741c083f886b7 0x15e42ad49c78842 0x9ec18782f2975b) (w 0x140c0a8432b8656 0x16a41d84baf8a6a 0x2ece1c0836c9763 0x5425dac5b30c95))))) (q (q (q (q (w 0x17fc31f4bb7972e 0x15c02c898a9773 0x4b4064815a9777 0x2efe29c85ee977b) (w 0x1e8a5e0c5850bb9 0x2f163f68bc380d6 0x174a5e3c4070fe5 0x101c59c4bc98816)) (q (w 0x2eac4044b398cc6 0x2eae27287f09013 0xf925e5c4f30a49 0x24cc3804bcd880e) (w 0x27264e486a49267 0x132a5e7c1ff0491 0x195432984e714b6 0x7c433786ae94b7))) (q (q (w 0x90c10c82068d5f 0x23be47787e897a3 0x195426586f107c9 0x90c0248a9897a7) (w 0x2d7c19c4a99848a 0x296e1c98a5a97ab 0x2f5e18486370531 0x134c5ecc47708cd)) (q (w 0xe4c46689d097b7 0x1892466c6550ca6 0xb523bac6530eea 0x1dd25eec1b701de) (w 0x90a3bac5b30aca 0x180c3a84bdf85fe 0x2b1c1b447518892 0x2f86438854e86d3)))) (q (q (q (w 0x20ba5f1c4a308c5 0x174a5f2c409082e 0x12f43dc4be79606 0x12f43e14be98fca) (w 0x2e842c84beb9096 0x2fb608a85e29743 0x195432984091259 0x231e36288c6925b)) (q (w 0x2fbe33987370a79 0x296a5f8c39307c5 0x2a4438d4a5b880e 0xb560db82d48e37) (w 0x1f62548c459068d 0x21823ecc4e509e6 0x180c3da4bf38c06 0x212630188488f6b))) (q (q (w 0x2fd629889fd0a19 0x1dda5fbc63b0409 0x1dde25886550ca6 0x2fe618480bb17ad) (w 0x132a405c5391015 0x298238dc6550e36 0xcda530c6550ca6 0x2ff60ce8bfb863a)) (q (w 0x67418e828f0611 0x2ffe11d825d04c2 0x194c1c9840b0e8d 0x2fd41a184388e8f) (w 0xd0c2864c018a6a 0x1f643ad4c038682 0x1f6631d87f68eb7 0x14c2602c5b30fed)))))) (q (q (q (q (q (w 0x105c3f94c0789be 0x1fcc27987d09813 0x127c52480f89817 0x9741308bfc981b) (w 0x304619d891f181f 0x304e32d89d70fb1 0xd1a60ac24b0675 0x91a216c42d0866)) (q (w 0x67260bc01b0042 0x97c0ce4c198436 0x18cc2a14c1b84c6 0x29cc3184c1d8b5e) (w 0x307e31786170686 0x73415183bb0e65 0x192c32485cd0422 0x10f2399c65b0b9e))) (q (q (w 0x10da21dc43b0682 0x8e4167443d868a 0x308e20385269843 0x1744611824b16f5) (w 0x1e2c3c6867911ce 0x15942e74b7b880e 0x309e0c88534984b 0x15ee1a181150af5)) (q (w 0xf92614c5790bbd 0x145c1c988bf0e0a 0x30b608a852e9857 0x1f9a617c49b0fdd) (w 0x249448f4c31924a 0xe4c3f84c338512 0x30de4af87f4986b 0xe4c2654c398c6e)))) (q (q (q (w 0x16c4185864e9877 0x1f403f8a7a987b 0x30fe12382cf05a6 0xb9c3c288ef0372) (w 0x2e243f383930fda 0x14ba620c78f0cfa 0x18340a88a571806 0x3ac2ff80f50326)) (q (w 0x1ec0058295018a 0x26f448a40c580fa 0x2adc0638441018a 0x1e0c34d871502b6) (w 0x13040a781330f1e 0x6dc0b9815305ce 0xa56552864c818b 0xe4c3f68c3f018a))) (q (q (w 0x18fc2768315071a 0x194c2ca85410982 0xcd4173894b0caa 0x1e0c14a40c58676) (w 0x195406284cb0e2a 0x13b409983150ca6 0xa563c2864c818b 0x1f6248ac47902a1)) (q (w 0x2a1c4484c438b66 0x19243c1870b0f26 0x311608a80d2950f 0x3114309863b1331) (w 0xe142c781dd032e 0x299c2d987f702a6 0x196c30083fd09da 0x1aba623c7f90ac6))))) (q (q (q (q (w 0xa84175831903da 0x192c1a98041089a 0x166c2ce85ed0bde 0x25bc3c989130fde) (w 0xd243aa87570936 0x257c2d987390b9a 0x311c3f886390fee 0x11e42b1860107fa)) (q (w 0x196c1c2858f038e 0x18343fd84250ff2 0x1f42150c7f502a2 0x2edc29882a10312) (w 0xbae2d987388543 0x18346238a170fa1 0x1cf42a64a178542 0x145c3fb895f0dd6))) (q (q (w 0x108c2a6473d869e 0x16bc0fb87e68847 0x161c2ea8bc5033a 0xa843098a17086a) (w 0xf8c1f3838d188a 0x1fb428b838507fa 0x2e3a50bc5430542 0x125c13c80dd0582)) (q (w 0x2e3e0cf84490be2 0x119c559800706d5 0x311e52a8479188b 0x1c3c4ec8b8f0aa1) (w 0x2e3e37f87011322 0xd3c5c78a170e79 0xff43fd8c470fde 0xe142b184c10c02)))) (q (q (q (w 0xa843f685170fea 0x196c2d98a9e8543 0x285e0f5859c8e7b 0x14ba54fc63d0fd5) (w 0xfda5c7c4df07fa 0x1ec1fb4c47874e 0x2e462558b909893 0x16cc625cb9d0fe1)) (q (w 0x193432584e5189b 0x1d6c2934c4f8cba 0x1fdc0b981810c72 0x17342e985b3182a) (w 0x1e2c3c6867911ce 0xc2c2b18417189e 0x1fcc32e80790c02 0x13cc470864c989f))) (q (q (w 0x1f441fe817311c3 0x87419385e10676 0x1fe42c3819d0446 0x1e43f9865d189e) (w 0x313e15986010616 0x27e2628c47d11b6 0x313c0c7853513fa 0x9a449d49f998a2)) (q (w 0x1e8c0c5833b1277 0x22424fcc2b313f2 0xbfc1678243123e 0x67419481d905fa) (w 0x29f42c74c4f8566 0x163a628c34308f2 0x17d424d8a7d06ae 0x308c3f68c510c2e))))))))) (q (q (q (q (q (q (q (q (w 0x65c11185e10ff2 0xff425687ef189e 0x1e3447385270a4a 0x1974279864d0f06) (w 0x61403c87f30fa2 0x24ec19d81730322 0x1eec15986010616 0x309c3d1493b93f2)) (q (w 0x1fb4550840b0fe6 0x163c1a083810f32 0x16cc32d85cd07fa 0x27e62b187f90fee) (w 0x18dc3f58c41120d 0x18cc3fb86350fe2 0x309c19387d0984f 0x1fdc2d9865b043a))) (q (q (w 0x29f43f64c278c66 0x27e461388ed0a2e 0x16cc325878b0cf2 0x65c18587f90cb6) (w 0x18cc3fb86350fe2 0x193449586ea93f3 0x295432e84e50fde 0x268403c87f30fda)) (q (w 0x17843fa83fd022a 0x1fdc4fc8ab90af2 0x18cc30685f50fe2 0x88c300830b0c6a) (w 0xf1c3cc492b843a 0x195a4fcca5706da 0x2c9a452c539114a 0x1ef252bc32d0266)))) (q (q (q (w 0x23ba55cc8230962 0x88c4b14b2785ce 0x6740cf8946984f 0x99c10e894f12b6) (w 0xd2419b833b0496 0x1ff425887ef0936 0xd1c23e84770c5e 0x27f459386530f76)) (q (w 0x310629a83fd0a62 0x30ba627c4d10935 0x1ff460184b109a2 0x67419b8631064a) (w 0xdfc3dd833b04ba 0x14d42988c41070a 0xcdc586833a985f 0x12c43e24b0d8c5e))) (q (q (w 0x12b442a4c418956 0x1f023e7cc410f9e 0x1fca628c835097a 0x30bc58687fd1102) (w 0x30be130833a9103 0x30c14d48819102 0x29ca2fcc2af0bf2 0x29ce2978c2d070a)) (q (w 0xe142c785db0489 0xd0c1a2843898a7 0x1f3c628883e98ab 0x53c0b0833498af) (w 0x174c2728b0282c3 0x105c3fe86310ac6 0x1fe40c487f3097a 0x195432987bb029e))))) (q (q (q (q (w 0x584133824b02e6 0x1e8a0a7c2e71102 0x5840a78b0384ca 0xb3a0a7c88105ce) (w 0x17e41684161855e 0x53c3f84c59893e 0x64c1328244829f 0x2c0a2804f0092)) (q (w 0x18bc62c80f701ea 0x12f425687fd0fde 0x259262dc7bb0fe6 0x52a62ec2d1017e) (w 0x317405c80fb000a 0x1fbc25887fd0c5e 0xe041a34c5d8f76 0x277c26984fb0936))) (q (q (w 0x98412044d38a5e 0x134c4a98c53035e 0x3d4005804f0092 0x18bc3188c5901ee) (w 0xd241fe873889a7 0x1fdc24d852f0b66 0x18e426d84d712be 0x99c3fc85650c6a)) (q (w 0x21c44af854e89af 0x17341a4875510d6 0x15943fb85b311aa 0x1fd426b824489b7) (w 0x1ff4027804912a6 0x3d4060849e89af 0x317426984d70296 0xb9c0a78c5b0312)))) (q (q (q (w 0x53e4408b270ca6 0x127c52480f50015 0x6dc07b82d289a7 0x117e269845f0016) (w 0x108c269c5650ff1 0x13444c7895f185a 0xd240dc87f50c72 0x11043fe84a305a6)) (q (w 0x135e22e87fb08aa 0x30b41fe84db0ff1 0x115431c84d10a5e 0x136e0cf81b90fea) (w 0x2d1a46ac8e50c95 0x1fe43b485650b66 0x14bc61685ed07fa 0x13444c787f712be))) (q (q (w 0x11043fe86530c72 0x25f43fa49df8ff6 0x135c24c84db13be 0x1ff4329845d08aa) (w 0x13ec1d184dc89af 0x16cc20587388747 0x1fb43fc895f0aca 0xe041ab879d0fea)) (q (w 0x1fdc1a4837f06ba 0x14c026824889b7 0x136c1a384f909ba 0x1ff41d186350c72) (w 0x13724bec1910f46 0xd1c52a84f90752 0x6e431a863909b6 0x135c24d83a312fa)))))) (q (q (q (q (q (w 0x1fcc0c887a308be 0x1ff425884bd0fde 0x53c4408b270ca6 0x254c52a44d78f76) (w 0x13741f58053009a 0xe041a384f90a5e 0xe8e318849b0746 0xb3c0dc84d114e5)) (q (w 0x117c1d184550bf2 0x3ea1d1c6310c5e 0xb4416780bd036e 0x18d44af445f8bf2) (w 0x137226dc54f0c72 0x17bc26f82ed172a 0x1fdc4af83150c9a 0x194c31a86390ff6))) (q (q (w 0x1cec3a489911226 0x67c0dc87f509b6 0xb3c05d896492fb 0xe8c22f897d05a6) (w 0x180417381890fa2 0x117e31885630c5e 0x25f624d838114a9 0x167432683c1067d)) (q (w 0x2cc17682e90e12 0x1d244c889130bde 0x1fd44af854f0e76 0x1fdc167819f0372) (w 0x18d431c89650ff6 0x12d43f78c5901ea 0x117c3f984bb095a 0x18bc31886010ac6)))) (q (q (q (w 0x194c17387bb09ae 0x13040a78881164e 0x53e546854e8167 0xba642784ad0f91) (w 0x307c49289bd0339 0x1e8c20b8be685db 0xcd43fc824b04ca 0x24ec3d144d7924a)) (q (w 0x1782384c527082e 0x1c243fc8587142a 0x1e34473852707fa 0xc2c19982b30c9a) (w 0x18040b984e509ae 0x12c121493b8ac6 0x18c449d87f293bf 0x1fcc25e87fd0c5e))) (q (q (w 0xf9a49dc7f10f76 0x964045897706e6 0x194c2058bc914ce 0x1d2c1cd4a158caa) (w 0x299c2e985b304b2 0x16cc517474b8ca6 0x1d2c1bb8097162e 0x19e43c186fd142a)) (q (w 0x1d2e329864d0f16 0x178408a860d0541 0x15e415983290446 0x1d2c3fc8267124a) (w 0x15c02c80cb08de 0x56c55b84cb00b6 0x1e0c34d871502ba 0x13b418a864d0f1e))))) (q (q (q (q (w 0x4cc32a865305ce 0x1d2e2b186010fa2 0xb4c16780bb0535 0x18bc3a58630942b) (w 0x6243f887bb02e6 0x2cc49d81910f46 0x1d2e44086530caa 0x2854539c1af0339)) (q (w 0x16454a8624951b 0x56c0ae810d00b6 0x1e3c3c4869b110a 0x12dc25f898f1646) (w 0x115c2ff4b478ffa 0xad40dc80d90a82 0x2cb41468633059e 0x24943fc8b470ff6))) (q (q (w 0x1ff425887ef0fa2 0xfda06cc29d0f76 0x115c1c6807d02a2 0x23342ff89070fda) (w 0x18cc3fb85410b66 0x19543298b470ff6 0xc543fe84b10fde 0x1892596c13309da)) (q (w 0x43402d80590ea6 0x1fec0ad815d131e 0x1e24319869b110a 0x297461e85c50f1e) (w 0x1fd459687f912c6 0x3dc07a81b90016 0xccc15582d1059e 0xc5425b817301b2)))) (q (q (q (w 0x4cc0c887a309da 0x1fbc3f881890fa2 0x1eec3a587fd0962 0x2c9c44080b31276) (w 0x66c0cc86530caa 0x16c38340d9853a 0x2d1c5de815d156e 0x1e0c3fc869b0e2a)) (q (w 0xacc32689250f1e 0x5cc14e80d90c02 0xc5427684b7097e 0x1d2c3dd87fd0962) (w 0x6443d187f10266 0x2cc49d81890fa2 0x36644086530caa 0xcfc5de8453156d))) (q (q (w 0x1e0c1c8869b0e2a 0x16cc4e889070f1e 0x194c3fd86330fee 0xcfe18a84ed0caa) (w 0xb84065827f0551 0x263c5918b470f1e 0x12c40998653067e 0x13b43fe84b7097e)) (q (w 0x6e44b14453862a 0x65c10c82230486 0x99c49283290e0f 0x1d2c06c84530ff2) (w 0x6443d187bb02e6 0x2c9c49d81890fa2 0x220417386530caa 0x1332059c0b30fe2))))))) (q (q (q (q (q (q (w 0x1bf438a83e3155e 0x2cc4a540d98caa 0xe1c01840b385ce 0xc41c3853488a7) (w 0xac4090812701de 0x974132819d0e97 0x63c19b833b04c2 0x1fbc1c48b909103)) (q (w 0x49c07780f30062 0x9940ce82b10242 0xcdc19d826104ba 0x1fba49dc8810fe6) (w 0x1ff42558b2d8946 0x1fcc1c483830c62 0x252c49d811d1102 0xe0e05982e711de))) (q (q (w 0xb4c0d781b70061 0x24ec0c5811d0706 0xb9c47780b31296 0x12ac24f87ee8707) (w 0x11ec240862f0ffa 0x2de1688123016e 0x88c326867b0bc1 0xc2c159832909e6)) (q (w 0x18043e88267124a 0x180418588e08cf7 0x238427984d691c3 0x65c130899889af) (w 0x1fe420b84d6968f 0x1ff42b1862f0cf6 0x3cc3f784ab1722 0x1e8c3e88383016e)))) (q (q (q (w 0x24ec0b9818b0302 0x195432988810fe6 0xb9c4a588ef0166 0x1f4420b8ad68167) (w 0x5cc0c581810f46 0xe0e07987ee816f 0x91a26bc07d1361 0x10d45e2493b93be)) (q (w 0x18cc3fd49b1884a 0x285417e82ce93bf 0x247c5ef88ee95af 0x1dac2f94b9195ae) (w 0x91a3b5c449169e 0xfe25cac1dd03b2 0x271a5efcbb318a6 0x161c4ba49c78682))) (q (q (w 0x126c1c0863097cf 0x31661a78a22987b 0x49a62dc321066d 0x180415a4c5d81aa) (w 0xbd432680c704f2 0x1a5c369891302b6 0x3045ed40c7862a 0x11e02380608d2f)) (q (w 0x27fa030c1811709 0x31046284bdb8316 0x275e32d89d69883 0x2c8a210c4211781) (w 0x196c4e84b238cb2 0x2d3e28a8b4e93a3 0x1baa16ac0f705a9 0x144c59c46eb8a2e))))) (q (q (q (q (w 0x2f063318c229673 0x1e6a550c6631541 0x1426b479b8a2e 0x2e7e32d8b9e89af) (w 0x2f9a33bc6530ced 0x197c4544be7832e 0x283632c8a0c9153 0x1dfa533c65b14cd)) (q (w 0x1454497477f8682 0x2d863318b60925f 0x222a561c65d1585 0x198c05b488b8cc2) (w 0x2bd632d8af4816f 0x2ea2517c65b145d 0x14043432d865a 0x144454b4085810a))) (q (q (w 0x2a5e28a8b50810f 0x2f025a8c5131799 0x197c5564ba98a26 0x2f061558c32955b) (w 0x2b82508c5171421 0x196c3544ae18cba 0x26fe4df8bde8d53 0xf9a351c5150d45)) (q (w 0x14441a7840900d6 0x2f7e0db82d2979b 0x52e00280070295 0x153a611c4f512ed) (w 0x155c5c34c338a72 0x239c2924c51804a 0x194c5ae4c5f89e6 0x10243ea4b5d8caa)))) (q (q (q (w 0xc545ae4c618f42 0x319610d820698c7 0x3192631c0b318c5 0x1fc2632c2431276) (w 0x2c1419a4c678c6a 0x3194635c1af18d3 0x1f44173894b164e 0x90a636c5b118c6)) (q (w 0x31b463481af0b4a 0x5cc5938c630fa2 0x252c2f085b10676 0xfca636c3fd05ce) (w 0x251c1944c6f9766 0x300c6164c71866a 0x91263aca0118e7 0x3ec1684c778b4a))) (q (q (w 0x30b431c8c0298f3 0x6e431785910686 0xca4159819918e2 0x178c59385c1066a) (w 0x31c6173894b0bc2 0x171263dc3410b89 0xcd463ec22314ba 0x32061c9890698ff)) (q (w 0x1fcc0c48c7118fd 0xff42f0833b18da 0x31fe1a7855098db 0xcd2641c19f048d) (w 0x1c0e04c85937a 0xaac56b8c878536 0x6e40d789629913 0x91c61f80829917)))))) (q (q (q (q (q (w 0x6c1694c3f9276 0x91c0528c3f191b 0x319261fc5e11916 0xcec61f82430b4a) (w 0x322e1738b271296 0x15243f8838f0bd9 0xf941f380690c72 0x178c4ba84250fda)) (q (w 0x221431185630ad6 0x1e0c3c486fd0f26 0x194c3fd898f0c96 0x1fd418587fd0166) (w 0x1fcc0c887a30372 0x16c40b9865515c2 0x6bc63487d1187e 0x252c19a87071916))) (q (q (w 0xcec6368b2705ce 0x18cc2e2406980c6 0x31ec2c8438f879e 0x1fcc0dc85e318e2) (w 0x16c40b9865515c2 0x6bc63487d1187e 0x252c19a87071916 0xcec6368b2705ce)) (q (w 0xe3c0348c7698f7 0x30fc63d83cf0b8a 0x2c9c19d83350e0e 0x117a034c2e71296) (w 0x1fc40db80830092 0xacc1508b9105da 0x18c431785870af2 0x252c0c78191084a)))) (q (q (q (w 0x1a419a833b05ce 0x238431742a1964e 0x252c54683270fa2 0xa843f9833505ce) (w 0x5cc32a8c6d0ca6 0xa8659380690676 0xa84176c2b30c5d 0x31f2150c069066a)) (q (w 0x1f4463187f318e2 0x17842c385b118d2 0xcec0b983350bc6 0x24ac194438f80d2) (w 0x624318862f1602 0x2c1433d862e88bf 0xa8422f87f30b0e 0xb9c4a58335071e))) (q (q (w 0xcec0b986550ca6 0x1804325467b80d2 0x194c2ef862d0b62 0x14a439389130cf6) (w 0xe3c150845f0fe6 0xcec19a81730616 0x19543298c6d00d2 0x29ea034c0b305ce)) (q (w 0xa8616982cf191a 0x2d8a1c7c2471276 0x1fc222fc6550ca6 0x18cc31a87f7018a) (w 0x6e40d78b050fa2 0xb9c4a58335071e 0x244c4e840c5964e 0x17fa383c7270cf7))))) (q (q (q (q (w 0x252a470c4410a6e 0xacc60f4a8d85ce 0x2a341c7862f0372 0x2c9c03480c5066a) (w 0xe3e0278a98818b 0x164a49cc6551271 0x2c9a2c9c55b158e 0xa8649d82470542)) (q (w 0x1fcc5b1c1910f45 0x31b6203840b187f 0x36c1e582a50a7d 0x226a1e5c729110a) (w 0x31ac150453f8ca6 0x7345b3489b964e 0x25642e986290696 0x1ca44388679110a))) (q (q (w 0x222c59c87250e56 0x2cc32a86530a52 0x1ff42b28173033e 0xa840dc87f5018a) (w 0x1fe419d8c6d164e 0x17f414d472980d2 0x2416883350556 0x2ce624f8b2705ce)) (q (w 0x4cc06c83930fed 0x117422b87f11456 0x31c64c787fa98d7 0x18046388c6b0bfd) (w 0x22142a780db0a6e 0x2cc3aa875910e2 0x3143fe8565033e 0xcec63681b90fea)))) (q (q (q (w 0x226c3e880690ff2 0x226e1508b270596 0xd1423b84390a5d 0x1341224c6b8686) (w 0x16cc3fb81ff183a 0x2ce444d85cd0b62 0x1ff42b286530012 0xa840dc87f5018a)) (q (w 0x1fe419d8c6d164e 0xb4244dc7ed00d2 0x2c07a849f0186 0x2c9c15081b71136) (w 0xf9c01d866e9137 0xb84382819507c6 0x9643a080df01c6 0x256449c853f04ae))) (q (q (w 0x226c3f7834f12b6 0x63c0c887bb0f46 0x1fb463687290fe6 0x67c05986550ca6) (w 0x3143fe85650676 0x2c9c15081b90fea 0x1fea394c0690ff2 0x263c276874198ce)) (q (w 0x1dc45dd80db02be 0x37c07181030d36 0x256449c874310e2 0xb8417185650166) (w 0x103c46341038ffa 0x18245b385cd0b9e 0x194c3aa877101b6 0x110c55b489b8aca)))))))) (q (q (q (q (q (q (q (w 0x13b44838391072e 0x136c31987f10fee 0x194c4c78b670ff6 0xe5e3fe85650caa) (w 0x244c3258c230c99 0x21c41cb80db0ee6 0xd4c1a6889b0e2a 0xb8419a830b0206)) (q (w 0x67c059865305c6 0x1ff403487f902e6 0xa840dc87f5018a 0x1e8c0c787bb164e) (w 0xcec0c487d10322 0x110e31c87f08207 0x19dc3fb84db89da 0xd4c1cb83150eea))) (q (q (w 0x21c438a853f069a 0x2cc32986290ee2 0xa21cbc7fd0aca 0x18a43bc839704b2) (w 0x1eec3d187d10206 0x194c0c781910312 0x159419d819f0166 0x6e43fa80c50ffa)) (q (w 0x1a43fc8b270542 0x1e8c03d83f88053 0x14a4285810387fa 0x14fc3bd834911ce) (w 0x2cc32a86530c52 0x40a1cbc56502e6 0x2564294850b0692 0x1dc43bd887111ce)))) (q (q (q (w 0x40e05986550ca6 0x16ec39283cb17c1 0x13cc63185250b66 0x2cc32a8653062a) (w 0x227c2e9453f8aca 0x1cac3dd86790316 0x14fc29286a7039a 0x1954329810309e6)) (q (w 0xe5c2b281730166 0x17341a68b668207 0x1cac438867912b2 0x230c171888b0e4a) (w 0x6043d187bb082e 0xe5c08187d1030a 0x195432980290fe6 0xcec0b9819f0166))) (q (q (w 0x1fd406287fd0aca 0x1fe459382a10372 0xf2a014c72900d2 0x173412b85b30c86) (w 0x21c433c854f0ba6 0xb8c44587250e56 0x1e8c3dd84171186 0x40c3e881850302)) (q (w 0x5cc05986550ca6 0x10543b141038aca 0x16cc276833f0c9e 0x18cc31a87f70fe2) (w 0x194c4c7860918e2 0x1eec014856502e6 0x1f440c887a3031e 0x1fcc19a830b0312))))) (q (q (q (q (w 0x6e43fa87290206 0x1fe406287fd164e 0xa840cf833b00d2 0x192c2768c4c8053) (w 0x36c3b989130c9a 0x27420e6c0b30ca6 0xa40e6433f89da 0x62419a87d10616)) (q (w 0xcec0cf81030fe6 0x6e43fa80c50ffa 0x2c9c03487f90542 0xcfc3f840298e52) (w 0x31c431986350fee 0x6243e88315039a 0xe5c3b987f31226 0x159439480290c52))) (q (q (w 0xcec3fc87fd0fea 0x194c150819f0372 0x3140348b270166 0x45c049815e8053) (w 0xb9c014894a80d3 0x3163a285748053 0xb32081cbbb02bd 0x105c58141cd8516)) (q (w 0x18b2150ca8d0052 0x102c414433f8566 0x112449743978f5a 0xe9c4bf800a8797) (w 0x36a1d3c3f70752 0x1ff44c7856511ae 0xa412580b30ca6 0x2e3c53285ce8a7f)))) (q (q (q (w 0x1fdc2d9824b0ca6 0xa415087f30c72 0x14fc3188563154a 0x1fdc2d986350ff6) (w 0x8c53d453f8c72 0x2b1c2b082d30dc2 0x14fc3fa81b91412 0xff431c86350a8a)) (q (w 0x1e8c20587ed164e 0x14fe546802904ca 0x63c07d848312e1 0xb3c16983370516) (w 0x9740ce81b9129e 0x1fc3b2457584c2 0x14bc0c48c028cef 0xb3a370c36d0a6a))) (q (q (w 0xfe411e807d14f6 0x2a342ba86770dc2 0x154a370cb270052 0xf2c3fb895f05de) (w 0x1fec1d58349071a 0xa3400583f907ee 0x281c0cf823d036e 0x1fd437082d305a2)) (q (w 0x121429f87f10aea 0x9740ce83fd0166 0x102c3f68b2704c2 0x2a3401482650f46) (w 0x27521e5c2a10fe6 0x6dc00583f70742 0x14fe1698a07047a 0x14bc23e82cb1771)))))) (q (q (q (q (q (w 0xd842a083470492 0xe84029849906ae 0xfe41fb83a70756 0x3d433b84830016) (w 0x1fb41e587ef0a7e 0x1fcc13287a30816 0x2c9c17383fd0542 0x256a150ca8d0052)) (q (w 0x163c31880531716 0x3d41ab83610016 0x17241258b270ca6 0x2a3401482610542) (w 0x135429743a78692 0xfe41fb83a70dc2 0xb3a1e5ca8d0cee 0x8f4241853f8516))) (q (q (w 0x9740ce83cb0aa7 0x2c9c0148a8d04c2 0x9742a9819c8797 0x2c9c0148a8d04c2) (w 0x2c1406a81708aa7 0x5ec26f87d10f76 0x288c51e817302f2 0xd2402383a70fde)) (q (w 0x1fcc2a983f907ee 0x194c06e86770796 0x9943d182a10166 0xa4130825d033a) (w 0xabc1684047951a 0x18bc4ad41718c5a 0xb4c168819f055e 0xa842e4824b0ca6)))) (q (q (q (w 0x98412e819d1306 0xe9e5938a8d0052 0xe9a1e5ca970fe1 0x15d602383f90692) (w 0x15d411e81cd0905 0x98412e819d008e 0x11e5938029151a 0x1f440e6cb05066d)) (q (w 0x148c29484e702e6 0x98405986550ca6 0x1fd22bac029151a 0x19de1a4834f12a2) (w 0x1b8624a80dd074d 0x174c2b187298cee 0x1c94395870b0cf2 0x2cc32a86530aea))) (q (q (w 0x2a34014824b164e 0x29ac19b47638542 0xe9a3bdc8e70eeb 0x2a344c187f5069e) (w 0x3bc47843a7964e 0x2c1406a816b01d6 0x5ec26f87d10f76 0x288c51e817302f2)) (q (w 0x1e8c59380b30ca6 0x98412e819d04ca 0x5ae06e8029151a 0x253c2e9877b0ebd) (w 0xd3c33b87f50ac6 0x1d8c3f883a702d6 0x92c05986550ca6 0x2c9c0148a8d0542))))) (q (q (q (q (w 0xe9e5c987f482d7 0x19e42e9856312a2 0x3cc3dd88c30e56 0x92c05986550ca6) (w 0x2a3413287a30542 0x1ff233bcb270052 0x158c2b287638c5a 0x15d4221895e8ef7)) (q (w 0x1d7c43888e70a9e 0x1dec2bac5d30eaa 0x1fd414682af033e 0x194c4c182d105a6) (w 0x9740ce82a10496 0x2c9c0148a8d04c2 0x2f3c14685449137 0x1fd40dc855b059e))) (q (q (w 0x158c31887fd0aca 0x24b433c80630ba6 0xd24461817b0e56 0x3cc33b800b0f76) (w 0x1fbc44d80f701ea 0x2cc32a865302d6 0x9943d182a10496 0x2a34130825d033a)) (q (w 0x2c8a0b5cb270052 0x1bfc489889b862a 0x18c29783e709be 0x18b43e88bcf0ffa) (w 0x62400587fb0a8a 0x8c14682af0516 0x254416783370692 0x6e44a7855b1306)))) (q (q (q (w 0x98412e819d0caa 0xe9c5938029151a 0x1fb40b587f30542 0x1ca21d3c563008e) (w 0x2a3459380b30caa 0x1d5438580470fda 0xa412583a70ba6 0xb3a37fc6530542)) (q (w 0x15440cf8c71051a 0x2a34130825d033a 0x1332394cb270052 0x11041c9874705de) (w 0x17fc3f887f716ce 0x1a9c29b86350c66 0x3cc0cf87bb0a9e 0x195414682d1059e))) (q (q (w 0x9740ce82650f46 0xd2c3008715164e 0x163437f87ef0e52 0x151c54682610b92) (w 0x1d6444287fd01b6 0x174c3aa88710166 0x194c15080290496 0x31c402387ed074e)) (q (w 0x221405987fd01b6 0x92c1d385d30eb2 0xd2e15080290ca6 0xe0455986970745) (w 0x2c042c78613187a 0xe8e29786310c5e 0xe8c3f7834f0dc1 0xb9c32a85470696))))))) (q (q (q (q (q (q (w 0x6742e48b270166 0x1fcc546826104ba 0x1c2c02387ed02d6 0x92c1d385d30eaa) (w 0x11e32982a10052 0x18bc3fe898f0c45 0xb3c14682af0ff6 0x221402387f50372)) (q (w 0x194c1d385d30eb2 0x674150824b0166 0xa4546826104ba 0x2a2c1f34047964e) (w 0x263c3f680630bde 0x1fec2a28361179e 0xa2c0c780fb14f6 0xd240118279051a))) (q (q (w 0x254416783370a6e 0x6e44a789830b26 0x9740ce82a10caa 0x11c2e488ad164e) (w 0x5ae0148a8d04c2 0xe4c3a382ef01b1 0x3ec22b81510fda 0xa8412580bd1102)) (q (w 0x6dc02382650f46 0x9740ce828d059e 0x2a34593802904c2 0x1fdc2d982d10fe2) (w 0x14dc2ff86350c66 0xa34167819f0a9e 0x188c300898f0ff6 0x1d543ac8871110a)))) (q (q (q (w 0x5ac3fa85650ba6 0xa8412580b30ca6 0x2a34130825d033a 0x3663fe8b270052) (w 0x21c424988e10a9d 0x174c3f787550e16 0x1fd41a485650cee 0x3740cf81b912b6)) (q (w 0x194c14682d1059e 0x172412580b30caa 0x98412e819d0542 0x1ff45938029151a) (w 0x188a0b5c0d90fe6 0x2214249854f0bd2 0x1d543ac870b10e2 0x159433b85d30fde))) (q (q (w 0x6e44ad87f50692 0x2cc32a8653033e 0x2a34014824b164e 0x3743fe82a10b92) (w 0x1954329877485df 0xd2e3f982a10166 0x15140118bcf0015 0x15943fa859312a2)) (q (w 0xd2c39586790ba6 0xbbc16782ab0516 0xa8412586530aa6 0x1ff4593825d033a) (w 0x10ec3f98261115a 0x1724014826501b2 0xbbe3fd8a8d008e 0x1fd40cf85650ae9))))) (q (q (q (q (w 0x194c177898305a6 0x1ff459382a10496 0x2a3401480d90fe6 0x6e444487f481b3) (w 0xa340b582cf0c02 0x2cc32987fd01b2 0x9740ce82a10496 0x2c9c0148a8d04c2)) (q (w 0x8e462986308167 0x11c167823d0372 0xa454682610166 0xabc3174047964e) (w 0x674059804701b3 0xa4546826104ba 0x215c2b28862808f 0x5ae1b485608167))) (q (q (w 0x1502150c5b316c1 0x180c41e42ef8c66 0xda61c985a08697 0x17fa1d1c6110bfd) (w 0x11c4dc43a78c02 0x25d2014c029151a 0x532023c1d90c76 0x11c12145538172)) (q (w 0x2c2418e819d05fe 0xa43f5892504ce 0x15d61858924808f 0x17a621484250325) (w 0xfcc308c4d51399 0x1a5e2c386308cef 0x74c5e086a7833a 0xc22370c0471296)))) (q (q (q (w 0x2405c86ff97ee 0x1d1e31d85448e53 0xb3c0108b190c61 0x11c48f86e105a2) (w 0x1dd631d894a8dc3 0x20f625b82e31145 0x17742b186230c4a 0x16dc2da83fd080a)) (q (w 0x1c142cf83e50b62 0x1ae435e8749110a 0x263c1c982310d6e 0x1e8c3fe87f1178a) (w 0x1fec3f687bb0fee 0x21f402989db0fce 0xa7432a865303c2 0x66c39480fb033e))) (q (q (w 0xb4401081c11296 0x10160cc891f059e 0x188c312820f1079 0x1e0c2b182310c92) (w 0x10042ac86bf110a 0xdc438f87190e2a 0x1c6c2658bd30692 0x2f144c7839309da)) (q (w 0x1e8c3fe87f10fa2 0x1fec3f687bb0fee 0x151432a86530fce 0x124028814313b6) (w 0xa7420283090252 0x3ec0cc81c1033e 0x844a5819b0e52 0x18f448f82d1059e)))))) (q (w 0x92c37087750c6e 0x84005833504ea 0x247c1688729059e 0x252c0cd8bc1063a) (w 0x231808e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,59485062437019035034756677438475403335),(11,125730867955240634914242567),(20,516155),(21,5679292589441038684265956960772106),(26,25390246441280434306392070),(35,16174669887),(48,12147990681),(52,3167086949730206889318536343312767618132377617),(60,1835103),(66,113261375783055),(67,12618009843415447429145),(89,9150639029324163661929),(90,7727877866085110128723784175968303),(91,12987232991551754608734),(98,36271648864101102147436584),(99,69289822821467209631166137924623507482),(105,9187568551774012473544),(108,16711590067),(109,13872496542763753201752),(129,386576056161210955100556771191501174743046),(137,12148170912),(138,132506252378321),(160,1040449725315235974),(165,102265051635847),(167,1715928639545819174),(168,123709286916303),(176,134702456807590),(181,8523413693231168536710),(184,1121523862846480534),(202,222104838832168),(216,1040428282691272873),(230,11275600029),(233,16174768301),(246,32340684347767820887670790),(265,33853944816845430664527933),(266,130870204740245898366631948),(280,132503299096639),(297,13577348635934796931113),(310,132503232192657),(313,1878071421143187548),(323,14352080331592878678034),(330,4722888952109641220156),(336,279806791223262370503984414737),(340,130870499888155476302905364),(362,968374537145409671),(372,8634085116382599127127),(373,316946806159533126414877982790),(374,16711655605),(375,16309338339),(380,38689094494809606832078874),(405,1414162722278776874),(406,130872971751863002314694698),(408,1783460090947747886),(415,136904768463029),(421,1089988765688963158),(426,13208413748962376736809),(429,1085481323139809415),(434,1040455772629557383),(436,13355924648408021327914),(446,127243279833567804797796360),(449,100615582834774),(455,792729752087707787),(458,127007620407462),(459,8265069165717538734161),(463,8671005660219488985293),(465,8966135550450710519986),(467,1094498968359288949),(475,1630361895557636173),(476,32947139645564275264667654),(481,128452353245149422426865676),(485,12618554794363924963398),(490,68010231737543660301041803),(504,13688060625574446301264),(513,871548476862227118711013711904),(528,1121528814205788361),(529,35063091988392191936053318),(534,123709286916241),(541,1080987069898670224),(542,8265100726655300206736),(543,8855446083207178027152),(545,1925210),(552,1040449725516931207),(553,941344690761965702),(559,35062427833525951571165213),(577,113811198722191),(581,36574249222369283047620663),(583,132506990542897),(594,118211594076231),(595,1824024375511933004),(599,123709018448075),(617,131949516365927),(619,7933036814229268979851),(621,15771344925),(640,121510733349021),(642,123709890822301),(644,123160135155868),(645,106389641527148872540094481),(653,14462679751585358856270),(655,113809252540462),(661,96768164479022),(671,100617462005907),(681,981870491076845706),(694,930969599633468175430514532391),(698,16174669885),(701,1085496168560730313),(713,9150666051479267508390),(715,567652471836961079992657672206893076668498),(734,3911169165215450349574),(748,8892398111550401233038),(756,8892272009660383592600),(764,134704335896755),(776,1085491219952951499),(811,233105055793214),(818,213856219643910),(819,8486466158039661658246),(820,216055242899462),(821,218254266155014),(822,127242025229758921382625287),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,91277847263391892178780174),(827,8892344073854645821638),(828,3481969),(829,1878063174201868348),(830,3547451),(831,1103514961828012178),(832,213308745809960),(833,216057524879400),(836,3514641),(837,3547409),(838,3514649),(839,3547417),(842,3318043),(843,16712081577),(844,3514653),(845,3547421),(848,218256548134952),(849,1022601344229814078840305811543),(850,237503102304318),(851,136905372369068),(852,279806790595928940866865324046),(853,218258695880776),(855,17531121683048928624328710),(856,3350827),(857,3318091),(858,3383599),(861,166584602312766),(863,3547439),(865,15975159623998677270554),(866,222656742391880),(867,3023159),(868,1630414672786972770),(869,3449143),(870,3547447),(872,2039913),(873,3416379),(876,1085481323207401670),(878,136355079839911),(879,11585037195888474431514),(880,16712081471),(881,4206317070399232901192),(882,436899197540089888),(883,1612398074985767010),(884,109412615340170),(885,100949254004974105169363023),(886,224306009833544),(887,111230362982076263191945324),(888,2842959),(889,3187019),(891,74962293200719307437859016),(893,74962293200719307437867208),(894,3383631),(895,56826413405907541311045770),(897,3481935),(898,3514703),(899,1589832798050156604),(900,479158949815817452142409671568049090297888),(901,3383639),(903,3449175),(905,3514711),(906,3383643),(907,3416411),(910,3514715),(912,11584965139944509423645),(913,103915929870504),(916,56826413405907541311021203),(918,3023201),(919,1085489020191482032),(921,7708226808319567020413126003294265),(924,316946806196426614562297086022),(926,4169446102999400841278),(927,3481959),(928,933978),(930,198465338834984),(931,16242204859),(932,3416427),(933,557130146175721489813076123792),(934,3481963),(935,118210788909194),(936,316949224306275218258498379805),(937,36573880323514957748928556),(941,123159933321309),(942,38689795673765634493628464),(945,16376463480),(946,936862532081139847),(947,3449203),(949,284755831186615783449415794710),(951,16174710961),(954,15772008511),(955,36574249204354884806565913),(957,134148002750567),(959,8486488679886492393677),(960,15975159621799385645078),(962,209465555796030),(963,70730683825120790760251596),(968,202868486029374),(969,3383667),(970,4722888959806357078078),(971,230906032537662),(972,8634058125577939419334),(973,316947410474810426097557692478),(974,1085496168627699916),(983,8855473062466563088465),(986,1089950282781990928),(999,1117015863091470423),(1004,1532010),(1023,8264925050529462878257),(1024,9150422825756194070571),(1028,8486511180284925698087),(1029,8486321992267675230262),(1060,1089990964712218714),(1077,133605361377478),(1078,113813011112078),(1079,968358042658816138),(1080,3383655),(1081,126451958292585),(1082,2941231),(1083,9150621011627119288416),(1084,9150621011629736509529),(1085,9150666047626010296409),(1086,783720353071489158),(1087,70730204160228680669446282),(1089,136349643186265),(1090,3449209),(1091,3088753),(1093,299616552193190518950048956448),(1094,13872496542762679066649),(1095,83022926962826),(1096,227057741840446),(1097,3088695),(1098,38690090862203211029659704),(1099,38689205319407381657403424),(1100,38689205319405182097276960),(1101,14020070494802264154141),(1102,36574286196931022469922886),(1104,131951059804241),(1105,3099395317540793450536),(1106,316947410622438425180156444710),(1107,207266532540478),(1108,36574286196931022201487422),(1109,15200693644017212915768),(1110,1117024664621293736),(1111,9150666051479267770566),(1112,118211460325511),(1113,13392912720395093475376),(1114,116562259992721),(1115,954876934080757899),(1116,91277699689437103546294314),(1117,14020102020550418202669),(1118,13613976375965979590694),(1119,235304079048766),(1120,114363101986887),(1122,118210788794503),(1124,91277847263391892245962766),(1125,11142671185715952746510),(1126,279806791038781414021211324442),(1127,1085481323408703627),(1128,1711434386102509621),(1129,132506722082992),(1130,1670905838284144700),(1132,579422437386256546727319519370),(1133,15101296793),(1134,1044962122311065775),(1135,316945294633278684609959657504),(1137,132506252337312),(1138,3121523),(1139,3514721),(1140,16174620832),(1141,132506252288160),(1142,14631485535),(1143,12483739711),(1145,102814874558598),(1146,2892123),(1147,2842939),(1148,103915392925853),(1149,102266662289564),(1150,1013431426891784399),(1151,1040449725382910154),(1152,128646820257835),(1153,3481903),(1154,14362984543),(1155,38689611147776452572176413),(1156,38689094494803559316766734),(1157,792729753295634571),(1158,103365838479520),(1159,136345952133207),(1160,2892119),(1161,3416445),(1162,1103505617925578959),(1163,98967926202540),(1164,12081045679),(1165,213310893555784),(1166,12214329391),(1167,12215238719),(1168,120410952876179),(1169,1058448728581857446),(1170,16174776495),(1171,18136064257745605194104854),(1172,986402131471908998),(1173,9187582064222363164845),(1176,1040449725382910094),(1177,1508763056686546982),(1178,16644833409),(1179,12550070355),(1181,96768768655499),(1182,2039968),(1183,132503769030816),(1184,16711950489),(1185,121506773541000),(1186,7674777888649368436870),(1187,103916131229862),(1188,1121529914053157077),(1189,12483674175),(1190,132503232192680),(1191,1040435430053781679),(1193,1040432130981970062),(1194,96768634388637),(1195,8892344067255361183910),(1196,13208413754460270542886),(1198,128650578813027),(1199,133056611278947),(1200,8634085096041432768608),(1201,9150670557827942449320),(1202,134702658117778),(1203,100617059377294),(1204,8855446076609705607312),(1205,131957301846188),(1206,1080987070167130256),(1207,3383659),(1209,190773858123838),(1210,1085496168627437740),(1211,4169455099202062680104),(1212,74962293200719305290121384),(1213,113809252556943),(1214,1049465171444646094),(1216,3039601),(1217,127005875363990),(1218,15200693644016407478328),(1219,38690090862210908685041720),(1220,842273747646120104),(1221,1918659564040838266886),(1222,1558298803491651610),(1223,16643956851),(1224,3416435),(1225,1666398390298755122),(1226,132506990543023),(1227,8633913992245169733770),(1228,837768498549981340),(1229,132503634780316),(1230,93469629595694),(1231,16107020395),(1232,132505379938511),(1233,16375521395),(1234,13208332681418425950255),(1235,3121467),(1236,14020102020550485614621),(1237,1711498159119564860),(1238,1058466322848465038),(1239,111225898279992692725637137),(1240,1085491219280551951),(1241,8523413684433464967302),(1242,1040455773166624934),(1243,111225898279992692725645329),(1245,11142585555746422120462),(1246,103915594293390),(1247,576949579437753854169768378502),(1248,94904919870141509616984090),(1249,13355929156954310008879),(1250,1103514963975757970),(1251,1085496166949920910),(1252,38689094494810157191938090),(1253,123709756661920),(1254,132506252443855),(1255,69521130730617819446427782),(1256,1711429987989159996),(1257,118211393167510),(1258,8302003220902328230038),(1259,1657386792460615728),(1260,3449191),(1261,1040449725315760270),(1262,123709890977992),(1263,1925234),(1264,69823804979453883109982342),(1265,9150670557827942711496),(1266,599232499111764944048062873734),(1267,1896072624640639014),(1268,121510196510920),(1269,113643749955257344492765209),(1270,16712007797),(1271,16711065705),(1272,279805884750263087619675389990),(1273,16711557289),(1274,1914089222441615402),(1275,1085491219147604166),(1276,4746653366473757432139193024839814),(1277,13651113095330943262802),(1278,15101173920),(1279,11342708881),(1280,1058466322915647686),(1281,118209782145162),(1282,100617461874835),(1284,127005875388591),(1285,123709823754385),(1286,4464630031477811691576),(1287,38689094629935189986885658),(1288,38689574245281106435366974),(1289,436899197137535038),(1290,1089973376687440038),(1291,13355929156955920621615),(1292,130307833176236),(1293,6862837375892594237487),(1294,132506990731433),(1295,1630365194696540234),(1296,1121528813870252208),(1298,12617752729),(1299,13651113095329265180727),(1300,1085496168627806416),(1301,129206845071506),(1302,1040449725517127830),(1303,1121458436870471728),(1304,616567288431679163471442337991),(1305,1080959579356135568),(1306,1035925232752582790),(1307,8301998692010376183942),(1308,228707009282110),(1309,38689205319405180889071645),(1311,12550643865),(1312,1855553423006335036),(1313,38689094494810157191938074),(1314,1058459725509836934),(1315,38689094494807957900247062),(1316,14430126215),(1317,113813010128967),(1318,114363102478471),(1319,127006881423399),(1320,1085491219147604103),(1321,15101034649),(1322,1035946125889749192),(1323,316941063208429071974319644701),(1324,1035928531555958952),(1325,2292177233700854618180047759187994),(1326,15906644173),(1327,13208413754460270772294),(1328,240188176162233725026115518486),(1329,14161469587),(1330,1661898639029403740),(1331,4280153591239116816464),(1332,8560329705974331457736),(1334,13577853047339735679056),(1335,136905574195431),(1336,124524082223690521716064288),(1337,824257699600760999),(1338,9187564044875917402320),(1339,1612416766616289350),(1340,118211594346649),(1341,98416425255046),(1342,127008023134415),(1343,1121528814205984976),(1344,1612380482799722594),(1345,100617260769449),(1346,94569275588765),(1347,21270000976831531061399413917523427383),(1348,10737918001),(1351,113643749955257345633607705),(1352,968389932053233811),(1353,63145348290971401981518527232611934237),(1354,299615645535660739433752592428),(1356,792729753094414482),(1357,32947176566074573828030504),(1358,132503701921952),(1359,1794106),(1360,13577312603838975057999),(1361,14429085719),(1362,2039925),(1363,1878064824006098994),(1364,127008760471591),(1365,1666456664415027250),(1366,14020070494803673833564),(1367,14429085767),(1368,104580015920006067334496327),(1369,1089990971021230278),(1370,132503768924305),(1371,104575551798932480008347677),(1372,9150422813659485626426),(1373,1094475326778867880),(1374,132503030726813),(1375,16174547101),(1376,115154907121677145612156960),(1377,35062427860561293230710801),(1378,7822225717358325055624),(1380,127008022642823),(1381,1089975025887764626),(1382,968390481809039495),(1383,132502963200081),(1384,1089990971021205705),(1385,1089998118048161993),(1386,133603213631654),(1387,1089975025954881702),(1388,16174547089),(1389,181974812164168),(1390,38689205319407381120532512),(1391,316946805790553202895824076832),(1392,32644576221327636767703069),(1393,8560329705972183711912),(1394,837765199746654363),(1395,127008022913159),(1396,134706416484531),(1397,16712081639),(1398,16712081609),(1399,136905439740084),(1400,16711819465),(1401,38689906390261073732845630),(1402,13024522774475814174800),(1403,134706416484541),(1404,15101173963),(1405,15975159617400802197542),(1406,1040434330542112918),(1407,132506721845329),(1408,16712097973),(1410,12684951709),(1411,34156176267255934228168756),(1412,12550799533),(1413,1044962122311327951),(1414,16711483552),(1415,16711852213),(1416,136903493255336),(1417,932356186828841099),(1418,134704336044232),(1419,32039633624114613744893962),(1420,9187564044322335940742),(1421,871548477452536443168008413201),(1422,13023977838920902246448),(1423,1666395090622799925),(1424,1089990971021189321),(1425,1711434386572542012),(1426,12617752721),(1428,1049453076279804105),(1429,118211594346643),(1430,13288783958),(1431,1085496168627699915),(1432,1085485721589465289),(1433,8634058129426297249993),(1434,62871780481830024744353926),(1435,121510196502728),(1437,871548477747684348347026112544),(1438,1085496167017054313),(1439,7261699395936474623288240319029346),(1440,13208332681419164295238),(1441,127008023109779),(1442,100067437764751),(1443,837768498482847900),(1444,13023977838920633810992),(1445,2596428235151942711924780267995153),(1446,103915929796765),(1447,12618090910408166268950),(1448,12322934001327489499150),(1449,1094492920844198035),(1450,12282282035),(1451,134706416558269),(1452,136905439813792),(1453,1540145),(1454,32644576194296693221752861),(1455,12685107368),(1456,279807093454717274161278091281),(1457,15100813328),(1458,25390246441299128285986845),(1460,116009685147786),(1461,4464548965033506504729),(1462,14020102016151365050397),(1463,118211392749703),(1464,4464621032526035189812),(1465,123709018407069),(1466,1085463729074946190),(1467,932356186829086859),(1468,8486322025257252274310),(1469,7728063563135853412778149138890831),(1470,1044962122311000233),(1471,1085496716772638891),(1472,93695994050526330485137446),(1473,1013430876330262673),(1474,12148015261),(1475,1049465169229701254),(1476,11585037213481465929757),(1478,85768416796689),(1479,15100256337),(1480,8929075410972855025727),(1482,128104850071694),(1483,16711917781),(1484,1794162),(1485,10469482555),(1486,1794154),(1487,34156102421708652494954522),(1488,9150634525731381903510),(1489,1896152340038828082),(1490,599232499111764944048062873743),(1491,127008760782983),(1492,12987016787981905813536),(1493,14630527069),(1494,1121528813870399654),(1495,1013431426086076573),(1496,1022436975872401546),(1497,1049465171377447046),(1498,14020102020550821240892),(1499,1121520017106149583),(1501,15717511525130361974661126),(1502,703177750965524787600633831443),(1503,13651113095330943262770),(1504,1085470326681657407),(1505,79170139185167),(1506,113259361722383),(1507,123152886276175),(1508,111225898279992691517685777),(1509,106390194929471083826642973),(1510,100949106403997718168330257),(1512,70729134154481968390389898),(1514,102816149733536),(1515,56826413423925238221193362),(1516,1089992620489990290),(1517,11342651537),(1518,824256600088977543),(1519,100617059221639),(1521,8043735295270132564114),(1522,1080977166776803345),(1523,1121528814071316649),(1524,9150287705671201398812),(1525,9150566928848098377817),(1526,1085495068646342832),(1527,4206317070397085155368),(1528,100949253964441708053258310),(1529,1089999760805240938),(1530,1013429777154179228),(1532,56826413423925238221193367),(1533,12550840480),(1534,102815881298080),(1535,6899879516919020281999),(1536,594279228978044124664184406160),(1537,121510666248348),(1538,15704399981),(1539,15100805213),(1540,123152886276113),(1541,15033663581),(1542,968389380820631698),(1543,102816216899744),(1544,102816552321087),(1545,1657427474793496624),(1546,1310769),(1547,96768768532615),(1548,130304208887976),(1549,132503232192687),(1550,1062978720112394410),(1551,9187568551774012211367),(1552,824256600223375531),(1554,111225898316026438285582384),(1555,74962293182682366792278184),(1556,1121528814205984944),(1557,38689574240771459292577806),(1558,132506252443860),(1559,11745435808),(1560,16174776366),(1561,13208386729564038815782),(1562,119853948723275),(1563,133056612319331),(1564,128658297020515),(1565,104576031423286146071388186),(1566,136903627784393),(1567,10805313552),(1568,1008923974476701785),(1569,12550283373),(1570,599232500292500700848365093064),(1571,1058466322915647630),(1572,936862535503962257),(1573,868442),(1575,121510733471942),(1576,128106460790951),(1578,1080981022584717456),(1579,1117015867252736089),(1580,2596403474235204747070761100115990),(1581,12550668445),(1582,815239504021627016),(1583,129662016957052695439736861),(1584,7600761199081552486428),(1586,8744810635517526139046),(1587,1990746),(1588,11812536477),(1589,8855450582408893153424),(1590,88518270001231),(1591,70428415458710739180142726),(1592,16644980853),(1593,8892344073305158394012),(1594,4888642614308416410573169512464540),(1596,7896030720146233507974),(1599,13208337187767973437478),(1600,316945295002213565533790887965),(1601,96768768458791),(1602,96768768712846),(1603,599232499111751435999570624679),(1604,599232499222458924238951006376),(1606,100616455184519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc22484ab14c1 0x1fec3fe87f10fe6 0x60431b863d0eb6 0x374118818f01e6) (w 0x5cc5e086e105a2 0x247c4a5831d066e 0x9c419a4231808e 0x100607982d086e3)) (q (w 0x1eea202c2310edd 0x117c25e84ab0706 0x1f443f987fb131e 0x11c3ba43838ffa) (w 0x252c584819c8d73 0x1b862028231008e 0x18dc4ba81d91721 0x1ae43708335032e))) (q (q (w 0x101411880471296 0x1eec0c787f2808f 0x2a52118c4b10956 0x194c3138625097e) (w 0x14e40a7864a880b 0x25da0a7c6530b66 0x127c4fc46b9882a 0x97458446e18a5e)) (q (w 0x1dd623c86168e37 0x212a41ec60310c9 0x2d7a440c7e509da 0x1a6c3c74889835e) (w 0xc6402c89d102ba 0x230e11c8334913f 0x1eec3fd87770ff9 0x26042e747778fe2)))) (q (q (q (w 0x194c29c85650bde 0x1a8436d831a918f 0x1b6e31e87f08637 0x239c29388d789ca) (w 0x1e8c20b85d10ebe 0x1fe40b986550ca6 0x6243f98185008e 0x1f443afc8ef1822)) (q (w 0x1fe410885bb0632 0xa9c18d45bb808e 0x16cc4eb864904b2 0x244c3ec80290ca6) (w 0x149c39587270cf2 0x16ec0b986550ca6 0x1fcc0c287a3082e 0x23bc60887d10312))) (q (q (w 0x1fcc46b80470ff2 0x23bc60887d10312 0xc6e27686da854f 0x23c615388e191de) (w 0xcd2408c6031021 0x2be41d8492d84c2 0x18ec31e891f03f6 0x24dc3f7492f91de)) (q (w 0x192249cc655098e 0x1c543c1862f18e2 0xc2415789d51272 0x2402880f917ae) (w 0x2be41d683b1000a 0x1fdc3f885b3125e 0xe3431d86370c7a 0xc2c02387f90ca6))))) (q (q (q (q (w 0x23bc608818f11e2 0x1dde3bb87ee875b 0x103c02d83910785 0xb7c31384b7080a) (w 0x1eec3d187e90ffa 0x64402387f90ca6 0x22144778c11031e 0x31c4324878b0f12)) (q (w 0xa9c18b85bb0ca6 0x18f43f8863711e2 0x23bc31d87f70b66 0x18aa1e1c0470ff2) (w 0x1c44300867914da 0xd241fe8497150e 0x195432983fb07ee 0x4a45ff8334880b))) (q (q (w 0x125c38687170992 0x16ee072830b0caa 0xfcc0a8871b1621 0x101424185bb0692) (w 0xeb4478893701ca 0x1fdc2d9863d0fe2 0x24b402387f90c76 0x1eec48f830b0786)) (q (w 0x1fec3f48c11031e 0x304a202c8ef0c6e 0x1fe418583fd16b6 0x34a2ddc8ef008e) (w 0x23fc297862788fa 0x19243c586790b76 0xeb447886530c02 0x1fe431d87f70b66)))) (q (q (q (w 0x10143f78b21008e 0x23bc31b863d0786 0x299a1d6c3c30c5e 0x18bc31886010ac6) (w 0x1e8c1d687ed0816 0x18ec3fb85b30786 0x64447880470ff2 0x30421d6c8ef1822)) (q (w 0x11c3fc88ef18da 0x163c1c28b288787 0x16ee2b28624880b 0x11c3fc8c4311dd) (w 0x23c618583348e1b 0x1e8c05b84171639 0x23c412582650326 0x304448f86550ca6))) (q (q (w 0x54c02387f911de 0x310c1d687f3054e 0xa9e02387f911de 0xf921d6c1910fe5) (w 0x23ba478c6550786 0x1ac4376492f8c76 0x1324106846f03e2 0xa432a815d02b6)) (q (w 0x1dec2a7420d8082 0x13b4324878310e2 0x257c3f88c710c2a 0x1fd431b863d183e) (w 0xc840ce87d10362 0x23bc329831f063a 0x24bc38680470ff2 0xcd448f8243033e)))))) (q (q (q (q (q (w 0x92c386875e88df 0x185447087d08c2b 0x1ba41fc46b188de 0x941fc46e98492) (w 0x247c24186e88ebf 0x23fc61b859c8dd3 0x24dc1c6820d0fde 0x247432a84c90996)) (q (w 0x18dc3fb8c1102e6 0x836477863d0fe2 0x1ba431684d70eed 0x4a4184828f055e) (w 0x63c31b863d041a 0x105c20785630fe6 0x17442e783fd06f2 0x1a6c38a896f0cf2))) (q (q (w 0x27443c787830f16 0x1f443f487a30d62 0x984199819d0c2a 0x11bc125826504ba) (w 0x23bc608891f0ca6 0x1c3415380470ff2 0x1aba1bcc92f0fee 0x167c2e880110416)) (q (w 0x25bc33c88f107c6 0x1e2c098812d0dfa 0x13b44e888cd0f06 0x247401486550ca6) (w 0x1c3415380470ff2 0xde43f683930786 0x2dea096c92f0fee 0x1fcc27289d10642)))) (q (q (q (w 0x1fc409687d10312 0x304432a86530c7a 0xa9c02387f911de 0x1fb449787f70e1a) (w 0x32c5dd412d86f2 0x3260ae815b0192 0x4c609e80030d25 0x322105c45d1491)) (q (w 0x63c3e887bb01c2 0x194c29387f30312 0x23bc60881730caa 0xf8e46b87f286f3) (w 0x23843e8846f8312 0x239c2e8825906f2 0x1e2c3c6869b0cf2 0x1fe460886530f1e))) (q (q (w 0x23bc38682a7008e 0x11bc60843798fd2 0xc6c3e8446f91de 0x1fe44e8846f0d63) (w 0x7f43fb82a7008e 0x11be48f88ef025a 0x6243e888e10419 0x105420787ed0fe6)) (q (w 0x25bc1fe8c6d082e 0x1e0c1bc869b0e2a 0x1fe4608846f0f1e 0x7f438682a7008e) (w 0x83648f88ef025a 0x4143c7869b02b5 0x1eec2798b5d13a2 0x6140c587f30fa2))))) (q (q (q (q (w 0x5cc10687a30322 0xa9c02387f91822 0x4b40fe87f70e1a 0xd2106c91f11de) (w 0x239c0af8527077e 0x4143c7878d0d36 0x3844e884bb096a 0x1f443dd84f316ba)) (q (w 0x6440c2818b0fe6 0x30440b986550ca6 0x1c3415380470ff2 0x23bc09681fd0fee) (w 0x83405687e9123e 0xff447f8c38806b 0xaa21bcc7ef11de 0xdec34086ed08e6))) (q (q (w 0xde42e885cd04b2 0x194c082815f00b2 0x1fe44778c1102e6 0x275a082c69b008e) (w 0x1a40af8117012a 0x1bb420a809c80d3 0x1a40ab80cd0202 0xe4403987ed020a)) (q (w 0x19a409886850726 0x39407086710cca 0x30440b9891d0052 0xafc15380470ff2) (w 0x1fa43d180ad057a 0x1e3c34d868f0d16 0xe342ce878b0cf2 0x1e0c4b7859f007e)))) (q (q (q (w 0x1c340f0803508de 0x23bc09681fd0fee 0x1fca01ac20d123e 0x1954034c18f016e) (w 0x11c3fc88ef1822 0x131401a81388203 0x38400181310d26 0x167c01f81010f76)) (q (w 0x1e0c3c6896f11ce 0xa410680ad08de 0x7f43fb81e10e1a 0x1fa448f88ef025a) (w 0x1a0412b8a2e8007 0xb5c16f82db0ffa 0xa9c02387f90056 0x1e8c34680030e1a))) (q (q (w 0x43408140358fd2 0x852070c2d705b6 0x40e3408bbb04ae 0x57c04a80930ba1) (w 0x1a643468653021e 0x26c12c81028127 0x24c0ab80cb0216 0x30440b9803501c2)) (q (w 0x1e3c34c86890006 0x19943d1878b0cf2 0x167c1c980730722 0xa9c4e8878312de) (w 0x1c340f080470ff2 0x23bc09681fd0fee 0x24743348685123e 0x15cc2e740358fd2))))))) (q (q (q (q (q (q (w 0x32406682590dda 0x194c1c8803502b6 0x19e434c8c1102e6 0x1e0c4b7859f0f16) (w 0x11c3fc82a713a2 0x7f43fb870d03c2 0x1e8c48f88ef025a 0xf0c4eb40358ce2)) (q (w 0x32402d82590732 0x1be401a813102ba 0x30440b980290ce2 0x167c3c586790d32) (w 0xa9c4e8878312de 0x1c340f080470ff2 0x23bc09681fd0fee 0x1b6a01ac7a3123e))) (q (q (w 0x1a640b98035177a 0xd64778c11054e 0x1ce01f805702b9 0xdec00b82bb0055) (w 0x6542e686c506ea 0x194c12c80970116 0x9c3c586791226 0x69400b402b80b6)) (q (w 0x1bb41f986730692 0x31b420a808d0fda 0x32c01589d707fa 0x56c44f805b019a) (w 0x244c346800302ba 0x9c1c6878b0cf2 0x25bc2cf8073006a 0x11c3fc89d10f06)))) (q (q (q (w 0x7f43fb870d03c2 0xa9c34c891f025a 0x1e8c4778c1102e6 0x12a437640178fd2) (w 0x11c3fc841506f2 0x3142a4866c8057 0x17442e6808b06f6 0x4f41c987ed0056)) (q (w 0xb6c35086730d22 0x44416b82df0576 0x55c02c805b0126 0x11c3fc80290ca6) (w 0x1cc1c6868d0fee 0x23bc60881730d32 0x1fba015c0270002 0x18c24a87f513b6))) (q (q (w 0x2741bd856706ea 0x1fb436284150b9a 0x1a4409e83930722 0x96412b86a1032a) (w 0x5cc01486550ca6 0x11c3fc88ef1822 0x1661c687130d12 0x31b403183f70fd9)) (q (w 0x1644eb809b07fa 0xac0af80cd0196 0xd40008027002e 0x30440b987a300e6) (w 0x1a6434480030fd2 0x16743c586790f12 0x1e0c4b7859f071a 0x11c3fc82a713a2))))) (q (q (q (q (w 0x7f43fb870d03c2 0x648f88ef025a 0x2ea41fe8c490fd9 0x194c0c887f30a4e) (w 0x30440b9891f0caa 0xe02387f911de 0x6243f984170a4d 0xc3d180010fa2)) (q (w 0x1e0c4b7859f071a 0x5cc32a865313a2 0xa9c02387f91822 0x7f43fb81e10e1a) (w 0x648f88ef025a 0x23bc19086150669 0x23bc18d80008007 0x2742000c0030fa2))) (q (q (w 0x1f44000878d0636 0xa9c02387f90006 0x23bc09681fd0fee 0x6243584001923e) (w 0x1c9c48989d11822 0x4b40fe87f70002 0x1fe4153891f11de 0x244c4e883e3008e)) (q (w 0x11c3fc80010e4e 0x4b40fe87f7054e 0x19ea000c91f11de 0x1fcc3e8872709e6) (w 0x1eec0c781810202 0x4b40fe87f70002 0x304402387f9054e 0xcc2000c8ef123e)))) (q (q (q (w 0x17440e782550d42 0xa432984170b9a 0x1e8c0c583368007 0xc2c18b83190006) (w 0x1c9c33c891313a2 0x16cc00082b70e56 0x19543298b1a8007 0x9bc1348bfc802f)) (q (w 0x195405b802b8676 0x5c3d180290fd6 0x18ec3f540038006 0x5cc01587a2806b) (w 0x1fac32a845f1586 0xc3ec40598052 0x1eec3f980290fd6 0x1ce49b8a608007))) (q (q (w 0xc045c0470ff1 0xa451f87ea8007 0xc8c1448308811b 0x1f4404687ba8127) (w 0x19e460940038006 0x5ec293808d8e56 0x19543298255082e 0x1fac02387f90fce)) (q (w 0x9bc4c440958052 0x61419e809784d2 0x419080950f46 0x125204dc0290fd6) (w 0x1c944bb870b069a 0x14945ae84450c0e 0x1fd42568a6100b2 0x3dc1c185810fde)))))) (q (q (q (q (q (w 0xb416981df01ba 0xc7c4c481c70366 0x194c04b83350616 0x1fec02387f90caa) (w 0xa43f580010526 0xc3f987d102ee 0x19344f687fc805b 0x166329830b1646)) (q (w 0x244c2e98563066e 0x105c39587270cf2 0x1e8c0c9801704aa 0x194c04d87d1005a) (w 0x1f9c00180ff0fe6 0xa4c3fd80470ff2 0xb601487eb0002 0xce404a81850f45))) (q (q (w 0x26e01487eb0642 0x276184863d0299 0xc7c0ce81b3059d 0x1fac000809d063a) (w 0xaa04ec00b0052 0x27404a87a3030a 0xa43f5800b005a 0x1e8a016c0030fe6)) (q (w 0x50c1848097012a 0xa43f580010642 0x5c20b808c812b 0x1fac00080970f46) (w 0x92c02387f90052 0x3fc0c98336811b 0x276c52d87ec813b 0xb4416780fb0382)))) (q (q (q (w 0x1fc43fb809d04de 0x52402880490c76 0x404683090252 0x1fe407f80290fd6) (w 0x1f440bb8005008e 0xc3f9802d012a 0x1c9c4898058811b 0x1e8c56a80170ff6)) (q (w 0x67401581d503ba 0x23418e831f0666 0x1fac00080950fa2 0x1fe400187f30052) (w 0x1fe2016c02d008e 0xa43f580471886 0x18c4384862e80b3 0x1e3425e88e70ffa))) (q (q (w 0xc2c02c864f16ba 0x11c3fc86550ca6 0xc3f987d102ee 0x23631b87fa80b3) (w 0x26c01680590669 0xb600187f3005a 0x166190813f0611 0xa4418480b905a1)) (q (w 0x1fbc2568072812b 0x5dc16880dd01ea 0xb414880590fa2 0x1fcc01487eb0002) (w 0x85c584402d8006 0x1fac004863b040a 0x2ab202cc02d0052 0x195432984bd1582))))) (q (q (q (q (w 0x101c57a8ba880e7 0x14c02589db0fda 0x7540e0820501f6 0xb4416782170042) (w 0x403987fd066a 0x16400180ff0fe6 0x1fec016830305fe 0x18ec3fb85b30c6e)) (q (w 0x11c3fc80290fd6 0x1660b983368007 0xa43f582ff0006 0x26241684003805a) (w 0x275a016c0210366 0x262416740738e5a 0x2763a385608137 0x2a062c0b90611))) (q (q (w 0x1faa064c0bb182e 0x38601480cb8c6e 0x1fca080c4ed0fa1 0x64460541038a5e) (w 0x746464105830a 0x1fcc46b80028217 0x185a086c0290fd6 0x922087c2930512)) (q (w 0x2b5c19a4111836e 0x24e0a18092822f 0x7640ee8ad5022d 0xa43f581178332) (w 0x2992096c0010c62 0x16cc3e885cf09da 0xc143fb87f102de 0x92c10f863b0c7a)))) (q (q (q (w 0x2c2418f847d0902 0x194c167809b021e 0x11c3fc80290fd6 0x18c42b1862f0c02) (w 0x17c204dc12d0002 0x1d543f78793126e 0x173c13c82cb093a 0x92c18484790aae)) (q (w 0x2c2418f8617183e 0xa43f586530336 0x18bc30080470ff2 0x1fec00086310ac6) (w 0x262418e83088263 0xa43f58131033a 0x1922096c12d0002 0x50c48987d109da))) (q (q (w 0x842e7800b0eae 0xc1419a82d10496 0x1fc42d9812d0602 0x18ec31b863d0fee) (w 0x1fe401487eb0ca6 0x158c3178601008e 0x26e04d80010c62 0xc7460f81b50339)) (q (w 0xa43f58047063e 0x18dc184812d8002 0xa4416782d10172 0x401487eb0136) (w 0x4c62b2814e8137 0x1fe40ce81b50fea 0x1fac023831f063a 0x67c18580010052)))))))) (q (q (q (q (q (q (q (w 0x180c09841398c06 0x1fdc09c87fa8263 0x18ec31b82fd059e 0x1ff400080290fd6) (w 0x1594045413d8136 0x173a045c09b0ffa 0xcd4438824b0eaa 0x257c0cf85b30a9e)) (q (w 0x194c31d82cf0fee 0x1fac000813d0c6e 0x2d6c463414f8052 0x1ff431d87f70b66) (w 0x4f431b87fb0136 0x53c13c80290fd6 0x22e04580470ff2 0x1a8a0a7c2550f45))) (q (q (w 0x1fb458587ef0462 0x17442b183fd0816 0x1e0c3c586790b9e 0x1f443d184ed155a) (w 0x92c08681890322 0x1ff43298335066e 0x22c3fa87fb0136 0x1fc409e86370a8a)) (q (w 0xa43f585b30c7a 0x7742c9410d8fee 0x4340dc88dd0486 0x22c3fa809b0b92) (w 0x1fac00086370a8a 0x11c3fc863b0052 0x1fec4c780290fd6 0xa43f5809b0c6e)))) (q (q (q (w 0x26e2d889e28117 0x812086c0f505a1 0xcd431d82170472 0xa43f5812d027b) (w 0x1faa096c0e10116 0x4f60458029027a 0x1dcc48984db1645 0x1fbc19d823101b6)) (q (w 0x1fdc3fa800b021a 0x4e40ea81b50366 0xc743e8898f033a 0x4f418582190642) (w 0xa43f5812d0ffa 0x11c3fc808b0002 0xa070c0e10ff6 0xe13b8191020a))) (q (q (w 0x38600080e1059d 0x1fac07083030115 0x14c1fb40e18052 0xbec19a41058096) (w 0x4e60c5802a825b 0xcd419b81d50005 0x11c18182ff059e 0x22c07081f903f6)) (q (w 0xe00080290fd6 0x22e32c87851645 0x3864af85650a9d 0x1eea09ec4250bc5) (w 0x9840d84157831e 0x1fb20d2c7e702bf 0x18cc3fb41c7869e 0x18c20fcc7fb03bf))))) (q (q (q (q (w 0x76c4a1420d8b02 0x8560c7833b0a62 0x180c2b280b50c95 0xb1205ac5b30cb6) (w 0x23542f742178506 0x126c26783f2843f 0xa9e43a82348463 0x2b8a154c3f71059)) (q (w 0x14e442142b78af2 0x67c0f082428577 0xafe4f48a48857b 0x2b72182c0dd093d) (w 0x5dc3cf43178cc2 0x198444c417982f2 0xc6e0148b808633 0x74191c2070489))) (q (q (w 0x4cc3e84331800a 0xde628b87ec869b 0x1a921c1c901045d 0xdfc435439195f6) (w 0xa432d8656877f 0xf8e0148a428787 0x289a140c2810591 0x284018446f8892)) (q (w 0x6ac42b40a1870e 0x11ce11a88c9101a 0xce224ec5b3142d 0x9a419c44a984ca) (w 0x13161a783e68977 0x133e32d840b0eb9 0x1b1226dc8a70c49 0x13bc376454989de)))) (q (q (q (w 0x12e4201457389e2 0x12e627885488807 0x1526301860b17dd 0x164a2c0c4110dc5) (w 0x19ca30ac55b172a 0x1672329c2dd05b2 0x139429346698e9a 0x19ee03e82448cdb)) (q (w 0xfda345c3a916d1 0x1a3e03b868d8752 0x25d2349c17716b9 0xf0a34ccc290436) (w 0x1a92351c5b30cd2 0x1d4c2a746b18d86 0x1b6e21385348d87 0x14d429885030859))) (q (q (w 0x13cc2048adc8dc7 0x166426546e98fae 0x105c33645998c9e 0x13cc56e466d8cb6) (w 0x196c03c8835082e 0x1c2615589248df3 0x1c2e1c483870bc5 0x2ada386c01d170d)) (q (w 0x16145f6477789ce 0x1f6601489c08ef7 0xfda188c3110d01 0x2b7221fc86d087e) (w 0xb0a340c02909ce 0x173a16ec2dd0342 0x64436d486b8b66 0xa40f589c88db7)))))) (q (q (q (q (q (w 0x227e0c88b8290eb 0x322453c1eb05e5 0x6e44c182cf1276 0x18bc1578c1e8193) (w 0x235629c85f2919b 0x238649d82070485 0x1a1e335868700e1 0x270a478c0291121)) (q (w 0x6bc50a49018726 0x6360c68530923b 0x24be2bc826714b1 0x20c249cc6030fc5) (w 0x149429384ab0812 0x2546272864c9287 0x30a24adc34f1349 0x9224b8c223043a))) (q (q (w 0x12ac3db497f80fe 0x2cea4a1c9430a4a 0x250c27987e518c2 0x1e9c20387b29287) (w 0x105c56e47a797ca 0x12ac43349818ff2 0x26e62938525082e 0x18ba4e0c47d021d)) (q (w 0x196c42849c396ae 0x139420488269393 0xa524eac5250a52 0x3943dd429589ca) (w 0x27b63c885d293d3 0x2bfa484c1ab1211 0x2d245d449f98ac6 0x13943d54a07880e)))) (q (q (q (w 0xc5e20483169447 0xa9e0d582a70aa1 0x289e41381330fa9 0x84a517c1b51429) (w 0x84e324864d077a 0x2b7438b83b50995 0x29621dac4e31472 0x1c0a643bd9312)) (q (w 0xc40934a3d800a 0x13fc06b81689487 0x2006400886289ff 0x174a52dc3990b3d) (w 0x43c3174a6196e2 0x29ae14183e294cb 0x1f563ea83930fbd 0x18c2543c55f0fe9))) (q (q (w 0x16cc4174a7794ee 0x35c0904a8b905a 0xa0c22485f2951b 0x4d409b866e952b) (w 0x2b06307862c952f 0x30ca561c2230bbd 0x198c3fc4ac78356 0xa0c4c785ee95ab)) (q (w 0x2bee32e87f295eb 0x1fe2374c6e90f51 0x1afc11a814f829e 0x2c0e46587f695ff) (w 0x2c4640f81eb10bd 0x1eb41cb806b0d51 0x2b142004b1b9052 0x66c13b4ac581e6))))) (q (q (q (q (w 0x62c56c4b1d8332 0x2ca65c687a2964f 0x2ce63f586a90ff1 0x1fe250dca1b103d) (w 0xd343584b3b880e 0x2d360308b4c9693 0x1e8c25584170a45 0x2d9e3fc8bab0ffa)) (q (w 0x22625bdcb051449 0x2e0e3d18b81882e 0x5de3dd81770fa1 0xcdc19a82750325) (w 0x1efc25e88309717 0x1edc25e879e8f7f 0x149429387bf0812 0x1ee40bd87a08f7f))) (q (q (w 0x13cc3f2417982f2 0x2e4627987e0971b 0x17825c9c4e50f7d 0x61419d4bb98bd2) (w 0x1eea5e0c26f1777 0x2f4e3d18bcf82f6 0x19325f0c9471429 0x1fe25f2c83f0696)) (q (w 0x1e8c3e8818515b2 0x13cc3f68409080e 0xc45f4bf78a52 0x12ea5fbcbf711ce) (w 0x61456c44bb830a 0x1943238a5a95b3 0x1fdc0f588cb065a 0xf6c26082250c72)))) (q (q (q (w 0x26aa323c6bf0fd6 0x158c3a985dd0626 0x1d2432345dd8c46 0x1bcc00186a51472) (w 0x1e8c12584131236 0x1f445828ad9066a 0x13cc5fb84f109de 0x105c59287a28de7)) (q (w 0x1bcc3e88b050ff2 0x1bce001889909e6 0xc31a8a0d0ff5 0x5cc0e681769357) (w 0x1bce07f86f314b7 0x225a592c99f0fed 0x3fc52d86f30006 0x296e20388988de7))) (q (q (w 0xcdc19a826f0325 0x2fde0cb81990652 0x2e4c5118beb13a9 0xc9c25d49d58f7e) (w 0x2e4e2fa862e8977 0xb3c24d85570c61 0x17dc3174beb9726 0x2b0c19a4beb97d6)) (q (w 0x2eec5fb4c0b84d6 0x6145424bf784de 0xf342834c118976 0x308e1388be69827) (w 0x9dc0c983250669 0x2bba13bc19b1466 0x844a2827712da 0x30de1c684dc84ef))))))) (q (q (q (q (q (q (w 0x128a0a2c14509b9 0x36c3ee4c3986c2 0xeac5894c439272 0x2b4c34588fe9627) (w 0x2c2c45788ad14fa 0x2792345c59306c2 0x1d7e1698ba50ebe 0xef2517c199145d)) (q (w 0xd0c57743bd83a6 0x296414486310b1e 0x1ecc3da80da95a7 0x2b5a577c7b70f5e) (w 0x9c419a8199036a 0x31260ec8ad6974b 0x1f8c27987070a49 0x11e4559470790c2))) (q (q (w 0x26123f1c36114fa 0x26162b288619122 0xb3c52c81d50669 0x314e37287f0989b) (w 0x229c3e88c5f0dad 0x1dbc19a830b160a 0x89452c8279051a 0x1b5e31987f70006)) (q (w 0x13cc3d18ad90fa1 0xc44c88970812 0x1b946334c5f8fda 0x2eec3e84c638006) (w 0x275c570824b029e 0x1fe25ddc7f90b66 0x1fb40018c5f14b6 0xcdc5e08b0498bf)))) (q (q (q (w 0xcdc5fb8b0498cf 0x1e8c07f851d18ef 0x317c0b98177179e 0x17e452a4c5f81fe) (w 0x161c2c2857914b2 0x101c0018adc98f7 0x18c43178c7b0ff2 0x12b43f784bd0ffa)) (q (w 0x31f63f6822518be 0x1fea645c18518cd 0x53c4f64c8d88ba 0x31f427987d11916) (w 0x1fe420385630006 0x1ff4318862f18f6 0x317c25687ef097a 0x1e8a62fc7ed044a))) (q (q (w 0x5dc5e78c7b9916 0x317e07f8c5f18fb 0x1b5e3198c230dad 0x1e8c323841315b5) (w 0x13bc3a48c8b0496 0x2e2c19a87f109e2 0x226444b86a51472 0x1a5c52c8c890dca)) (q (w 0x14741128aeb0dae 0x317c3f580ff0006 0x1f4420b8c7a8827 0x19f433c8b891776) (w 0x2eac29287310e56 0x18cc31a87f70fe2 0x1b445a546478ff2 0x1b5e3fc814f0f46))))) (q (q (q (q (w 0x2b6e4e88a931895 0x1c9c33e87151226 0xc5429287310e4a 0x1b5c64587d109e6) (w 0x1fac00186470ff6 0x314a209c4130ff2 0x2cac4b246478c72 0x2bac2c38a590bf2)) (q (w 0x9da36bc62f0c62 0xb3c1a388ff083a 0x2594251845509b2 0x2fac1b087e314fa) (w 0x18c45a1820d0afe 0x27b213bc6d70c5e 0xc0a787a3082e 0x1b5c3fc86310ac6))) (q (q (w 0x31f420984ad0fde 0x30f220ec22501fe 0x2fdc52c858f0bf2 0x1fbc36b8277083a) (w 0x104c25686310c5e 0x3fc28e822518fa 0x15f44ba427798be 0x10760cb82710827)) (q (w 0x9dc3fe84bd18c5 0x191e00186468bf3 0x1bcc31f46d7897a 0x12f42fc8ba50dae) (w 0x225a2fcc2770ffa 0x263c2ee46d79756 0x18d44d587fb05c2 0x13c427787710f06)))) (q (q (q (w 0x225c44883fd0fe2 0x17e43fa83190dca 0x1ff425e87eb0006 0x2b643d145dd84ee) (w 0x3fc2ee8177179e 0x192418985488bbb 0x244c24e825313a2 0x1cac393896f0cf2)) (q (w 0x15262d985250e4a 0x13bc18c85810d45 0x1fdc0f5854909e2 0x1ff400185e70c66) (w 0x6522a4c5470ff2 0x12e44bb864b0626 0xb8420884ef0f06 0xc6444b889105c6))) (q (q (w 0x1ff425e898f141a 0x12e4127819489df 0x10443aa82e3184a 0x2244430860b0c82) (w 0x15944548319112e 0x13bc3fd85490fea 0x1fe43fe84bd0006 0x2f3c63b87a2849f)) (q (w 0x1774127817302ee 0x1fac07f851d04ee 0x9de31e8c52849f 0x1922277c24f0006) (w 0x1f8a2a4c60111ae 0x19e455087ed0c7a 0x1fe42d985490f16 0x18c431785630af2)))))) (q (q (q (q (q (w 0x12b425e87ef0ffa 0x18dc31d87f709de 0x316c0bb44ef849e 0x3fc277854982e6) (w 0x1a5c1de44ef849e 0x177617e83348b03 0x18c42c0811715a5 0x17e625e87fd022f)) (q (w 0x13bc2fc854904ed 0x3fc00182250c6e 0x2c1419e40ff849e 0x7ac1c8424f8302) (w 0x3ae0758a0489df 0xcd22a4ca610ba1 0x2f222fccb1d0566 0xcea379c2550f22))) (q (q (w 0x18c40c08b7b03ba 0x1cc660f8a148e57 0x27923c5c565135d 0x127c16980250186) (w 0x1e4607984010946 0x285246bc56513d9 0x30924d5ca59190e 0x26be3d887b30b66)) (q (w 0x1e4625587910fdd 0x219442f883d177d 0x28162d98bf293db 0x215c530c6031769) (w 0x275a595c85910b6 0x1fe43d18761082e 0x92c3b7826f065a 0x289419d830b160a)))) (q (q (q (w 0x1eec0c081eb00c2 0x1fac31987f701fe 0x18d45a487f09717 0x7ac5c587d1062a) (w 0x1fac00186330fee 0x3fc5bd87ba9693 0x2b6a5c5cb49145e 0x1a943c1871d0cfa)) (q (w 0x2bac3fc8891117e 0x2b6e18a87fb0006 0xc5456d808b0ff9 0x1fec5c587d109e6) (w 0x2b6e3f580031692 0x22a25c5c181157d 0x263c5c587f90f22 0x1eec112872b0ffa))) (q (q (w 0xc5a487fb01fe 0x1ff2395cadb0fea 0xc54045864d154a 0x1e0c39587d109e6) (w 0x1fac5a487fb1122 0x62c3db472b8006 0x2b6e5c888968f23 0x156a5a4c5b30f29)) (q (w 0x20925ddc1b503ba 0x224439289430dd2 0x2bbc20b8b908dd3 0x22443b888971132) (w 0x20ec37c87d6904b 0x147441284ab0f52 0x1ebc4eb46f98c36 0x1fbc2558276904b))))) (q (q (q (q (w 0x2bf457580f30ffa 0x29e43f7494383a6 0x9dc57984ab0882 0x16044af87fd131e) (w 0x89431d89430fea 0x1eec31b87fb0006 0x13cc4c0872b01fe 0xc51f8b290fa2)) (q (w 0x1e8c39580ff0f76 0x1cac07f87bb0272 0x4e619686a481ff 0x225c44c84f318c1) (w 0x1efc2798be884ef 0x2244392817904ee 0x9de2fd8bba82f3 0x1cae3d084170fc1))) (q (q (w 0x2052174c2e91071 0x1f5a3d0c7bd095a 0x1caa3f0c7b9095a 0x250e44b889909e6) (w 0xce24c0c6031151 0x24fa53cc26b1586 0x64050493f864e 0x28601482f48033)) (q (w 0xbca17ac02905ed 0xa439042f38052 0x1c8601488c885ef 0x2fc2262c5190989) (w 0x143c3bb45198a2e 0x1ca605d87288eef 0x26a2201c5130805 0x161c49745138cba)))) (q (q (q (w 0x24be32f8c249193 0x1e2a336c50f0cd9 0xa4354478b8cbe 0x1dee1a1877a8d53) (w 0xbe2484c32f1211 0xa423942f98052 0x26a63318b4a88e7 0xa52561c6db00f1)) (q (w 0xa435842958cba 0x144628889b88d63 0x2d24dcc0291525 0xa458d40b58a72) (w 0x2c6e0018b389527 0x2bfa063c029018d 0x19642a44aff8006 0x2ce66238b3e8a93))) (q (q (w 0x100a10bc029042d 0xcbc16e44038cc2 0x254632e895085bb 0x229a28bc5171875) (w 0x198c50348a78052 0x145628a876a940f 0xa523aec65b0eb9 0xd0c21e42958a1e)) (q (w 0x219c4f68858887b 0x1dae20b8aee8a1f 0x173c20b85b30f61 0x2d843d249ed8ba6) (w 0x15944d44aef903e 0xfe44b483fa9353 0x2cfe2d9884e92d3 0x13d43118b710c95))))))))) (q (q (q (q (q (q (q (q (w 0x22c17088851226 0xc5450687971472 0x1ae25a5c6030052 0x174c305860905c6) (w 0x182e31186290b9e 0x165e38b89910b2d 0x1ae61258c0b12e9 0x92c1fe85630bc9)) (q (w 0xd3c39084c50a9a 0x9fc3a94b7180d6 0x17bc2da85b7088a 0x180c29c8a1715e6) (w 0x1e5c3b386570e9a 0x1d4e07f87f2888b 0x192c27b84f516c9 0x1f442d98aad05c2))) (q (q (w 0x1fe42b787f70f76 0x263c44a862303a2 0xc44887710f06 0x1f445a580348adf) (w 0x1fec2b787f90f76 0x188c43987f88adf 0x15bc3fe48738ee2 0x2d9625887ba8adf)) (q (w 0x15be3fe856f0fde 0x111457989370fd5 0x1fdc00187f512be 0x37c07181ec888b) (w 0x25d424a824b0722 0x1564605819f0692 0x15143fb84450ab6 0x7442b187970e1e)))) (q (q (q (w 0xb8444887710c46 0x1fc206fc003112a 0x1fac31c80e39372 0x22443c180df0c76) (w 0x28e438b86a50cfa 0x263c3dd87d10006 0x1fbc5b287fb0ade 0x1d4c0c4818f0ffa)) (q (w 0x71e0e387f481bf 0x18d43f58b890fe1 0x19f431987f70c6e 0xe463e880030d4a) (w 0x37e3a9818901be 0x53c5dc8b710fd9 0x153a222c7a30496 0x8ae29c859d0456))) (q (q (w 0x45e06f8225022d 0x285c19685b10889 0x11163fb895f03d6 0x15be31785f90e61) (w 0x26e43f886390889 0x1c7433e8783062a 0x240c381873f0e9a 0x1fec3f587f50fa2)) (q (w 0x195c45f86a51122 0x25040c88189022e 0x45e3a9800301be 0x53c3fc856310d5) (w 0x1fdc57584458c62 0xc31d86570cf2 0x45c3a980df0322 0xcb42bc86b890d7))))) (q (q (q (q (w 0x18e43fb81eb088a 0x1e0c18a89b90fe2 0x1f4433c871d0cfa 0x1a9444887fb0fd6) (w 0x45c4358657117e 0xc06f81910312 0x1faa06fc7ef0ea6 0xe4208bc7f709de)) (q (w 0x37e3a980df0312 0x1fac0a781eb0271 0x1ec21c8c0030fee 0x11160f58b1104aa) (w 0x21c44b7822b1121 0x8ae2d9892f0eaa 0x23a4277ca9d17f9 0x2dc64dc884090d7))) (q (q (w 0x1f4a5c4c02912e5 0x15225e7c81709da 0x2ada2a4c3c30cf2 0x220441184491712) (w 0x13725c4c7e51096 0x37c19b4be9809a 0x1fec080808a97d7 0x301c0454bf18fe2)) (q (w 0x9a6134833a97e7 0xcdc185800317e5 0x1fec3fe80df0ea6 0x13e4216853497ef) (w 0x26e43e8418d831a 0x10b63f887eb160a 0x87418e89f30339 0xbb4608832897fb)))) (q (q (q (w 0x2ff410e82251466 0x37c19d89f3066e 0x23243164c1197ee 0x26aa316c2ab0566) (w 0x304431686310af2 0xcdc19d8bfd13e6 0x18b606f822517ee 0x2fba5fbc5b3125d)) (q (w 0x16cc24e825311a2 0x1aa620586a884a7 0xc2c06f89ff0721 0xe463168beb0c6e) (w 0x27443c180031121 0x20741928635179e 0x18dc10e830b033a 0xaa25e7c62d17d6))) (q (q (w 0x18242a483fd07ba 0x4cc265864d071a 0x8d4422806309da 0x251c3ef819f0c6a) (w 0x7ac0ce829d064a 0x1c5c481832d1002 0x28e432b86a50f06 0xc2c5e780291122)) (q (w 0x89431b83910496 0xaa63168beb043a 0x207c58880290271 0x18dc125830b0552) (w 0x18b4319862d17d6 0x2e7a09cc0df0676 0x32c31642a98266 0x2db422583b88723)))))) (q (q (q (q (q (w 0x1ac0338ab714ae 0x67c422823509da 0xc944a387df0c6a 0x7a441c819d0f62) (w 0x1c5c481832d03d6 0x28e432b86a50f06 0xa4185862d1122 0x37c19d821d0496)) (q (w 0x18cc5f5833b04ea 0x18b409c80df11d2 0x12c43e440678722 0x9843f340df9072) (w 0xcb60d78ad68273 0x4e419a81990fce 0x2d5410f439180ce 0x180c2d98539033e))) (q (q (w 0x221c06d41318262 0xa43f543b9925e 0x1c945b387f287bb 0x6bc491444b9122) (w 0x18b6148800a8a93 0x1edc288841700e5 0x215441f886710c6 0x213c3c18aac80e7)) (q (w 0x1be4448885310a2 0x5cc3ad80730006 0xee2288c2650496 0x21341dcc5b30c06) (w 0x1ec64298851109e 0x315c3d880030dad 0x16cc40f46d78496 0x1eda3e4caef103a)))) (q (q (q (w 0x215443388630542 0x14440c08c570dae 0xcd40b9824b04ca 0x1f22150c0670fce) (w 0x1b5e01485118c7a 0x22643b8876b0ff1 0x315c3d886d71122 0x1b5e132824b02e6)) (q (w 0xcd4132824b0a21 0x13cc20b8a668a23 0x1f5c3d485b30aca 0xd2c41d8839106e) (w 0xcd413285110956 0x18f440c4511944a 0x2fda288c7e70a22 0x2144427884d0eaa))) (q (q (w 0x144401486f91122 0xa840b986d7144a 0x1f9c19a82650496 0x6043e742a180ce) (w 0x1cc2d98b8d16c2 0x20fc43388630f6e 0x92c13282a110aa 0x19c3f38173066a)) (q (w 0x14460dc85928543 0x1f9c1c885450542 0x26a440c42a180ce 0xa440f881b0f4a) (w 0x13943b588468daf 0x224444b88990ee2 0x21323d8cc5702e6 0x1f2642988511302))))) (q (q (q (q (w 0x5cc62b86d70f62 0x205425588188f63 0x1f6a400c0290dae 0x214c42088190ea2) (w 0x28943a8c6f9106a 0xcd412588010f62 0x60462047b182e6 0x5cc3d386e91132)) (q (w 0x1ec631c87b08dd3 0x2b743e78a251719 0x1edc01484171132 0x208c42a883f10ce) (w 0xcd4132863b0f62 0xa8403387e702e6 0x205c25585148f63 0x145640a88211032))) (q (q (w 0x20d2374c0290dd1 0x145401486e90896 0x9e4005807d0ffa 0xb3c085853f01ba) (w 0x28c12e819d1306 0x14dc2d589530486 0x18ec0dc85930c72 0x19c3f382a10f62)) (q (w 0x25407d42a18722 0xb3c16881b70472 0x20ec25887ca8897 0x9744c4844a8a2b) (w 0x20dc25887c68897 0x1ba630187fa8a7f 0x1f9c1c8844b0669 0x112e03382a1031e)))) (q (q (q (w 0x207c40d84b10771 0x20743de88151042 0x1ec618a8b2a8773 0x1ec44978a051151) (w 0x14fa3e5c0291886 0x1fe43e580df17ee 0x22443aa87710f06 0x1ff45ad83b90052)) (q (w 0xa840c781890896 0x1fd437488a88773 0x1f32225c0290ff2 0x2f923e5c7b91136) (w 0x1f2c25887d7062a 0x174c1fe852f09be 0x159444887550f06 0x112c29f85150052))) (q (q (w 0x1ff45ad844b8fd6 0x63c0c483b90c76 0x14443f343b98542 0x3ea3e6c5450a2b) (w 0x260c167810b0176 0x6e428885ab12a6 0x63c1dc87cd0fce 0xa861c880670542)) (q (w 0x1f4c25585b316b9 0x207440a881f1032 0x1c1c42943b98052 0x2142383c8a9131e) (w 0x2cac62b870715b6 0x1c1e1dc88910f06 0x13d445487330c49 0x21dc04586030b66))))))) (q (q (q (q (q (q (w 0x214c42887db109e 0x2cac383818b0df2 0x22443aa87710f06 0x2d7c58281730772) (w 0x1e443e747078616 0x22444738b5d002e 0x1f9432787830f1a 0x2c1442a8173171a)) (q (w 0x20fc43388630b66 0x117a00bc30b0e0e 0x20643e984ab0c06 0xa45af88151042) (w 0x2d2c3e2445f8616 0x1dc46218a3b10a6 0x315c3f587f91122 0x18e43a8470782e6))) (q (q (w 0x117c383818b0ea3 0x2e2222fcb0502e6 0x1c1e41f88690c72 0x5c31d845f160a) (w 0x6e44a38ad6802f 0x19c3f3801708bf 0x22a200bc2a10722 0x1f1a3c6c02918e2)) (q (w 0x310c3c6885b1696 0x1e3601488910ee2 0xb8425b84bf12ed 0x1f04325862504b2) (w 0x15945b2834b0f52 0x1dc43c1878d0a7e 0x1fe43f580291122 0xc2c5af87fd0896)))) (q (q (q (w 0x112e06487e68697 0x6240c781910696 0xe441508333002e 0x19c618801780ce) (w 0x1f9c1968b5e8543 0xe46150831d00ce 0x20643e986930f79 0x2e3446f453f8052)) (q (w 0x24e4325469390aa 0x1fcc4488a3b0f06 0x1a4c0b985b10a7e 0xc2c0b989630b62) (w 0xe444cd8c570666 0x67229fc0170542 0xc94193832d865a 0x19c3f3845f0a7e))) (q (q (w 0x1c2c018453f8542 0x1d6c3c2864e8d27 0x16c411189790c72 0x604023899b12c6) (w 0xe443f3845f0a7e 0x19c150830b0666 0x17a437b4391802e 0x305c4e7808313ee)) (q (w 0x24ec2c482fb059a 0x6bc4b389750486 0xc7c5af845f0a92 0x6440c78189124a) (w 0xc543dc42cd84ce 0x205217dcab90962 0xbee17d87d7062a 0x17a429fcbb30bc5))))) (q (q (q (q (w 0x169c085808313ee 0x152612182471276 0x1644500834318e5 0x16262f485e30dba) (w 0x193c32584ed1271 0x31e22d3c64b1092 0x169412280830012 0x1c242a481b70b12)) (q (w 0x258c111832912f2 0xb34150845f1336 0x63c0c887e704ce 0x19c00b83910312) (w 0x1f9c607833a802f 0xcda150c067002e 0x1be43f942cd929e 0x2ca43f943919002))) (q (q (w 0x21545c6807288bf 0x1d42039c45f0722 0x1cc383845f1002 0xcec1258265059a) (w 0xcec12e8261150a 0x5c03387e70542 0x984132834a80e7 0x19c3f382cd066e)) (q (w 0xcdc582801700e6 0x5c03387e704c2 0x14d422981268697 0x9843a583288723) (w 0x2d3419b825d04ca 0xa843f3826100e6 0x5c1a5833700ce 0xcea039c0170676)))) (q (q (q (w 0xd2e3f382a184ce 0x5e033801700e6 0x182a039c9190fcd 0x1f143aa877110ee) (w 0x225c44888510f5a 0x99436b86350eb6 0x5c31b8c570fce 0x21ca229c24b00ce)) (q (w 0x34415a88910c02 0xb3c16881b701f6 0x1b5c2298919051a 0x1f9c132824b02e6) (w 0x315c03380170c6e 0x1edc0148b8088a7 0x114c42a88671046 0x1f9c132817318ae))) (q (q (w 0x114e03380170c6e 0xbec06f899f0c95 0x1dc43c184d30c46 0x15042ff88910c02) (w 0x6dc07d8633017a 0x67414682cf05a2 0x1ff41eec7f507ba 0x97413084530312)) (q (w 0x19c00b86370fce 0xe2c4b4839688a7 0x15441fe84170692 0x134e4d785650ba6) (w 0x1fe42698b4910ad 0x22443cb875513b2 0x18cc15a875b0c02 0x8f408e81190c6a)))))) (q (q (q (q (q (w 0xa3416782d1033e 0x92c0b9880100e6 0x1f9c130858d04ca 0x60403380170c6e) (w 0x1ce3fe8453031e 0x14440dc85fb059d 0x5c3f3826100e6 0x1f72039c33300ce)) (q (w 0x226451d87af030a 0x1cf45c789d08233 0x37e06f82fb023b 0x1fca15ac0730669) (w 0x1b1217dc7d11476 0x95c0ca83bb082a 0xbee0b982fa8777 0xbec0c28b830fe5))) (q (q (w 0x213217dcc5702e6 0x1fe208cc1730232 0xeec30542fb85f6 0x1fdc3d189d10e7a) (w 0x1e0c3b8875505c6 0x159430487bb1122 0x37c4c288a9054a 0x1fd43fc87fd0aca)) (q (w 0x1e0c17d81890322 0x18dc31980031122 0x37e15a830b002e 0xa9601483b91045) (w 0x1a6448872500d1 0x20ec42884ab1285 0x6040c5817300d2 0x2e344e84069831e)))) (q (q (q (w 0x1a442a886710c6 0x63c15288910f06 0xad418580df0302 0x5cc00b86370c66) (w 0x19c3f380730192 0x98412e88f880d3 0xcea039c33b066e 0x9741ee40df84ca)) (q (w 0x1f9c034833b04c2 0xa9600b80670c6e 0x16cc5b686351101 0xa9441188630fca) (w 0xc44887830c66 0x1f9c03980170c6e 0x219a15ac06900ce 0x2432152c2b5054a))) (q (q (w 0x1cc15242b5864e 0xa9603480670fce 0x6e419c893b17a1 0xd0c52142fb859a) (w 0x2f742ff863508c6 0xacc14682b101d6 0xcec1328261066e 0xcec130825d033a)) (q (w 0x1a417d8541054a 0x19c31b87e70c66 0x309c4bc4069802e 0xa9613389251336) (w 0x25e4158c1d911c1 0xc9c49242fb92ea 0x1f9c13382fb054a 0x18cc03382fb8c6e))))) (q (q (q (q (w 0x32200bc01700d2 0x19c00b87e704ce 0x18cc17d401780d2 0x1fec11587f680cf) (w 0x1ff43fc87f50aca 0x21c454082ce80d3 0x1f9a115c75504f2 0x213a17dc24b00d2)) (q (w 0xee6429885114c2 0xee41ddc191029d 0x22443c1806901fe 0x9543db43dd8006) (w 0xf7442a88670322 0x3fc03483350616 0x1f9c17d833b05f6 0x180c43b84da80d3))) (q (q (w 0xbee429885110aa 0xf7631b863b00d1 0xb44169828914e5 0x3843fa44158e36) (w 0xb3c070c19f0ff2 0x276448c828908a7 0xc7419644d38f2e 0x1ff438d84d3066a)) (q (w 0x18ec31b800307ba 0xf763a987e6865b 0x134e50a81d51355 0x16cc463822b125d) (w 0x206c30185390aca 0xa4410881f103a 0x46643c81188457 0x159449789ed167d)))) (q (q (q (w 0x136e44887550232 0x152640d87b10fb9 0x6242a48c05125d 0x22443c1875509b6) (w 0x9e451c89910a1e 0x114c19682650496 0x8ac3cb89d900d2 0x2a26dc32d0496)) (q (w 0x174c54583fd0d1a 0x16262b2892f1792 0x136c19b80e1128d 0x2464115879713b2) (w 0x38619680690496 0x18fc37a84c10731 0x79c0f785690d42 0x1d342e7859b081e))) (q (q (w 0x133c14e86a30eaa 0xa41e185b30eba 0x6743db853911e2 0x219c42e882310c6) (w 0x99412e80e110d2 0xcb4034824b04c2 0x2074098881a81c3 0x4c60148821103e)) (q (w 0xb2c06184a50aa1 0xaac50a829b033e 0x27642b2845303df 0xa6e18581310f2e) (w 0xb3c236819f0d85 0x14e413c827f15e6 0x22c32585b50b6e 0x20f442f850f103e)))))))) (q (q (q (q (q (q (w 0x2764595829b10ca 0x28e43cb87831322 0x4c618581311122 0x153c2b485671145) (w 0xedc0f38be1033e 0x193c2ce86070c0a 0x1e0c39f874d0c96 0x23c41e185b30a72)) (q (w 0x219c42e882310c6 0xcd4185813110d2 0x26ba098c017065a 0x26442a4850f0b12) (w 0x224451c87550f06 0x246411580eb00c2 0x100413c82650496 0xb4c31f823d036e))) (q (q (w 0x4c403480e101e6 0x1a63fe832d002e 0xedc23a86071145 0x38618a8b6d0c96) (w 0x27442b2811d0eb5 0x105c51140f38616 0x6140c487f3023b 0x27442b2873d01e6)) (q (w 0xcec19a86350616 0x1fdc2d9892f0496 0xc44887550f06 0x1a63fc87f500d2) (w 0x1e7a079c32d0fd5 0x462098c4bd082e 0x1a43fe41198312 0x1ed414a87aa80d3)))) (q (q (q (w 0xa43958417062a 0x214c5b887da83cf 0x12f40c587ca8457 0x8ac293852503ce) (w 0x5cc03486390eb6 0x1e0c39286a50cfa 0xa451c87171122 0x2c7426941e781e6)) (q (w 0x6640cb8328852b 0xa5419a81ef14b2 0x4cc063819c83df 0x97413087f109da) (w 0x1fea063c1730666 0xcd45f081af085a 0x7bc31c87d1018e 0x19f41e1873f0aca))) (q (q (w 0x1c5c44887830d4a 0x6443fa80291472 0xcb4034801703ce 0x10e429a40c781e6) (w 0xe94600822a83cf 0x16bc522800b02f2 0x1e0c38b85a70b62 0x1a944488a390cfa)) (q (w 0x99411c86390052 0x10040868a5905aa 0x8740ea83290556 0xcdc19d830b17c2) (w 0xcb42a18069002e 0x31c3fc40f381e6 0x31e034863301e6 0x222a079c4df0115))))) (q (q (q (q (w 0x180c2b284bd082e 0x206c3de88190f4a 0x66448e41799042 0xc9c12e83348457) (w 0x174c098876a852b 0x67419283350496 0x3fc3f3822b052a 0x4c644887710aca)) (q (w 0x12fc25b89770e65 0x1f2430182e305c2 0x4c417d88530f8a 0x224433c85650f06) (w 0x5e401483c30232 0x5cc0c481850302 0xc9448b84d28233 0x46419b833b064e))) (q (q (w 0x31e3fc832d018e 0x31a08cc1890fe5 0x1a63fe80690c66 0x26d461c81d90d15) (w 0x133c3f640c79616 0x6443fb814f0f46 0x31c00187530263 0x5c034863b0a8a)) (q (w 0x3220bcc7f90fce 0x15140bc85111776 0xee20bcc0690c76 0x1f6c40c83150f0a) (w 0x3fc2a280c70262 0x1fec07187d08263 0x28e433e87830e2e 0x38e3f586a51122)))) (q (q (q (w 0x5c4a581310c72 0x4c60bc87e700d2 0x38a14dc2550d51 0x14442a286390006) (w 0x1a40bc8a2f0262 0x102c58d40e38ff2 0x1fdc0a787a30fda 0x13b41544131978a)) (q (w 0x1fac3fb87d10fe2 0x18dc3f3863502f3 0xaa63fc80e30c66 0x3242fd82610b25) (w 0xaa416ac1b9059e 0x79a071c06901c6 0x7742ae835d13fa 0x9bc19d8a33036a))) (q (q (w 0x31c3f38753033a 0x1a431d831d0a8a 0xcdc19d821d002e 0x45c3f341e781c6) (w 0x45c31c8bf0822f 0x79c4a58be1033e 0xcdc19d830b0496 0xc545f8411781c6)) (q (w 0x18e40f3c7eb0fa2 0x18d40bc87f884df 0x45c31b87e70c66 0x45c166833a822f) (w 0x133a071c06901c6 0x20a442887ad0ffe 0x1f9c00180ff109e 0x31c19b8189030a)))))) (q (q (q (q (w 0x18ec31b83210a8a 0x45e0718069002e 0x1f9c07f811901c5 0x1a451781cc8553) (w 0x45e154811701c6 0x213a098c1310ff1 0xb3a170c8191526 0xcec51981b504ee)) (q (w 0xaa408b8c6700d2 0x984064411781c6 0x1e8c18b87ec84ef 0x5bc26f80030fe6) (w 0xab403e80490086 0x260c1678a151406 0xccc13281730312 0x18ec4a98243059a))) (q (q (w 0x144407185450b56 0x1a400b81b904ee 0x1a408b82d5022e 0x7644ba40698ffa) (w 0x74c52c82cf04e2 0x257c2f782790c76 0x26443fa87fb131e 0x1a4023863b1472)) (q (w 0xdc462485e281c7 0x30da08bc19904e2 0x168413bc1290882 0x14e40f586df15e6) (w 0x28e43a486a50cfa 0x79c18a80f30052 0x1fac3fa87d10fee 0x11c3fd87e70c06)))) (w 0x11c13783dd0312 0x3fc03487f30312 0x79c0e30fce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491007),(1,63),(10,59485062437019035034756677438475403335),(11,1117010367614025822),(12,114910240563337),(20,516155),(21,12550668433),(22,842273747176317063),(26,1925178),(35,1974335),(44,1540129),(48,12147990681),(51,1117026314425778222),(52,1117024661265186910),(57,11745362077),(60,1835103),(66,113261375783055),(67,12618009843415447429145),(69,4464630031478080127036),(70,1532018),(73,6899906541816393212043),(74,846779546565165203),(75,842273747646161041),(77,9150670554527931367533),(78,1089998116705755302),(80,1414163272303001626),(89,9150639029324163661929),(90,299616250293822049564072837167),(91,12987232991551754608734),(98,6936818042713054306451),(99,74962330121229603585056975),(100,127005875372207),(101,1990714),(105,9187568551774012473544),(108,16711590067),(109,13872496542763753201752),(111,11745362065),(112,4237634337858100592877346213997377552313024541),(113,614091407983979849068739297374),(117,100617461899411),(121,5030636814204615309078979175981150),(127,824229107063308335),(128,10469744731),(129,14765654112),(130,114363102224523),(133,12282093703),(134,118209782366355),(135,1103498469489172659),(136,824254950485901447),(137,12148170912),(138,132506252378321),(139,1090003614934950057),(140,10805813344),(142,8043428996612623147089),(150,102816351125675),(152,8855491110955570561071),(156,11879653422),(158,1085495068646301872),(160,1040449725315235974),(162,8117553796212875042955),(165,102265051635847),(167,131951059410991),(168,123709286916303),(171,15100813336),(175,127005338452137),(176,134702456807590),(181,8523413693231168536710),(184,1121523862846480534),(187,85772108308513),(188,8634058113479888216111),(198,1013430323420274833),(202,222104838832168),(210,127005002899502),(216,1040428282691272873),(227,126457662332999),(230,11275600029),(233,16174768301),(239,1990762),(246,32340684347767820887670790),(247,3992162823749666370894280884353411885082411111),(252,933994),(261,133605361377415),(262,16711999657),(265,7707632597100673135379230344486984),(266,15100879001),(267,11437499272096421175318),(271,38689906390266571559239730),(277,1089973376687399081),(280,8154447287109476278470),(295,96768298819737),(297,517290349550164463064450039035320150122540),(308,11611144337),(310,132503232192657),(311,73148682894155009277804606),(313,1878071421143187548),(315,990912320115400731),(320,93694038682141518159069203),(323,14352080331592878678034),(330,11745468573),(333,34156102363161857339039758),(336,16174669984),(338,74962293200719305961234588),(339,257522660594037597616292093966),(344,70730757467960454830981289),(346,96218878574749),(347,75264524642109965081100456),(349,8486484121854260568154),(350,96768767647783),(351,995413728840712327),(366,11437526291494759424041),(368,4746638506658633277096109250314287),(372,8634085150470546735193),(373,316946806159533126414877982790),(374,16711655605),(375,16309338339),(377,1414163272303001642),(378,1414163272302936090),(379,1414180314733232157),(380,4722789853673566847002),(386,14430126103),(392,14314948153214964662301),(396,36573585135079581041541152),(397,11437499272096421175334),(401,70729023428980979902038154),(405,1414162722278776874),(408,70729023428980979902242951),(415,136904768463029),(421,16174546990),(422,85768014356507),(426,13208413748962376736809),(429,1085481323139809415),(434,1040455772629557383),(436,13355924648408021327914),(444,13825204315),(446,127243279833567804797796360),(449,91282532736386614472073254),(455,792729752087707787),(456,68008276179991720438661254),(458,127007620407462),(459,8265069165717538734161),(463,8671005660219488985293),(465,8966135550450710519986),(467,1094498968359288949),(470,10805715040),(474,316941969976580760890507526170),(477,1080987616431972399),(478,8892366574258918637736),(479,1094495120404390089),(485,12618554794363924963398),(490,68010231737543660301041803),(494,1008906933522923614),(497,4722789854223926706202),(504,13688060625574446301264),(513,12987052816778052313120),(514,8855486620551492485288),(521,8892384612846214152361),(522,102816619552918),(526,132506856513705),(528,1121528814205788361),(529,35063091988392191936053318),(541,1080987069898670224),(542,1008923428546789520),(543,72543814313632103021019278),(545,1925210),(546,594281947880267333963476230187),(549,127005875372078),(552,1040449725516931207),(559,123155772473377),(567,111829918476942290041921591),(569,747786514375139103323181146126),(577,113811198722191),(581,36574249222369283047620663),(583,132506990542897),(590,13355951674954057474095),(595,1824024375511933004),(596,103365838373009),(599,123709018448075),(604,222657614946376),(605,11611119761),(610,12322888959833724805134),(615,34156102430726847872761873),(619,7933036814229268979851),(631,132503701880992),(639,66196547657538609962229900),(640,121510733349021),(642,123709890822301),(644,123160135155868),(645,106389641527148872540094481),(647,916150591401302634678472015922),(648,74962256293718160435437736),(649,1711431637323751453),(650,74962256293718160435380270),(651,12765628834750780792858),(652,12322906976431257542726),(653,14462679751585358856270),(655,113809252540462),(661,96768164479022),(671,72846267097939996992471174),(681,981870491076845706),(694,930969599633468175430514532391),(695,616567288431679147526577307792),(697,224306882388040),(698,16174669885),(701,1085496168560730313),(704,9187564042673941045422),(713,9150666051479267508390),(715,8458081752435895626034420575330386),(716,63145347830451359732031829871780257818),(733,113643749955257346237980728),(734,3911169165215450349574),(748,8892398111550401233038),(750,12550824112),(764,1103513862249234576),(776,1085491219952951499),(778,74962256293718159898493070),(787,75264672265609850461593800),(790,842273747645841542),(803,129199126544416),(809,1842038771873669164),(811,233105055793214),(818,213856219643910),(819,8486466158039661658246),(820,1914089222441812010),(821,218254266155014),(822,12987016787981838319633),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,91277847263391892178780174),(827,8892344073854645821638),(828,3481969),(829,932341891634380939),(830,3547451),(831,1103514961828012178),(832,316941969976580762539573641245),(833,216057524879400),(835,2877773149089082458118),(836,3514641),(839,986402681496150155),(841,8892123369431062618246),(842,3318043),(843,16712081577),(844,75264524655624065786445995),(845,3547421),(848,218256548134952),(850,237503102304318),(851,136905372369068),(853,218258695880776),(855,17531121683048928624328710),(856,4722789854223926640666),(857,3318091),(858,3383599),(860,132506856521777),(861,166584602312766),(863,3547439),(866,222656742391880),(867,3023159),(868,1630414672786972770),(869,3449143),(870,3547447),(872,2039913),(873,3416379),(876,1085481323207401670),(877,15101190289),(879,11585037195888474431514),(880,38884584388056541050793358869004468358),(881,123705796829329),(882,436899197540089888),(883,1612398074985767010),(884,16241336437),(885,100949254004974105169363023),(886,224306009833544),(887,111230362982076263191945324),(888,2842959),(889,316946806048807612779791245329),(891,74962293200719307437859016),(893,74962293200719307437867208),(894,3383631),(895,56826413405907541311045770),(897,3481935),(898,3514703),(900,132503299317935),(902,1049465169229701263),(903,3449175),(905,3514711),(906,3383643),(907,3416411),(909,12550791341),(910,3514715),(912,11142315338119512449038),(913,103915929870504),(916,6936818040514165268627),(918,3023201),(919,1085489020191482032),(920,75264561576132708438302900),(924,316946806196426614562297086022),(926,4169446102999400841278),(927,3481959),(928,933978),(930,198465338834984),(931,16242204859),(932,3416427),(934,3481963),(935,118210788909194),(937,1008906930435637295),(941,123159933321309),(942,4169446097500903030832),(943,4908912639373555927299068930474130),(945,16376463480),(946,936862532081139847),(947,3449203),(951,16174710961),(954,134706416476340),(955,12765583798204147130397),(957,1121528813467541680),(959,8486488679886492393677),(960,15975159621799385645078),(963,70730683825120790760251596),(965,111225640025575111036100625),(969,3383667),(970,4722888959806357078078),(971,230906032537662),(972,8634058125577939419334),(973,316947410474810426097557692478),(974,1085496168627699916),(976,7896044216647773003834),(979,1080977169931051089),(991,58491062362195244701993486051009331232),(999,1117015863091470423),(1002,8634004053787322966044),(1004,11585073225236054728730),(1008,7895909108658951888924),(1009,9039994594235728453839),(1023,8264925050529462878257),(1028,8486511180284925698087),(1029,8486321992267675230262),(1032,1116992770998689846),(1042,7464521014881219497644534560202800),(1054,1090003059340124272),(1072,38690090808160015501213752),(1077,16174768288),(1078,113813011112078),(1079,968358042658816138),(1080,3383655),(1082,38689574254271261716135983),(1084,9150621011629736509529),(1085,9150666047626010296409),(1086,783720353071489158),(1087,70730204160228680669446282),(1089,136349643186265),(1090,3449209),(1092,851283146192576679),(1094,13872496542762679066649),(1095,83022926962826),(1096,227057741840446),(1097,3088695),(1098,38690090862203211029659704),(1099,38689205319407381657403424),(1100,38689205319405182097276960),(1101,14020070494802264154141),(1102,36574286196931022469922886),(1103,123709823770769),(1104,131951059804241),(1106,316947410622438425180156444710),(1107,11585037196439035723823),(1109,15200693644017212915768),(1110,1117024664621293736),(1111,9150666051479267770566),(1112,118211460325511),(1113,13392912720395093475376),(1114,116562259992721),(1115,954876934080757899),(1116,91277699689437103546294314),(1117,14020102020550418202669),(1118,13613976375965979590694),(1119,235304079048766),(1120,114363101986887),(1121,103365838463143),(1122,118210788794503),(1124,9187564044322940010673),(1125,11142671185715952746510),(1126,9187568551774012203175),(1127,1085481323408703627),(1128,1711434386102509621),(1129,132506722082992),(1130,13651108587333000773682),(1131,316949224232528776009104212016),(1132,579422437386256546727319519370),(1133,15101296793),(1134,1044962122311065775),(1136,8633913992795529773222),(1137,132506252337312),(1138,3121523),(1139,3514721),(1140,16174620832),(1141,132506252288160),(1142,14631485535),(1143,12483739711),(1144,227057741840443),(1145,102814874558598),(1146,2892123),(1147,2842939),(1149,102266662289564),(1150,1013431426891784399),(1151,1040449725382910154),(1152,109411771653779054783848495),(1153,3481903),(1154,14362984543),(1155,38689611147776452572176413),(1156,38689426680315922522431502),(1157,792729753295634571),(1159,136345952133207),(1160,2892119),(1161,3416445),(1162,1103505617925578959),(1164,12081045679),(1165,213310893555784),(1167,12215238719),(1168,120410952876179),(1170,16174776495),(1171,18136064257745605194104854),(1172,986402131471908998),(1173,9187582064222363164845),(1174,12617900201),(1176,1040449725382910094),(1177,1508763056686546982),(1178,16644833409),(1179,12550070355),(1181,96768768655499),(1182,2039968),(1183,132502762291357),(1184,16711950489),(1186,7674777888649368436870),(1187,103916131229862),(1188,1121529914053157077),(1190,132503232192680),(1192,1711431636585504828),(1193,1040432130981970062),(1194,96768634388637),(1195,8892344067255361183910),(1196,13208413754460270542886),(1197,108202661326189092844003375),(1198,128650578813027),(1199,133056611278947),(1200,8634085096041432768608),(1201,9150670557827942449320),(1202,134702658117778),(1203,100617059377294),(1205,131957301846188),(1206,1080987070167130256),(1207,3383659),(1208,1121528813870096557),(1209,190773858123838),(1210,1085496168627437740),(1212,74962293200719305290121384),(1213,113809252556943),(1214,1049465171444646094),(1215,932341341542989959),(1217,127005875363990),(1219,38690090862210908685041720),(1220,842273747646120104),(1221,1918659564040838266886),(1222,1558298803491651610),(1223,16643956851),(1224,3416435),(1225,1666398390298755122),(1226,132506990543023),(1227,8633913992245169733770),(1228,837768498549981340),(1229,132503634780316),(1230,93469629595694),(1232,132505379938511),(1233,16375521395),(1234,13208332681418425950255),(1235,3121467),(1237,73148498426729119549341864),(1238,1058466322848465038),(1239,7464521016090145384820854793568272),(1240,1085491219280551951),(1241,8523413684433464967302),(1242,1040455773166624934),(1243,111225898279992692725645329),(1244,7708172398800219968447085843800093),(1245,11142585555746422120462),(1246,103915594293390),(1247,576949579437753854169768378502),(1248,1103503417291497651),(1249,136905439813821),(1250,1103514963975757970),(1251,1085496166949920910),(1252,131956428775520),(1253,123709756661920),(1254,132506252443855),(1256,1711429987989159996),(1257,118211393167510),(1258,58491062391922126438627389958469173280),(1259,1657386792460615728),(1260,3449191),(1261,1040449725315760270),(1262,123709890977992),(1263,1925234),(1264,69823804979453883109982342),(1265,9150670557827942711496),(1266,599232499111764944048062873734),(1267,1896072624640639014),(1268,83568722632727),(1269,113643749955257344492765209),(1271,16711065705),(1272,279805884750263087619675389990),(1273,16711557289),(1274,1914089222441615402),(1275,1085491219147604166),(1276,132502963167313),(1277,13651113095330943262802),(1279,11342708881),(1280,1058466322915647686),(1283,34155991763780352463994912),(1284,127005875388591),(1285,123709823754385),(1286,4464630031477811691576),(1287,38689094629935189986885658),(1288,38689574245281106435366974),(1289,436899197137535038),(1290,1089973376687440038),(1291,13355929156955920621615),(1292,130307833176236),(1293,8855274904080005603375),(1294,132506990731433),(1295,1630365194696540234),(1296,1121528813870252208),(1297,981863890114289680),(1298,12617752729),(1299,8043708243427744768027),(1300,1085496168627806416),(1301,129206845071506),(1302,1040449725517127830),(1303,1089998115900416169),(1304,616567288431679163471442337991),(1306,1035925232752582790),(1307,8301998692010376183942),(1308,228707009282110),(1310,119857237680263),(1311,12550643865),(1312,1855553423006335036),(1315,38689094494807957900247062),(1316,14430126215),(1317,113813010128967),(1318,114363102478471),(1319,127006881423399),(1320,1085491219147604103),(1321,15101034649),(1322,1035946125889749192),(1324,1035928531555958952),(1325,316946805790553200696800821280),(1326,15906644173),(1327,13208413754460270772294),(1329,14161469587),(1330,1121512867998654643),(1331,4280153591239116816464),(1332,8560329705974331457736),(1333,38689869402176441069002778),(1334,13577853047339735679056),(1335,136905574195431),(1336,124524082223690521716064288),(1338,9187564044875917402320),(1339,1612425562709311558),(1340,132506721820832),(1341,98416425255046),(1342,127008023134415),(1343,1121528814205984976),(1345,100617260769449),(1347,127556637737062),(1348,10737918001),(1350,959354692097482902),(1351,113643749955257345633607705),(1352,968389932053233811),(1354,111829881506892948957519927),(1355,1824007880823758854),(1356,792729753094414482),(1357,32947176566074573828030504),(1358,132503701921952),(1359,1794106),(1360,13577312603838975057999),(1361,14429085719),(1362,2039925),(1363,1878064824006098994),(1364,127008760471591),(1365,1666456664415027250),(1366,14020070494803673833564),(1367,14429085767),(1368,104580015920006067334496327),(1369,1089990971021230278),(1370,132503768924305),(1371,104575551798932480008347677),(1373,1094475326778867880),(1374,132503030726813),(1375,16174547101),(1376,136905507012789),(1377,13892722783),(1378,7933054815431893917832),(1379,108203104088588605979025455),(1380,127008022642823),(1381,1089975025887764626),(1382,968390481809039495),(1383,132502963200081),(1384,1089990971021205705),(1385,616567288431679148076333121704),(1386,16107184225),(1387,1089975025954881702),(1388,16174522513),(1390,38689205319407381120532512),(1391,316946805790553202895824076832),(1392,32644576221327636767703069),(1393,8560329705972183711912),(1394,837765199746654363),(1395,127008022913159),(1396,134706416484531),(1397,16712081639),(1398,16712081609),(1400,16711819465),(1401,38689906390261073732845630),(1402,13651707570481151828023),(1403,134706416484541),(1404,15101173963),(1405,1835137),(1406,1040434330542112918),(1407,15975961310911032246286),(1408,16712097973),(1409,11142887365099632590862),(1410,12684951709),(1411,34156176267255934228168756),(1412,12550799533),(1413,1044962122311327951),(1414,16711483552),(1415,16711852213),(1417,1058459725174284427),(1418,134704336044232),(1419,32039633624114613744893962),(1420,9187564044322335940742),(1422,1080963428250927248),(1423,1666395090622799925),(1424,1089990971021189321),(1425,1711434386572542012),(1426,16108044397),(1427,16174489745),(1428,85771571437601),(1430,13288783958),(1431,1085496168627699915),(1432,1085485721589465289),(1433,8634058129426297249993),(1434,62871780481830024744353926),(1435,121510196502728),(1436,886437913989574825051809439842),(1437,131947905556559),(1438,1085496167017054313),(1439,1053965465691201632),(1440,13208332681419164295238),(1441,127008023109779),(1442,100067437764751),(1443,837768498482847900),(1444,38689906381258822280511550),(1447,12618090910408166268950),(1448,12322934001327489499150),(1449,1094492920844198035),(1451,134706416558269),(1452,136905439813792),(1455,12685107368),(1456,279807093454717274161278091281),(1457,15100813328),(1458,83571004612695),(1460,116009685147786),(1461,4464548965033506504729),(1462,14020102016151365050397),(1463,118211392749703),(1465,123709018407069),(1466,1085463729074946190),(1467,932356186829086859),(1468,8486322025257252274310),(1469,11275575449),(1470,1044962122311000233),(1471,1085496716772638891),(1474,12148015261),(1475,1049465169229701254),(1477,16174522521),(1478,1116978477548707933),(1480,1080949679992873053),(1481,16712098003),(1482,128104850071694),(1483,16711917781),(1484,1794162),(1485,10469482555),(1486,1794154),(1488,9150634525731381903510),(1489,1896152340038828082),(1490,1090003616478453929),(1491,127008760782983),(1492,12987016787981905813536),(1493,14630527069),(1494,1121528813870399654),(1495,1013431426086076573),(1496,1022436975872401546),(1497,1049465171377447046),(1498,14020102020550821240892),(1499,1121520017106149583),(1500,72846488427326089379152024),(1502,703177750965524787600633831443),(1503,13651113095330943262770),(1504,11342684305),(1505,79170139185167),(1506,113259361722383),(1507,123152886276175),(1508,111225898279992691517685777),(1509,106390194929471083826642973),(1510,100949106403997718168330257),(1513,83572548182049),(1514,102816149733536),(1515,56826413423925238221193362),(1516,1089992620489990290),(1517,11342651537),(1519,100617059221639),(1520,1089975026156232870),(1521,8043735295270132564114),(1523,1121528814071316649),(1524,8117553796209653702795),(1526,1085495068646342832),(1528,73148055569729271066247228),(1529,68007980856425261272907836),(1530,1013429777154179228),(1532,56826413423925238221193367),(1533,12550840480),(1534,136901882765489),(1535,6899879516919020281999),(1537,121510666248348),(1539,15100805213),(1540,123152886276113),(1541,16175136941),(1542,968389380820631698),(1545,1008927827197329617),(1546,1310769),(1547,96768768532615),(1548,130304208887976),(1549,132503232192687),(1550,1062978720112394410),(1551,9187568551774012211367),(1552,824256600223375531),(1556,1121528814205984944),(1557,38689574240771459292577806),(1558,132506252443860),(1559,11745435808),(1560,16174776366),(1561,13208386729564038815782),(1562,119853948723275),(1564,127008023109782),(1566,136903627784393),(1567,10805313552),(1570,599232500292500700848365093064),(1574,1035931280670605486),(1575,121510733471942),(1576,128106460790951),(1578,1080981022584717456),(1580,2596403474235204747070761100115990),(1582,815239504021627016),(1586,8744810635517526139046),(1587,10738704529),(1588,11812536477),(1589,8855450582408893153424),(1590,88518270001231),(1591,70428415458710739180142726),(1594,4888642614308416410573169512464540),(1598,10201341985),(1599,13208337187767973437478),(1600,316945295002213565533790887965),(1601,96768768458791),(1602,96768768712846),(1604,599232499222458924238951006376),(1606,120410953375858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f443fd831517e5 0x1a402381e78fd6 0x3cc07187e70ea6 0x38c55f806881c7) (w 0x2f12071c7fd01e6 0x3ce03189b11262 0xcd4167824b1375 0x74c5f889890616)) (q (w 0x64407986a50d7e 0x3fc31e8ba50fe6 0x5c03480e3008e 0xaa63f380ff0232) (w 0xd2401384bf06f9 0x19bc36283fd0ac6 0x6542f085df0ac2 0x13d427b85b1033e))) (q (q (w 0x944057827f025e 0x192c11b824b049a 0x1c8443a86df0116 0x1fdc3d1831503d6) (w 0x1e5c3f587d10f76 0x19f435f88910f06 0x3cc0c786030d4a 0x15143fd80470322)) (q (w 0x226a013c04704de 0x9c1ee40f389da 0x1f9c03480e3002e 0x1f9c07f81190552) (w 0x2e9427740178ffa 0x5c3f9804703ce 0x73407f806901c6 0x1a40718017174a)))) (q (q (q (w 0x13ec2bd8346802f 0x1ff2013c63909f2 0x1ac200bc7e7002e 0x1fc418a81eb069a) (w 0x18d43f587d10fee 0x5c31b87e70c66 0x1f9c07f8119002f 0x23a40e6801681c7)) (q (w 0xb3a00bc06901c6 0x24945af82fd035e 0x1ff2071c069002e 0x18e419a830b17e2) (w 0x5c1338047054a 0x8ac63480e300d2 0x1a400b826701c6 0x1a400b822500ce))) (q (q (w 0x1a400b82670192 0x11e5418a58802f 0x1eec3e881750f45 0x1a65b287fc80cf) (w 0x139c5d488f50a2d 0xd343f840e38266 0x15944db89ae82eb 0x79c412885683cf)) (q (w 0x9460d7893a849b 0x25aa137c0f51241 0x91460e83f70442 0xa960ff83ab00fa) (w 0x2352154c48102dd 0x17642d742ad8892 0x7fc1d5807d07ee 0x1fb450887f683ff))))) (q (q (q (q (w 0x9461318250859b 0xfcc1a083c913c5 0xc37242d58f32 0xbee4d083f285c7) (w 0xc5e3fb85170fd9 0x265a196c4290d1d 0x18f431c82d30036 0x15ba1b8c1b7000a)) (q (w 0x16cc459437d9586 0x24121ccc651093a 0x1844528437d86fa 0x1e4482837106fa) (w 0x18e42a283650c6a 0xdf631e89050c6a 0xd1c27d8c2d01a5 0x82c251845506be))) (q (q (w 0xdf407b8ae7093e 0xd7e476820b80f2 0xd8c1bcc3790fe1 0x82c1af80f70946) (w 0x10941ad86f68417 0x2d21adc07914a2 0x18e43fb87d1062a 0xe6205ac7fb0fd6)) (q (w 0x2d427e889f029e 0x1fd43fd85650a72 0x82c3fe87eb0ff2 0x241403c86390fee) (w 0x18e43f3820b06b6 0x15141b28635120a 0x42c48286390c6a 0x122421140b586e2)))) (q (q (q (w 0x18f405a435b890e 0xd7e07b8b6e816b 0x11545664363816a 0x4c21b2ca490946) (w 0x2f7c3f380791416 0x1e41b1836509f6 0x2efa1b1c0b501ee 0xdf63fd87f7131e)) (q (w 0xd921b1c63d06c5 0x2d407b8a51073a 0x26441be439980f2 0x8d416886b704f2) (w 0x1e432a8a0b178a 0x6cc5d088d30496 0x18d43fa82d3033e 0x3dc1b284fb0416))) (q (q (w 0xe643f380b500f2 0x15820d9c37106c6 0x11441b3845d0a8a 0x18e405a81b3037a) (w 0xde41af88ed016b 0x5441f940b5816a 0x82e02683f88367 0x1e422b84990365)) (q (w 0x1e40c481788367 0x82c0d9435f8fce 0x5e43f341b38932 0x115c0a881b282f3) (w 0x1f41af41b380f2 0x9240bc436386f2 0x143423e85ff0596 0xd5c5b9836307aa)))))) (q (q (q (q (q (w 0x41424d852f0a6a 0x6cc319863700f2 0xde405a80f50016 0x2464485819c82f3) (w 0xd9614683a286c7 0xdc61af896706c5 0x23ea1bec60d0c5d 0xd941b885310a06)) (q (w 0x5e40a8849b07de 0x18dc31985410366 0x3d41bc800b0ff2 0x18d447680b500f2) (w 0x54422b849e82f3 0x127c2fe82d08367 0x5e631a88ed02f2 0x1dc4246879313f5))) (q (q (w 0x263c1ad80db113a 0x1ff42b287fb12be 0x2a4424f40db8fee 0x2abc4fd435b93a6) (w 0x1e0c438879314be 0x27ea1b2caad0a72 0x115452a43718882 0xd921cec0d30733)) (q (w 0x23944fd43658c06 0x7ba1d1c6510c92 0x19243c188710322 0x15940bc80790ca2) (w 0xdc61b8849a876f 0x1fd43fc80db0fdd 0xdc206dc63902f2 0x1ce43aa83490f26)))) (q (q (q (w 0x137c29783fd0b9a 0x14e430183650b66 0x1fdc3fd87fd0aca 0x194406d87f50ff2) (w 0x36e31c817900f2 0x18bc1b8c6130e61 0x5e403c852f02a2 0x18c21dcc0db0c7a)) (q (w 0xf0e03c815118de 0x13541e18a310935 0x1e41dc84f909a2 0xee606d8179016a) (w 0x14bc1e1c4d112f9 0x24141ce8af10c62 0x5e403c80db0772 0xe760f587ea81b7))) (q (q (w 0x171c0cd81971355 0xa941fd887d183a 0x109c05a863f0756 0x1e41bc852f0832) (w 0x27ea1dcc17901b6 0xf5632885b307e2 0xa941dc849913c9 0x2c1ea87f70c76)) (q (w 0x1594476844108b2 0x14bc0a883fd0fea 0x2d403c83790ff2 0x5e406d87fb0c06) (w 0x21c40c481ee8773 0x1f9c0a785d30eaa 0x1594328863f054a 0x14bc21383fd0fea))))) (q (q (q (q (w 0x2c03c853106f2 0xee424f80b501ea 0x36c47681790ff2 0x1fdc29c82ea83df) (w 0x126c1a481ef0c76 0x194429783fd0772 0x5e43fd88ed00f2 0x36c3fa87f90aca)) (q (w 0x11dc5318a2a83df 0x30742d883b685d7 0x2c08283ab054a 0x2dcc175849f01ea) (w 0x1fdc31d86030a6a 0x2d40f784df06ca 0x1fe43fd80791642 0x36c47687f506f2))) (q (q (w 0x2e6c59143b782f2 0x174c3ab89130fd6 0x2c15287e7029e 0x11dc281849f01ea) (w 0xedc1fe842702a2 0x137c1b287f70c76 0x1fd4328856503de 0x23b41bc87fb0ff2)) (q (w 0x2d406d807902f2 0x18bc1b880d283df 0x1ff40bc83791642 0xdc606d88ed03de) (w 0x14e42d986d10e71 0xd241b8863b0fee 0x11e4297849b07fa 0x1ff431780d308fa)))) (q (q (q (w 0x1fe43fd8b2103de 0x36c47687f506f2 0x36e0bc80790ca2 0x19da0bccaf10871) (w 0x1dfc31c879d1766 0x1e421280b511da 0xf4c37d41ef81b6 0xb5616a835713c6)) (q (w 0x13e426a8b31068d 0x36c03c89cd09f6 0x2e5c286437183de 0x2734514858516e6) (w 0x2ba21dbc079084a 0x178431788c90bee 0x28a41db834514ba 0xdc40f7842505aa))) (q (q (w 0xede03c80db139a 0x262c341844f0a35 0x17c40f181ad0346 0x1e4c11982350fd6) (w 0x19243c787830d7e 0x1ff413c824b0c06 0x251c31782cf066a 0x14340ce847d053a)) (q (w 0x16fc2e080630382 0xfdc3f381170b62 0x4141d581ff0b5e 0x127c07a800b0066) (w 0x2c843fd8b7305d6 0xedc319863b0a86 0xdc43fa89cd09be 0x195432881ef090a))))))) (q (q (q (q (q (q (w 0x10941ed80b50a3a 0x2414019c0db00f2 0x45e297807881eb 0x18e4268897d1451) (w 0xcc06d8379022e 0xe6408a41a381ea 0x10c407a803306f2 0xce03c80db0346)) (q (w 0xfca06dc19100f1 0xd1c1ac80f589aa 0x1e408b84fb09f2 0x68e019890511da) (w 0x6b61fc804d0281 0xcc05a88ff06c2 0x4c428a41ef8346 0x18d42a2863d145e))) (q (q (w 0x7bc01980790322 0x7fe31c80790a66 0x13e41a3835d189d 0x1e40ff823389f6) (w 0x18c20d1c1a30066 0x13e41a381ff8afe 0x1e40d1852f09f6 0x68e0f783790066)) (q (w 0x68c1bc8027022d 0x9e019807903de 0x27c36f81591645 0x1b4c4898689062a) (w 0x1adc35e87d10f46 0x26c40f5824b046e 0x155c3f38c0b12ea 0xff432a819f0372)))) (q (q (q (w 0x18f43f581730936 0x2bac3fe86390fee 0xd1c22a84f90a62 0x10ac21a83790862) (w 0x1e42128033120a 0x2f8419a409f804e 0x1fec04f855b0bb6 0xcc31c85450c7a)) (q (w 0x9c03c842506f2 0xd1c27c85310312 0x10941bc842b0862 0xde431a802700f2) (w 0x27e0138079084a 0xb3c0acc9650c5d 0x6e446e822b115a 0x27c01981310fce))) (q (q (w 0x9bc31c85450c7a 0x36c1bc8905004e 0xde431a80790a62 0x1e448283790466) (w 0x11540a840db8066 0x9c03c8a7d0263 0x31a0d1c0db0066 0x293c2e941ef8c5e)) (q (w 0x1da435f8679046a 0xcc32a86510eda 0x17b2115c02707fa 0x1f9c0a7822b1346) (w 0x16a44ed8b7700c6 0x11040f785370a8a 0x1fec53e87e30282 0x2d41b081a30ff2))))) (q (q (q (q (w 0x36c2138033013e 0x275a0d1c079004e 0xe740f7c655117a 0xb4c3f3819f029e) (w 0x2402780fb12a6 0x109c1fe8033016a 0x1fe4013807901b6 0xea426e8049013e)) (q (w 0xb3a115c8ed01b6 0x67c1c684dd017e 0x25bc2d981ef0b3e 0x9c1fe89d70eaa) (w 0x7ac0c7822b0016 0x36c21380b5029e 0x1fe4476802700f2 0x137205fc7eb013e))) (q (q (w 0xfac4a98997009e 0x1f9c0dc856107de 0xcc06d8027017e 0x2fe2a287f711da) (w 0x7bc0cf8a3705a5 0xff405a814f03d6 0x1fac04f87f9084e 0x1e4013815108b6)) (q (w 0x14420f7c8ed01b6 0x237403e8b950c5e 0x11e400581ef0fce 0x151429880bf08b6) (w 0x18f431c81510fee 0x2d403c81a311da 0xcc06d809f004e 0x29f447e8bd8813f)))) (q (q (q (w 0x9c03c80331686 0x2d447e88ec816b 0x27c06d802700f2 0x54422b8a7c813f) (w 0x1e401380db0066 0x18d44764027813e 0x1fa4013c09f004e 0x2405c88d88067)) (q (w 0x2d60c780f8813f 0x1154524849f013e 0x10ac4828027185a 0x2fe03c853100f2) (w 0x2e404f83c509b9 0x2414013849f181a 0xb0c55485cc81b7 0x1db43b486cd0cf2))) (q (q (w 0x195432882df1326 0x17345d187588347 0x68c3fe86310ac6 0x63c3dd80db0882) (w 0xff401982830ca2 0x1fac05f87f90b66 0x18e42a281170fee 0x14c403c87fb0c7a)) (q (w 0x3843e841a380f2 0x17340e782570ace 0x19e43a6878313ae 0x11042f987690f26) (w 0x6440c787a301b6 0xcc14186510312 0x14e42d983fd0fd6 0x1fd43fc80790fee)))))) (q (q (q (q (q (w 0x45c05f81a30a62 0x1fec03c863d0c72 0x158c0cf855c817f 0x3860fe87e681b7) (w 0x1e40d1c2df02ad 0x68c24541ef8066 0x68e01387e900f2 0x137405c818f1819)) (q (w 0x115424f849b07d6 0x2fc297802702a2 0x156a115c0790a62 0x1b540cf867914da) (w 0x8ce32880a1124e 0x67c2e686c70591 0xfac2ac85610ac6 0x1944119812909ba))) (q (q (w 0x87a119c3fd0caa 0x1fd4317895f0c02 0x1fdc3fc85b30ca2 0x1d64536421f8ff6) (w 0x116c4e28ba30c56 0xc5410f82330882 0x6240c787d113d2 0x1fec14181a30ffa)) (q (w 0x1fe40a885b30fd2 0x8ac3f787eb0fee 0x14bc29889cd07fa 0x194431e86390a8a) (w 0x2fe05f802700f2 0x1fbc3f581a30ff5 0x153c2b68bbe8347 0x1d644388793110a)))) (q (q (q (w 0x159429c85cd0eaa 0x1fe406385b30fea 0x151408b83fd084a 0x23b403c86510fee) (w 0x1ff4301803306f2 0x50210fc0bf0ff6 0x8ae47f83ab1162 0x9c03c801b0169)) (q (w 0xde41b084a31686 0x158c54740b591da 0x1d3c462855f0f76 0xd8401986510016) (w 0x8ce47683791686 0xeac4ed80b50a61 0x17b43c987710466 0x31c53e85370882))) (q (q (w 0x1ff43fd88ed00f2 0x320a05ac0bf06f2 0x37424d82c707de 0x106432a835b08b2) (w 0x2dba119c07902a2 0xa94119800b182e 0x53c3f38079084a 0x1b3433c85d30496)) (q (w 0x7bc312877d0ef2 0xcc47686510a62 0x109c05a87f50aca 0x1fec301821f07fa) (w 0x45c21287f90ffa 0x2d605f837900f2 0x23b41bc87e30c5d 0x6ac0a789f0843f))))) (q (q (q (q (w 0x158c2028b950fce 0x1fd43fc803306f2 0xd241f783eb0c62 0x87c31784790936) (w 0x27341fe842702a2 0x23b403c80b50a5e 0x18d405ac0bf06f2 0x87e4f487ee817f)) (q (w 0x23fc3c383a10281 0x189413c83a68467 0x9be32a8651058a 0x221413781ef0a61) (w 0x17343b087590d9a 0xdf42d987fd0aca 0x37453e87f50a82 0x5440d987f908ae))) (q (q (w 0x1fdc08b83fd084a 0xcc1bc80790ca2 0x2fe05a80bf11da 0x2fa08bcb790fcd) (w 0x1fd205ac0b50c66 0x18042bf85b30746 0x18bc31887f90882 0x7bc3fe8aed187a)) (q (w 0x2d426f80790a6a 0x36c31240bf8ff6 0x1e243668885058e 0x128c55680dd0f1e) (w 0x19442bd835d0ff2 0x2d426f80790caa 0x36e30187f70066 0x2d427d897d0f39)))) (q (q (q (w 0x2cf4312426f80f2 0x11044fd87930ee2 0x19441b287f904de 0x1e430184fb09be) (w 0x36c3fb87f5016a 0x2d427d84f9068e 0x15fc1e140db80f2 0x1fec06d87fd0c62)) (q (w 0xd1c3fb80bf0a8a 0x2d403c84fb09f2 0x36e1b287f4817f 0x8c205fc639017d) (w 0x13e405f834706ae 0x18d403c80b509f6 0xd1c1bf8c4e817f 0x1e405a84f909f6))) (q (q (w 0x92c19c40bf817e 0x238c31e81a28463 0x68e05f8079120a 0x2d447e81ef0a69) (w 0x9be03c80bf120a 0x1fdc3b985b304e5 0x1fd42b286390c4a 0x2d437484df0ca2)) (q (w 0x158c4c342738ff2 0x15143fb85590b66 0x9bc13983591402 0x194437481a30ff2) (w 0xd1c48288fd09be 0x1e405a84f909f6 0x135420241a3817e 0x2414318857f0b16)))))))) (q (q (q (q (q (q (q (w 0xd1c0d187fd15da 0x1e405f84f909f6 0x90c3f340bf816a 0x2fe31a80be8347) (w 0xb5447f83c70f0d 0x23b405a8079084a 0x36a137c0bf06f2 0x151413787f9018e)) (q (w 0x1fec3fe84df0fee 0x2fc05a88ed06f2 0xf4c47f89e281b7 0x85c01a4273878e) (w 0x16c4324878f0d9a 0x127c0f789e301ba 0xd1c23b85350456 0x137c328842504e6))) (q (q (w 0x2d4301803311da 0x2fc1bc87fd00f2 0xb14551899284e7 0x1df43b886cd0f26) (w 0xa0c29a81ef0c4a 0x1954328863b0fd6 0x1e4301803311da 0x2fc3fc87f50aca)) (q (w 0x36c13987fd0456 0x1fec47683791642 0x8541c842a5817e 0xcc03c82df0f76) (w 0x18944498216842b 0x18ec2b287eb042a 0x127c53e80dd0fea 0x54415f847708fe)))) (q (q (q (w 0xa9420c852d084e 0x180c06d82730ff2 0x2d403c86511642 0x1ff4019837911da) (w 0xd7a06dc0bf0ff6 0x19444c34273817e 0x1b8453d85fe854b 0x9cc26b800b08c2)) (q (w 0x18042a080270c6e 0x1fd42b281ef054a 0x23b41bc80db0466 0x9bc3fc87f70b66) (w 0x137c05f87fd00f2 0x23b41bc88b1016a 0x2ccc03c8535017e 0x7be05f837911da))) (q (q (w 0x9e43b082150f01 0x15042b285ff0b9a 0x37453e85b30fea 0x1fe422b847f08fa) (w 0x107c0a881b3057e 0x10642968425084e 0x19443fb81ef07fa 0xde405a80790caa)) (q (w 0x23b406d87fd0066 0x18cc06d41ef817e 0x31400540db83de 0x8d43f3807d0476) (w 0x2efc14182b90fd6 0x92c35f8991093e 0x1d0c39d844100c6 0x153421183f70bc2))))) (q (q (q (q (w 0xd241e383d3055e 0x11f455983470c2e 0x1954317860116ae 0x14e41bc88b10066) (w 0x36c31885630ff6 0x31605a80bf11da 0x18c1e9848f0469 0x2cdc23b83f7068e)) (q (w 0x1b3416380dd093e 0x6ac2a787430d7e 0xcc1bc80b50caa 0x26520f7c0bf11da) (w 0xde405a89571432 0x8563f380bf00f2 0x1fec29c80c503de 0x2e1c2b187f70fea))) (q (q (w 0x36c45882330c62 0x9c05f88ed06f2 0x7be313862e818b 0x22c411980b5018a) (w 0x2fc476837901b6 0x85432a82a6818b 0x17841a480630496 0xf1c1e989f707ee)) (q (w 0x2e1c2b187f50066 0x22c411980b51452 0x2fc476837900f2 0x2e5c05a4215804e) (w 0xeec11a426f81b6 0xcc03c86550356 0x18c45a384048067 0x1afc01987e70c6e)))) (q (q (q (w 0x180430786490f1e 0x1fe431780630b66 0xd1c1e3821507ee 0x8cc3fa80c504de) (w 0xde426f86511162 0x23b406d8b730a6a 0x2fc3fb8079016a 0x16bc08282008067)) (q (w 0x66c1e383d30c76 0x18bc23e8617068e 0xcc1158543018b 0x2fc47680db06f2) (w 0x2dfc1214201816a 0x18c45c3820104ce 0xcc458822b004e 0x2fc47680db06f2))) (q (q (w 0x34a100c0330c66 0x804317847d0c66 0xde405a80330456 0xce06d80bf11da) (w 0x3e2100c1831805 0x2d4c4e982011162 0x9c29a80331642 0x23b403c8379016a)) (q (w 0xde406d8bb7017e 0x9e03c80b5017e 0xbd2019c06b0535 0x2bdc3174079944e) (w 0x2fe2d9859e816b 0x15e42ad81d517cd 0x115c52a40db856e 0x44c14b42019292)))))) (q (q (q (q (q (w 0x11dc23e85fe8227 0x8ae0fd8b78842b 0x126a119c3b107f5 0xe141bf862b0bea) (w 0x9ce63285e084df 0xa5e53a8b9314a9 0x7e00f801b0945 0x1fe42d9865b1901)) (q (w 0x1fc43f687f70fa2 0xa96319829b804e 0xd3428b865912e5 0x1fc43f687f70ffa) (w 0xa9e01380290c66 0xa9c2968633052d 0x219a14bc4df1806 0xa9215bc6590cb6))) (q (q (w 0xa5e31b87eb052e 0x80431b82a70fd5 0xa9e3788516854b 0x2fd43f582a50535) (w 0x18cc26f8c03052e 0xa6e0c482978c6e 0x140c14d81150a69 0xb343f842a5852e)) (q (w 0x126c15b84410573 0x23bc319837f04de 0xa6c29a85050c6e 0xa96152829709be) (w 0x45415fc1890a69 0x9bc00b42c58a06 0x9c3fc85050cb6 0xb14152829b0a6a)))) (q (q (q (w 0x10f4609426f852e 0x1c545588518852f 0xa6e01383930dfa 0x239c0138029117d) (w 0xa9601387f30f7e 0x28a453a8b9312f9 0x24d415242c58c66 0x137c0b98181058a)) (q (w 0xa9613782970a12 0x1782162cbd30fe5 0xa9449f8a19157a 0x18cc13782970a12) (w 0xa5e137850915b2 0x2cec013829b14e1 0x2b7c42342a589be 0x197401484df054a))) (q (q (w 0x1fb43f987f7004e 0x2a244e842a58c66 0x16cc3aa87830ba2 0x1fe4203829b059b) (w 0x1fdc3f8865d02e6 0x137c15287ed0fe6 0x1fac13782970c66 0xd0c283426f8c6e)) (q (w 0x183c53742978682 0x6ac35d82368537 0xf3439742a5804e 0xf341e989e285ab) (w 0xd6e4f9833a85d7 0x24021afcb3f10a1 0x30bc0ce43658b66 0xad60c08061056a))))) (q (q (q (q (w 0x1fe43fb8393143d 0xde6219853486e3 0x33e06780ed023d 0xde208fcb3b0fd9) (w 0x61425443798322 0xe461a6831686fb 0x1fe21cec6590ff9 0x65c20943a18cb6)) (q (w 0xe9e0788ac88747 0xd9e1b381bb0ac1 0x27221dbc47714a9 0x9c50743b98cba) (w 0xf0e61a87f68777 0x9bc52a83b71889 0x3cc4d382f6876f 0xbde013849081e7))) (q (q (w 0x14921e3c0270a51 0x9c26543d5804e 0xfae01384c887bb 0x149a1f8c027098d) (w 0x9c2914401804e 0x104e0138494881f 0x124a215c027092d 0x9c266442d804e)) (q (w 0xf9601383e48867 0xfa21f3c02707cd 0x9c44b43e9804e 0x1146013850a8873) (w 0x291a229c0271419 0x9c4484459804e 0x1176013889488b7 0x1e5a230c0270d49)))) (q (q (q (w 0x9c51c446d804e 0x11fe01388be88eb 0xbe2242c0270cad 0x9c4dc42f9804e) (w 0x12260138906890f 0x23c2245c02715c1 0x9c5b0448d804e 0x12460138898891f)) (q (w 0x1cf2249c027156d 0x9c4524495804e 0x12760138af2892f 0x2da251c02715b9) (w 0x9c3ca40b7804e 0x22e013808a894b 0x133a1f1c02707c5 0x9c18c44b7804e))) (q (q (w 0x12f601385988633 0x1d7225fc02710e9 0x9c34044c7804e 0x132e01389088993) (w 0x1ac21dac0270769 0x9c53544cd804e 0x3fe01380fe899f 0x1bca269c0271691)) (q (w 0x9c5e544d5804e 0x136e01389d489af 0x165a277c02710c1 0x9c00b44f5804e) (w 0x13de0138a5a802f 0x442013c02711ad 0x27741db41118036 0x13ee5ac853089f3))))))) (q (q (q (q (q (q (w 0x1c4c2094503831e 0x87e10f87e88a0f 0x672284c2670fcd 0x13b4153429b8536) (w 0x1fac3e88519069a 0x1fdc3f681c70fe2 0x18cc31a86370fde 0x8044a485310312)) (q (w 0x14bc1fe8343139a 0x14aa100c7fb185a 0x154403189b1033e 0xff4381873f098a) (w 0x2c0435342a7869e 0x624286450b8ff6 0x142c13582d50676 0x1fec100862f0c1a))) (q (q (w 0x806576820113ba 0x9ae1de8c8914b1 0x10aa1dec9dd0a5d 0x1fd4153834f0e22) (w 0x740e142a78fda 0x14562ed86308a17 0xef628a8aed0779 0x27643f4895f12b5)) (q (w 0x1fb43fa84c50e02 0xff45e283990fde 0x30b44e6852f0322 0x1dec2f389dd0a62) (w 0x18e42a280db077a 0xef63f382010bce 0x18bc52c82af1355 0x18f41de851595d6)))) (q (q (q (w 0xef610085e70d2e 0x1dec28dc9dd1399 0x20c0248be88a47 0x28544de8479036e) (w 0x91a292c3350c5e 0x149e0e1893b0106 0x115410f82a70fdd 0x110423c862b0ac6)) (q (w 0x140a583af09ba 0x2c3c0ce85250a4e 0x14bc0c48191068a 0x18f44ee8531185a) (w 0x179c28186970c72 0x99c291877b0402 0x27c606414b877a 0x27745f68455093e))) (q (q (w 0x156c0dc88d314d2 0x1dec291814b0af2 0x140c2a283bd04ce 0x27e10085e70c72) (w 0x24920a5c1f30c7d 0x52c19882a796be 0x2bac0e1801d048a 0xa9c103433197ce)) (q (w 0xcc449d82430296 0xbb4194414b97ce 0x249419d81890663 0x179c04f814b03fa) (w 0x1a5c0e141fd8402 0x7f41218245003a 0x1c34122401d95d6 0x7dc2ef81fd8486))))) (q (q (q (q (w 0x2bac0a5801d0b82 0x7604f82010bce 0x6720a5c9c30a5d 0x19c20fbc69703a6) (w 0x2bac37687f506a6 0x374216842b06e6 0x33413c87e905a2 0x2843ec805700b6)) (q (w 0x1c3c0ae8bbd02b6 0x1c7c38c869b0cfa 0xd3427683150926 0x1f443dd87eb0892) (w 0x6240b987f10f46 0x27c1008191031e 0x2cd202dc7ef00af 0x241db8b37124a))) (q (q (w 0x45461680b5000e 0x18bc2bc847908ce 0x1e57681910c62 0x28661682d50a19) (w 0x27c02d8007093d 0x18ba02dc2010bce 0x2f405ac46708f2 0x16c10085e7013e)) (q (w 0x2bb4575836a819b 0x15c3f78a490936 0x2e5c0504115819a 0x28604f89cd04ce) (w 0xfdc57c80c50761 0x145407c80090102 0x63c52486970142 0x300c066805b0322)))) (q (q (q (w 0x2bac2a1809f0312 0x179c08a8425139a 0x15e02b87ef0402 0x52c24f87291819) (w 0x2840c7800703a6 0x179c02b8189084a 0x295202dc09f0402 0x27c575805b000e)) (q (w 0x1e10085e715da 0x1c57582a70b01 0x1ca2003c0570d2e 0x3ec0ce831d124a) (w 0x262416882cf005a 0x108a016c1d30d2e 0x24dc3fa81c712be 0x179c4a2863b0fde))) (q (q (w 0xdb42b185db0c02 0x2bac57686310c5e 0xcd410080070322 0x28f437f405b80ae) (w 0x27c0c4805b000a 0x67202dc05703a6 0x15c0e9805b01b2 0x15c34b8b5f0d2e)) (q (w 0x16c133801c80b7 0x63c02b8007005a 0x7600f8140800f 0x112a00fc05d02d1) (w 0x18ba02bc24b04aa 0x1dc1fc405b82c2 0x18bc2c28b1480bb 0x2407d409f8c62)))))) (q (q (q (q (q (w 0x88451040a1800a 0x239c20740c594fe 0x33633084ab08fe 0x11d208ac631002d) (w 0xc26341419226 0x56e004838e8297 0xfc20aec1eb05f1 0x21fc1fd416189ca)) (q (w 0xd4e22483ba8443 0xe7a1b5c8b10015 0x10844d0834714fe 0xe3e38e851686db) (w 0x200a1cfc2830591 0xebe239881b0996 0x8ca1dbc44907d5 0x8ce58c8025000a))) (q (q (w 0x10aa1dec6790909 0x2a9c23a43eb8e26 0x6bc49d80828843 0xc841be408392ce) (w 0x108e21485e086fb 0x14c2214c9f50909 0xf52225c8eb0a0a 0x15f42f1447389ca)) (q (w 0x1fc407187f68a07 0x1fb43f587f30ff2 0x1d3424240e38fa2 0x196c22d8a408a1b) (w 0x142c12145158b66 0x30c14c450b848a 0x145e20b84008187 0x25fa1eec4e707b9)))) (q (q (q (w 0x60c22545238376 0x1496382847e8897 0xfe2293ca1d0339 0xe4c2144529968a) (w 0x11241c984328853 0x1fb43f887f70ff6 0x14ce4ee85308a57 0x8d411b84451435)) (q (w 0x111629286ea846f 0x12b41e38911169d 0x197427984a2895b 0xf7609983dc8a87) (w 0x141e1a7850708fd 0x14ba2a4c6030949 0x230c04a454f89f2 0x15b6001808a8abb))) (q (q (w 0x14e423689d914ed 0x13b43ef456f869e 0x143628685a08afb 0xbe22bfc50b0fcd) (w 0x2ff419d42f98506 0x196c23f4581866e 0x162613181b08b0b 0xe2a1b6c5bf06d9)) (q (w 0x279c236438b8b06 0x18c40ee85dc8b07 0x1f9c07f87f28b17 0x3ec52983b90b1b) (w 0x2143ba8ad314fa 0x1c6c18f81d3012e 0x18bc2c5819d1612 0x6c14482910526))))) (q (q (q (q (w 0x163c1a18a648b17 0x101c26345978c62 0x135632d84d48b33 0x1fe22cfc9611099) (w 0x16863fb87ed1542 0x214c41a856f109d 0x246409682408adf 0x169e56a80fe825b)) (q (w 0x1f442768b2514cd 0x165a2d4c7f10ff2 0xb42ee89f3013a 0x3dc07782cb0526) (w 0x173a016c62d0046 0x7da04ec7f9164a 0xaa408740ef8512 0x11e423340f79382))) (q (q (w 0x3de07b862e83ef 0xaa631881dd0669 0x18043f9811f0b51 0x18c42b1862f0c7a) (w 0x50c02f80f68b5f 0xa24154819d0b5e 0x17e31d80ef005a 0xcd404b81790a5d)) (q (w 0x43c1a289c101de 0x17e17e805f0c5e 0x214204bcbab0fe5 0x151207bc7a7072e) (w 0x43e4da89db0756 0x18041af875b0949 0x18ec31e80ff0006 0x25041dc87e70c5e)))) (q (q (q (w 0x165c08780fb144a 0x18c417e833503ba 0x17c07780050526 0xb2c016858b025a) (w 0x2332016c2910512 0x67434b82d315fa 0x17e01682890526 0x19e43b3824d0a1d)) (q (w 0x3fa077c48508da 0x1f9c096c7f30cba 0xa260728412849b 0x26fa148cb5f0669) (w 0x8f408a80d31642 0xa4e00b80210372 0x18bc4c185f71199 0xaa600b82d305a2))) (q (q (w 0x162e0ce81af11c1 0x116c3c18bb50fed 0x18cc31786010ff2 0x16be00b83350616) (w 0x16bc31782b30e61 0x16be00b80c9066a 0x10122dac9bf0229 0x43408a82931252)) (q (w 0x8f439886130b6a 0xb2c0dc862f0472 0x101613080170042 0x5c202805b1429) (w 0x18bc3078918880b 0xaa43f685af080a 0xfe2154c0170006 0x5a202c3fb078a))))))))) (q (q (q (q (q (q (q (q (w 0x174c3fc45af8c5e 0x16d61fe845b0eaa 0x4542b1855707f2 0x1706165824b008e) (w 0x1fe42e98255187d 0xcec3f3845b0eaa 0x158c2ab83f907fa 0x17043f380ff022a)) (q (w 0x65c08c8328822b 0xcd408a8a590233 0x1f9c07f85c10676 0x17e42d741158596) (w 0x16be1de85d284ab 0x158c2ab83f907fa 0xcdc19d833f0496 0xeb607f83ad002e))) (q (q (w 0x9541d686db10a1 0x3fc08a81990382 0xcea08ac0210fce 0x313451a8a590232) (w 0xb2c01087e701fe 0x23fc48a8a7c8233 0x1fcc4a0862f0142 0x1360108081009a)) (q (w 0x313431782b30231 0xb2c3f380ff009a 0xcd40518336809b 0x45402682ed0103) (w 0x1c8c19d40a1802e 0x2040508c3f13fe 0x5c08a804d0112 0x2aea026c7e701fe)))) (q (q (q (w 0xcdc19d8be1043a 0x562040c2cf13fe 0x5c16780a18176 0x56400b404d809a) (w 0x229c3fb41158176 0x4661c186b70da6 0x5660c8814f0fd6 0x56419d81d50e45)) (q (w 0x56613c819f0616 0x1fac3e883150231 0xcd419b824b0312 0x46415581588233) (w 0x9e4169819f0fce 0x251208cc04d05a2 0x53c2b185570b6a 0x233431881bd0fce))) (q (q (w 0xb4c08c82d10c66 0x1fcc36d8017009a 0xaa43f687e701fe 0x169c61f404d8006) (w 0xe8402641198fce 0xb3c05082d2809b 0x5664a383368143 0xb4a050c0a10739)) (q (w 0x28605082cf022a 0x5c453785db0ebd 0xb2c145828d055e 0x11e5758046822b) (w 0x29bc52c4115822a 0x45419a82ab0566 0x18d420d8232822b 0x9ac2f0810b0c66))))) (q (q (q (q (w 0x302c4b882231632 0x4544a68335033a 0x5c61ce8016822b 0x28602680a1022a) (w 0x1a5c08ac935002d 0x2844cd88e90312 0x2492050c7ed009a 0x18fa0dec11505da)) (q (w 0x2e409142339256 0x2d5c26e84811532 0x8cc31a87750c2e 0x1a4c1f68c1d0c5e) (w 0x1ec03f85e11772 0x302c10c89bd0446 0x4540de819d052a 0x99c19d80c9124a))) (q (q (w 0x162c3198ad68173 0x2e40cc8197035e 0x31d205cc267124a 0x18bc2c883430702) (w 0x25e20dec425027a 0x67415981bd0c5e 0x6242f082231336 0xcec06480b9084a)) (q (w 0x28413387ed124a 0x27cc2cb404d809a 0x18c2050c335189a 0xc740ce82cf03b2) (w 0x2e608a831f05fa 0x18c42b183bd0b9d 0xd7c05c83350496 0x1f9c07f88510c76)))) (q (q (q (w 0x13408a83b90006 0x16cc27284a48173 0x1fcc149882d104e 0x2c0430982390c7a) (w 0x18040ce831d066a 0x17c16781af0c5e 0x1fe431d871b082a 0xc08a83b90172)) (q (w 0x30f406940b9809a 0x18f404a80b501f6 0xcd458086130472 0x6dc0dc819d063a) (w 0xb416781af0c5e 0x2564a0871b082a 0x25400bc2b7002d 0x16a205ac0b9009a))) (q (q (w 0x11f42b1852f07fa 0x18042fc86170c62 0x18bc2c081890322 0x5c05a863b0c7a) (w 0xb4a00bc04d0172 0x5a016c2cf005a 0x11a00bc04d0c6e 0x67418e8335124a)) (q (w 0x1340e9805f0d2e 0x1fda00bc171002e 0xf52023c7f913ae 0x161c2f1404d8956) (w 0x17602e894480bf 0x22e205ac65d09ad 0x198c28b40b9865e 0x45632e847281f7)))))) (q (q (q (q (q (w 0xbaa040c5810101 0x1402e41bd8682 0x74e32d84d280bb 0xae2013c65f004d) (w 0x196c16641d98006 0x79e33081e68467 0xa92077c66101dd 0x19642a44255865e)) (q (w 0xa2e33184f684d7 0x1352041c2610105 0x186c07742938006 0x215c1748c5881df) (w 0xc4c45d42a5905a 0xaae0c485308553 0xabe12e89bd0671 0x5c215bc2ed0339))) (q (q (w 0xae60b8835b161a 0xb2e0cb81dd1331 0xe14069858f1602 0x18c400b83db18aa) (w 0x50432642cd82e2 0xa4c61f41418616 0x50419a825d0fce 0xe8458082cb033a)) (q (w 0x18bc30080170a3a 0x137c0b886310ac6 0x6440c482cd0a5e 0x31fc3fa41418572) (w 0x16c242819f0e7e 0x158c00b83a10e62 0x5060a081710c62 0x153c4be84d11805)))) (q (q (q (w 0x18c41ed87ef0a5e 0x6440c482cd0282 0xc00b81710572 0x121c22141418ff2) (w 0x11d43c186d30e2e 0xe8431987fb08b6 0x1fda149c1890fa2 0xae402b8293098e)) (q (w 0x5c3fc840b0282 0x16ac4cb40578fd6 0x30fa088c1110ac2 0xae428e800300ae) (w 0x5065b182b880af 0x1fe2149c63102e1 0x8d435a87551792 0x158c0a0819f0742))) (q (q (w 0x6e43f38bc50526 0x6440b88057005a 0xc00b83db0572 0xb40da82910496) (w 0x2820a0c17100ae 0x50402b8171012a 0xc7431b8c1e812b 0x15c0168141012a)) (q (w 0xe842c6805782e2 0x42c0118110812b 0x28244c1802d14f6 0x2462050c1710372) (w 0x25460b811180b6 0x2ec005817105a6 0x38a05dc2cf05a6 0x162c60f82950c6a))))) (q (q (q (q (w 0xcec14882b302e6 0x5c1ed823d066a 0x28405d862f035e 0x38e0b8809500ae) (w 0x32120a0c5b30915 0x5c4580819d04ba 0x38c04a80bb035e 0x1e943d0848e81c7)) (q (w 0x6d62d984c70052 0x1e9c0da82a51071 0xa42b741b587b6 0x1fe40da8819109a) (w 0x2c2ae810d01d6 0x3740b9824b04ca 0xacc1688337066a 0xe840718c1f119a))) (q (q (w 0x15c050862f002e 0x25405d81b702e2 0x6d65d584a281c7 0x12b440b42938052) (w 0xa4c3de8821102a 0x5cc06e810d01d6 0xb4419b87f30f4e 0x9941d08639119a)) (q (w 0x18ec39882b3066a 0x2ec31780e30c66 0x2540b880570142 0x6dc005801707b6) (w 0x1f82050c0950176 0x1fca05dc4910a86 0x1b4424a40e380ae 0xe840da40eb82e2)))) (q (q (q (w 0x4340758b9c821b 0x38c3d380290ff2 0xa63f5801707b6 0x281c1cb835f14cd) (w 0x18f43ad86310ac6 0x67414880930496 0x1fe438d863b035e 0xf6c050809503f6)) (q (w 0x18bc3008057002e 0xa60b88029005a 0x5c42c080890231 0x99414840938052) (w 0x5c40168093035e 0xacc1b140938052 0x1d431781af012b 0x5c413283350142))) (q (q (w 0x7d419440e38052 0x61407189470482 0x99403a83350676 0x1d604980290142) (w 0x2240b88c3f0101 0x65c5e089988103 0x2040e08a350332 0x24c03a87e701fe)) (q (w 0x28400283a10052 0x8f40ea80948053 0x1d6002862f146a 0x1d40ac835b0339) (w 0x5cc19b833b043a 0xa605081710052 0x2c7417086331429 0xb400b83db0496))))))) (q (q (q (q (q (q (w 0x3fc040885102e2 0x1d602b83a10fce 0xb8419a863317c1 0x214404080750ffe) (w 0x5c1ed87e701fe 0x5c401680570742 0x1d408880c880eb 0x163203ac02902e2)) (q (w 0x15c01480750372 0x222449240298742 0x9340b8802d0052 0xd3c49984c4805b) (w 0x64c56287f50fde 0xff40528019087a 0x90c2f08563033e 0x8641118c0b00c6))) (q (q (w 0xf6c0cb8295137a 0x32419d8925002e 0xa409687e704ce 0x1f9c19889248033) (w 0xa40b8802d025a 0x20c0ce402d8032 0x42c0168ad9064a 0x1f9c492801707b6)) (q (w 0x5e00c8029025a 0x6400b8967056d 0xa409687e7124a 0x1c0b8401782e2) (w 0x5e01480170572 0x2134429859f0b05 0xa60e382f68033 0x1fa2016c0970945)))) (q (q (q (w 0x2dac3fe4057802e 0x1d63dd87f10fe6 0x48c090818b0061 0x6fc0ea83a28103) (w 0x24e16f845c8107 0x2565be81dd0361 0x1ff2000c0010059 0x2214016c7f50b76)) (q (w 0xd3426640a188da 0x3ae1bf843681c7 0x1d2000c0010fe5 0x18422f40758006) (w 0x5cc61740ff858a 0x17e131805e8217 0xd5c4d0820b1661 0x87c2588506821b))) (q (q (w 0x30bc5ea41118fde 0x48e0b982650233 0x4463dd80030221 0xe72096c0070a69) (w 0xa3460d41598402 0x12f2064c0c91412 0x11d407187830e2e 0x1fac18a834d08b6)) (q (w 0x137c00181590c6e 0x14143e889dd0fe2 0x32a0b8c1df0bce 0x196c22d878316da) (w 0x18cc0b887f9164a 0x14143e884df0006 0x274418586ee82e3 0x18044c787550f06))))) (q (q (q (q (w 0x1fdc59281d308b6 0x5c43fd84df0006 0x1f620c9c7f90cb6 0xc541a6849311ee) (w 0x3ce14180f2835f 0x11d438b84870069 0x1fc422d87830ff6 0xc230867d13ba)) (q (w 0x5c401ac7f90cb6 0x64e0c985050fa2 0x1ff426f856d0ff5 0x6c60c9817115d6) (w 0xb7c3dd818f10d5 0x22aa0dac7fd0fd2 0x18ec514856308b6 0x6c418583370a5a))) (q (q (w 0x263c07987eb036a 0x64c57587fd073a 0x5c3f481710ff6 0x1f444ee87f10006) (w 0x26c13541938a0a 0x137c001852d0137 0x6c63fd87fd0326 0xc19c830b0115)) (q (w 0x26c426541b58ffa 0x92c133809b0fce 0x137c00181b1036a 0x1ff41ce81930fea) (w 0x1fe204dc7e90ff6 0x1eec16f809b0142 0xe743fe81930006 0x26e3f487fb131e)))) (q (q (q (w 0xc045830b14a5 0x1ff426f809b0ff6 0xd43e8409b802e 0x2a940e940358a0a) (w 0xc3fc80350fee 0x13e201ac09b09be 0x21ac3f540a191c6 0x2843f78449035e)) (q (w 0x27743f884df000e 0x1fec0c985050fa2 0xd400b87e90136 0x4b204dc633006b) (w 0x11140ef41af8a5a 0x4b41fe84250fda 0xc0d780a10fde 0x64c3fa89dd0fe2))) (q (q (w 0x28601a85e702b2 0x26c18b834d0195 0x137c00184750e2e 0x56428289dd0fe2) (w 0x26e47180350bce 0x278c1e986330df5 0xd429681930142 0x5c401a409b8136)) (q (w 0x32e1c983e48143 0x4b61a7853914bd 0x140a0acc1eb0999 0x4b4421417184e2) (w 0x4b642588451066 0x23fa0c9c18f11d5 0x15320d6c8b1035a 0x39c1404015802a)))))) (q (q (q (q (q (w 0x6c61a2836c835f 0x12920dac41d1299 0x14e440d41b78cba 0x202c40641bf903a) (w 0x75625584908383 0x1f9a05cc1eb0171 0x1394066407f80fe 0x10240bd849083bf)) (q (w 0x8062b186e682f7 0x14c2016c98f0059 0xab43fb420b975e 0x8663f787f50fe2) (w 0x10b210ec6370e8d 0x6c3b242238e26 0x1403e822a847b 0x2e9c0dd86148457))) (q (q (w 0x90e24a87f88483 0x2c2c4da85db0a51 0x845b7424d86c2 0xd1a131c9b513c2) (w 0xfc2140c361080a 0x115c140429191ea 0xfbc075429394fa 0x29431b85450ab2)) (q (w 0x7cc54e8b750a16 0x178c4ba83cf032e 0x2492052c0170bbe 0xa9c20e81fd05fe) (w 0x13d2052c0a5002e 0x1fdc49b87fb131e 0x8fc11040eb8c6e 0x1b8a14ac9b506c2)))) (q (q (q (w 0x12ac05a4187830e 0x29613380a4854b 0xb1a153c23912e9 0x101c2a142ad85be) (w 0xa262588288856f 0x882158c1970561 0x1a6215cc3fb00a6 0xfbc2ac42cb8af2)) (q (w 0x14d2166ca210af2 0x190c2f742cf831e 0xb4e18a808a85a3 0x432170c6030a29) (w 0xbbc10a410d8686 0xba62928518842b 0xbae13783bf13b9 0x10820bcc3cd02f1))) (q (q (w 0xa0c04584cf0986 0xaf4179408b8c06 0x1b3433e82bd8636 0x138c48d42ed8506) (w 0xc643f942ef89c2 0x212a18cc7fd0006 0x10ac22487c30962 0x2bac27c43298826)) (q (w 0xcc62f3863e865f 0x15e406d8ac10a89 0x10941fb4343802e 0x67419f8336869f) (w 0xd5e1c887f0867f 0xe721b0c63309f5 0x1c57d436d927a 0x1e1ce83a106da))))) (q (q (q (q (w 0xd443558b4105d1 0x14340f886af0d5a 0x1c23689d90726 0x4660b9811883e3) (w 0x282062c0c50535 0x1c23f429b9806 0xdb600385ae85d3 0x1c22486030939)) (q (w 0x13ac2dc84a48707 0x14040a24391800e 0xc2c19b41458752 0x1fa414183e30727) (w 0x1c00b8bfb0fd6 0xdb40c68bc6872f 0x65416d81d10f76 0xbcc11681e30636))) (q (q (w 0x5d4095866f062a 0x1bc3fc87d1072e 0x19f45c287ed00da 0xa0c23684610d96) (w 0x247c14e8bfb0fd6 0x1c00b87e9044a 0x5c48f82b680db 0x6443f98173044a)) (q (w 0x6143e887ed0ff2 0x1fec125827500da 0xa343fd406d978a 0x63630787fa80df) (w 0x15120e8c5ff0ff5 0x179c14c422d8bce 0xa662f38466851b 0xf5216dc007078d)))) (q (q (q (w 0x1c3144397800e 0xe860038622873b 0x1fea1d6c0070c49 0x179c23243b988ae) (w 0xefe2f38468877b 0x192a1e3c0070ba1 0x1c20043cd800e 0xf56003840e87a7)) (q (w 0x174a1f1c0070c99 0x179c4e243ed800e 0x101e00384388803 0x2aca207c00708b1) (w 0x1c22d44158bce 0x10e60038460886f 0x11d221ec00708d9 0x1c2424443800e))) (q (q (w 0x115e0038486888b 0x2b4222cc0070911 0x1c3cd445b8bce 0x1186003848c88bb) (w 0x1242232c5e716b1 0x179c0694467800e 0x11a60038c2a81a7 0x307a236c007092d)) (q (w 0x1c24e44738bce 0x11f600384a288eb 0x27aa23fc5e71079 0x1c25e4481800e) (w 0x121e00384be890b 0x132a244c0070991 0x1c109448b800e 0xed600383b48427)))))))) (q (q (q (q (q (q (w 0x133a246c0070999 0x179c063448f800e 0x124600384da818f 0x13ba24ac5e70a1d) (w 0x1c5b64497800e 0x6ce0d987fa893b 0x1fea251c5e7145d 0x1c12a426f84de)) (q (w 0x12962f38aca84ab 0x7621ddc0070775 0x179c0f741d9800e 0xd4e003835283df) (w 0x1fea1d7c007075d 0x179c33f44ad9602 0xbe600382f8897b 0x10a225fc0070a19))) (q (q (w 0x179c2954429800e 0x131600386ee8987 0x2ea026c0070099 0x1c04e40bb800e) (w 0x1c2f38018813b 0x108600384208033 0x7da087c5e7021d 0x1c15441f78bce)) (q (w 0x3be2f380ee8553 0x572088c0070221 0x1c049415d800e 0xd62f380348127) (w 0x38a000c0070001 0x1c0ac40e3800e 0xb6003802c82b3 0x1fea075c00701d5)))) (q (q (q (w 0x179c06142938526 0x5ee003817a8187 0x752064c0c90ff5 0x8543fd41d5800e) (w 0xbae17587fa842b 0x1fea003c0070115 0x179c036408b818a 0x316635829880db)) (q (w 0xba214cc53906d1 0xda600184ed071e 0x13b418a848505e9 0x14e433441338266) (w 0x20ac41682f5888a 0xaec2ce438f8006 0xc222874d0852 0x25d215dc1e10b62))) (q (q (w 0x5c133893b170e 0x80c2e18485800a 0x169415d863d040e 0x7842d2838f0436) (w 0x16943fb42bb8b62 0x16c28842bb8576 0x128c1238c190bae 0x12c11681b911ba)) (q (w 0x12e2d2821b0406 0xb2a02dc0d102dd 0x156a068cbad0472 0x15d4179416f854e) (w 0x15d41e641b98506 0x1e0c0dc8811048f 0x6e621c84370cfa 0x10dc3018783048d))))) (q (q (q (q (w 0x34400181b91046 0x7842d885c30096 0x86c10182bb045a 0xc214404b8b4a) (w 0x31942eb855a8373 0x204c2148816848f 0xb2e2148804854f 0x156c1c7c5d70669)) (q (w 0x1415d822d0106 0x12c2e181fb05fe 0xba2025c21b0b4a 0x5c02543cd8006) (w 0x128e214884a8097 0x8b4102838f02dd 0x81c17f85c30576 0x12e10d85a50096))) (q (q (w 0xaee24987d507e1 0x30821c7c1750919 0x32460c897900de 0x234101820704a2) (w 0x1be10d85a50b86 0xb1c25380dd1659 0x67c6288735073a 0x5bc123853d0ac6)) (q (w 0x167429b84850a8e 0x11143b886cd0e9a 0x211440384370872 0x80c10381e10b62) (w 0x86c2e283b30b86 0x2345cc80030b4a 0x2032064c04b00de 0x2f8c0e8416f8596)))) (q (q (q (w 0xb0c163827901ba 0xeb4366860102de 0x245cc80030872 0x24ec0cf8c510aaa) (w 0x7842d885630bae 0x23410385c30406 0x169410d85c5068a 0x1dc4064804b00de)) (q (w 0x32413389748193 0x16942e1808d0406 0xc21b804b0436 0x170c1018207090a) (w 0x12c046821b0b4a 0xa9c21480788193 0x20742be82ba80f3 0xc940e8844100f2))) (q (q (w 0x30642aa87090566 0x24ec4ba82b1170e 0x170c10181e10b62 0x86c2d28207000a) (w 0x1c7421c867d0616 0x2345cc800305d2 0x80c49282670096 0x2342d2821b0b86)) (q (w 0xe3a03cc04b00de 0x5c4492824f0616 0xb7c3e1848504ce 0x1bc03c8817100e) (w 0x81c5cc81e10192 0xf3c2e1808d0406 0x169410d804b0b8a 0x20c4251886280df)))))) (q (q (q (q (q (w 0x16940f085b100de 0x1be0258b990006 0x17c60c818d14dd 0x1bc2e283cf0406) (w 0x12c046821b0b86 0x80c10384850b4a 0x12c10d85c3011a 0x25742a6404b8b4a)) (q (w 0xc222873f0fea 0x8ec4ba85630692 0x81c046820507ee 0xf2417d841b020a) (w 0x12c10d85c5068a 0xa94081405f8b4a 0x1fbc27680eb0e4e 0x16c08c87f10fa2))) (q (q (w 0x3441d187fd1832 0xbfc116805f052a 0x2c183863d011a 0x293410382050476) (w 0xf241eb810507ee 0x169450c85c50836 0x206a025c04b0436 0x170a02dc81d08da)) (q (w 0x12e2d2821b0096 0x1fe43f988a1078d 0x1fdc4ae8a1680bf 0x1594619406f8fea) (w 0x3260ee82b080f3 0x702075c7130799 0x2b1c40141038506 0x572082c81d1036)))) (q (q (q (w 0x13cc16941198506 0x5c60c4820a82df 0x11f20c6c4fd04dd 0x7d433d41c189ca) (w 0x65c0f9850a83bb 0x8160478720832f 0xaf20bbc1770fe5 0xa5c01842078506)) (q (w 0x67406a8c5d02d2 0x1082018c04503ea 0x1e0c1f1421b8892 0x94627683b6848f) (w 0x123c1a986450841 0x110a14ac2830892 0xbd214bc9d11226 0xb3c03342a78b66))) (q (q (w 0x1fd424580568563 0xa441e94057829e 0x43445b82fa8523 0x1dc45a83f4821b) (w 0x43c1ca82928567 0xa4e1f582e8821f 0xfea00fc17f003d 0x3f400d802309b2)) (q (w 0xbca0bfc017017a 0x302412142bb8c86 0xaf63fb87a30ff2 0x6c1fd89df0761) (w 0xefc0028463068a 0x2f407e802302fe 0xe34148417f802e 0x8c11e83fb07fa))))) (q (q (q (q (w 0x2f424140238036 0x1fc45d58022847b 0x110407c82c50fe6 0x5a2011c0bd002e) (w 0xff40e041698302 0x1fc400583ab07e6 0x5a2148c0030fe6 0xeac1fd80490086)) (q (w 0x3c4148845f0016 0x11dc23d80bd0046 0x5fc24c89df082a 0x5fc05e886e8047) (w 0x205c0b088188093 0x1c7436682c90506 0x1fd40d582e90872 0x16b44bf89b50fce))) (q (q (w 0xe34001863b1762 0x12407c801b07f6 0x2da400b87e9017a 0x277c24c8415068a) (w 0x2c4c06e844102fe 0x8e0bf84990046 0x8a024c14f00bd 0x2f444740238c72)) (q (w 0x5fc24c83fb02c3 0xdb436887fc8523 0x22840a787f50f16 0x1d543d187f30ff2) (w 0x2ddc3f389e1086e 0xbec14880050566 0x115424c80170006 0x8c0bf8c8d045a)))) (w 0x29189b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008926175512887328),(1,63),(3,36574249204341140709924919),(10,7261360160768925175141195976376392),(11,183),(12,579425459884845125990410076198),(14,1040449725315276938),(15,66496713050082214595928203),(17,1058469071896043671),(19,4464621029225822404656),(20,12618608887587232473170),(21,12550668433),(22,13873068562588726337592),(24,2497980217539715966025615690251206556965232774),(25,4169446089253156413457),(26,123709890822259),(35,1657456619971805232),(36,13577884625315765780527),(37,1941675),(38,12987052816778924843040),(43,1080990364070174734),(44,1540129),(45,579425458482892557694504747046),(46,936862535235518603),(47,13577884625315765780528),(48,12147990681),(51,85772108693537),(52,136349643120727),(54,7600873807215386288143),(55,109416420787241579843117103),(57,11745362077),(58,1117015867521171488),(60,108203325485551235583762470),(63,113809051148334),(64,7379454318343925956742),(65,72846414748439485005226118),(66,113261375783055),(67,12618009843415447429145),(69,9187564043225106022514),(70,1532018),(73,4464634531777159290905),(74,1040455770481967273),(75,15034171485),(77,132506252452040),(78,1657456619972001840),(79,136905372623052),(80,15101305032),(82,1085496168090656943),(89,9150639029324163661929),(90,1585320401054203933),(91,1585355589789032545),(92,91277847448039477437923375),(93,64683287418134133270364192),(95,1630365194696343594),(97,950359589014364275),(98,594279228978066643760893263987),(99,74962256293718162583183475),(100,1053970418393014441),(101,12322906976431257542670),(102,4464548965584940433470),(103,7932820613957418115208),(104,75264524655623515695079595),(105,9187559539075991535731),(108,16711590067),(109,75264524655623515695136942),(111,11745362065),(112,129205167022126),(113,702611573675876394),(117,343),(119,39881586526890674543404501694432034864),(121,4464630029826598035485),(122,995415928132460742),(123,1080987069696835665),(125,12987016787981905428497),(127,123157450194977),(128,10469744731),(129,70730646769448073858342963),(130,7261682063565781206096727329161263),(133,11745435681),(134,8892299034010014236811),(135,69823399124062662661619851),(136,7896026202250874249295),(137,837769598262837394),(138,1585320401255989280),(139,8486322022506594091054),(140,4243233054552609906714),(142,8043428996612623147089),(143,131955220553809),(145,102816082436129),(150,59487983428382150590640564383324520527),(152,8302021239699354034383),(153,114860719424477891580616733),(156,11879653422),(158,1085495068646301872),(160,34156102444238196309229597),(162,8080619774019407945867),(165,62129588273200),(167,131951059410991),(168,123709286916303),(171,15100813336),(172,481918149437284378),(173,96768768565387),(174,481917599077490714),(175,127005338452137),(176,116008611340426),(180,8117274542246364086412),(181,8523413693231168536710),(183,4464630033125334278173),(184,15101190301),(186,119857236893723),(187,123155772538913),(188,9187559534127987933328),(189,3579064710501731868689),(191,117661905838231),(195,15100780689),(198,8302030246898272804978),(201,132506252288153),(202,222104838832168),(203,8486344547104082747565),(209,96768433111086),(210,127005002899502),(214,1040449725382910150),(215,93694961032858202682998803),(216,9187564045424532250829),(217,8302003222002040750194),(218,1085496168560361649),(219,522476936913190974),(220,486447589735653418),(222,1117025214175879373),(223,8634112156672665083962),(224,436899197003218976),(227,126457662332999),(230,11275600029),(232,1099002567986659442),(233,522479686363349054),(234,4464548962835691454496),(236,1053962173397303378),(238,932341891634405515),(239,4464548965035184619582),(243,7464521016090145353291259355865136),(246,32340684347767820887670790),(247,9187559539076595515507),(248,9774940821433947097956886708803946875298016018442),(251,1103501769634365555),(252,933994),(254,8597218666330316988586),(255,16711999689),(256,1612416773058781282),(258,747748125482682656079890096145),(259,6369444191570174390306302847287351),(261,123708950970525),(262,16711999657),(265,940869492838205937824014409800),(266,1035949424625729650),(267,11437499272096421175318),(268,111834272426527470155358258),(269,4280162589091381624882),(270,1859771),(271,117659959230487),(272,8634058125027579117706),(273,1932092624492707862),(277,8486434621845811880075),(278,15705333875),(280,12617777201),(281,15200837754806638182480),(283,6125881982250684735367682497757198),(286,950373332573937807),(288,9150666051479267565703),(289,1080922741420982334),(291,226507180703804),(294,72846304045475188767637681),(295,96768298819737),(296,12765664862997775097882),(297,517290349550164463064450039035320150122540),(298,463901001343385614),(305,8523413693780991590574),(308,11611144337),(309,544998784078938174),(310,132503232192657),(311,995415378846400626),(313,72846414644858892733243558),(315,990912320115400731),(320,8523364152535823220878),(323,14352080331592878678034),(324,12618117929805699014681),(325,4169401058206027333664),(326,819754100241612915),(328,1008926727215898775),(329,391858252256100374),(330,34759975013189260312764442),(331,508965587939475516),(332,109412029908202684592807978),(333,123709890969756),(336,16174669984),(338,12987052816778588848157),(339,4243260102541874544682),(340,1711431637256331309),(341,15101296797),(342,93696215411453014768295958),(343,96218878574734),(344,1013424275837812769),(346,11745337497),(347,4169401053257083912221),(348,8634058125027579355278),(349,11585082259373344309290),(350,8855491120848356311102),(351,15101198493),(354,123155504037921),(358,75264524642109966758838415),(359,15101198489),(360,13651108588432176685106),(361,4464630030376555208733),(362,132505983885488),(365,1585320401054597152),(366,11437526291494759424041),(368,4464630041924447223868),(369,53332421574688),(372,3506238),(373,8302030246898474532978),(374,1072109273214080734491128037431),(375,1747449987975569480),(377,1414163272303001642),(378,4243237584543737692202),(379,1540279456911474758),(380,517946396431958042),(381,1085484072322023622),(386,14430126103),(392,14314948153214964662301),(395,12766200854575686836250),(396,1117015858796429344),(397,11437499272096421175334),(401,70729023428980979902038154),(404,846825948315481241548315213846),(405,1414162722278776874),(406,1085487920612253835),(407,75264524615085620752662728),(408,128657491705971),(415,1121523862108176544),(417,9187564044875917074606),(421,16174546990),(422,85768014356507),(423,1085491219147604110),(425,4243165518152533000218),(426,13208413748962376736809),(427,104580717454789898616406075),(429,16711491744),(431,1080992568462647392),(432,136904970084512),(433,810744151469572235),(434,109411956121219791879364655),(435,1040455773166362759),(436,481935193209544730),(437,968388282986676362),(438,508963937866727472),(440,13356523701925722153039),(444,15101141137),(446,102816082534545),(449,4464630033677036478526),(453,8523332621290513440904),(456,522479685289484350),(457,1310781),(458,127007620407462),(459,1585320401323098144),(460,8486488680436583743688),(463,93695994050526330417889302),(464,1693419988130267224),(467,127008022667399),(470,1693419988130267192),(471,747786514375157185341655736334),(474,3579078220201102409754),(476,118211795902578),(477,414381199000584218),(478,963886882650996851),(481,128657490829387),(483,1657386792527724592),(485,12618554794363924963398),(486,428),(489,1585320401323032608),(490,1585320401323098192),(494,12765583798203610259485),(498,1504246261309063182),(499,1504246261309030414),(500,1504245711217672206),(502,1657386792259289136),(504,1558296054712647754),(512,1103499570611110003),(513,12987052816778052313120),(514,113813212414094),(515,436899747295903776),(519,279253966913945622),(521,1540279456911376406),(526,132506856513705),(528,522480784197009458),(529,1085497266461343889),(533,1540278906820018198),(534,1540279456911474710),(537,1558295504352788506),(539,3383358),(540,3539006),(541,1080987069898670224),(542,3440702),(543,72543814313632103021019278),(545,3407934),(546,3473470),(549,132506251927705),(552,12987016787981636993041),(553,544998782736515128),(555,114860719424482289627127837),(556,486438792501616669),(557,981902930294153331),(558,34760417753075723381891134),(559,123155772473377),(560,3383355),(562,136904030027891),(563,436897547735777312),(564,3948013103325701980174),(566,4243233078742872473638),(567,111829918476942290041921591),(569,9187559539073843781747),(570,522480785270915134),(574,436899746759032864),(575,1080930438875078768),(576,13872496542762007986201),(577,113811198722191),(578,8892384612296391229579),(579,481918149437308975),(580,3579078221850168524829),(581,463901001410535438),(583,517946946456313882),(584,871584749101432061770966245408),(586,916150591327488634579128811570),(587,544992735422562360),(590,1711427238203187229),(594,851280397144834163),(596,103365838373009),(598,16711590002),(599,123709018448075),(603,4169446089253357748241),(604,222657614946376),(605,11611119761),(606,1103481976277581939),(607,481939041164967978),(609,104580717454789895864901658),(610,13577925168710481223788),(639,66196547657538609962229900),(642,123709890822301),(644,16174686254),(645,8486322025807343861928),(649,1711431637323751453),(650,522479686363103292),(653,1085491219952951496),(655,113809252540462),(657,1040445325121503367),(659,1085497268071989420),(665,123709756604576),(671,72846267097939996992471174),(673,436893148481060893),(681,981870491076845706),(697,224306882388040),(701,1085496168560730313),(703,8486322025807008301102),(706,28723519550),(708,1085494515534741673),(713,9150666051479267508390),(716,4169446099150103363632),(719,8634112177563386011744),(720,13577884630817484636257),(734,3911169165215450349574),(778,74962256293718159898493070),(803,129199126544416),(809,1842038771873669164),(818,213856219643910),(819,8486466158039661658246),(821,218254266155014),(822,12987016787981838319633),(823,222652312666118),(825,224853617901608),(826,91277847263391892178780174),(829,932341891634380939),(830,3547451),(833,216057524879400),(835,2877773149089082458118),(842,3318043),(843,16712081577),(848,218256548134952),(855,17531121683048928624328710),(857,3318091),(860,132506856521777),(863,3547439),(868,1630414672786972770),(869,3449143),(870,3547447),(872,2039913),(876,1085481323207401670),(881,123705796829329),(886,224306009833544),(891,74962293200719307437859016),(898,3514703),(903,3449175),(905,3514711),(907,3416411),(909,12550791341),(910,3514715),(912,11142315338119512449038),(918,3023201),(927,3481959),(928,933978),(930,198465338834984),(932,3416427),(934,3481963),(935,118210788909194),(941,123159933321309),(945,16376463480),(947,3449203),(951,16174710961),(955,12765583798204147130397),(999,1117015863091470423),(1028,8486511180284925698087),(1078,113813011112078),(1079,968358042658816138),(1084,9150621011629736509529),(1085,9150666047626010296409),(1089,136349643186265),(1094,13872496542762679066649),(1095,83022926962826),(1103,123709823770769),(1104,131951059804241),(1107,11585037196439035723823),(1111,9150666051479267770566),(1114,116562259992721),(1120,114363101986887),(1125,11142671185715952746510),(1127,1085481323408703627),(1128,1711434386102509621),(1133,15101296793),(1137,132506252337312),(1139,3514721),(1140,16174620832),(1145,102814874558598),(1150,1013431426891784399),(1153,3481903),(1159,136345952133207),(1164,12081045679),(1174,12617900201),(1181,96768768655499),(1182,2039968),(1183,132502762291357),(1192,1711431636585504828),(1194,96768634388637),(1196,13208413754460270542886),(1198,128650578813027),(1201,9150670557827942449320),(1206,1080987070167130256),(1210,1085496168627437740),(1212,74962293200719305290121384),(1213,113809252556943),(1215,932341341542989959),(1221,1918659564040838266886),(1222,1558298803491651610),(1223,16643956851),(1225,1666398390298755122),(1228,837768498549981340),(1229,132503634780316),(1230,93469629595694),(1232,132505379938511),(1234,13208332681418425950255),(1238,1058466322848465038),(1240,1085491219280551951),(1241,8523413684433464967302),(1242,1040455773166624934),(1246,103915594293390),(1251,1085496166949920910),(1253,123709756661920),(1256,1711429987989159996),(1259,1657386792460615728),(1260,3449191),(1261,1040449725315760270),(1262,123709890977992),(1263,1925234),(1264,69823804979453883109982342),(1265,9150670557827942711496),(1268,83568722632727),(1271,16711065705),(1276,132502963167313),(1279,11342708881),(1289,436899197137535038),(1291,13355929156955920621615),(1295,1630365194696540234),(1297,981863890114289680),(1298,12617752729),(1300,1085496168627806416),(1302,1040449725517127830),(1311,12550643865),(1317,113813010128967),(1321,15101034649),(1340,132506721820832),(1342,127008023134415),(1347,127556637737062),(1350,959354692097482902),(1354,111829881506892948957519927),(1355,1824007880823758854),(1357,32947176566074573828030504),(1358,132503701921952),(1359,1794106),(1362,2039925),(1365,1666456664415027250),(1366,14020070494803673833564),(1370,132503768924305),(1379,108203104088588605979025455),(1383,132502963200081),(1388,16174522513),(1393,8560329705972183711912),(1394,837765199746654363),(1397,16712081639),(1398,16712081609),(1400,16711819465),(1402,13651707570481151828023),(1407,15975961310911032246286),(1409,11142887365099632590862),(1410,12684951709),(1411,34156176267255934228168756),(1413,1044962122311327951),(1419,32039633624114613744893962),(1422,1080963428250927248),(1423,1666395090622799925),(1426,16108044397),(1427,16174489745),(1428,85771571437601),(1431,1085496168627699915),(1436,886437913989574825051809439842),(1448,12322934001327489499150),(1455,12685107368),(1460,116009685147786),(1463,118211392749703),(1467,932356186829086859),(1468,8486322025257252274310),(1469,11275575449),(1474,12148015261),(1477,16174522521),(1478,1116978477548707933),(1480,1080949679992873053),(1484,1794162),(1491,127008760782983),(1492,12987016787981905813536),(1493,14630527069),(1496,1022436975872401546),(1505,79170139185167),(1506,113259361722383),(1510,100949106403997718168330257),(1515,56826413423925238221193362),(1517,11342651537),(1523,1121528814071316649),(1532,56826413423925238221193367),(1533,12550840480),(1535,6899879516919020281999),(1537,121510666248348),(1539,15100805213),(1546,1310769),(1550,1062978720112394410),(1556,1121528814205984944),(1559,11745435808),(1560,16174776366),(1564,127008023109782),(1567,10805313552),(1576,128106460790951),(1587,10738704529),(1590,88518270001231),(1598,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x882159cbab03a5 0x126405e800b0036 0x6e011817f0522 0x2eac1f8838d07f5) (w 0x1fc43f984990882 0xc14882e90e3a 0x53c24542cb82fe 0x1f44bd87e7068b)) (q (w 0x2f400d82cb00c6 0x6e00b87e90fea 0xb1c2b1861f0ec5 0x120c3f381ab158e) (w 0x11d4509838d07f6 0x1fdc22081f712ba 0x276421c86cd0fe2 0xdaa0fbc003087a))) (q (q (w 0x7dc1dc810d1342 0x2f406e87f50036 0xa44011817f0932 0x6e3f980170fd2) (w 0x2da400e83950501 0xa1a00ec499035a 0x2bc177829f05e2 0x10cc1f882c70592)) (q (w 0x10e425f871d0d9a 0xe14585853705d2 0xa040cf838d06de 0x1104001810f13b6) (w 0x2be1dc87f10fe6 0x67c11a89030889 0x158c1b6410d8fce 0x1f9c0a7810d0abe)))) (q (q (q (w 0x7405780630906 0xee44d088b50ff2 0xa4405e80dd0006 0x8c3fb80170fd2) (w 0x6c24c81ad07fa 0xc121401d82fe 0x4361fe87f7015f 0xae4086824d0cf5)) (q (w 0x842b189e10906 0x8b44da85590e9e 0x2f400d81ad003a 0x8c0bf8499002e) (w 0x4c41fc401b8522 0x126411e8221003b 0xec2010c01b02fe 0x4361fa8023895e))) (q (q (w 0x1fe40a780270ff9 0x276c013c62f0fea 0x109420c84790762 0x4341fe842702a2) (w 0x223c00187e7003a 0x5fc24c80bd0042 0x16b4124401d8036 0x2ec44da402187f6)) (q (w 0x11e401087e7004e 0xff42138151084a 0x26b41fc83fb080a 0xc5b4801d02c2) (w 0x7600d817f0932 0x236c29a847702a1 0x7400280f9031e 0x6e00d80bd002e))))) (q (q (q (q (w 0x118c00ec3bd1731 0x275c396866c8043 0x1840ce4027882e 0x75c12740bd8976) (w 0x604132893b0152 0x30bc0184045808a 0x29f45bc804f008a 0x6c0c08005002e)) (q (w 0x21b40a2807d02e2 0x1f453e8b7900a6 0xc600d8005002e 0x412022c01b0935) (w 0x6ac1cf405380de 0x1b2c3fa87e90fd6 0x256441140a9887a 0x158c1418631103e))) (q (q (w 0x1fa40d585510592 0x10f44ec86cb0fea 0x15040e84105802e 0x5c089810513be) (w 0x49c06b86190642 0xcec1ad827103b6 0x1845128327033a 0x60406e80450692)) (q (w 0x3e400180310fce 0x1407e801b14fa 0x2f6c05e4031802e 0x1fb438283e6808b) (w 0x2f60018bc505d2 0x49c082c1db0675 0x3e40c08104821b 0x3e45bd8017000a)))) (q (q (q (w 0x6040938017000a 0x41600b800501f2 0x5c0028a2501f1 0x49e1a287f4821f) (w 0x4c63f38bc500ad 0x2c14098835d0715 0x4c60c085310876 0xba438283e50fd9)) (q (w 0x2141018055071a 0x3dc00187e7178a 0x22bc1a480bc82c3 0xe9402a83d90b46) (w 0x2143f3820d02c2 0x1fa409380f70876 0x2f142988131068e 0xc9c0c080170fce))) (q (q (w 0x3f46178321160a 0x35c08d80310302 0x2c1400b800501f2 0x414087816502ce) (w 0x3e40878b0517b6 0x2c0a018c017000a 0x1563f38bc5029e 0x60458281630219)) (q (w 0x1407c8031144a 0x12a43f34031802e 0x3e45c58030810b 0x21bc018c017000a) (w 0x258c2df8978817b 0x1dbc23284ac81f3 0x672082c2d5037a 0x1a5c5c2876f12aa)))))) (q (q (q (q (q (w 0x5b41338ae4821b 0x6640cd832501f2 0x278c1e28c1d07a2 0xcea07cc5bf0682) (w 0x41408680f90ede 0x16fc29340f98c76 0x3e65c280f9127e 0x121c332830d0621)) (q (w 0x464141812f0256 0xab2082c1a10352 0x158c543410d81ca 0x125c0cf83490a96) (w 0x1eec16f810d0512 0xba438984390d9a 0x186c3f780690006 0x2c9455281b680d3))) (q (q (w 0x18ec31e8097014a 0x4363f587f30006 0x43e61483430369 0x46e53e801b1871) (w 0x1ff2093caa50841 0xdcc1d0412b85be 0x10f2097c56b0a9a 0x14e442f41318006)) (q (w 0x58e18582f282c3 0x5964f084411555 0x8d20b3c1830415 0xc117416d8006) (w 0x60e00182c682ff 0xb220cdc0030585 0xc20341ad8006 0x6de0018a12836b)))) (q (q (q (w 0x103a0dec00308a5 0xc21b41d18006 0x7de001843883af 0x1112101c0030885) (w 0xc22e420b8006 0x8d60018466845f 0x11b211ec00308d1 0xc23e42438006)) (q (w 0x93600184b68493 0x74a127c0030769 0xc24b41d38006 0xa06001828a84e3) (w 0xd4a143c0030775 0xc06642898006 0x8de0018236819b 0x1452135c00304d5))) (q (q (w 0xc25f428b8006 0xa7e00185848523 0x2ea156c0030a85 0xc00c40bb8006) (w 0xae600184208033 0x24a077c00301dd 0xc0d740938006 0x77e00181de835f)) (q (w 0xada0bdc00302f5 0xc2cc42b78006 0x1e00180068587 0x7c2163c0030721) (w 0xc1c141f18006 0x75600181d48593 0xaf2165c00305c1 0xc05442bd8006))))) (q (q (q (q (w 0x5be001816e8153 0xaca153c003054d 0xc16942b38006 0xa4e001829285a7) (w 0xa5a0e0c0030381 0xc17a42978006 0xb86001867485ab 0xa5202dc00300b5)) (q (w 0xc09342958006 0xe001821a824f 0x44a018c0090061 0x20c0e24113802e) (w 0x7162e481e68107 0x1fca02ec35900b9 0xff40a541e78492 0xea400286668297))) (q (q (w 0x18c03b82368437 0x140278b78846f 0x5c03e83a913b6 0x7d431c8484809f) (w 0xea44ed801716f2 0x10fa174c07d000a 0xbbe03e83a904ca 0x2cc40d81410fb9)) (q (w 0x2e445c683ed038a 0x1d5422f87f30492 0x159c58340b383ae 0x21ec43c83c707da) (w 0x3fc12482db08e2 0x246403087f3053a 0x1d541e688e70496 0x22d406980b303ae)))) (q (q (q (w 0xba417784dd08aa 0x18e41fb83fd10da 0x5c4ed822b1732 0x92c03e83a9009e) (w 0x54422a84dc80c3 0x1f41fb886d13ba 0x90c40640b38752 0xb6c17988790506)) (q (w 0xcec3f981810616 0x19f40858999066a 0x11cc1e681f711ce 0x314402d819912ea) (w 0x18449d819f0386 0x2de40f081f50166 0x140278b990c72 0xfdc1fe8b770692))) (q (q (w 0x1f41d489db0456 0x1d54023404f802e 0x56c125826703ae 0x1f41fb83fd0c72) (w 0x21b429940478752 0xd8a02dc07d0752 0x16c06f810b01fe 0x137202dc07d02e6)) (q (w 0x244b6843f0042 0xea403e806187ee 0x2ea059c047009e 0x2cc06f81850316) (w 0xea41fb83fd0fe6 0x16e02d804f00fa 0x137410f84410525 0x21b402d89dd11b6))))))) (q (q (q (q (q (q (w 0xea40238b770692 0x5c02787ef00fa 0x7746288974808f 0x5c02382671276) (w 0x11e1d4863916ee 0x922027c3a900c1 0x22844eb405b9142 0x1863fc87f7029e)) (q (w 0x110410f82930fdd 0x54426e88db08aa 0xfdc436801713ba 0x2ce1d483fb0692) (w 0x17b415c8103037d 0x4c40698767131e 0x18e44ed84551342 0xea443683f70c7a))) (q (q (w 0x2ee22080171732 0x11041498081043d 0x86c20e847b0fde 0x6c05d804f0042) (w 0xd2431c8009000a 0x5c1d4886d07f6 0x117c0f3401b8166 0x6c26e814509be)) (q (w 0x21b41fb83fd0166 0x127440c401b8752 0x1fda010c35f0fb6 0x9240b987f90466) (w 0xff40eb87830042 0x51426f89dd07ee 0xcb41d4863d09ba 0x8ca010c6390036)))) (q (q (q (w 0x1fe43fb87f30a42 0x22d422a87ef05ee 0xfec1fb834907fa 0x5cc1e681d70e26) (w 0x18e400d832d0752 0x2e32027c0210882 0x1fcc12481d50c5e 0x1fbc215821f003e)) (q (w 0x11e423d84550e26 0xd241fe88b5079a 0x5c1d483fb07ee 0x134401084410036) (w 0x21b40598021009e 0x3f4092401b8752 0xb140048005002e 0x7e0b9801b00ee))) (q (q (w 0x512010c02f16f5 0x7a00ec009003a 0x117c27f801d0042 0x6c0218077058a) (w 0x13f4155401d82e6 0x23f4167401f803a 0x7400f806711b6 0x17200ec01b00ee)) (q (w 0x7e02389dd11fa 0x144f086390459 0xeba010c047002e 0x18e40fb86bf182a) (w 0x11c3f3863d0042 0x2e640b9801b00c6 0xac200ec017003a 0xeba010c4fd11fa))))) (q (q (q (q (w 0x26cc0fb86bf029e 0x5c00283ef084a 0x1dc03180470fce 0x18e4116863d0036) (w 0x15a017c52f1732 0x18e407a83811452 0x1dc03180470fce 0xbc00f88fd13ba)) (q (w 0x2764029401f8036 0xbe10187490262 0xba027c077029d 0x17842f185b10ac6) (w 0xebc125804f1342 0x8b44f081f70d7e 0x1422a86390c7a 0x18c02387e7002e))) (q (q (w 0x1faa017cb990036 0xfbc2f085b100de 0xebc125804f0936 0x7dc10186bf0e92) (w 0xbc31e86390236 0x11c3f380171732 0x14fa017c01b00c6 0x9ac3fe405387de)) (q (w 0x16c426e84df0c62 0x92c02983f30baa 0xebc02783a9000a 0x2e640fb86bf00c6) (w 0x6c31c863d005e 0x15e00b80470fce 0x180c0ea859f0bd9 0x1104200862b0ffa)))) (q (q (q (w 0x7400485d500ae 0xff40988767003e 0x92c027805307e6 0x2e640fb86bf075e) (w 0x1f9c03180170fde 0xbc31c863d008e 0x15e1d480050036 0x1764cd809f0b21)) (q (w 0x87c31787cf0859 0x134423d805d02d2 0x1c4c31e84410802 0x1763f78b99079a) (w 0x137c1e988090031 0x177c2b1805d09ba 0xfcc46783fd00ae 0x13c02982fb0db2))) (q (q (w 0x239c35f83af0496 0x2400283cd03ee 0x18c02387e70752 0x7c00e801b0086) (w 0xbc5cc863d0c72 0x158c15e4009802e 0x1afc11b819f0ab6 0x6603b87e703ee)) (q (w 0x263c3fe84ab0741 0x158c0eb87710fe6 0x6404180db0ab6 0x18f45cc822d0012) (w 0x6c02380050c72 0x5c01787ef003e 0x2615687d0800b 0x4645cc40198fe6)))))) (q (q (q (q (q (w 0x1fa43fb801b8fd6 0x11c3f380170c72 0x1600281490252 0x7441e685eb0445) (w 0x7616f80e50126 0x9aa00fc2b50fcd 0xb7c0de402f89ca 0xc6c08381ac8087)) (q (w 0x37c3f340478506 0x2bc41978178809f 0x15e07987d080a7 0x1760c38c7d0fe5) (w 0x1de29883790141 0x1760b9805d02ee 0x141427e845b0a69 0x19c0b88173031a))) (q (q (w 0xb14298805d058a 0x2a02ec17300ba 0x2f425040318062 0xdfc1c380cf018a) (w 0x5c42258505031a 0x19e29884fd0a6a 0x174033829b0a61 0xb4c54f408182e6)) (q (w 0x8402987d10ffa 0x14c426f85350102 0x14e0b9805d00ce 0x3b410a808d0225) (w 0xbac0d981510236 0x17402985350a62 0x14e0b9807702e6 0x85a022c04500b9)))) (q (q (q (w 0x5cc1344081860a 0x5cc4ff819c8107 0x2c9c02e40838106 0xa5c0b781f88127) (w 0x27e27983150ffa 0x18bc3008461048d 0x1fcc18a84f3013e 0x1fe43e887eb00a6)) (q (w 0x2fea022c0450126 0x116041804502e6 0x117c02e80ed0061 0x1740788053008a) (w 0xcdc0ed8b048063 0x14c022845f0676 0x1740b98031024a 0xb601687f88063))) (q (q (w 0x123a022c30b0595 0x1ec3f3405382ea 0x20e05287e680bb 0x99c06882cd0489) (w 0x8d44fc82708127 0x44121409f85be 0x7cc3f3400f801e 0x2ce12087e6814b)) (q (w 0x1fd43f6822f0fe1 0xf8450f40bb8fde 0x31612f8196817b 0xf4a067c11b0fdd) (w 0x84a068c3ff09e2 0x34e1e9839706ee 0x10944e386f7069d 0x22e34b808a81cb))))) (q (q (q (q (w 0x2772025c04b0bc1 0x3b60c8853106f2 0x36a078c425057d 0x24e00b822d0126) (w 0x99412e80ff0339 0x3ce0b9833b04c2 0x92c11381630679 0x9fc187848681eb)) (q (w 0x3fe21a853481fb 0x5d2006c00d0d0d 0x1fac31c810398ce 0x3a42de8a94820f) (w 0x28b45b781648217 0x151c06e810b0fde 0xabc191410b8506 0x3203dc07b04ca))) (q (q (w 0x2e2006c037015a 0xfc05f4113982a 0x654360866f04b6 0x229c108832b0d06) (w 0xb840e481a90582 0xf6c056800d1196 0x1d240fb867d0d7e 0x1f9c0f580890406)) (q (w 0x7dc33e80f4801b 0x2b61418b98807f 0x1afc46582e1007e 0x1c205fc7e703ee) (w 0x6840d486830d0a 0x1b3445381ad0626 0x2b433e81eb0656 0x1f9c0fb80bf006e)))) (q (q (q (w 0x341ed80890fd6 0x1fdc3f5800500f6 0x363f581070206 0x2c5c03181e904a9) (w 0xddc1c6846b07ee 0x263408a828707fa 0x5c3fa80970002 0xf34473871d07b6)) (q (w 0x1fcc12787eb0b2a 0x1f9c00686390fe2 0x39c067407181be 0x113c0db40ad8216) (w 0x654359866f0736 0x85c0d481cb0546 0x78c0f480ad035a 0x7e4247828305f2))) (q (q (w 0x5c06f87e700e2 0x1d9c0fb86cd07b6 0x93c3f585950262 0x3431c87f10fe6) (w 0x16c40878b2480e3 0x1fdc006801a815b 0x1c4002807b0fce 0xb04118817e800b)) (q (w 0x684170401b83d6 0xfdc37680630ce6 0xe341fe837708d6 0x4540e08313050e) (w 0x56413d8097131a 0x1fcc3f8824f02ba 0xf34473871d0fd6 0x13c3fb81f70d7e)))))))) (q (q (q (q (q (q (q (w 0x16038800d000a 0x99c139823f0a15 0xff4450835b1672 0x4c44ec80170492) (w 0x1372006c7f50fce 0x3426f86410d92 0x17bc2f9898f0882 0x4c43b387f50a72)) (q (w 0x1eea006c2030e92 0x5bc44687d1056a 0x17a027c7fd131e 0x13c0498b25182a) (w 0x1dc43aa87e7001a 0xa0c3fb87f303ae 0x14e4168400d8fd6 0xb82037c7f500de))) (q (q (w 0x4ec03288cb007e 0x264c0ca80b10d2a 0x1b3435f87fd05ba 0x3f411281310ece) (w 0xa0c4538313062a 0xfe3f581f70cfa 0xfc04980ad0091 0x3411288a700de)) (q (w 0x1d540fb867d0506 0x1d24098876703ae 0x1e8c3f584c10406 0x33a006c1290fee) (w 0xfe1e688e7009a 0x1431c800d1731 0x2e641c9848e801b 0x1fe2006c7eb001a)))) (q (q (q (w 0x239c3f3866d0542 0x1263d187f1079a 0xd1c3b783890bc5 0x49409080d701aa) (w 0x37418d81090f76 0x5c3fa80a90356 0x1124093404d8fd6 0x46c3fe87ef00cb)) (q (w 0x1f4407c804d007e 0x70422b87f907fa 0x12404b866d022a 0xf34473871d0506) (w 0x1e0c0fb867d0d9a 0x1fc43f987eb03ae 0x277c00287a3001a 0x25c150805a8093))) (q (q (w 0x952038c7f30fce 0x1ee0f580b90122 0x1fd401f808b0ff9 0x70402d83fd00f6) (w 0x1fdc1988071012e 0x1fcc3f887a30092 0x140fb86bf0fd6 0x19b43fc4005801a)) (q (w 0x1fa2006c7f10f46 0x1eea002c017000a 0x5bc44687d11716 0x11843b887fd131e) (w 0x1fcc08f80008093 0x319c3e8405b802e 0x19f43c187a308ae 0x7dc0eb84090e3a))))) (q (q (q (q (w 0x1fc43f68001079a 0x18e43f980170fd6 0x25c1244071800a 0x24631c808b823e) (w 0x14ec39b86530101 0x17bc18984410fde 0x180c00389930006 0x7dc36682830a8e)) (q (w 0xcfa001c1310ece 0x1e474857914f2 0x2062ad80c90b25 0x1fe43fb8c150585) (w 0x1fcc03880050fda 0x1fac02487f28127 0x1f9c03788a68093 0x1d243f582830542))) (q (q (w 0x4c4101867d0ece 0x122054c7f703ee 0x24c03880a9000e 0xa0c0378486800f) (w 0x80c3a481310ece 0x1be00389de8093 0x12e446882a90329 0x2ea42d985710c3a)) (q (w 0x1ff42d082810806 0x239c3f587ed0ff2 0x75c3c18755079a 0x102463387a280e3) (w 0x1fc45d581c106ae 0x1fb41e6871d1732 0x1403787f30fd6 0x1600b87e9000e)))) (q (q (q (w 0x10440208447162d 0xf743bb82f9049e 0x1c743e8834d0912 0x6140064007879a) (w 0x141e688e7000e 0x1fcc3f5859507b6 0x1e31c87f10ff2 0x81a020c4f30939)) (q (w 0x1f9c339830f05ae 0x53c0e782570ae6 0x3ec228837b0496 0x6143d182bd00be) (w 0x2dc3dd80410fa2 0x19f43aa8783164a 0x7dc0eb88e70d9a 0x1fac3f987f9079a))) (q (q (w 0x102003c007000a 0x2443f9405f8b66 0x1b44038406f800e 0x1d5403787f70b42) (w 0x1e00387f303ae 0x2e64006406f93be 0x1fe402f87d1030a 0x75c47387830fd6)) (q (w 0x1fdc0038005079a 0x10a003c7f300de 0x363dd87fd1106 0x18e45d58aa501a5) (w 0x239c2ca85c9096a 0x191c0eb8783079a 0x10e00387bb001a 0x1f4418a863900a5)))))) (q (q (q (q (q (w 0x143f580430302 0xaec16a404393be 0x13c5f3850b03c2 0xa0c3f385ef04ce) (w 0x1fd400b804912ba 0x75c3b881f70cfa 0x1d02024c1310ece 0x604027c7d10266)) (q (w 0x1c743f587f7000a 0x1e0c0fb867d079a 0x142a02fc04303ae 0x1a5c3f385090096) (w 0x1d400083fd00f6 0x1afc00b87a31732 0x1fac024805f03ee 0x10c3fa80070fee))) (q (q (w 0x1f442d8804080bf 0x17c13a81850846 0x143f581d70f06 0x102400c405f800e) (w 0x660c581810f46 0x1be00b8b990001 0x1f442798b9906ad 0x1bc20487a3030a)) (q (w 0x1fb41e6871d0092 0x1fdc00380050fd6 0x142a021c04300be 0x1f9c13380171336) (w 0x27a024c1e103d6 0x9d40c587bb1106 0x6040068b9880bf 0xfc04b84f30fa2)))) (q (q (q (w 0x2bac02180050ffa 0x1e8a006c0070086 0x1ff402f888302f6 0x1fb400c8aeb0f76) (w 0x1c0218005001a 0x12c400e40058fe6 0x53c5e2848a800f 0x1eec0c38066801b)) (q (w 0x62423782df0fde 0x1fac02b898f005a 0x1d9c0eb87710ffa 0x18e43f889df0262) (w 0x1fd44ae8af48033 0x4c43b3801d8fd6 0x5c43e8402d9732 0x1fc4021c133007f))) (q (q (w 0x1c743f587f700af 0x1e0c0fb867d079a 0x14d2016c02d03ae 0x159405783fd18da) (w 0x1fd43fe87f70fda 0x9943f3405f8ff2 0xb6016805e80cf 0x18e4029c05313bd)) (q (w 0x5c4037c7d1062a 0x1ce03987e680e3 0x115c3e886e3001a 0x277c31c87f10fea) (w 0xa7c38e87eb00e2 0x75c3c181f70cfa 0xc54029400d8ff2 0x62403740538fa2))))) (q (q (q (q (w 0x363f5800d00e3 0x1f4409989cb0fe1 0x3054126407582e2 0x1ee3f687f90f46) (w 0x14c407684df06ad 0x1fdc03a807b0dc6 0x287c13b85f280eb 0x1d9c4ae8283091e)) (q (w 0x1fdc10187490262 0x12743f884df1732 0x6243e88133062a 0x1fd43fb8b2500ea) (w 0xf3438e87eb0ff2 0x75c3c181f70cfa 0x1d6002800d801a 0x14d421880a10a61))) (q (q (w 0x238c0c4804e80f7 0x1fdc1e6871d0fd6 0x75c3c181f70cfa 0x13e0988767003a) (w 0x112c088826f0555 0x2e643f881330fa2 0x1d9c00e804f0fda 0x4c438e867d0f06)) (q (w 0x1fdc1e681f703ae 0x5c3f587f50ffa 0x62403787ea803b 0x124179404f80f6) (w 0x7dc33e87f70506 0x2e643f587d1062a 0x1e0c3e881330fe2 0x75c0c4871d0cfa)))) (q (q (q (w 0x1fdc03d83cd03ee 0x1d4024c04f0fd6 0xc3f8404f800a 0x16543fe87eb0c72) (w 0x1be027800393be 0x92c5cc80450671 0x3b43d14045849a 0x1fe44e587ed008a)) (q (w 0x732022c7f70ffa 0x1f9c3e881e102be 0x2c941b281330372 0x1143f880430fda) (w 0x1c743fb87f90fd6 0x1e0c0fb867d079a 0x10e101874903ae 0x11616f8481019d))) (q (q (w 0x1dc4022898f1731 0x10c0c787bb03ae 0x67c04040458ffa 0x1545cc822d0636) (w 0x1b3435f87eb008a 0x1eec16f819103ee 0x1163fe8043031e 0x1f4402281330fe1)) (q (w 0x19f43c180430312 0xf340fb81d70e3a 0x143f5806f0fee 0x6ec3f34055809e) (w 0x1d60fd87e680df 0x1f9a03ec07d0fcd 0x8e43f340818476 0x24e4de87e68123))))))) (q (q (q (q (q (q (w 0x26ca04fc22515c5 0x2ffc3f340a9844a 0x2de49687e68163 0x1f9a05cc71b0fcd) (w 0x89458e40bf92fe 0x33e11280da8193 0x1f9a069c3670fcd 0xdf43f340d583fa)) (q (w 0x36e2c487e681af 0x1f9a06fc5230fcd 0x2543f340e78246 0x3d61128262812b) (w 0x1f9a07cc22b0fcd 0x18543f340fb85da 0x31606287e68207 0x2b2083c10d0fcd))) (q (q (w 0x3cc3f340ad844a 0x42601887ee81e7 0x5b2085c98f08dd 0x277a047c099011e) (w 0x1fc409887670216 0x1fac00281090c72 0x96420b83ec821b 0x1a7c172817d0ad2)) (q (w 0x3a454b866b0d9e 0x7c0d5831b035a 0x4dc09a86070f76 0x112414a846f010e) (w 0x277c0a981090506 0x1fe431c87f100a6 0x1d5430d87f50fd6 0x1c3c0fb86cd03ae)))) (q (q (q (w 0x143f981310ece 0x2684026401f821a 0x23c3f683d50362 0x2a3434e817d179a) (w 0x1eec06e80e90cca 0xa5402381ad026e 0x75c39280310506 0x6bc1e687050d7e)) (q (w 0x1fd40b9834b0356 0x25c3f881f70d9a 0x1fac31c805302a6 0x424086801f0fe6) (w 0x3ca00fc9df000a 0x1fdc3fa81730226 0x7c00281f70d7e 0x3cc002401f8fd6))) (q (q (w 0x18e403287f0808f 0xa0c0028109021a 0x1c82026c9df0fd6 0xcf409d824b006e) (w 0x264c350844d0d22 0x13044c780fd0552 0x7dc35f81d70f06 0xc2c3fe81310ece)) (q (w 0x42c3f84037890e 0x121c16e8155006e 0x1fdc0b982830232 0x4c43b381f70d9a) (w 0x121a01bc1090ffa 0x2e62032c15d02aa 0x11c3f5804d006e 0x292c2094087800a))))) (q (q (q (q (w 0x6c1c680cd06ae 0xf7427380650616 0x7ac0b987d101c6 0x1c3c0fb86bf0fee) (w 0x12ac10187170262 0x6e3f881090fe6 0x196129831313a1 0x2ad43d180990409)) (q (w 0x1943fc841d160a 0x1fc400d809703be 0x5cc3fe8037010e 0x1fcc3f5801f0a8e) (w 0x75c3c187550fee 0x80c3a481f70d7e 0x14084804d008e 0x33c63380608037))) (q (q (w 0x285c02085370fa2 0x1fcc0b98017015a 0x1e0c3aa87eb0fee 0x11c101874903ae) (w 0x7c00d8005009a 0x68a002c0170fd2 0x7840cf84c50666 0xa0c24382f3035a)) (q (w 0x19f436681d70eaa 0xa2c3008b9903ee 0x1f440c789e9062a 0x46c0b889cb0fde) (w 0x1402287f9164a 0x6e31c87f70fd6 0x18e400d857b0a35 0x7e027801b800a)))) (q (q (q (w 0x143f5817100a5 0x1e0c24e4037803e 0x5c43e881d709da 0x1fac00f87f1164a) (w 0x4ca020c005006e 0x1f443c1871d0cfa 0x3c40eb83cd03ee 0x1fac3fb87f10082)) (q (w 0x7e0028037003e 0x7e43f88457007d 0x1e0c38e867d0c72 0x1fac0eb83cd03ee) (w 0x3201bc595000a 0x15a006c00511c6 0x1fac3fb800d0036 0x1c740eb878302e6))) (q (q (w 0xdc0fb867d079a 0x1ea006c01f000a 0x14027801902e6 0xd8400240038006) (w 0x1fac00280710006 0xc00e802c8007 0x5cc0214019800a 0x32a00dc00500aa)) (q (w 0x6a00ec40b00d6 0x236a00dc0190006 0x1400d857b0142 0x3ea00fc0190006) (w 0x1b3418d81050a12 0x6243e883151732 0x1ff43dd82df0a62 0x15ec4ee81f70fee)))))) (q (q (q (q (q (w 0x6400180050036 0x1f4200fc01f0fd6 0x26c3f881330556 0x1c740eb87830fee) (w 0x7c0fb867d079a 0xc00d857b0fd6 0x8ca00cc019000a 0x1e8c2058461180e)) (q (w 0xcc039401b81da 0x11643e886e30f46 0x1fdc00d87f10786 0xa2a00dcb250ff2) (w 0xc543fc80af13de 0x6c0c48c6d0fa2 0x1fac3fb87ed0ff2 0x640028003001a))) (q (q (w 0xc57580488007 0x5c3f48019000a 0x14c457881ee8007 0xe641a340058a6a) (w 0xd24054400d95da 0x6e0b088588033 0xfe200fc7450aed 0xfda016c8af083e)) (q (w 0xb9c0014033965e 0xfe31e8002806f 0x2ca2020c2a710b9 0xadc415404381ce) (w 0x11e3fc82a7008b 0xb52020c04110cd 0x712024c84d06be 0x26740d1805d0496)))) (q (q (q (w 0x1682026c079033e 0x1140eb87550aca 0x10e0218002808b 0x144c027c4b31535) (w 0x100c05a835504fa 0x6c24a847f01a2 0x114407882f10b2 0x1cfc0eb87830e4a)) (q (w 0x11609887670416 0x1fdc3fc82a70fe9 0x126024884e80a7 0xa02ac28f0005) (w 0x18ec0014057863a 0x186070800280bb 0xa032c1490005 0xc040014071828e))) (q (q (w 0x1ee0a1800280e7 0xa043c3070005 0x4fc001408f8642 0x26e18480028133) (w 0xa046c08d0005 0x29400140a185fe 0x1d603a8002814b 0xa054c31f0005)) (q (w 0xbf400140ad8606 0x2d654e8002815f 0x1aba065cb5f0005 0x2fe400140cd806e) (w 0x3765eb800281a3 0xa058c0b10005 0x28fc00140b98172 0x38e10e800281c3))))) (q (q (q (q (w 0xa073c8f30005 0x35c001402b8056 0x20e041800281af 0xa076c0f90005) (w 0xdc0f840f197f6 0xe062800281e7 0x10a01bc037020d 0x243c014404382a6)) (q (w 0x9411040298fde 0x1fd414c87f0804b 0x2ab2062c7f70fda 0x9c42140f99446) (w 0x13a013c1c501f2 0x7040d3812f081a 0x6c16a824305c6 0x211c407847f0f66))) (q (q (w 0xa741a4802710b2 0x4e4040819d0442 0x10419a824b00ce 0x1e0c3b887550fee) (w 0x294105873f03ae 0x1740f0804900ea 0x210c2d9802e8037 0xfc050801a804f)) (q (w 0x204047833c8037 0x12ac1e583490442 0x1fdc02180410fa2 0x1c4c00d81730212) (w 0x12403a803f079a 0x124200dc05d03c2 0x1242017c181030a 0x11c3e880e101ae)))) (q (q (q (w 0x2ea021c1d70e4a 0x11e01881090956 0x1243fb80410086 0xfc0f0801b00ba) (w 0x9e02680268037 0x254413c830b0135 0x9c423847f092a 0x1ff402e87f70fe6)) (q (w 0x82c39f81310ece 0x1060eb87550f06 0x21413c824b01dd 0x23c017809b0672) (w 0x75c39280450fa2 0x1fcc02387fd00ba 0x1043fe805d0fee 0x21c046803f0036))) (q (q (w 0x1064c782b28037 0x1ff43fb80270ff1 0x82c39f81d70eaa 0x23401f801b00ba) (w 0x9e01f808b0037 0x174413812d108d 0x1c4c014808d0892 0x424105873f079a)) (q (w 0xfc00d80270062 0x25d200dc0370fe6 0x6a001c00301aa 0x30c200dc05d0106) (w 0x14245f380278196 0xc602e87f68053 0x14e4019820107f1 0x6e00b801a8067))))))))) (q (q (q (q (q (q (q (w 0x10e02e81e100a5 0x1163f7821f0651 0x109407280810095 0x11e00d805d0086) (w 0x312024c4a50669 0x784023820b0e9a 0x1fda023c03f00ba 0x67c3fc87f500f2)) (q (w 0x12e105873f0346 0x45c02580b10015 0x9405f404b81da 0x3b4025807f004b) (w 0x17402387fd00be 0xa025c03f0036 0x11c02580038a12 0x2c940dc404780ba))) (q (q (w 0x12e3fb87ed0fe2 0x21c023c0470119 0x3b40128116809b 0xb242748014804b) (w 0x159455682c7025e 0x263c3fc87f112ba 0x1e0c39f87f50fee 0xf6c0eb820b0ee2)) (q (w 0x13402e80030ffa 0xff411e4015807e 0x83c07980390a5e 0x137c1e08447089e) (w 0xc5c4ae84330b36 0x1fb43f883c3018a 0x1c743a687f50fee 0x5402e83cd0416)))) (q (q (q (w 0x11c094801b007e 0xa40294015811a 0x1201cc01503c2 0xc2c05b40058006) (w 0x2c4276857f052e 0x1fc428f87f90fa2 0x62400180250fee 0x25741b84005800a)) (q (w 0x963fa87ed0fe2 0xc105874d000a 0x5402e803f0072 0x1fba001c08d0036) (w 0x127c3f887d104a2 0x5c40a685530182 0x1c74094801b01da 0x9401f8003079a))) (q (q (w 0xfc02e820b0e9a 0x23400a805d0052 0x1624f82188007 0x5603880650015) (w 0xcd2001c0170005 0x6e11681030122 0x28400d80810669 0x6e046800300ba)) (q (w 0x32a012c03f0095 0x26c0718039812a 0x2b400dc0030036 0xb8c08e8846808f) (w 0x13625581d5036a 0xb41a480eb0089 0x19c02687f314a6 0xfc005804900fa))))) (q (q (q (q (w 0x1ff4059801b015e 0x17411680c70fde 0x2e40ce402d8006 0xb4026c055008b) (w 0x6c0238003034a 0xf4c017875a805b 0x66a017c7f301ee 0xbc0ab87e90256)) (q (w 0x9e40248067066e 0x7dc36683cd11ce 0x2bc01f802d009a 0x8b42c9819f0036) (w 0x11c00181a500ba 0x23400d80af00b2 0xc20e80268037 0x9a016c0610036))) (q (q (w 0xb4001801b01b6 0x1fc427682888037 0x6a016c7d1004f 0x37c005402f810e) (w 0x194059800a808f 0x8b400d800300e2 0x1ec023404980ba 0x31c3f7802d0132)) (q (w 0xbc00d81290006 0xb6024805d045a 0xda406980e70fa1 0x1fc43f684c30fde) (w 0xb41e6871d0fee 0xc02e822d0092 0x30c2016c01b0252 0x23400d802d00e6)))) (q (q (q (w 0x28419a401b802e 0xff401183f6805b 0x1fe40eb875507da 0x92c03a803f006e) (w 0x8b4048855b0ac6 0xb4040801b00c2 0x1840f080250006 0x9601387ee8047)) (q (w 0x674049807d0015 0x8c071809501ba 0x12f4317400b8006 0x6c00580570136) (w 0x254022400b8046 0x8c001805d045a 0x15402b809a804f 0x2e011800b004e))) (q (q (w 0x9e001822d0071 0x26c06880c3093d 0x9e02e8023004e 0x2540ce80a90135) (w 0x8c001805d045a 0x130c01e80cc805b 0x6b405580e90096 0x8240168279051a)) (q (w 0x1fbc0b5819f033a 0x7dc013871d0d9a 0x8b404a87e9079a 0xfc011800300ba) (w 0x36404d400b8016 0x8c00d800b00ae 0x1f42013c0e70017 0x54013811b004a)))))) (q (q (q (q (q (w 0x9600581290006 0x1fc43e884ed062d 0x17409483cd0e3a 0x2c012801501ce) (w 0x26740718ba68017 0xc011800b00de 0x1740144003811a 0xe00b801b0006)) (q (w 0x1fdc14b84ed0fe1 0x1fe4047830b0fa2 0x4c43b380048017 0x26c06882790186) (w 0x10c02e803f0016 0x9f416c819a800b 0x16dc01d898a8017 0x95416a8291001e))) (q (q (w 0x178c1fe8318801f 0x60c125813d0c42 0xd44009848b0fda 0xa1400781ed0022) (w 0x26942f7800b0ac6 0x25740d58ac706aa 0x1fd44c787fd0fee 0x1d9c365820b0e7e)) (q (w 0x1743f480030262 0x79400f400b800a 0x3e2458255039e 0xff44d8803f0001) (w 0xc105873f0066 0x4603187f50fee 0x10bc4d8800d0001 0x1fbc2cd85b10bca)))) (q (q (q (w 0x71c13683e107be 0x3c0088bc50fda 0x26942b18375163e 0x1fd43fb895d158e) (w 0x4c439f874d0ece 0x1724001805d0416 0x1fa4002800b0c36 0x1dbc05a89748003)) (q (w 0x1743fb8ac70ac6 0x1fa43fa820b0e7e 0x14001800102e6 0x90c460806c8003) (w 0xcd412581ab0916 0x32405180a700ae 0x1fdc02b80f1066a 0xc02e87e90fea))) (q (q (w 0x15c19a40058002 0x445e282750017 0xc3fa80010916 0x2a002c00500ba) (w 0x1fa400080050496 0x40b980f0800b 0x9a40ce4001800a 0x1fcc61f8076800b)) (q (w 0x7b2006c0890017 0x180c1aa85ef050a 0x1d9c58f8255001e 0x6ac12183750262) (w 0x3e105873f158e 0x2b1c2b186b90915 0xec2008c20b0e7e 0xfec2028051007e))))) (q (q (q (q (w 0x90c1a4801100c6 0xf4a008c1ab0fee 0x2bfc2e5800d0972 0xf3447381f70916) (w 0x6540d5824306ea 0x257458f805303ca 0x1fe42b481310ece 0x82c39f87f7158e)) (q (w 0x4e00187f500ba 0x18c114814b07e9 0x14c50f838d0026 0x1d3400080110ff2) (w 0x90c1a4895d0416 0x1fd40d5805d0fee 0x2b6400440018006 0x3c5e183df001a))) (q (q (w 0x6ac12183510b92 0x2f400940098006 0x43f680090ff2 0x90c4ae820b0e9a) (w 0x1fd40d5805d0fee 0xaa000c7e90006 0x64c01a40098322 0x343d1400f91b6)) (q (w 0x1fc41e1801d16a2 0x932006c7f70006 0x463fc87a3029e 0xf34382803f0019) (w 0x3602e87ed0ff2 0xfa43dd83a70031 0xfc1d683c305be 0x402009c09f0ac6)))) (q (q (q (w 0x1fc422481d901c2 0x1fbc00387bb007e 0x263c3fe841d0026 0x8b4000800d019e) (w 0x75c3b883cd0e0a 0x363f6805d0006 0x2c28e803f00b5 0x1fb4006806b178a)) (q (w 0x2b3c156400b8006 0x4e0eb87830a26 0x4c3f98c3f01fd 0x263c13a8ad90fa2) (w 0x2f14035800b019e 0x17411687ed001a 0x236a005c0010006 0xc2c262400d806a))) (q (q (w 0x10415989d10c02 0x272009c7f3012e 0xd42b1889f029e 0x8b410681ff013e) (w 0x1a426f88da802b 0x544c787fd03a6 0x1fe4592803f0026 0x4005822d01ea)) (q (w 0x1fdc0eb87830eaa 0x1f42009c00300ba 0x3200ac2a501c2 0x1eec00a87f30af6) (w 0x4c06787fd000e 0x3d40eb87ef0e4a 0xc005805d045a 0x600b87e90002))))))) (q (q (q (w 0x27fc0b9800508bd 0x160b980f108be 0x1463380e10589 0x5cc49e400582e6) (w 0x44018400b8002 0x300c01a400d8fda 0x3446d81670042 0x42400387bb0012)) (q (w 0x400280170fd2 0xe00587fd0006 0xc000800f0009 0xc00387ba8007) (w 0x5c3f4800b0ffa 0x4680010212 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h55 h59 h79 h92 h95 h96 h108 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1070 u81 81),Z2015,Z2965⟩,⟨(R Z347 u79 79),Z1247,(R u98 Z2163 98),Z3342⟩,⟨Z567,(R u125 Z1483 125),Z2364,Z3683⟩,⟨(R u96 Z815 96),(R u98 Z1828 98),Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2043,Z3091⟩,⟨Z386,(R u18 Z1293 18),(R (R Z2220 u108 108) u123 123),Z3488⟩,⟨(R (R Z614 u92 92) u108 108),(R u96 Z1529 96),Z2448,Z3752⟩,⟨Z922,Z1882,(R (R Z2726 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4124,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),Z2064,(R u62 Z3194 62)⟩,⟨(R u65 Z450 65),Z1355,Z2276,Z3546⟩,⟨Z651,(R u98 Z1735 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3791⟩,⟨(R Z966 u81 81),(R u34 Z1922 34),Z2783,Z3929⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4159,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1213 96),Z2106,(R u63 Z3270 63)⟩,⟨Z520,Z1410,Z2330,Z3620⟩,⟨Z700,Z1789,(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨Z1023,Z1971,(R (R Z2909 u119 119) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2020,(R u62 Z2977 62)⟩,⟨Z353,Z1262,Z2175,Z3397⟩,⟨Z575,(R Z1494 u95 95),(R Z2378 u126 126),Z3703⟩,⟨(R u96 Z819 96),(R u98 Z1841 98),Z2692,Z3876⟩⟩,⟨⟨⟨Z158,Z4105,Z158,Z158⟩,Z1132,Z2047,(R Z3096 u59 59)⟩,⟨Z400,Z1311,Z2227,Z3496⟩,⟨Z618,(R Z1551 u126 126),Z2460,Z3760⟩,⟨Z934,Z1893,(R u125 Z2743 125),Z3907⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),Z2076,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z460,(R Z1367 u59 59),(R Z2299 u61 61),Z3574⟩,⟨Z664,Z1746,Z2597,Z3803⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2859,Z3935⟩⟩,⟨⟨⟨Z307,Z4165,Z307,Z307⟩,(R u96 Z1222 96),(R Z2116 u97 97),Z3319⟩,⟨Z532,Z1448,(R u62 Z2335 62),Z3637⟩,⟨Z719,(R Z1794 u97 97),Z2654,Z3839⟩,⟨Z1037,(R Z1984 u55 55),Z2920,(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),Z2028,Z3001⟩,⟨Z363,Z1273,(R Z2191 u59 59),Z3445⟩,⟨Z587,Z1508,(R u63 Z2388 63),Z3721⟩,⟨(R u96 Z823 96),Z1860,(R Z2697 u114 114),Z3880⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4112,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1152 u55 55),Z2054,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),Z2233,Z3525⟩,⟨Z627,(R (R Z1574 u15 15) u32 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3764⟩,⟨Z950,(R Z1903 u97 97),Z2753,Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4137,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1188,(R Z2086 u33 33),(R u63 Z3235 63)⟩,⟨Z491,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u125 Z2308 125),Z3589⟩,⟨(R Z668 u79 79),Z1765,(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R Z2883 u55 55),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R Z322 u15 15),(R u96 Z1226 96),(R u34 Z2128 34),Z3327⟩,⟨Z547,Z1464,(R u62 Z2343 62),Z3654⟩,⟨Z723,(R u34 Z1800 34),Z2665,Z3858⟩,⟨(R Z1044 u17 17),Z1997,(R (R Z2935 u59 59) u61 61),(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2039,(R (R Z3017 u114 114) u126 126)⟩,⟨Z373,(R Z1285 u81 81),Z2211,Z3456⟩,⟨Z592,(R u62 Z1520 62),(R u63 Z2399 63),Z3737⟩,⟨(R u82 Z907 82),(R Z1874 u33 33),Z2710,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4119,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,Z2060,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z443 65),Z1343,Z2240,Z3539⟩,⟨(R Z639 u15 15),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2499,Z3784⟩,⟨Z961,(R u34 Z1911 34),(R u62 Z2767 62),Z3918⟩⟩,⟨⟨⟨Z261,Z4154,Z261,Z261⟩,Z1201,Z2094,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R Z507 u66 66),Z1398,(R u125 Z2319 125),Z3596⟩,⟨Z680,Z1778,(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨(R u82 Z1000 82),Z1955,Z2901,Z3951⟩⟩,⟨⟨Z333,Z1235,(R u98 Z2151 98),Z3335⟩,⟨(R Z559 u79 79),(R Z1473 u61 61),Z2356,Z3670⟩,⟨Z792,(R u34 Z1811 34),Z2678,Z3862⟩,⟨Z1057,(R (R Z2009 u111 111) u119 119),Z2948,(R (R Z3977 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4034,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1071 u81 81),Z2016,(R u62 Z2966 62)⟩,⟨(R Z348 u79 79),Z1248,(R Z2166 u108 108),Z3343⟩,⟨Z568,(R u125 Z1491 125),Z2368,Z3684⟩,⟨Z816,(R u98 Z1829 98),Z2683,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2044,(R Z3092 u59 59)⟩,⟨Z387,(R u18 Z1299 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3489⟩,⟨(R (R Z615 u92 92) u108 108),Z1532,Z2456,Z3756⟩,⟨Z924,Z1887,Z2733,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R u62 Z3195 62)⟩,⟨(R u65 Z452 65),(R Z1363 u59 59),Z2283,Z3553⟩,⟨Z652,(R u98 Z1736 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3792⟩,⟨(R Z967 u81 81),Z1929,(R (R Z2801 u114 114) u126 126),Z3930⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1215,(R Z2112 u97 97),(R u63 Z3272 63)⟩,⟨Z521,Z1414,Z2331,Z3632⟩,⟨Z703,Z1790,Z2647,Z3833⟩,⟨Z1025,(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1077 18),Z2021,(R u62 Z2978 62)⟩,⟨Z356,Z1264,Z2177,Z3399⟩,⟨Z580,Z1500,(R Z2379 u126 126),Z3716⟩,⟨(R u96 Z820 96),(R Z1850 u108 108),Z2693,Z3877⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,Z1140,Z2051,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z406,(R u82 Z1319 82),Z2229,Z3512⟩,⟨Z624,(R u63 Z1566 63),Z2461,Z3761⟩,⟨Z935,Z1894,(R u125 Z2744 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2077,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z471,Z1381,(R Z2300 u61 61),Z3575⟩,⟨(R Z665 u79 79),Z1752,Z2604,Z3805⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2878,Z3936⟩⟩,⟨⟨Z310,(R u96 Z1223 96),(R u34 Z2119 34),Z3321⟩,⟨Z541,Z1452,(R u62 Z2337 62),Z3639⟩,⟨Z720,(R Z1795 u97 97),Z2655,Z3840⟩,⟨Z1038,Z1985,Z2922,(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2029,Z3007⟩,⟨Z365,Z1274,(R Z2193 u59 59),Z3446⟩,⟨Z588,(R u62 Z1509 62),(R u63 Z2390 63),Z3722⟩,⟨(R Z825 u79 79),Z1866,(R Z2699 u114 114),Z3881⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,(R Z1153 u55 55),Z2055,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2235,Z3534⟩,⟨Z628,(R u96 Z1646 96),(R (R Z2485 u111 111) u128 128),Z3765⟩,⟨Z951,Z1905,(R u62 Z2755 62),Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1189,(R Z2088 u33 33),(R u63 Z3236 63)⟩,⟨Z492,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2309,Z3591⟩,⟨Z671,Z1766,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z995,(R u98 Z1948 98),(R Z2884 u55 55),Z3945⟩⟩,⟨⟨(R Z326 u15 15),Z1227,(R u34 Z2131 34),Z3328⟩,⟨Z548,(R Z1469 u61 61),(R u62 Z2345 62),Z3661⟩,⟨Z777,(R u34 Z1801 34),Z2666,Z3859⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),(R (R Z3972 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z2040,Z3071⟩,⟨Z374,(R Z1286 u81 81),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3458⟩,⟨Z593,(R Z1521 u32 32),(R Z2404 u15 15),Z3738⟩,⟨(R u82 Z910 82),(R Z1875 u33 33),(R (R Z2721 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,Z2061,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z446 65),Z1346,Z2241,Z3540⟩,⟨(R Z640 u15 15),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3786⟩,⟨Z962,(R u34 Z1916 34),(R u62 Z2768 62),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z262,Z4155,Z262,Z262⟩,(R Z1208 u32 32),Z2097,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R Z510 u66 66),Z1402,(R u125 Z2321 125),Z3601⟩,⟨Z694,Z1779,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u82 Z1008 82),Z1958,Z2904,Z3952⟩⟩,⟨⟨Z336,Z1236,(R u98 Z2152 98),Z3337⟩,⟨(R Z560 u79 79),Z1478,Z2357,Z3675⟩,⟨Z795,(R u34 Z1813 34),Z2679,Z3863⟩,⟨Z1063,(R (R Z2010 u111 111) u119 119),(R u125 Z2956 125),(R (R Z3978 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u81 81),Z2018,(R u62 Z2971 62)⟩,⟨(R Z350 u79 79),Z1251,Z2170,Z3384⟩,⟨Z569,(R u125 Z1492 125),Z2370,Z3686⟩,⟨(R u96 Z817 96),(R u98 Z1837 98),Z2690,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2045,(R Z3093 u59 59)⟩,⟨Z388,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨(R (R Z616 u92 92) u108 108),(R u96 Z1538 96),Z2458,Z3758⟩,⟨Z925,Z1888,(R u125 Z2735 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4128,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),Z2067,(R u62 Z3196 62)⟩,⟨Z455,(R Z1364 u59 59),Z2285,Z3570⟩,⟨Z653,(R u98 Z1739 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3800⟩,⟨(R Z969 u81 81),(R u98 Z1932 98),(R (R Z2804 u114 114) u126 126),Z3931⟩⟩,⟨⟨⟨Z303,Z4162,Z303,Z303⟩,(R u96 Z1216 96),(R Z2114 u97 97),Z3317⟩,⟨Z522,(R Z1420 u32 32),(R u62 Z2332 62),Z3633⟩,⟨Z714,Z1791,Z2652,Z3835⟩,⟨Z1027,(R Z1982 u55 55),(R Z2911 u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),Z2026,Z2994⟩,⟨Z357,Z1265,Z2181,Z3437⟩,⟨Z581,Z1506,(R Z2380 u126 126),Z3718⟩,⟨Z821,Z1852,(R Z2695 u114 114),Z3878⟩⟩,⟨⟨⟨Z173,Z4109,Z173,Z173⟩,Z1141,Z2052,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2230,Z3521⟩,⟨Z625,(R u63 Z1568 63),Z2476,Z3762⟩,⟨Z936,(R Z1899 u97 97),(R u125 Z2746 125),Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1185,Z2080,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z472,(R (R Z1388 u92 92) u95 95),(R Z2302 u61 61),Z3579⟩,⟨(R Z666 u79 79),Z1754,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R Z2880 u55 55),Z3937⟩⟩,⟨⟨Z316,Z1224,(R u34 Z2122 34),Z3323⟩,⟨Z542,Z1458,(R u62 Z2339 62),Z3641⟩,⟨Z721,(R Z1796 u97 97),Z2656,Z3841⟩,⟨Z1039,Z1988,(R (R Z2933 u59 59) u61 61),(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1100,Z2030,(R (R Z3013 u114 114) u126 126)⟩,⟨Z366,Z1277,(R Z2195 u59 59),Z3447⟩,⟨Z590,(R u62 Z1510 62),(R u63 Z2394 63),Z3733⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,Z2700,Z3882⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4115,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1154 u55 55),Z2057,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z434 65),(R Z1337 u92 92),Z2236,Z3536⟩,⟨Z637,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3773⟩,⟨Z952,(R u34 Z1906 34),(R u62 Z2761 62),Z3915⟩⟩,⟨⟨⟨Z244,Z4139,Z244,Z244⟩,Z1192,Z2091,(R u63 Z3246 63)⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),(R u125 Z2310 125),Z3594⟩,⟨Z674,(R Z1768 u33 33),Z2624,Z3826⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z2897,Z3949⟩⟩,⟨⟨Z329,(R u96 Z1228 96),(R u34 Z2134 34),Z3331⟩,⟨Z554,(R Z1470 u61 61),(R u62 Z2348 62),Z3665⟩,⟨Z788,(R u34 Z1802 34),(R Z2671 u50 50),Z3860⟩,⟨Z1052,(R Z2006 u111 111),(R u125 Z2944 125),(R (R Z3975 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z2041,Z3085⟩,⟨Z375,Z1288,(R (R Z2218 u108 108) u111 111),Z3469⟩,⟨Z596,(R u96 Z1527 96),Z2435,Z3739⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R (R Z2722 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,Z2062,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z447 65),Z1347,Z2242,Z3542⟩,⟨(R Z644 u15 15),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3787⟩,⟨Z963,(R u34 Z1917 34),(R Z2776 u50 50),Z3924⟩⟩,⟨⟨⟨Z275,Z4156,Z275,Z275⟩,(R u96 Z1210 96),Z2102,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z512,Z1403,(R Z2324 u111 111),Z3609⟩,⟨Z695,Z1780,(R Z2644 u123 123),Z3830⟩,⟨(R u82 Z1009 82),Z1962,(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨Z342,Z1239,(R u98 Z2160 98),Z3339⟩,⟨(R Z564 u79 79),(R u125 Z1480 125),Z2359,Z3680⟩,⟨(R (R Z798 u15 15) u32 32),Z1824,Z2680,Z3864⟩,⟨Z1064,Z2011,(R u125 Z2957 125),(R (R Z3979 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u81 81),Z2019,(R u62 Z2972 62)⟩,⟨(R Z351 u79 79),(R Z1260 u17 17),Z2171,Z3385⟩,⟨Z571,(R u125 Z1493 125),(R Z2376 u126 126),Z3697⟩,⟨Z818,(R u98 Z1838 98),Z2691,Z3875⟩⟩,⟨⟨⟨Z146,Z4104,Z146,Z146⟩,Z1130,Z2046,(R Z3094 u59 59)⟩,⟨Z399,(R u18 Z1306 18),Z2226,Z3495⟩,⟨(R (R Z617 u92 92) u108 108),(R u96 Z1540 96),Z2459,Z3759⟩,⟨Z926,Z1892,Z2736,Z3906⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4129,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),Z2070,(R u62 Z3197 62)⟩,⟨Z459,(R Z1366 u59 59),(R Z2297 u61 61),Z3572⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3801⟩,⟨Z970,(R u98 Z1936 98),(R (R Z2805 u114 114) u126 126),Z3934⟩⟩,⟨⟨⟨Z306,Z4163,Z306,Z306⟩,(R u96 Z1217 96),(R Z2115 u97 97),Z3318⟩,⟨Z528,Z1447,Z2333,Z3635⟩,⟨Z716,Z1792,Z2653,Z3837⟩,⟨Z1032,(R Z1983 u55 55),Z2912,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),Z2027,Z2995⟩,⟨Z362,Z1267,Z2183,Z3439⟩,⟨Z586,(R u62 Z1507 62),(R u63 Z2385 63),Z3719⟩,⟨(R u96 Z822 96),Z1854,(R Z2696 u114 114),Z3879⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,(R Z1151 u55 55),Z2053,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2231,Z3524⟩,⟨Z626,(R u63 Z1571 63),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3763⟩,⟨Z948,(R Z1901 u97 97),(R Z2749 u119 119),Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4136,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1186,Z2083,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z486,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2307,Z3586⟩,⟨(R Z667 u79 79),Z1763,(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R Z2881 u55 55),Z3938⟩⟩,⟨⟨Z319,(R u96 Z1225 96),(R u34 Z2126 34),Z3325⟩,⟨Z546,Z1461,(R u62 Z2341 62),Z3644⟩,⟨Z722,Z1799,Z2664,Z3854⟩,⟨Z1043,Z1991,(R (R Z2934 u59 59) u61 61),(R (R Z3970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4055,Z113,Z113⟩,(R u82 Z1103 82),Z2031,(R (R Z3016 u114 114) u126 126)⟩,⟨Z369,(R Z1282 u81 81),(R Z2196 u59 59),Z3452⟩,⟨Z591,(R u62 Z1519 62),(R u63 Z2396 63),Z3735⟩,⟨(R u82 Z906 82),Z1872,Z2706,Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1155 u55 55),Z2059,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z440 65),Z1341,Z2239,Z3538⟩,⟨Z638,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2488,Z3774⟩,⟨Z960,(R u34 Z1910 34),(R u62 Z2762 62),Z3916⟩⟩,⟨⟨⟨Z249,Z4153,Z249,Z249⟩,Z1198,Z2093,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z498,Z1397,(R u125 Z2312 125),Z3595⟩,⟨Z676,Z1777,Z2630,Z3827⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z2898,Z3950⟩⟩,⟨⟨Z330,Z1231,(R u98 Z2148 98),Z3333⟩,⟨Z558,(R Z1471 u61 61),(R u62 Z2349 62),Z3668⟩,⟨Z790,(R u34 Z1810 34),(R Z2673 u50 50),Z3861⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),(R u125 Z2945 125),(R (R Z3976 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z2042,Z3086⟩,⟨Z377,(R u18 Z1290 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3471⟩,⟨(R Z613 u108 108),(R u96 Z1528 96),Z2440,Z3741⟩,⟨Z917,Z1881,(R (R Z2724 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,Z2063,(R (R u125 Z3175 125) u126 126)⟩,⟨(R u65 Z449 65),Z1353,Z2243,Z3543⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3789⟩,⟨(R Z964 u81 81),(R u34 Z1918 34),Z2782,Z3928⟩⟩,⟨⟨⟨Z281,Z4158,Z281,Z281⟩,Z1212,Z2103,(R u63 Z3269 63)⟩,⟨Z516,Z1404,Z2329,Z3613⟩,⟨Z697,Z1781,(R (R Z2645 u119 119) u123 123),Z3831⟩,⟨(R Z1021 u92 92),Z1965,(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨Z345,Z1242,(R u98 Z2161 98),Z3341⟩,⟨Z565,(R u125 Z1482 125),Z2362,Z3682⟩,⟨Z814,(R u98 Z1826 98),Z2681,Z3866⟩,⟨Z1065,Z2013,(R Z2962 u123 123),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
