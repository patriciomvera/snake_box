import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1305694 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102265185058846) (lf 90119) (lf 90119)) (lf 1859747) (lf 63227757748243) (lf 8389566549)) (node (node (lf 112710479093899) (lf 138550948364346) (lf 112710479093899) (lf 112710479093899)) (lf 792729753094504590) (lf 1794139) (lf 3490077)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 1548465) (lf 53332555735073) (lf 3473751)) (node (lf 51129237069845) (lf 120410282221707) (lf 15906726091) (lf 3539325))) (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 5973385299) (lf 68727329366109)) (node (node (lf 25840603750411) (lf 16241279043) (lf 25840603750411) (lf 25840603750411)) (lf 1466419) (lf 1810525) (lf 3326247)) (node (lf 10671546503) (lf 1679555) (lf 63229100089443) (lf 3490145)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 139104127639725) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 48934106488855) (lf 25636634718)) (node (node (lf 1187857) (lf 14362124374) (lf 1187857) (lf 1187857)) (lf 11946737814) (lf 105181121517887267174711324) (lf 3440955)) (node (lf 50029859676187) (lf 98530627489893313900199942) (lf 57731273482311) (lf 3244397)) (node (lf 87971601793174) (lf 12322848423588720590862) (lf 131957100691630) (lf 12482723864))) (node (node (node (lf 9597722763) (lf 128654538260526) (lf 9597722763) (lf 9597722763)) (lf 15906218155) (lf 53332287348809) (lf 3482023)) (node (node (lf 1812127763) (lf 15369764960) (lf 1812127763) (lf 1812127763)) (lf 1548349) (lf 139103053652125) (lf 3342667)) (node (lf 102814874558603) (lf 14564335817) (lf 7047274537) (lf 3252619)) (node (lf 123705863954589) (lf 62127843385361) (lf 1666395641519816754) (lf 95667980976156)))) (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 102158438020455122562727954) (lf 138554908754148)) (node (node (lf 918820095555379338) (lf 14362894422) (lf 918820095555379338) (lf 918820095555379338)) (lf 26941189333009) (lf 12765570287955625001034) (lf 3440927)) (node (node (lf 14228299922) (lf 133056611369066) (lf 14228299922) (lf 14228299922)) (lf 12617908384) (lf 106390194929471084095471648) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 981896882577490058) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 4765048839) (lf 1335374) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929608) (lf 6241820693) (lf 14020102025498824900668)) (node (node (lf 43433863667727) (lf 14362001486) (lf 43433863667727) (lf 43433863667727)) (lf 11289668610479358230546) (lf 53332555816989) (lf 3309867)) (node (lf 963857191810515078) (lf 1876169) (lf 8634112179769926238370) (lf 3309923)) (node (lf 10551681742394114621454) (lf 14027432077) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 9664798854) (lf 16912449571) (lf 9664798854) (lf 9664798854)) (lf 8633859947400709554314) (lf 12617996332616565440534) (lf 1056881)) (node (node (lf 44533509398537) (lf 131955757547606) (lf 44533509398537) (lf 44533509398537)) (lf 32439015923739) (lf 123709890977949) (lf 3350935)) (node (lf 50031738724379) (lf 118210990497927) (lf 1612345848116297766) (lf 3375473)) (node (lf 1318945) (lf 62127843434573) (lf 13577380161132188991536) (lf 14362001432))) (node (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 5973401625) (lf 3211529)) (node (node (lf 5570256915) (lf 133055940280416) (lf 5570256915) (lf 5570256915)) (lf 68723570860061) (lf 6510338139) (lf 3457359)) (node (lf 120407194820755) (lf 14564270217) (lf 128108541542600) (lf 3449251)) (node (lf 10805813393) (lf 132506252353741) (lf 134706483716275) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 56628003282983) (lf 133605361377491) (lf 8657903705)) (node (node (lf 17043571204107) (lf 15033983072) (lf 17043571204107) (lf 17043571204107)) (lf 62125695639569) (lf 121510733439131) (lf 3178789)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 811075) (lf 123709890961569) (lf 3539291)) (node (lf 121506840682651) (lf 6241755211) (lf 68726792478765) (lf 9663873040))) (node (node (node (lf 10134610055) (lf 14631067738) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 16443416787) (lf 139104664527037)) (node (node (lf 96217938927759) (lf 1876046) (lf 96217938927759) (lf 96217938927759)) (lf 16308920467) (lf 68725718605853) (lf 3457327)) (node (lf 84628054144109948558278664) (lf 1026937276964864194) (lf 860261) (lf 3424615)) (node (lf 10551960966121102950414) (lf 44535523139655) (lf 9298226494919463764140) (lf 131951059927056))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 118211661586583) (lf 3187075)) (node (node (lf 6493974569610265067656) (lf 14630559834) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1414162721943142426) (lf 121510733389981) (lf 3227973)) (node (lf 50031738740763) (lf 7047028807) (lf 15504007335) (lf 3482023)) (node (lf 18144022437905) (lf 62128917192783) (lf 16175177905) (lf 1875992))) (node (node (node (lf 7453250302387237781643) (lf 119859250413626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 6510288921) (lf 3522833)) (node (node (lf 10403094675) (lf 15704342629) (lf 10403094675) (lf 10403094675)) (lf 16980091067) (lf 6376087639) (lf 3244369)) (node (lf 120409073868947) (lf 50033081294923) (lf 59930565173291) (lf 3187075)) (node (lf 1008894837821505680) (lf 132506252353681) (lf 134156727894194) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 133051511095326) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 8043744303020015894674) (lf 206715971502168)) (node (node (lf 43431850270727) (lf 15704342595) (lf 43431850270727) (lf 43431850270727)) (lf 11879686289) (lf 990912328639266970) (lf 3162407)) (node (lf 47830836371463) (lf 1859779) (lf 123709823844512) (lf 3375457)) (node (lf 8117288054694580748428) (lf 5436448781) (lf 110016824881924623227781164) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 90068884532266470469812234) (lf 16443482325) (lf 139104597409980)) (node (node (lf 783705509597364358) (lf 16241279054) (lf 783705509597364358) (lf 783705509597364358)) (lf 11363716799950764785684) (lf 53332555702301) (lf 3309875)) (node (lf 1269787) (lf 56630687899719) (lf 1908965) (lf 3391851)) (node (lf 88521357582479) (lf 52232104534031) (lf 1974447) (lf 10603446296))) (node (node (node (lf 5033287691) (lf 123156980039726) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 118761685827734) (lf 3326211)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 103366643826858) (lf 139103322218701) (lf 3211591)) (node (lf 102815008792731) (lf 14027399367) (lf 1908841) (lf 3391859)) (node (lf 53328528777241) (lf 53331750395921) (lf 1990771) (lf 16241279000))) (node (node (node (lf 42333143965709) (lf 126456320278586) (lf 42333143965709) (lf 42333143965709)) (lf 1360113478899384334) (lf 123159866687700) (lf 3424537)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 16980091053) (lf 6376054815) (lf 3342675)) (node (lf 8043618172539944263826) (lf 50033081278475) (lf 1630362445917470762) (lf 3416479)) (node (lf 811043) (lf 50033618231379) (lf 2007157) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 10603749406) (lf 155655) (lf 155655)) (lf 368681) (lf 63228026183699) (lf 8389566517)) (node (node (lf 95118293082253) (lf 639043) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 51133398278219) (lf 3522845)) (node (node (lf 29139004497941) (lf 133056342933606) (lf 29139004497941) (lf 29139004497941)) (lf 1548449) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 51131384569883) (lf 129206375243915) (lf 15906726059) (lf 3359103))) (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 2751782921) (lf 6241820755) (lf 68727329366077)) (node (node (lf 43432789794827) (lf 16241942642) (lf 43432789794827) (lf 43432789794827)) (lf 32439150206995) (lf 53332555817045) (lf 3424553)) (node (lf 118208171532423) (lf 1745091) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1302559) (lf 15906480331) (lf 130307900154029) (lf 9664315408))) (node (node (node (lf 9740205143287027277830) (lf 16107462768) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129205167055019) (lf 12617996333166656897094) (lf 1056893)) (node (node (lf 26939175854093) (lf 15369683030) (lf 26939175854093) (lf 26939175854093)) (lf 1531963) (lf 123709890978005) (lf 3473723)) (node (lf 32437539397651) (lf 98531217785703672605851654) (lf 57731273252903) (lf 3309933)) (node (lf 87971601793166) (lf 12322848423038629232654) (lf 1974385) (lf 548888))) (node (node (node (lf 10403029131) (lf 131953073193006) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 6510288983) (lf 3514795)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 33539064504349) (lf 9298167940976811344076) (lf 3359055)) (node (lf 120407060603019) (lf 15638077641) (lf 7584161865) (lf 3375481)) (node (lf 10805829777) (lf 62128917192721) (lf 1666395641519685682) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 120410953392339) (lf 134706416615636)) (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688745) (lf 12765570287955625000986) (lf 3473695)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 581699) (lf 106390194929471083827036192) (lf 3440987)) (node (lf 85837127663781805736280076) (lf 1053954476615417994) (lf 1941613) (lf 3473791))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 7852433429) (lf 14020102025498824769596)) (node (node (lf 87420906365067) (lf 14630469710) (lf 87420906365067) (lf 87420906365067)) (lf 11289920812058490978322) (lf 51133398294557) (lf 3359023)) (node (lf 48929945346069) (lf 1745101) (lf 8929260084949279064226) (lf 3342691)) (node (lf 86441664234464075638292494) (lf 15906611405) (lf 139104127393965) (lf 15369109520))) (node (node (node (lf 13422895238) (lf 16912769148) (lf 13422895238) (lf 13422895238)) (lf 8633913991695749628042) (lf 119311441748167) (lf 1056865)) (node (node (lf 82209907429036952849072136) (lf 133055269191766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1414163272303001642) (lf 139103053766869) (lf 3547567)) (node (lf 32437673615379) (lf 127008023044231) (lf 1612345848116068390) (lf 3408241)) (node (lf 18144022470681) (lf 44535523155985) (lf 13577380161132188794928) (lf 14630469656))) (node (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 6510288981) (lf 3227913)) (node (node (lf 5570453523) (lf 138553498501216) (lf 5570453523) (lf 5570453523)) (lf 68723570810909) (lf 6510338135) (lf 3490127)) (node (lf 102815008776331) (lf 15638012041) (lf 131957033566408) (lf 3473785)) (node (lf 123705863938193) (lf 123709085556881) (lf 134706483585203) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 126454441230366) (lf 1335435) (lf 1335435)) (lf 56628003266567) (lf 120410953375891) (lf 1693423836420964440)) (node (node (lf 25839664226315) (lf 1876163) (lf 25839664226315) (lf 25839664226315)) (lf 11879702701) (lf 121510733373595) (lf 3195173)) (node (lf 47830836387863) (lf 1630403) (lf 123709890896033) (lf 3244381)) (node (lf 121508719730843) (lf 7315497035) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 14832836821) (lf 139104664395965)) (node (node (lf 96217938911371) (lf 15435874382) (lf 96217938911371) (lf 96217938911371)) (lf 1089973376418857106) (lf 68725987057749) (lf 3506479)) (node (lf 10330573015638421454868) (lf 1630279) (lf 893029) (lf 3457383)) (node (lf 10551960965571011592206) (lf 44535523139599) (lf 9298240007367613317292) (lf 133050571571216))) (node (node (node (lf 2885787659) (lf 11677581358) (lf 2885787659) (lf 2885787659)) (lf 4094042157) (lf 118761685926086) (lf 3195139)) (node (node (lf 7674638247921714299016) (lf 15369715802) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916399648923) (lf 139103053766813) (lf 3260741)) (node (lf 50031738707987) (lf 5973352521) (lf 127008828350631) (lf 3506545)) (node (lf 53328528793625) (lf 53331750412305) (lf 16174948529) (lf 15435874328))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 26941189316623) (lf 5973286937) (lf 3391763)) (node (node (lf 10403111059) (lf 15705350250) (lf 10403111059) (lf 10403111059)) (lf 139100906021037) (lf 6376087631) (lf 3162451)) (node (lf 120409073868939) (lf 58829174317131) (lf 59930564976683) (lf 3219847)) (node (lf 319523) (lf 1080987069898653896) (lf 134156727763122) (lf 128653330300956)))) (node (node (node (node (lf 873787397950750854) (lf 138549069316126) (lf 873787397950750854) (lf 873787397950750854)) (lf 15503581351) (lf 8929188018558074372242) (lf 206716776808536)) (node (node (lf 25840603766799) (lf 15705071722) (lf 25840603766799) (lf 25840603766799)) (lf 16174686381) (lf 120960977617050) (lf 3211559)) (node (lf 10671546515) (lf 696393) (lf 123709823778976) (lf 3408225)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 139104396091627) (lf 95667175669776))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082665643) (lf 14832803989) (lf 139104597278908)) (node (node (lf 783713206245908618) (lf 16912449614) (lf 783713206245908618) (lf 783713206245908618)) (lf 1466535) (lf 68725987057693) (lf 3391797)) (node (lf 17044376608787) (lf 56630687948871) (lf 1941733) (lf 3441003)) (node (lf 87421577519247) (lf 52232104501263) (lf 1925351) (lf 286744))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 118211594469526) (lf 3350935)) (node (node (lf 1543675923) (lf 133055537627226) (lf 1543675923) (lf 1543675923)) (lf 103366643826842) (lf 123709890863261) (lf 3293511)) (node (lf 120407194837147) (lf 14564270279) (lf 7584161895) (lf 3424627)) (node (lf 53328528777233) (lf 62127843418129) (lf 64329148555347) (lf 16912449560))) (node (node (node (lf 9887797121270329483274) (lf 128655343566906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360112928808026126) (lf 119311374647496) (lf 3490073)) (node (node (lf 14161240211) (lf 16912449637) (lf 14161240211) (lf 14161240211)) (lf 16980091037) (lf 6375989279) (lf 3359063)) (node (lf 8043618172539944263818) (lf 58829174300683) (lf 1630362445917274154) (lf 3441021)) (node (lf 1368227) (lf 63228026200147) (lf 8389566579) (lf 10603487262))))) (node (node (node (node (node (lf 155659) (lf 13087522846) (lf 155659) (lf 155659)) (lf 434217) (lf 102157552558725185994768402) (lf 139104664576213)) (node (node (lf 112710479126669) (lf 1597518) (lf 112710479126669) (lf 112710479126669)) (lf 26941189365777) (lf 51133398278171) (lf 3359007)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 12685025441) (lf 106389051217826615441096736) (lf 3539287)) (node (lf 85835946946058649289785356) (lf 129207314768011) (lf 15772442827) (lf 3383707))) (node (node (node (lf 4764852231) (lf 1597603) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 7852433491) (lf 68727329235005)) (node (node (lf 25840603750407) (lf 16912449603) (lf 25840603750407) (lf 25840603750407)) (lf 63225878454323) (lf 53332555817037) (lf 3195179)) (node (lf 14429708439) (lf 1679561) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 18144022421519) (lf 14832771277) (lf 139104396091597) (lf 117657408552976))) (node (node (node (lf 9740205152083120300038) (lf 16241279011) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167022219) (lf 12617996333166656897046) (lf 8658067569)) (node (node (lf 44533509398543) (lf 126458199326806) (lf 44533509398543) (lf 44533509398543)) (lf 33539064487963) (lf 123709890977997) (lf 3506491)) (node (lf 50029725442067) (lf 98531217821732469624815622) (lf 56631493189671) (lf 3342701)) (node (lf 87971601760398) (lf 1712209) (lf 62129722695729) (lf 1597464))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 11879686285) (lf 53332287348761) (lf 3547567)) (node (node (lf 5570224147) (lf 128657893703776) (lf 5570224147) (lf 5570224147)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3408207)) (node (lf 120409073885339) (lf 14027399305) (lf 7584161833) (lf 3408249)) (node (lf 123705863954577) (lf 101553901350691461298487368) (lf 1666395090623021106) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 123155906297886) (lf 1335431) (lf 1335431)) (lf 15302230178) (lf 133605092925651) (lf 138554908639444)) (node (node (lf 918828892453707914) (lf 14631329882) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 12765570287955624935450) (lf 3490079)) (node (node (lf 17044108140563) (lf 133057014022256) (lf 17044108140563) (lf 17044108140563)) (lf 614467) (lf 106390194929469984315408416) (lf 3473755)) (node (lf 88521223397517) (lf 1679437) (lf 68727060930667) (lf 3506559))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 14564368595) (lf 14020102025498287898684)) (node (node (lf 87420906365063) (lf 15033172046) (lf 87420906365063) (lf 87420906365063)) (lf 12550824083) (lf 68725718605901) (lf 3408175)) (node (lf 48930482233367) (lf 1876173) (lf 8929278099347788546210) (lf 3359079)) (node (lf 10551960966121102983190) (lf 14832738445) (lf 9298240007368016167116) (lf 126453501706256))) (node (node (node (lf 13422952585) (lf 102266258800686) (lf 13422952585) (lf 13422952585)) (lf 1417261) (lf 119311441748119) (lf 8657969249)) (node (node (lf 114909770817679) (lf 138552827412566) (lf 114909770817679) (lf 114909770817679)) (lf 1414163272303001626) (lf 121510733455517) (lf 3178821)) (node (lf 50029859659795) (lf 1035937878814244998) (lf 1612345298024710182) (lf 3441009)) (node (lf 18144022470673) (lf 53331750412361) (lf 13577380161131920359472) (lf 15033171992))) (node (node (node (lf 13624369291) (lf 12482887738) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 5973385241) (lf 3391755)) (node (node (lf 82814444134824463330082835) (lf 15435874405) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107373) (lf 6510338127) (lf 3539279)) (node (lf 120407194820747) (lf 8560262142083443769480) (lf 1925227) (lf 3506553)) (node (lf 15100813469) (lf 132506252353737) (lf 133605898215603) (lf 123155772080156)))) (node (node (node (node (lf 1597579) (lf 128653464518686) (lf 1597579) (lf 1597579)) (lf 10846892702916925472774) (lf 133605092909203) (lf 206716776906856)) (node (node (lf 43431850270731) (lf 15435874371) (lf 43431850270731) (lf 43431850270731)) (lf 11879702673) (lf 120410684874907) (lf 3309861)) (node (lf 47830433718279) (lf 1663171) (lf 123709622460577) (lf 3342685)) (node (lf 121508719730829) (lf 6241787981) (lf 68727060930605) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 16443449557) (lf 139104127525053)) (node (node (lf 96217938911367) (lf 15704342606) (lf 96217938911367) (lf 96217938911367)) (lf 4094074931) (lf 53332555767837) (lf 3522863)) (node (lf 10330573015638421454856) (lf 47834058006599) (lf 958565) (lf 3506535)) (node (lf 88521357615255) (lf 44535523106831) (lf 1974507) (lf 138548129792016))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 118761685926038) (lf 3227907)) (node (node (lf 7674638256168252850316) (lf 126458467762266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816351084699) (lf 139103322218709) (lf 3293509)) (node (lf 87421711769747) (lf 5436416009) (lf 15503777959) (lf 3539313)) (node (lf 53328528793617) (lf 62127843434513) (lf 132507057660081) (lf 15704342552))) (node (node (node (lf 15944059559947) (lf 12483076154) (lf 15944059559947) (lf 15944059559947)) (lf 1360113478899417126) (lf 123709622509781) (lf 3227925)) (node (node (lf 12013723795) (lf 16107044965) (lf 12013723795) (lf 12013723795)) (lf 139100906021021) (lf 6376087583) (lf 3277139)) (node (lf 6862900449933387776138) (lf 58829979623499) (lf 58830516477995) (lf 3375485)) (node (lf 352291) (lf 1080978823225868432) (lf 1099011914909499570) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 11677319203) (lf 1105927) (lf 1105927)) (lf 15503515783) (lf 8929206032956583854226) (lf 1693423836420964440)) (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 16174686353) (lf 120960977551514) (lf 3260711)) (node (lf 118208171532435) (lf 11953940565911115726914) (lf 123709555343520) (lf 3440993)) (node (lf 8117414157133615939724) (lf 7315496973) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 1122313) (lf 15704342563) (lf 1122313) (lf 1122313)) (lf 102815948431499) (lf 1761367) (lf 139104060407996)) (node (node (lf 783713206245908614) (lf 119861129461846) (lf 783713206245908614) (lf 783713206245908614)) (lf 1466519) (lf 68725718556701) (lf 3359035)) (node (lf 17044376608779) (lf 47834057990151) (lf 2007269) (lf 3457387)) (node (lf 720663361889681550) (lf 12322848423588720623686) (lf 1925295) (lf 1335320))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 1777753) (lf 3416479)) (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (lf 103366643761306) (lf 139103322218653) (lf 3342663)) (node (lf 102814874558611) (lf 15638012103) (lf 62129454243913) (lf 3473779)) (node (lf 53328528744465) (lf 62128917192777) (lf 63228563054643) (lf 86871887822876))) (node (node (node (lf 95117487743115) (lf 131953878499386) (lf 95117487743115) (lf 95117487743115)) (lf 11745452199) (lf 123159866687688) (lf 3522841)) (node (node (lf 14161436819) (lf 16913309820) (lf 14161436819) (lf 14161436819)) (lf 139100905906333) (lf 1843297) (lf 3408215)) (node (lf 8043618171440365453450) (lf 99739700883462732043010058) (lf 1630361895557480490) (lf 3473789)) (node (lf 1400995) (lf 63228026216531) (lf 7852679253) (lf 10940039198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603839518) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 102158438002440724053245970) (lf 1135041812513980628)) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 51133398212635) (lf 3408159)) (node (node (lf 10182981059645553156114) (lf 131957099724906) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1450145) (lf 106390194929471084095537184) (lf 3359067)) (node (lf 85837127537679366701088780) (lf 1053962173263995074) (lf 15772442795) (lf 3408255))) (node (node (node (lf 2617434119) (lf 639011) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 7852499029) (lf 14020102025498824900700)) (node (node (lf 43432789794823) (lf 16913031292) (lf 43432789794823) (lf 43432789794823)) (lf 63225878437907) (lf 68725987057755) (lf 3244331)) (node (lf 14429642887) (lf 1745097) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 17044242358287) (lf 15906513101) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 110510650499207) (lf 16241680498) (lf 110510650499207) (lf 110510650499207)) (lf 6862972516324592599178) (lf 12617996333166656798742) (lf 8658067553)) (node (node (lf 44531361882121) (lf 128657222615126) (lf 44531361882121) (lf 44531361882121)) (lf 33539064422427) (lf 139103322218715) (lf 3522875)) (node (lf 50029725442059) (lf 127008023060679) (lf 1612345848116297798) (lf 3285391)) (node (lf 87421510402190) (lf 53331750412365) (lf 13577380161132188991568) (lf 639000))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 5973401673) (lf 3383707)) (node (node (lf 3422773267) (lf 131956428636256) (lf 3422773267) (lf 3422773267)) (lf 33539064438813) (lf 9298154428528259072156) (lf 3440975)) (node (lf 102815008776339) (lf 15638143177) (lf 131957033582820) (lf 3424633)) (node (lf 15100813471) (lf 101553901283135817486237712) (lf 134706483716307) (lf 10469621788)))) (node (node (node (node (lf 1597575) (lf 10604027934) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 133605361361107) (lf 8658002025)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 62125695672337) (lf 12765570287405265141786) (lf 3522847)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 680003) (lf 123709890961617) (lf 3490139)) (node (lf 103914654638235) (lf 5436448843) (lf 68726792478797) (lf 3539327))) (node (node (node (lf 13355786375) (lf 14630469667) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 14832804051) (lf 139104664527069)) (node (node (lf 96216999387271) (lf 827470) (lf 96216999387271) (lf 96216999387271)) (lf 16308986035) (lf 51133398229021) (lf 3440943)) (node (lf 48929945346057) (lf 1876181) (lf 827491) (lf 3408231)) (node (lf 10551960966121102983182) (lf 8707854109071898132620) (lf 8855504637150434525356) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 119311441649815) (lf 3162371)) (node (node (lf 114910844559503) (lf 123159932829786) (lf 114910844559503) (lf 114910844559503)) (lf 1414163272302936090) (lf 139103053766861) (lf 3195205)) (node (lf 32437673615371) (lf 1646665) (lf 15504007367) (lf 3457393)) (node (lf 53328528793629) (lf 44535523123217) (lf 16175177937) (lf 827416))) (node (node (node (lf 13624500363) (lf 117660227125306) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 6510288969) (lf 3244301)) (node (node (lf 10134659219) (lf 15436914790) (lf 10134659219) (lf 10134659219)) (lf 12685107357) (lf 6510338079) (lf 3211601)) (node (lf 120409073901723) (lf 1663051) (lf 59930565173323) (lf 3539321)) (node (lf 15100813457) (lf 123709085524113) (lf 134156727894226) (lf 15369207836)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 10847144904496058220550) (lf 133605361344659) (lf 206716776906840)) (node (node (lf 25839664226311) (lf 15436636262) (lf 25839664226311) (lf 25839664226311)) (lf 16174686383) (lf 120960977617098) (lf 3326245)) (node (lf 47830836371475) (lf 1728707) (lf 123709823844560) (lf 3318163)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 110016824868412175078228012) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 1876131) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 14564368533) (lf 139104597410012)) (node (node (lf 711647915559436422) (lf 16107044942) (lf 711647915559436422) (lf 711647915559436422)) (lf 7852171315) (lf 68725987057741) (lf 3162419)) (node (lf 10330573015638421438472) (lf 56630151028807) (lf 1876195) (lf 3359083)) (node (lf 88521357615247) (lf 52232104534087) (lf 1974503) (lf 10469212184))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 972895731106496662) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 128657491050586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846779546229620890) (lf 123709890928797) (lf 3342661)) (node (lf 87421711769739) (lf 99135754527527676485877768) (lf 1044962122311188646) (lf 3359091)) (node (lf 18143888220177) (lf 62128917192781) (lf 1085497268139327664) (lf 16107044888))) (node (node (node (lf 24740957921293) (lf 15369453626) (lf 24740957921293) (lf 24740957921293)) (lf 1360113478899417102) (lf 123709622509769) (lf 3375385)) (node (node (lf 14161207443) (lf 16108003440) (lf 14161207443) (lf 14161207443)) (lf 12684992669) (lf 6376054863) (lf 3293523)) (node (lf 8043492070650799079562) (lf 58829979639883) (lf 1630362445917470794) (lf 3391869)) (node (lf 417827) (lf 1728595) (lf 133605831098546) (lf 133051376877596)))) (node (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (lf 1035923583015338118) (lf 1744981) (lf 2072701)) (node (node (lf 43433863553039) (lf 16107724912) (lf 43433863553039) (lf 43433863553039)) (lf 1080961229026328720) (lf 120410617757850) (lf 3309863)) (node (lf 14429642899) (lf 1646787) (lf 1859683) (lf 3473761)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 139104127639757) (lf 9664225296))) (node (node (node (lf 13745036271623) (lf 15704809578) (lf 13745036271623) (lf 13745036271623)) (lf 129205167038635) (lf 48934106587159) (lf 1056863)) (node (node (lf 783713206178758790) (lf 123159664394326) (lf 783713206178758790) (lf 783713206178758790)) (lf 1368215) (lf 68725718491165) (lf 3391803)) (node (lf 32437673631771) (lf 56630151012359) (lf 1892455) (lf 3178861)) (node (lf 720663361889681550) (lf 12322848423588720623630) (lf 1892527) (lf 11677319192))) (node (node (node (lf 80396297311661228071944203) (lf 126455514972206) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11611234445) (lf 5973401685) (lf 3449251)) (node (node (lf 3422724115) (lf 15033213024) (lf 3422724115) (lf 3422724115)) (lf 102816283967642) (lf 139103053717661) (lf 3424585)) (node (lf 120407060603027) (lf 13490512009) (lf 7047274569) (lf 3506547)) (node (lf 10805829789) (lf 53331750363153) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 95118293049483) (lf 133053390143546) (lf 95118293049483) (lf 95118293049483)) (lf 11745419407) (lf 123159866671304) (lf 3391773)) (node (node (lf 1220629) (lf 128658296356966) (lf 1220629) (lf 1220629)) (lf 1135011022429847708) (lf 53332555800657) (lf 3424599)) (node (lf 8043618172539877081226) (lf 129207314784459) (lf 15906726115) (lf 3506557)) (node (lf 1466531) (lf 50033618214931) (lf 7852679221) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2162489c41108a5 0x165a48ac7a9051a 0x13b41de49178a66 0xc442a3491987a2) (w 0x7e42a4491b8616 0xd84198491d83e6 0x24863c2872c923f 0x238a491c7850d09)) (q (w 0x11c43e949258ab6 0x239c23887d6924f 0x249e49388e29253 0x1d9a495c13905b5) (w 0x1da43a6492d8ed2 0x24c62e6892f8ece 0x1aaa499c36108fd 0x156c42f49358f0a))) (q (q (w 0x1c763b4871c926f 0x24ee28589398ece 0x156c309493d8c2e 0x25064918718927f) (w 0x1e0c32049438362 0x1e143b149458cce 0x197c3b38616928f 0x252e3c287189293)) (q (w 0x1c644a6c7850f05 0x2546285894f8c82 0x151c4a9c9210ec5 0x1af24aac55b127e) (w 0xf8c3d649578f0a 0x198439949599202 0x1d8a4aec54d12b7 0x257e320894d929a)))) (q (q (q (w 0x247a4b0c411092d 0x1e143a44963873e 0x142a4b3c78312cb 0x199434749698e32) (w 0x25b60a881af12d7 0x1d224b7c22b05b9 0xabc16c4971926a 0x236425487f492e7)) (q (w 0x25de3c6864092eb 0x1a2a4bcc68d0cc6 0xb024bdc6b10ea2 0x5440d7497d841e) (w 0x2606032849c92ff 0x20044c1c23104ed 0x1dc435b49858ffe 0x1ade10382ab0d22))) (q (q (w 0x18a24c3c125038d 0x2626321860305ca 0x262e14585650b91 0x26361ac836108b1) (w 0x263e30d892f0b91 0x2646321858d0ab6 0x6ba4c9c55508b1 0xb84495499592f6)) (q (w 0x97413086389257 0x26660f381c4932f 0x258a33ac7610ce9 0x126c28c851b085a) (w 0x20b400d499b893a 0x199c3ba499d9112 0x26863918720933f 0x1e2c4d1c7510dd1))))) (q (q (q (q (w 0x14724d2c6410782 0x1c8c37549a787da 0x1422359c6b30dd7 0x58c00d49a99282) (w 0x1e1438349ab82be 0x1b124d6c7190e0f 0x1de435f49af8cc6 0x1c3a4d9c6871363)) (q (w 0x20c400d49af935e 0x1c1c3ba4831911a 0x212c453801a936b 0x20d4448801a936f) (w 0x21ac411801a9373 0x26ee32d86d69047 0x19024dec697063a 0x135419849bf8f12))) (q (q (w 0x99c18449c189b2 0x22f24e1c2f90c7a 0x1ac24e2c4f309ee 0x13dc45f49c78cc2) (w 0x24d43ba49c989da 0x5ec00881789397 0x201c27c88a882f3 0x13ec27b880882f7)) (q (w 0x20dc00d417b82f6 0x5a40b6801a906f 0x13dc444882d117a 0xc5c24b49cd89e6) (w 0x14f431b49cf862a 0x125c4b189d18a76 0x1bfa4e9c4c70a36 0x275e34489d58ed2)))) (q (q (q (w 0x1e1437d49d9888e 0x111c4eec76313b7 0x17344b2868493bf 0x27863a8878a8d0b) (w 0x1ad2358c6410d62 0x275437346b58cca 0x2796149830893c7 0x133c19849e785f2)) (q (w 0x27ae3bc877693d3 0x14224f6c6630d19 0x8324f7c6630e42 0x212c43389f18526) (w 0x27444cd49f391fa 0x230c416820c93eb 0x27e6366831c93ef 0x27ee29d853d0c71))) (q (q (w 0x212e47e884b0419 0x1a5a4fec2f90611 0xb0232dc2070cb6 0x14f42f846979326) (w 0xb6c03582d893ff 0x280e20984549403 0xb02502c0b310a5 0x116a503c1fb03fe)) (q (w 0x1b8a504c313062e 0x5a40e04a0b933e 0x283e3c286e2941b 0x284e1e08a118e32) (w 0x1bf450ac7790e11 0x206a50cc48b142f 0xa5c4874a1b8c86 0x268c345429790ce)))))) (q (q (q (q (q (w 0x203250fc3c1143b 0x27c44fe4a218c96 0x23844758859041a 0xa6c1844835906a) (w 0x21524fec2f913e3 0x6c2511c7ff09f2 0x13ec3ff4a2593b2 0x156c2a54a2790a6)) (q (w 0x207c428801a9453 0x2824503801a9457 0x2214414801a940f 0x20642908814945b) (w 0x1fb40a088ce945f 0x14dc29e85ee9463 0x28d60fd821e9467 0x21e4409813f0fe1))) (q (q (w 0x1e36391878c946f 0x25e40d8468d8d1a 0x192432588e69473 0x1986330874e9477) (w 0x233a3a7c46310a9 0x28f63f688eb0962 0xb3a39bc7850e6d 0x1d6a51fc2e90462)) (q (w 0x2906360875b8ed2 0x1d5a521c7850ead 0x186a3abc62b133e 0x255c3b1499f8ec6) (w 0x48c08e801a948b 0x22b427988ce948f 0x292e3b8864e9493 0x293610380070d22)))) (q (q (q (w 0x1d62527c5fd0c2d 0x290c3b147598ef2 0x294e2fd881a94a3 0x193e328864f000d) (w 0x1d2a328c9490ef5 0x17ec2f1494993d6 0x295e3bc86ac94ab 0x13b445c4a598d7e)) (q (w 0x13b44754a5b91d2 0x13b44554a5d9176 0x1b1a524ca4909d2 0x14dc29546658cca) (w 0x255c3ba452b8402 0x298625d862694bf 0x298e45684eb1151 0x173249cc9390c35))) (q (q (w 0x186a532c3e3051a 0x25943714a678ab6 0x13b4277880692cb 0x22b427d880c94d3) (w 0x17e431b4a6994d2 0x27a626589e894d7 0x13b44424a6d892e 0x27245314a6f9122)) (q (w 0x298e21a860a9393 0x29ae2ef858b14d5 0x18ea538c09b0f51 0x5c424d4a738bf2) (w 0x29de3a8873c94eb 0x182c31b4a798d86 0x29f6118857a94f7 0x29fe2bd8a79059d))))) (q (q (q (q (w 0x28b2540c7790e71 0x18e2541c9b909da 0x15e2542c58b0bf2 0x18ea53cc2cf14f2) (w 0x10c420d4a8785e2 0x17562ea85ae9513 0xb2a545c58b0c79 0x25c413b4a8d8cca)) (q (w 0x295e52b873892e3 0x21ca547c2f105b9 0x18f2548c86d09da 0xc5c24f4a938872) (w 0x13b44594a95862a 0x1dc43794a9791c6 0x17e430b46f38d9a 0x2a6e2fd88ba9533))) (q (q (w 0x172a54ec36901ad 0x18fc5334a9f8506 0x2a8e2c6862c9543 0x17c2552c9db0e91) (w 0xedc2a64aa78c1a 0x197c39c87310afa 0x9ec35686af0cba 0x127a1dbc5210462)) (q (w 0x16342e546af8822 0x2aa628884548e73 0xcc2555c7690e61 0xe422d4aad898a) (w 0x10cc1984aaf806e 0x2aa6554849a9563 0xcc24a3c9470dc5 0xcc2559c43506d2)))) (q (q (q (w 0xcc255ac47508ee 0x145c22c839f06b2 0x2ae65288616956f 0x116255dc2a10581) (w 0x130c5564abd956a 0x2b062348616957f 0x1852535ca6b0aed 0x25c42e54ac38bf2)) (q (w 0x9dc4e5862c958b 0x272e31f82310b1a 0x2b1e44481251411 0x3e4564ca350581) (w 0x6a565c11b0382 0x234a3dec7c50f7a 0x1732566c8b109e6 0x292c3664acf8e9a))) (q (q (w 0xfc366c31d000e 0x4d408281010082 0x14a2020c1d70266 0x1832525c5bf0b7a) (w 0xbbc27346338c66 0x10bc28c4ad185e2 0x9fc51a4ad388aa 0x3e422d82c10aaa)) (q (w 0x7040328a0701f6 0x9fe092899903ce 0x70256ac3ed0661 0x2ac0e14ad7824a) (w 0x104415982c095b3 0x2b6e0f381c102de 0x8340be82f70341 0xea408482c1055e))))))) (q (q (q (q (q (q (w 0x79c0e080090a36 0x2b3455a842d083a 0x3c019845b15b6 0xd422c800b001a) (w 0x2b7613f81231332 0x5f456fc2af0581 0x107455a8add09b6 0x11642168adb159a)) (q (w 0x704019803508b6 0x3400781231332 0x79c13f80090016 0x14741d2851884ff) (w 0xc94195847b15b7 0x22ac27888a895bb 0x16bc31b49c5938a 0x2b2a570c331086a))) (q (q (w 0x9fc4e24acb8016 0x70c0798998938b 0x230c27b88b095c7 0x2b9608d81c09187) (w 0x27140f38ae782d2 0x146c4b1851895d3 0x2bae193831f12c7 0xc451684f71339)) (q (w 0x1a457584930382 0x230c57489c503ce 0xf6c0204aeb84fe 0x198c3a6867b0b9a) (w 0x186c3b3876d0cbe 0xabc16f465f8c7e 0x2bb62ad865e8cc7 0x209c106829b116e)))) (q (q (q (w 0x1f9c41488af1106 0x272c45b48298506 0x22cc2dd85b7116a 0xba408582831052) (w 0x20a645d87e710da 0x22d42ad85bb1165 0x22dc14689cb0cbe 0xc2417f826b0bae)) (q (w 0x198c43682e91052 0x11741b083670f8e 0x220c413810b1186 0x13c45d87e7115e) (w 0x11a4576465f945a 0x272c45a85bb1166 0x1f1c331886d05d2 0x22bc44188270216))) (q (q (w 0x28b402788bb0fce 0xb72414c28d09ee 0x20a445b4aed85da 0x1e8c32f851d07da) (w 0x28b40558067140a 0x704018808f09ee 0x266c26384c90942 0x127c20d81e71186)) (q (w 0x2ba419389c515d6 0x81a32fc27f063e 0x180c3008829937a 0x18b431582110b26) (w 0x1974355877704f2 0x17343a4874b0cce 0x2312355c63f0ab6 0x272c35588c70b76))))) (q (q (q (q (w 0x221c460828d07aa 0x16dc29446ab9056 0x17c435588c90b6a 0x834126860d057a) (w 0x20b41a78327063e 0x23343f4886f05d2 0x19c42a87a50cc6 0x22a44ce80b30156)) (q (w 0x1324263841b0cbe 0x266c24f80310942 0x2ba44e281e70382 0xc7c13f88c3011e) (w 0x2b1232fcaeb064e 0x1634118828d07aa 0x16ec2db88c71192 0x2aec16646ab8c7e))) (q (q (w 0x1d2433386bd105b 0xa341ea855b0b9a 0xa0c2eb49bd8c7e 0x1ab431682770b16) (w 0x1afc333865d0eea 0x12841b382cf0d7a 0x199e28d851d0462 0x18fc2da83ed118e)) (q (w 0x26f64de88c88d7b 0x1e9435588c50d7a 0xcc05682e910aa 0x1fa4466886f016a) (w 0x9fc0f388a9133a 0x5b409c808f15d2 0x197c0ad816f0376 0x1afc41646bd938a)))) (q (q (q (w 0x2a8232ec6ad0cba 0xb3423486bf948a 0x22cc16082a10f8e 0x9dc11888b50b76) (w 0x4e4047828d0cba 0xcc0b7886d0376 0x2b43d180b510a6 0x27140b68ae9145a)) (q (w 0x199c45a465d89ee 0x197445b85b507da 0x21b405a82e910a6 0x13dc51687e71176) (w 0x2ba40f3863f0d7a 0x5bc0b68139011e 0x197e4e2865f02b6 0x199e28d83610a31))) (q (q (w 0x27140f3865f098e 0xe9c170863c8cbf 0x197c45b83f50cba 0x13dc51680ad0a36) (w 0x230c4cd816d15d2 0x79c26389cf04fe 0x10d431b46bd938a 0xfa42e78331105b)) (q (w 0x2b456e83f49397 0x5b44e586bd133a 0x273c28d85191336 0x2ba44e281e7098e) (w 0x1af632f827f1186 0x230c4cd81391379 0x23143f482e9139e 0x21bc42a87a50d56)))))) (q (q (q (q (q (w 0x125a355c8a9119a 0x16d4198838b085a 0x1aaa4dec9cf07d2 0x267405a8033015a) (w 0x6ec35e808f15d2 0x5b44de815b02de 0x146c28c89cf1336 0x9fc461865f03ce)) (q (w 0xba432e46ab938a 0x1f9c45d886d116e 0x56c4de86ab09ee 0x14644cd816d02de) (w 0x27140f389cf0a36 0x1af432f827f1186 0x222427b88848cbb 0x197426184c50662))) (q (q (w 0x271413f88c30cbe 0x197e0908a2c8cbb 0x197e32f81211399 0x1aae42984f710a9) (w 0x70c0b6865f1331 0x79c4e28ae90cba 0x13c442b427f84fe 0x14dc294465d90aa)) (q (w 0x22d427688e48a53 0x214c27688588cbf 0x22261f1850a8d7b 0x7023a9c7230ea5) (w 0x10e42f748c383ce 0x2716263863a937b 0x34a4e6c63b10cd 0x141a502c3a5075a)))) (q (q (q (w 0x12840d68a459282 0x126a562c4970272 0x6b2574c49f0742 0x17da575c4f90226) (w 0x1de43434aef855e 0xb344d981ae95e3 0x7bc1f5851a95e7 0x19044a6861695eb)) (q (w 0x141a57bc5fb129b 0x28543c34af9929e 0x190457ec48915f7 0xdc41bc86cc95ff) (w 0x2c0e4d982ce9603 0xe2a582c13f15d6 0x2c1e24d849700da 0xfd2584c5eb0c15))) (q (q (w 0xc9c28b851903d6 0xeac2d84b0b8656 0xefc50885028b63 0x16342bb4b0d87a2) (w 0xbc1af804a961f 0xd7e0a881ac805f 0xd7c578caf10e11 0x1b32588c151091a)) (q (w 0x2b52589c3ff07f2 0x5042464ad587d2 0x1d443864b1586ee 0x15f4244873d8e7a) (w 0x4fc0d64b1786ee 0x11c449d861a9633 0x102c1c4493b8ab6 0x1eda58dc3150662))))) (q (q (q (q (w 0x12a58ec791039a 0xae06b80d50056 0x141a58fc4a70919 0x6ba590c48b135a) (w 0x1d7a346c6410d1a 0x1d7e38785df0e46 0x17c23a9c7530e41 0x56c0e14b23855e)) (q (w 0x142c50883bc964b 0x218c2cd8866964f 0x141a594c6490c86 0x6c237fc6ff0e3a) (w 0x171a38ec44513ae 0x27640d64b2b87a2 0x2cb60e987be93b3 0x151a597c4710a0d))) (q (q (w 0x1c0a598c7290a4e 0xd7a3c6c6410f1a 0x1e1c3204b3392f2 0x129c3288626966b) (w 0x2cde25d8af88ca3 0x2cce3ff8b331099 0x219c17ac2f50fc1 0x129c4e684a70952)) (q (w 0x1ddc3bc8b34939b 0x2be259dc6271673 0x12844e64b3d894e 0x2cfe59687fe939b) (w 0x1e1a5a0c4710f7d 0xc723bbc7770ef2 0x194443346d78dae 0x2532328c5f90c0a)))) (q (q (q (w 0x11a43df4b438bf2 0x2d1e5a185ee968b 0x1ffc27a81d31665 0x19044f087329667) (w 0x218c2ad89e18a8e 0x151c4a9861a9693 0x2d2e42f88630ab6 0x1efc15781251665)) (q (w 0x2ad421a88590be6 0x217422d84530216 0x140a599c32b10a2 0x17ba4a5c7831296) (w 0x1c8c3814b4d8afe 0x19043bb862c8e07 0x162c3288b4c969f 0x7941fa4b518e9e))) (q (q (w 0x2d4e2da85190a2e 0x9b406680710035 0x16cc1fa82b102f2 0x145c2fb8aef1616) (w 0x16d42c18b530a32 0x181421a832b0afe 0x214442e881f0872 0x2ccc5a88859169a)) (q (w 0x33642b8851069a 0x190416886650f1d 0xb3452f862c9617 0x6c0b9884d05d2) (w 0x1f8409c82a101f2 0x26ae40f88511356 0x17ca599c9410359 0x132c21c88671356)))))))) (q (q (q (q (q (q (q (w 0x33424f84970942 0x171a066c5810b16 0x156c49f84cb925e 0x1f824d5c85f10c6) (w 0x49c22a4b5185d2 0x115421a8b4c96ab 0x17a45a34b57824e 0x2d1c2bf85f6968f)) (q (w 0x3345ab865d169a 0x3345ab8855168a 0x2d1e1e28516819b 0x1dde32087770c51) (w 0x2d325abc2e90599 0x33606684970872 0x26ae43183d11355 0x140a066c5810199))) (q (q (w 0x21322c0c5c70ea6 0x2d3617082e905b2 0x33659485bb0199 0x2d665aa834d08a5) (w 0x8325adc45d08a5 0xcc42d18b5d903e 0x33642e8851019a 0x1ffa5afc85d16b9)) (q (w 0x24fa5b0c7e103c2 0x2d042c04b6392be 0x1934274885307a2 0x162c2cf8867094e) (w 0x217c43188590ab6 0x171c55284428b03 0x214c32683d10676 0x103442a874f154b)))) (q (q (q (w 0x218c2ad85810662 0xfdc2c5885110ba 0x2164274885f019a 0x156c55245818b6a) (w 0x13ac2ce88630e9e 0x104420788550662 0x217442c858110ae 0x3341fb858b10a2)) (q (w 0xe9c28b458190be 0x79c3ff459d8756 0xf5457a879a954b 0x1e0c3c287490b8e) (w 0x104442b84f30c82 0x214c23d8b658ab6 0x2ca4066858b0a2e 0x2ca61d383ab0656))) (q (q (w 0x16024b3c9670c81 0x2ca642f88631652 0x14645b3c1ef07e9 0x10b42178b698a2e) (w 0x2174594833116d7 0x16d42c080cd10a2 0x16062ad8546819b 0x1112594cb450885)) (q (w 0x1b4418e4b6d93aa 0x3362dd80cc8da3 0x2cfa1c1c3830b11 0x291e428881f148e) (w 0x14725b7c15105a1 0x79c28c4b7183ce 0x2dc65b883a516e7 0x2dd61bf84c5092d))))) (q (q (q (q (w 0x1c5c5984b7790ae 0x1c58986570aba 0x111c1bc83ff0042 0x1bec48c83c10886) (w 0x1c8c3c287350dc6 0x13ac28187210e32 0x1e6a2aec3d10676 0xf141ea851b03d6)) (q (w 0x1c8604e87fe8dc7 0x114a598c1510919 0x1b5418e4b7988fe 0x192449c85028dab) (w 0x125a49cc3d10ab6 0x1284253885706fe 0x1af45ac845d1272 0xcc442f885910a6))) (q (q (w 0x2dee431885d10a2 0x17ba5bec4f50c81 0x24fc2a385f90a3e 0x1e143b487630e62) (w 0x156c32487830f12 0x1e2630685ee8e63 0x147c43186491695 0x2dfe42e861f0f12)) (q (w 0x1a8618e89bb0d41 0x26ee3c18785133d 0x156c32487ff16fa 0x2dfc199845b024a) (w 0x11745bb885f10c6 0x21441988b7b16b2 0x1e2c3204b7790ba 0x214c19d89e096f7)))) (q (q (q (w 0x218c2ad864909e2 0x187c3c4851f10be 0x27865bb885510ba 0x214c355874f1271) (w 0x125c25084c510b2 0x2ddc4f0885706fe 0x2174428833110be 0x95456749e190c6)) (q (w 0x1cfc3b385970ed2 0x17e43b886131356 0x147c29385ef0e4e 0x176442d881d109e) (w 0x217c2ad86490ada 0x18da2cbc86307a2 0x1e1438c85030942 0x151c4aa872d0bf2))) (q (q (w 0x13a442f855b0c92 0x2de2396c86307a2 0x11742cb872d0666 0x33442c885316b2) (w 0x21744288331071a 0x184a2cbc9e110ce 0x2d64279845d12be 0x270431b85f910a6)) (q (w 0x217442880cd0b2e 0x217c431855b0c92 0x29b22cbc9e110ce 0x1cc4320472d86fe) (w 0xcec42a8b450c92 0x165c42a865d10a6 0x2784433872d10ae 0x2174428833110be)))))) (q (q (q (q (q (w 0x252c320459790c6 0x1cc614e879a8e5b 0x5440a082f51099 0x1d9e17d863c85eb) (w 0x1bcc18e494b8fc2 0x2556509850a8de7 0x1c3a2cbc5b50b2d 0x10cc24b470f8e46)) (q (w 0x27860b9849e9357 0x1572536cb6310c5 0x218a2aec4a70b26 0x19442ae8acf8b6a) (w 0x2d6442a874f10a6 0x214442d881d109e 0x10d442f856d0bb2 0x15762cb860510ce))) (q (q (w 0x217a328cb4910bd 0x251c49f4a6d94da 0x1d3c19d8acf1232 0xdbc4298b5910aa) (w 0x21442ae8857092e 0x10e421a85f910be 0x21445ac455d8b2e 0x44c4ef8612928f)) (q (w 0x1ffc19d855b08d2 0x2d4c42988630f7e 0x2d1453649df8b6a 0x145c1958b669693) (w 0x277c42a4b538a32 0xcac2ae8859128e 0x10e421a85f910be 0x251c355455d8b2e)))) (q (q (q (w 0x15762cb84350aba 0x125c42b84a71271 0x214c2da858510c6 0x17bc42f847510b2) (w 0x10cc31b886708ba 0x24e6066855d0b2e 0x16d4429833b1695 0x11742f7851f10be)) (q (w 0x24e62ae893910aa 0x215419d8b451695 0x16d42f7851f10be 0x15744288b5910a6) (w 0x11d45ac455d9272 0x24e642886bd0d56 0x218a2aec5970aba 0x18da4a3c85f0b02))) (q (q (w 0x2d2e30289df89aa 0x190c325886710b2 0x129c31b886696ef 0x2ddc2ae4b798942) (w 0x17322aec0cd0b2e 0x122a2cbc283078a 0x52457dc64115f6 0x146c219851c96fb)) (q (w 0x56417782da96ff 0x2e0e4e086369703 0x21625c2c33b0779 0x16ec2ae4b878c96) (w 0x15741958b6a8abb 0xcec3284b6b8b6a 0x16d442f88551713 0x2e2e429885709e6))))) (q (q (q (q (w 0xb025c6cb7102ed 0x5145804b8f8066 0x18ac244848b0c02 0x1e143bc87750e12) (w 0xcdc19f87830f0e 0x207442786510c82 0x217c431864510b6 0x1940e24b9189e6)) (q (w 0x2d345c84b938382 0x131426d88570fc2 0x147c42983f70942 0x2e0c43385870bda) (w 0x16d4066855d0bce 0x21744288b6b0662 0xb7c0c78b8c9723 0xd7c3ff4b8d85b2))) (q (q (w 0x1b2c08581230d1e 0x1904199878f08b2 0x7245c6884d0ca2 0x13cc43186450a32) (w 0x214400d885710a6 0x26ec3204b8d903e 0x2e345cac45d1377 0x2e44198885f0ab6)) (q (w 0x2e2c20a885309e6 0x219c3228b6b10ae 0x214406685e71706 0x161c2da886310ba) (w 0x2e362ae851f0bda 0x1ffc5cbc09d1471 0x724085879b16e2 0x145c28c845907d6)))) (q (q (q (w 0xd345ca84f30c8a 0x13cc5c58b8d0012 0x191428f885310ae 0x15742f38b8310ce) (w 0x16d4431855b019a 0x21445b5833110be 0x2ca25c5cb9110ba 0x251c39987510e02)) (q (w 0x104442a86ab0676 0x214c42f83f71716 0x1cce2da855d0a3e 0x3dc07e821f0581) (w 0x207c5b584190016 0x110a10fc55d10a2 0x188457e481f93ba 0xfdc5b28a6d0c82))) (q (q (w 0x217c431845d09e6 0x2e0c2fc8a6c93bb 0x145c22e89dd10ce 0x16241b783a1073e) (w 0x13cc39985b5019a 0x1034198885310ae 0x2174428855d043e 0x2bf65b887fe93bb)) (q (w 0x1de4384848b0282 0x1f8425086410f0e 0xb540be470989b6 0x2bea3c3cb930382) (w 0x14443c387ff0282 0x10541fb8709089a 0xcc426d87e10942 0x215c42e8851081a))))))) (q (q (q (q (q (q (w 0x13cc39984d9154e 0x1034198885310ae 0x2174428855d043e 0x2740d7470993ba) (w 0x1f84553c1410f0f 0x1a3c5b881ed0ffe 0x19043cd878f0d96 0x145c28c83eb0392)) (q (w 0x188c2e3468f89e6 0x1e6c42683d50596 0x1d243638af5055e 0x1e0c3c787850d96) (w 0x1a3c22e864114da 0x17ac5c188670ab6 0x13cc431885f0542 0x2144206833110ae))) (q (q (w 0xf02347c22b10ba 0x116437486c78666 0x28e43c5810b0ea2 0x2bf43c1c09d0c82) (w 0x18f257dc79b0392 0xfac57d4b6585e2 0x13cc28b8519078a 0x29b257dc85310ae)) (q (w 0x17c42fc8afb08ba 0xcc44ee87090d1e 0x215c279821f081a 0x1574066885110ba) (w 0x87e39988530b6a 0xa8416a8b0b1099 0x24fa347c1390456 0x110c37d87850ec6)))) (q (q (q (w 0x27457e46fb88ba 0x1e2c3a886e90782 0xf1442f833b0c82 0x131428b83eb0f36) (w 0x27450f81ae8dd3 0x17e437d86e88e13 0x162424e868f0be2 0xcc419d837f098a)) (q (w 0x104420788550d56 0x334428885d043e 0x214c42f855d07ee 0x192439985b510c6) (w 0x1e6a10fc5b510c6 0xc64295468f813a 0x14a610085288a57 0x181a159c1ff0565))) (q (q (w 0xc5c20c46078a7a 0x182e29e860a8833 0x1072296c2010a59 0x7f4123441d862e) (w 0x9260fe8248848f 0x106a1c4c3150711 0xc4c1a6441b862e 0x182629e8608869b)) (q (w 0x92a306c53d0c19 0x14ec2d7424b83fa 0xe2e18a838a8b5f 0x159a1c3c315070d) (w 0x14e42b545678a72 0x16ce29d85b28ad7 0x15a22d6c53b0b59 0x14f455945398a72))))) (q (q (q (q (w 0x1ba618b8a888ad3 0x292a37dc53d14c5 0x14f458447338402 0x18ce21c86328ea3) (w 0xd123c2c649127d 0xc341be43458616 0x8e60fa823886fb 0xaa2155c1f70555)) (q (w 0x7cc10a42a983ee 0x16662998598842b 0x1012204c30f0811 0xc3c2034405861e) (w 0x8de0fa8236880f 0xd0a10bc1f3042d 0xc2c1a043438616 0x14960fc85248683))) (q (q (w 0x149a291c1f90a45 0x14ec2ea452783f2 0xd7e27a835e8bab 0x262a3c5c4e9163d) (w 0x1934444493f8c92 0x258e18a89629113 0x2c3235bc1f70d6d 0xc34580498b8c9a)) (q (w 0x272e28789ca93bb 0x2cf250fc4ed164d 0xc3c5894a4b89d2 0x2a262748b2094c7) (w 0x24ea384c4fb0e11 0x34106493b8c96 0x2ace0e8835e801b 0x1a32bc657000d)))) (q (q (q (w 0x194c00346598cb2 0x1e32a80068ca7 0x3b202fc66d00bd 0x1a4410340ed8ce6) (w 0x19b634982068cab 0x8a2103c695040d 0x1aec15c42298d46 0x19ce367831c8573)) (q (w 0xd5a18ec6d30639 0x1e3c32043578dbe 0x19fe3bc867e8c83 0x3b202fc77900bd) (w 0x1de415c40ed8ef2 0x19e63b486788573 0xd5a114c7690451 0x1c8c33d43578ed2))) (q (q (w 0x1a0639186808cf7 0x19f2338c6cb0ce1 0x1b2c341467d8d96 0x1a463b887268d07) (w 0x1a92349c7710d31 0x1dcc32946958ee6 0x19b63b9866c8ca7 0x19aa339c7730ce5)) (q (w 0x1d84003466b8ec2 0x1a663b086d0800f 0xc7234ec7470d39 0x1c5c36d431d8e8e) (w 0x1a9638b86f68d47 0x1b5232bc7170cad 0x1b2432c46bb8e2e 0x7ee0fd801a8cb3)))))) (q (q (q (q (q (w 0x6a100c2010035 0x7fc00d41fd83fa 0x826104801a83ff 0x6a364c7fd0035) (w 0x211c00d46cb9076 0x1b46421801a8d9f 0x6a369c7df0035 0x1e6400d46d5907e)) (q (w 0x4e009820c8037 0x83200bc0170419 0xc44292420d904a 0x148e18885228a4b) (w 0x1492293c3110a4d 0x14bc29145258a5e 0x149e29785268a47 0x14a236dc893106d))) (q (q (w 0x14dc29646df8632 0x1bde29b87328a5b 0x18ca38bc4310ea1 0xc6410046338a7a) (w 0x836449820c8403 0x1b222eac3a70ba9 0x225c36546c9900a 0x1b3e45186ce8d97)) (q (w 0x1b4a368c89f0da1 0x226c36a46d38fca 0x6e3d0801a8dab 0x2c42391c4ed1315) (w 0xfb44e5472789ea 0x1d1e0e58b048e67 0x1aea3a8c6471495 0x1e123b0c46708be)))) (q (q (q (w 0xbc416d4769903e 0x3dc07e8ac88ee3 0xd2c20c47738016 0x87a3bcc0fd03fe) (w 0xddc5c2421f8b76 0x2dec4d1878f90a6 0x215c42a865d0f33 0x190c42f83c510c2)) (q (w 0x10e428b886716b2 0x14a42f784350c0a 0x219a3d0c21f10a2 0x171c2c5858d1706) (w 0x218442e88510ab6 0x21823efc863043e 0x103442a821f0f32 0x217c428885d0662))) (q (q (w 0x19242e788628f33 0x145c1e2879916ee 0x10bc206842d0cba 0x214442e83310f42) (w 0x2854372465d90ae 0x1e3e1e2878e8f33 0x17ba3d0c14916ad 0x1f9610f88510a52)) (q (w 0x197420784c3160d 0x87c428885d0662 0x1ff607e85f08cbb 0x207e009800d03fd) (w 0x2baa3fec7fd0831 0x7843df87ff02a2 0xfa43ef48258392 0x1f8426d851b078a))))) (q (q (q (q (w 0x2cd433089b10f42 0x13d455247df96f6 0x20ee250851a906f 0x215c41fc4f310a5) (w 0x211e1d3851a9087 0x1f7c43384d91706 0x214442182af109a 0x1f7e150885710ba)) (q (w 0x123c449c37710a5 0xabc4268aa502a2 0x1f7c41b89770e1e 0x218442885290be2) (w 0x217c42b865d043e 0x2e0a3efc7e507ee 0x192443388630b4a 0x1f7c42e88510c86))) (q (q (w 0xfa42e047df8cba 0x157c2b088288fcb 0x225e5a8862a906f 0x183244dc06b0491) (w 0x1ac0bb498b9382 0x21444c549cb85b6 0x974124498b90ba 0x4407d82df05b6)) (q (w 0x262e195898a9497 0x87c4c587e50a2d 0x122a4c5c65d0fbe 0x259c2e5492b9256) (w 0xb1e163857a95f7 0x28545408629091e 0x2c064a28b350eea 0x215c42984f31299)))) (q (q (q (w 0x1f7c2fc898b08ba 0x54404e8af28fbf 0xbc43ff8853109a 0x7240f382a105c2) (w 0x146c2fb863d0f36 0x13642d28af507d2 0x190c324886710c6 0x87c32e88510a52)) (q (w 0x2bc40d7498b8c7e 0xddc04e848f15e7 0x1ffc429884d02a2 0x7240f3879b05e2) (w 0xfa428d8af50c7a 0x219c43184d90b4a 0xfdc31f86430c92 0x87c43087df1316))) (q (q (w 0x5d23efc8570cba 0x18f4169818f03ce 0x17dc07c885d0f12 0x27b45758aa485a7) (w 0xb4c28d498b92ee 0x125c1c083a3073e 0xcac428852915d2 0x11ec28b42d3898a)) (q (w 0x131419587e5160b 0x87c32e82d30822 0x192443142d38fbe 0x1f7e496861a8cbb) (w 0x26f23f2c9e30785 0x10c42fb49bd885e 0x190c4334b098be2 0x6ba588c605161b))))))))) (q (q (q (q (q (q (q (q (w 0x2c7e1e18b13943a 0x1e6c3f0809d0282 0x2c860e481ef03da 0x23c3ff81390385) (w 0x1c3c1df8b15091a 0xddc5bd89771346 0x2cf62db8862964f 0x2dec53b8b51961e)) (q (w 0x147c433885306ee 0x215c41f886110ae 0x20fe26184d5137a 0x8da570c9c315c1) (w 0x2d444334b5782a6 0x29dc2bb858b13be 0x2d461bb851f16f6 0x10d416985b716a5))) (q (q (w 0x2c1c42b8b5116a7 0x2174198883f10c2 0x2d4610f82d310a2 0x218c5878a7716f5) (w 0x2d444294b6b90c2 0x17bc41f8b5296a3 0x217419882d316a2 0x2d9a5a8c21f10a2)) (q (w 0x193a5a9c2d30b6e 0x1aec4fc86a916ae 0xcf419a82510736 0x15f4244848f00ae) (w 0x1c3c1df83bd0aee 0x2dec4bb89a314ee 0xddc40e884f10b6 0x14645a985168d53)))) (q (q (q (w 0xcc441f8b51085a 0x87c169885110ba 0x2d4e13585ae96a3 0x2d824efc9df0c76) (w 0x15432b8145029a 0xef42478729067a 0x268c3878525077e 0x213c5bd89770d52)) (q (w 0x215a0a6c377103a 0x1aac279840d160e 0x20fc5a8885110a6 0x217419882d3043e) (w 0x45c32c483f90a2 0x123208bc1b10232 0x12c40a4862d136a 0xcd4366411985d2))) (q (q (w 0xbdc1844b51867a 0x123c2568a6296af 0x1ffc0e18139091a 0xcd4047809d012a) (w 0xef41df879b067a 0x216c28d83c507e2 0x285459a44ad903a 0xfc434783be96c3)) (q (w 0x2741df468f878a 0x1c343cd89a307aa 0x2dc43ff8b1503de 0x2b6c25084db0fc2) (w 0x285458a4b6786ee 0xefc3f086e50962 0x2dc43ff809d03da 0x145c1e283eb0f36))))) (q (q (q (q (w 0x214c431837716ce 0x2d9e4308adb0b6e 0x2dde41f82d3043e 0x18b411582af1699) (w 0x3dc20c4b4d8af6 0x2e2e28f8b0e970b 0x2e36246813915ad 0x2ddc41f832b08f5)) (q (w 0x664077810896ef 0x196439540ef8382 0x28c08685250333 0x6bc0d68b0f014e) (w 0x1c44386896b14ee 0x12c40a08b150396 0x8ac33140a786ee 0x2a040d7857b0272))) (q (q (w 0xefc37686e512d6 0x146a331c09d03a2 0x2e4626d83eb03d6 0xefc426896d0dd9) (w 0x1e6c04e81d10cc6 0x1f8426d86e31722 0x207442787bf014e 0xddc431858d0bb2)) (q (w 0x19c12440a790c2 0xb6c16f82ed0cc7 0x2e2a5c8c1c312db 0x106438685f714ee) (w 0x2e4409c8167091a 0x21342588481055e 0xcac430858d0232 0x2e2e10f8863107e)))) (q (q (q (w 0x1c1c53b87751699 0x79c5c58b8d0e1a 0x16342588119109a 0x1ffc430837710c6) (w 0xb4c29f883f014e 0x1e642474119843e 0x116c04783f7077e 0x28ac1a58123038a)) (q (w 0x3bc09c815702aa 0x78428d83a916ee 0x4643f084db0dc6 0xb4c29f80a70ffe) (w 0xddc431883f0656 0x29e429821f10c2 0x29e05385b705a5 0x1f82077c3f70be5))) (q (q (w 0x7840a684890956 0x25419a87ff14c6 0xefc1de809d004a 0x25dc1bb8a150dd6) (w 0xfac3cd8853166a 0x216c56d8517078a 0x1364430838d103a 0xb4c29f85d908f6)) (q (w 0x215441f821f0656 0xefa04ac0a710ce 0xbd404e81199626 0x1b8e0928458829b) (w 0x2b6c0e4814d15f9 0x2c0be4afd8f36 0x7045c980b91627 0x5343ff8125038a)))))) (q (q (q (q (q (w 0xbc417d87e103ae 0x1efc429879b0902 0x214c1bb8afd0a2a 0xf141f583a70c7a) (w 0x25426c821f10c2 0x25641f80a710ce 0x46604e83d50231 0x1f840a08853167a)) (q (w 0x2bd40f687ff0f36 0x146c0e4889303ce 0x87c430809509b2 0x20fc053886705a6) (w 0x29e0a08aea812b 0x7240f687bf0fc2 0x218c2c68b4e9127 0x297c1674afd90c2))) (q (q (w 0x74408c4b4d8c5a 0x1a242348b6c969f 0x42c0d587bf16db 0x73404e821d15be) (w 0x5943ff8a2b0fc2 0x2dde09c816f02e6 0x1b5c3b086011299 0x89c2b1865b040e)) (q (w 0x26242e585c7051e 0x1d2459a89eb0b1a 0x2d0c5c1428f928a 0x21345a2828f10ce) (w 0x216c42e885116ee 0x87c430881d109e 0x25442b838d05a6 0x2bea147c79b107e)))) (q (q (q (w 0xa3c42a4b778b1a 0x214c1fb8411082e 0xfa424b849d10c6 0xf141f5839f074e) (w 0x20fc04a8857098a 0x214c5a78b3c851f 0x2ba424b813906de 0x1ffc3df847b0822)) (q (w 0xb4c57a81e70f36 0x131428b851b0656 0x2e0e1fb8444967b 0x20fc04a8b3d10ad) (w 0x2bac3df4095851e 0x126a147c1e70ffe 0x2cf6222813907ee 0x116a5c5c97915d5))) (q (q (w 0x28ac0918b8d8696 0x125c1c08a2702d2 0x1314355841115d2 0xb4c41f80951086) (w 0x20fe26a8b0c812b 0x190c43385b713bd 0x21441988b11107e 0x254169821f10ba)) (q (w 0x21444e08b0c843f 0x2d72169c09510ba 0x218c2d2863d05f2 0x2174321864910ce) (w 0x2561698095043e 0x214c19d8b450ed1 0x17ec1fe885f10c6 0x25dc4f681ac843f))))) (q (q (q (q (w 0x1da65ac885485a7 0x219c2178433043e 0xcc4261885709aa 0x254432885110ba) (w 0x2174198842f1272 0xb84184421f90a2 0x1b9a49cc283107f 0x1e3c373c5df0eb6)) (q (w 0xff42da88610a42 0x21944288b5910aa 0x214c279885f012a 0x26419f83c093bf) (w 0x2c4620189dc8133 0x17ec217843313bd 0x1354433809510ca 0xcc42618857043e))) (q (q (w 0x122a10fc85110ba 0x285c22249df936a 0xff423481130916 0x1efc0a08769142f) (w 0x219421781e70ffe 0x135c3f0851d012a 0x10cc25084c310ae 0x87c428885d0662)) (q (w 0x13d4552851c8ed3 0x215c219821f0ed2 0x214442e83310986 0x189c4da8488843f) (w 0x2184429858d06ee 0x282c1de47698b76 0x26d62c683770c4e 0x26d4505c5bb10c1)))) (q (q (q (w 0x215422988530666 0x12843b4c76907fa 0x10bc21983c510ce 0x21942fd84c310ae) (w 0xcc426a8867012a 0x218c10f885110ba 0x1e6c1ea8852936b 0x17ec28e81ef0ed2)) (q (w 0x25443284a110ce 0x10bc21989b510c6 0xcc426a84c310ae 0x16dc10f885110ba) (w 0xcc4261821f1086 0x1cd210fc85110ba 0xcec2a384890e1e 0x277c315473586ee))) (q (q (w 0x1e6a3b4c2e90292 0x15bc313484387aa 0x15be4f584890bbe 0x2da24dac141142d) (w 0x275c0d549df843e 0x285e10f851893af 0x27b40f388930ffd 0x42c22c4b5d92ee)) (q (w 0x224c0898b6c96d3 0x1efc0f387ff07fa 0x16ec49b85c69127 0x219c31b8ae10b16) (w 0x218c4a28af70e92 0x2174198843508ba 0x1542474ae190a2 0xf145704b6d877e))))))) (q (q (q (q (q (q (w 0x254432821f0a36 0x11d442a889313be 0x214442e833113be 0x177a4efc09510ca) (w 0x74438e4ae18bf2 0x1b9a38ec4690226 0x219c3c785210bf6 0x16dc399886110be)) (q (w 0x2174428851b0b6a 0x254432885507fa 0x21741988475043e 0x1b9e4ef8a1710a2) (w 0x1f843ff84b11369 0x1e3e3df81ed03ce 0xef43ff83330dc5 0x177c3ae89a30d1e))) (q (q (w 0x10c431b88670bf6 0x2d641bb852107ee 0x16dc2e7886110be 0x25443288510b6a) (w 0x1a3e28b83c510a6 0x504371c09d0d19 0x7b40f387e10ffe 0x2740d849b58392)) (q (w 0x224c3478854942f 0x87c428885d0662 0x1c02347c09510ca 0x1484221857714ee) (w 0x214c1fe83770676 0x166c43085b710be 0x1e3c43386370b16 0x117404a8865043e)))) (q (q (q (w 0x1a3c23a8855086a 0x1b9c428885d0662 0xfd428b468f93be 0x277e2dd885e8dcf) (w 0x2d625c8c0ad0389 0x3cc5154b958816 0x126c036845516aa 0x2e6e2058b99892e)) (q (w 0x87c428885d0662 0x19044b5828e973b 0xa3e0e4849b0272 0x2a94089878d0889) (w 0x2d1414783f70f7e 0x87c28c8b9d10aa 0x217a147c68f10ae 0x27438e4aa58b6e))) (q (q (w 0x79c3df87ff173b 0x21525d0c3f7173f 0x16ec5364ba39736 0x945264ba58bf6) (w 0xa9c152824f00ae 0xb3c1df83bd0aca 0x1bac2e385cb059a 0x19044bb87490cca)) (q (w 0xbc42c5884d128a 0x219c4e2863705c2 0x2074427885b174a 0xf1428d4ba790c6) (w 0x214c5838ba71753 0x4e424b836f10a2 0x7445754bab8936 0x7bc4218ba6975b))))) (q (q (q (q (w 0xdbc4288853160e 0x218c24d8139092e 0x7244c548439756 0x126c09c845d1756) (w 0x2e9e2da8b069317 0x1efc4c58bab90a2 0x11d4216843510aa 0xcc43478857051e)) (q (w 0x219410f885110ba 0x2dcc3ff428f812a 0x288a347c85709ea 0x1a3c28c81e71736) (w 0x1a3c23a86aa8d1f 0x214442e8331051e 0x4fc3c3421f843e 0x79c3cd87e10ffe))) (q (q (w 0xa3e0e481ef03da 0x1da2347c64112d6 0x164c41446ab8962 0x5a451547698b2a) (w 0xbb4184498b82da 0xcec4d24a238536 0x2dce4b385c6934b 0x2e6e1b781390939)) (q (w 0x122a5d7c3f708a9 0x87a5d8c1410962 0x1dcc20e4bb395b6 0x16ec5b34bb596b2) (w 0x1e3e3c78855176a 0x87c195809510ca 0x21744e0886710ae 0x2a9c3cd4b6790a2)))) (q (q (q (w 0x1e3c4334aa78ffe 0x214428b83a714f6 0xcac04a886510ba 0x215c5d98b67043e) (w 0x1e6c5ce87be8f1f 0x1d7c24441eb83d6 0x67407881088ebf 0x2d9e01a845a81e3)) (q (w 0x21945cec45d15ed 0x182c31b4bb3812a 0x87c26c8846976b 0x136404a832b176a) (w 0x1e3c5d98867043e 0x18ec0668b52908f 0xcc430284a116f2 0x1cb4066c85110ba))) (q (q (w 0x2d4e43183d110ca 0xefc19e805714c5 0xddc354857d1232 0x2a041e8881d10b6) (w 0x282c4bb86eb166a 0x128c35d87290a4a 0x268430985030ac6 0x21544df8977125a)) (q (w 0x214c1e8884f10b6 0x2cfc50f40578a7e 0x114c22a8333024a 0x1de416046a987a2) (w 0x4945c9899308b2 0xbd4040819c967f 0x49c2478a2b0272 0xccc38c84590e0e)))))) (q (q (q (q (q (w 0x1ffc5968a1f0a16 0x1aa41fb8415167e 0x214425084a90fc2 0x29b4195886307a2) (w 0x101a040c85706ee 0x1b7437c83450636 0x9402a80e90cb2 0x1c1c48c8489091a)) (q (w 0x140c3918719141e 0x207442783770102 0x2d4c43183d110ca 0x10f4536853f10ae) (w 0x218c53680571416 0x214c42b8b53071a 0x20617d87e080af 0x140c25084a90c76))) (q (q (w 0x218c1e889771342 0x215c42980570bf2 0x1284254894a80af 0xc6e04783c285eb) (w 0xb34221815316a1 0x2c242f782a107ee 0x15dc19882350a3e 0x169442682e10af6)) (q (w 0x2de44e6863b0b16 0x214425084a5084e 0x2074427885b10ba 0x16621c6c3770bf2) (w 0x1aa62be857704a2 0x17bc34c851f0e82 0xfdc1fc83cd078e 0x26841c684890a06)))) (q (q (q (w 0x19944ea8a151502 0x19044df8b3512ee 0x219c427885b06ee 0x21821c6c5f90b86) (w 0x25341c687238b6a 0x219442b885310aa 0x12842d28766871b 0x175a4a5c4a90fc2)) (q (w 0xbec31d4a0b853a 0x252c198860514db 0x214425084a90fc2 0xa6c5af494b90ba) (w 0x101e3798406967f 0xfdc5a8c3770911 0x16d450a8b5910c2 0x252c42885b7166a))) (q (q (w 0x215c02b838d10a6 0x196202bc86510ce 0x15ec247805b01c2 0x2db432c438d86ee) (w 0x148c2f280e313ba 0x1ca43b3858b071a 0x12a435d86d70fc2 0xcf425084a50946)) (q (w 0x1114281833b066a 0x2a0437589a10886 0x25dc4ea875b142a 0x218c1e889bf166a) (w 0x214c40e884f10b6 0x252e42a80e387fa 0xcf4252838d0dad 0x110c2228489066a))))) (q (q (q (q (w 0x2cd44ea8a151502 0x218420f8377137e 0x162c2d2859b0662 0x213c42d885d10a2) (w 0x214c1fe82f5103a 0xddc57f438d90b2 0x12241d8850295ff 0x275450a89a10886)) (q (w 0x2d4e4df8b3512ee 0x21541fe894b071a 0xd121c6c85310b2 0xefc48c8025804a) (w 0x93c167434587a2 0x18ec103884d05c2 0x216c2fc85ff139a 0x177a48cc4a1103a))) (q (q (w 0x121c29189190906 0x1b64394834506ee 0x15942b186730d76 0x216c2e385cb0ab6) (w 0xf4425184a5109e 0x26fc3ad86410cca 0x25143a489770dd6 0xd142c58766868b)) (q (w 0x12a43f084a1087a 0x15dc2908aa48907 0x166c43083770b16 0x2cd454082f5090f) (w 0x214c42c848310c6 0xf44396438d871a 0x1aa42ed894c8907 0x2bfc1fd86990e82)))) (q (q (q (w 0x128e59a8a8106ee 0x140c1e683c70e46 0x213c42d89771342 0x21641c6848310c6) (w 0x216402b886710a6 0x1484012405790ae 0xddc2bb83bf077a 0xd14431859b10c2)) (q (w 0x2a0437582f50b16 0x19cc36c8b3512ee 0x213c42d84a509fe 0x96235846308de) (w 0xcc217ac6590db9 0x15a1c6c4df09c2 0x11fa02bc8591682 0x117424144a58656))) (q (q (w 0x1d1226fc86310b2 0x299c42f46a98cb6 0x38c1a246dd8b76 0x214c431885908ba) (w 0x2de421a8bb481c7 0x21642ec80e30b16 0x129406640e38942 0x216426f80e310ca)) (q (w 0x20b2066c86710a6 0x169c5af40e38866 0xc6e199831a868b 0xd14252c0e308fd) (w 0x215c02b80cd10ce 0x3360718bb480af 0x140c1e683c70945 0x128e2b28614868b)))))))) (q (q (q (q (q (q (q (w 0x178430a855b0a45 0x1ca42518207056a 0x18ac2ca85930d76 0x27ac237846b0c4e) (w 0x2cd4241875b125a 0x189a26fc5fb137e 0x17ec26f85958b1a 0x137e59a89eb094e)) (q (w 0x137c24084fd00ad 0x15e42d884f103a 0x1c8e0e48b410a15 0xccc3a0c3f708a5) (w 0x1d9e5a084828e8b 0xc22012c02510cd 0x172c416c28305f6 0x19842ec8bb50b16))) (q (q (w 0x1c8c02b832716f6 0x12841e889771342 0x219c3b384a90fc2 0x216c427881d09be) (w 0x114c07b841c80af 0x2bdc1a244df88b2 0x26845a085b510c2 0x218c427885b12ee)) (q (w 0xfdc245434580ae 0x246614e83088e47 0x7643cd87e105f6 0x924a5c1c903ba) (w 0x219a012c345094e 0x10c45ac4487890e 0x29ec31b832701c6 0x217442884870b6e)))) (q (q (q (w 0x2a92071c8670bb2 0x21541fe84430676 0x2cd43818a8101c6 0xd1425384a112ee) (w 0x96012805710c6 0x219c02bc94b0f7d 0x101c212862701c7 0x140c07483cd078e)) (q (w 0x28544f589a1091a 0x2bfc59a897715f2 0x162c2da886106ee 0xd1621e884f10b6) (w 0x282a243c767159d 0x1e6c21286130ab2 0xf341e383d3080e 0x123428180e9078a))) (q (q (w 0x25dc4968a151342 0xddc57f89bf166a 0x10f41a2848710c2 0x2d04012884f10b6) (w 0xf0a074c76710c6 0xd1619e84470042 0xf0c2be833b0a49 0xd14327805500b6)) (q (w 0xf1c35d89f90e52 0x26842468503079a 0x275450a8a810dd6 0xddc4df8b3512ee) (w 0xffc1fc85b510c2 0x216c074885516a6 0x2d04012881d109e 0x17ba012c76710c6))))) (q (q (q (q (w 0x29b202ac605081a 0x1284433894d0bf2 0x9425384a90fc2 0x169458340259682) (w 0x85202dc8510b36 0xf042a58223003e 0xc741e6855f06ae 0x2aac427885b0d3a)) (q (w 0x1bd457b840881d3 0x16c43384b701d2 0x25dc37584a110ae 0x111c072842307ee) (w 0xcec4df89d50886 0xe541c883bc80b7 0x2ed41958ba6842b 0x1cc42eb422390a2))) (q (q (w 0x19621abc3c507a6 0xf041de80590042 0x110c072835700b3 0x215419d874f088e) (w 0x157c36b884f103a 0x219c2fd86130ab2 0x1bd420485d90446 0x39402d821501d2)) (q (w 0x110c22383f70846 0x25dc4ea892d0dd6 0x213c42d833b137e 0x2154250802510ae) (w 0x394204405b8e9e 0x2a92074c443088e 0x109c4a6405b80b6 0x111c2008058842b)))) (q (q (q (w 0x1c5434c83350886 0x6fa1abc4c10e26 0x6960d287ff02b6 0x39420480590df1) (w 0xcd402cc443088e 0x23c0d240e5879a 0x2ed20d2c10b0392 0x6fe11186370862)) (q (w 0xc72111c6f301d1 0xfdc37a855d069e 0x213c42d844301d2 0x7a4184440190ca) (w 0x171c3108612884b 0x81c4c48236884f 0x2dac2bc837b049e 0x16342e58af70a4a))) (q (q (w 0x207442d89df10c2 0x198459a89eb1502 0x156c394886316f6 0x158c34c86bb0d4e) (w 0x12dc25984270aca 0x26fc496884f10b6 0x218c1e88b7b0cc2 0x93e0ec87be846f)) (q (w 0x2074427885b06ae 0x6942ed844486af 0xe443f083bf0aee 0x25341ab84b90736) (w 0x2a044df89d510ae 0x268428586eb166a 0x13021abc3d112ee 0x216c12786990e26)))))) (q (q (q (q (q (w 0xfdc2f74427909e 0x15dc0d2851f088a 0xe6c1c887e1077e 0x25342fc84270972) (w 0x21841ab886501ca 0x2074427885f0b76 0x2cd454089bf13aa 0x25dc4d0850b0dd6)) (q (w 0x16c11b886307a2 0x9442b88550e9e 0x110c2ed805881cb 0x14fc19d87850ca2) (w 0x9440e884f01ca 0x27541e8874f10aa 0x25dc37589bf125a 0x1d3c10a805b10c6))) (q (q (w 0x196408687be80b7 0x1b5c0d781ad0146 0x213c42d83cd0a02 0x7425984b7103a) (w 0x394596850a81cb 0x1b40af87ff1456 0x125c24d813902b6 0x12ec3f084a10822)) (q (w 0x69657b886481cb 0x25ac4bb89a101ca 0x9442b805b0c82 0xd24023803a81cb) (w 0x1ffc4c58123015a 0x1e6c2a681af041e 0x142c1e983b10766 0xdbc24e813900ae)))) (q (q (q (w 0x16dc42f85210aee 0x2184583840b0662 0x6fc2c5859b0b4a 0x16c250885d10a2) (w 0x26fc555864112d6 0x25dc4d08b351502 0x9442b80e510ce 0x93c04040478bb2)) (q (w 0x12844a685f90c76 0x26841e8850b10ce 0x394023886312ee 0x2c1c2d28a0a808f) (w 0x214430d85590b6a 0x1e6c43388570942 0xf141e883d310c6 0x15e42b88650822))) (q (q (w 0xef41998a4708b5 0xdbc03680570a16 0x219420884970936 0x1bac4d080e5008e) (w 0x12844df8977125a 0x11e012885700b6 0x11fa02bc1271719 0xccc22c405b86b6)) (q (w 0xe6c1c885768103 0x11e5a0804681cb 0x38a0dfc4111731 0x120c4318af915ee) (w 0x2a944314215808e 0x88a11bc0470906 0x8dc19d894d0c02 0x2154012884f10b6))))) (q (q (q (q (w 0xf344df89d5042a 0x25dc4d08503078e 0x218c57c80e3008e 0x14a210ac0470906) (w 0x10442f785b70b6a 0x25342fc85fb10ca 0xd1c229423790a2 0x2be411b80e2849f)) (q (w 0x854023848310c6 0x1652012c02510ae 0x2d0401240478bf6 0x5cc1c2849c804b) (w 0x8561b783be81c7 0x17ca11bc5f90be1 0xabc3b84357855e 0xe6e1a584588723))) (q (q (w 0xcc21e3c34908b1 0x26a40d644278692 0x127407d841a890f 0xcac262837f16ea) (w 0x21645d588428973 0x130642a8b45004a 0x1f841748b390c55 0x21642fd84a10992)) (q (w 0x2e7c3cd4501804a 0x2174428899b03de 0x3ec012885910aa 0x13042aec3f70836) (w 0x87c19386070a02 0x219401288590972 0x7b442344b990ce 0x1ffa260c02510b2)))) (q (q (q (w 0x146a0f5c1e103d6 0x199c260450195aa 0x215442b83fd03d6 0x1aac3f0802510b2) (w 0x215c1fe88670bf6 0xb1431541eb90aa 0x28544f585e30916 0x12844df8b350eb6)) (q (w 0x12e442b83fd03d6 0x219c43285fb10aa 0xcac347850083d7 0x9442c885d10a2) (w 0x2c1c193855c858b 0x216442882c5043e 0x106c24b42c5804a 0x87c1cf815f0656))) (q (q (w 0x7b4333851b1336 0x163431482e90fc2 0x217442882c510c6 0x2cd44f588650bf6) (w 0xb16012885910c2 0xb1425084c9112d 0x21942fd802510b2 0x218a162cb3513d6)) (q (w 0x1f842c68825095a 0x2bfc3558b010942 0xb1442b83fd06ee 0x25dc4b58a150dd6) (w 0x7ac4308641166a 0x17ec42a802510b2 0xc220f5c86710ca 0x7ac42642c5953e))))))) (q (q (q (q (w 0x94147885883d7 0x19044b58667095b 0x12e60128859012a 0x2174428828f0a01) (w 0x1306193802510b2 0x151c15085710595 0x14a419d85610be2 0x1b5c32d85b710be)) (q (w 0x163c2fc86030c02 0x27ac316862b0b22 0x26fc59a86651556 0x21442da88610c82) (w 0x215440e884f10b6 0xba42508095069e 0x7ac25c84c90fc2 0x2134433802510b2))) (q (q (w 0x15c65c4885e8abb 0x1aec39485270b76 0x18b431585930c02 0x2bf42b68b3513d6) (w 0x1f84174855d10c6 0x216c25c84a10992 0x213442a8867109e 0x7ac04a834f0bb2)) (q (w 0x1e2225cc02510b2 0x2bfc1fb85b70a52 0x215c42684c10942 0xc9c42e88510972) (w 0x9442c81eb012a 0x16d4430864112d6 0x12241b887608983 0x1ca43c483f70886)))) (q (w 0x15c419d851f0a4e 0x21742b685bb10be 0x176442a884f10b6 0x21640f58095064e) (w 0x275425c8857004a 0x130459a8a15137e 0xabb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,15302230151),(9,15302230155),(11,15302230163),(13,657604719695413264),(18,6420043451735850213422),(21,7674746351356409421964),(23,1630345),(32,381132868086438622483239765877504878977034),(35,114852675792885824166387804),(42,1139544311555875029),(43,127008023134343),(44,31243321877580584061201579937868077580969868541986),(45,123159866671303),(47,126033247002113479417102347),(64,118761685434439),(74,1094498417932353582),(76,100949106390483070995275783),(83,86441553801698162977775641),(102,1139543762471190745),(113,1058466873409495179),(114,1630361895557636173),(116,6937420966373282454330931436748870),(118,126033542186047456325828627),(119,134156727500883),(120,66498742345056558871912588),(139,67962582286409492337299852447543574538),(140,279802861550175733525608874001),(166,2821301549996131737036578746621248674577244177),(188,981886983952629915),(189,14362591327),(204,13097485548602093813766),(210,73146432130152194082799662),(223,73450361095388234645880878),(245,5111766447783629392762549515706414),(253,873790146729820294),(254,873792345753075846),(255,873796743799586950),(256,124804368777350),(259,14905419600110310195234),(260,873793445264703622),(262,1597612),(266,12323339323644752551950),(267,1324114368224616454),(271,8301953677456122576942),(273,3813582614325309221811945441273082303073534018),(276,15532626910815719833608),(283,133605830836341),(284,10994736881380184383498),(291,837765199746654346),(292,1053937981860438154),(293,1053944579064422538),(295,1040450275608510665),(319,15100797023),(327,708169710968782909006655479854),(331,1135004421198839854),(340,1378133375302656018),(341,1378164161628233746),(345,133053390676114),(348,15385107008019447037972),(354,111228112100963915572019280),(355,109411771653769707727052827),(361,4722789838828884672534),(378,12064467880474358923270),(397,12323321336185217474634),(398,14794739153262386675778),(416,12027664488512367419398),(417,12027736546106405347334),(418,846851935645522180025751257095),(422,126457260597382),(427,134156727763131),(431,10551947470165694996502),(446,12175256455500821782538),(449,8707921672961913077899),(451,128657491853515),(452,119860459298954),(453,128656552321162),(454,9335079443521531822237),(456,139104529899674),(461,1040450275608019079),(475,2332742054721694262400277683683342),(483,972895730502123655),(512,3813747323286663575134931386451626389903294510),(514,12470404365078758055954),(515,2312442308819152052944432278290450),(516,12470512453668838203410),(524,981902380739747986),(525,1089988771796639890),(526,1089990970819895442),(530,103365905457297),(531,68916704772860842610278535),(577,38689795628729639025442895),(579,2596388618048186500197491214073878),(593,1693423836421038121),(594,1139540463130976456),(598,708154296684818857780526407726),(604,5111709502541822265269904155992110),(608,5111763971903550822001999717457966),(613,13909421554458960920656),(623,8929206035155875692742),(640,72846193360509895997669536),(657,194620672491619),(658,194621209362531),(659,194621209395299),(660,128658297348290),(661,16242229475),(662,133056612294850),(668,15638249672),(686,41875448763376266423817838002780626990),(691,16108036326),(692,1103501219409182857),(693,16108036296),(695,4650209049288385189583074884517069763633700946),(696,4868347809887468137797479018651694),(704,1612350795918622790),(715,13577744987887720341608),(716,13429788193594314162220),(718,130307229155533),(726,1135039063399416012),(727,1080994218401956012),(728,9298226494919463903404),(729,1135039063399170220),(746,1067481768574460076),(772,16913441010),(773,16443654356),(774,16913440980),(793,16443482301),(800,28992077918),(807,14351864145614343323654),(809,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,131953073332270),(815,128657893703775),(816,3481969),(817,1053937981860438159),(818,3547451),(819,123709823721632),(821,3252489),(822,14499591230488700059682),(824,3547409),(825,14499591248083033849922),(826,3252501),(828,3449113),(829,3514649),(830,3547417),(831,3416349),(832,3514653),(833,3547421),(834,10589007621190972997680),(838,4722789838828884672526),(840,3187043),(841,3186983),(842,3219755),(843,1040450275608248470),(848,10884029409635961733186),(849,3318087),(850,3318099),(852,13466573562360965169186),(853,316950433268988321034756644893),(855,1094495120404332698),(856,20335034462),(857,2744623),(858,3547439),(859,34458075442046894512341010),(861,14942313105852063088706),(862,123156980031534),(863,1418696011941666904),(867,12323321309246243069966),(868,711649014735487006),(869,1035908187906162790),(870,2028448957264014187361744988487686),(871,1089951383434608754),(872,1080944184179867760),(873,702641815480746012),(874,1053922586415644778),(875,15052993570294320398402),(877,125903880405126),(878,113647697797186497402306606),(879,15705358563),(881,38689094571355955815202833),(883,72543851202621598749753488),(884,1103514963975757970),(885,3514703),(891,15235301551),(893,16443654361),(895,103670111835338168452448288),(897,3514711),(899,3383643),(900,24181431293125797785845777),(903,3514715),(907,16443400371),(910,28412966863724824620048398),(912,6420178549825844944911),(913,12766097210211606159386),(915,27808651491856696322809878),(918,4722803383716721393744),(921,76473450448213247966978242),(922,17780534069267299817583672046115242063),(923,3383659),(924,111225898334040836727767088),(926,2974043),(928,118761685827667),(930,118761684885575),(931,26296350451642499535708185),(935,963865984279191598),(936,563003285842886688),(937,3023201),(939,13688060632172052840508),(940,3416435),(941,3449203),(943,287236849347507371761057022026),(944,14942313108601580388418),(948,20771479616325677961960456857401491490),(953,126457998590099),(955,4722929496601989464124),(956,571994192429384540482069487754),(961,4381532827294748100976206934171665),(962,1693417239149863000),(963,86441664446133808216096785),(964,9298253513218558951634),(965,12765709902292852490266),(966,23019389022),(967,557138912105484376428730105902),(972,2842959),(976,11585118278274758623261),(990,80273610948632),(1007,231455788433496),(1010,12654889816365401161742),(1022,73753441132045579415355603),(1039,1026927379682263186),(1041,837749804301860922),(1044,2028448957264014187371642338213922),(1046,139098959618097),(1048,981864992377716826),(1050,1008894285783498798),(1051,2129908054257763068531062230843426),(1053,123709018079325),(1055,11812470845),(1059,557138911515071464783131426862),(1061,16912842876),(1092,106389641527148872540094481),(1097,557125611891943917448482971694),(1101,1053937981860438171),(1121,123705729695894),(1161,1094495120471548102),(1162,8264925050529462878257),(1163,13429788191944845393964),(1164,132503768924305),(1165,196819561537603),(1166,196819561537571),(1167,8412692695292954902722),(1168,3383655),(1169,3383583),(1170,1035951067181686880),(1171,126458870415449),(1172,131956428636249),(1173,856711031035014413333327134781),(1174,3449209),(1175,3088753),(1176,13909421554458692288560),(1177,123159866671313),(1178,3383599),(1179,1035923579390992430),(1180,10737918001),(1181,34155954870293304623497241),(1182,38689906309194081014251552),(1183,1657386792527454249),(1184,2892063),(1185,13023824671998182866958),(1186,27717009502),(1187,108207716328588270105051182),(1188,3121521),(1190,70376529576024),(1191,23690477662),(1192,4722803383716452892704),(1193,3088743),(1194,2596388618048038926270742678208526),(1195,3383611),(1196,8855473062466563088465),(1197,3481959),(1198,1914086473058533414),(1199,25301090398),(1200,1094495670428688586),(1201,8412728728488221696160),(1202,3023183),(1203,24764219486),(1204,124524082223690521447628832),(1205,3547423),(1206,8633918497494601515151),(1207,103366643630123),(1208,1661854653933240334),(1209,133603280773290),(1210,8855419025868775497821),(1211,28723642462),(1212,19261292638),(1213,2482463),(1214,11946606631),(1215,86441664500191847218667534),(1216,990912328101912715),(1217,11142315338119512449038),(1218,747772005199160331514836926478),(1219,118208171557006),(1220,1711436585125765173),(1222,118211527385238),(1223,4722875449008146022448),(1224,4612194984016065790000),(1225,1040450275608158358),(1226,11179150264627227738126),(1227,139104596893867),(1228,123705729663118),(1229,68917073743779359821660314),(1230,963850593868234838),(1231,226507986108504),(1232,3514721),(1233,3481935),(1234,38689426680333516856221710),(1235,1085491219751575712),(1237,986407629701660874),(1238,2892123),(1239,2842939),(1240,3416379),(1241,2580767),(1242,4563973012619284187083888415588369),(1243,1134987379708313724),(1244,1008886590141939808),(1245,70375724269656),(1246,133605831188693),(1247,28186771550),(1248,9335079445721964413122),(1249,139102986281120),(1250,1139544861244612796),(1251,3481903),(1252,15034138719),(1253,539798683541831705747122258066),(1255,14765744323),(1256,16980418780),(1257,626465670036407043956284080288),(1258,3449175),(1259,103668857163972541377855502),(1260,232759326963731751916523438102),(1261,3383639),(1262,2028466290842674116885172300431366),(1263,129204294041646),(1264,986403780672577675),(1265,2810191),(1266,103365838479520),(1267,139099966382240),(1268,9335079443522806939842),(1269,3416445),(1270,3514655),(1271,129662016957052695708565536),(1272,132503769030816),(1273,138550344384558),(1274,76472860116370792163573914),(1275,14362706006),(1276,14315123807345938333762),(1277,16980418748),(1278,139104395567264),(1279,133606032556210),(1280,103366643826827),(1281,986407080079573139),(1282,8154384215269987958920),(1283,968356393055764614),(1284,14430003350),(1286,986376289995899027),(1287,3383631),(1288,2892111),(1289,13023824698389683552270),(1290,3416411),(1291,86441664446133808216064017),(1292,12654889823513367691290),(1293,138549069357086),(1294,2744607),(1295,316941969755170293510409076768),(1296,123155906568222),(1297,132503701921952),(1298,232759326963731751916523405326),(1299,95668115595310),(1300,1612350795918393382),(1302,80273610948686),(1303,8929278060856559296542),(1304,8265123215508995563547),(1305,16309330130),(1306,126455515504774),(1307,8486340030308973068315),(1308,4722789838828884639758),(1309,16107962497),(1310,9298167939323382202461),(1311,94905289007684416478355482),(1312,3039547),(1313,3383667),(1314,86745150360733360006561824),(1316,15034171487),(1317,8634026588833729331347),(1318,2028404384168011861222355525255174),(1319,1693423836353724501),(1320,3088755),(1321,1134993975368638494),(1322,1666400589322010674),(1323,2973999),(1324,2580783),(1325,133055940280415),(1326,138553498501215),(1327,3121467),(1328,114852675792886373586575389),(1329,2028466291749516060052333485178886),(1330,111225898279992692725637137),(1331,1693423836219629656),(1332,15033679967),(1333,7505387898412235848170025041674314),(1335,15033983071),(1336,8264789916147932979215),(1337,139102986403957),(1338,990912328639144083),(1339,3481963),(1340,32644945174212514352021530),(1341,9335142502164531478740),(1342,13355929156954310008879),(1343,32644945066126123295129626),(1344,3416427),(1345,1008886590141939807),(1346,139100838338669),(1347,139104597278907),(1348,316941969902793790644325449754),(1349,139102986403949),(1350,1950091627960090666),(1351,139100771664026),(1352,123157785337914),(1353,1139545411738575036),(1354,14698438810),(1355,126458870415455),(1356,206724628742232),(1357,138546317779022),(1358,65591900464948588764602508),(1360,1693415589211267160),(1361,114852675792884724251983932),(1363,47523430379814355059048919602441748509),(1364,68010157995616555272192150),(1365,3449191),(1366,68917073748282960657318082),(1367,118211594215559),(1368,8412710712439907877058),(1369,86441553675596823252877329),(1370,8412728726839155589314),(1371,4624946529149149318418606776139926),(1372,203967997837400),(1373,11141300275),(1374,68917073721253115616313494),(1375,8412728729038447247554),(1376,1693423836420825113),(1377,206724628742248),(1378,298122249755061988074601093973303676362774),(1379,13087531094),(1380,1035925782508257414),(1381,1035923582545551507),(1382,15369715807),(1384,8154442781860312883387),(1385,8302007728900605739158),(1386,8892357587952331268290),(1387,118208238706842),(1388,720663361889640587),(1389,123709555318944),(1390,123709421101216),(1391,133603213492374),(1392,1666466560019808338),(1393,1013397887760097422),(1394,87971601793171),(1395,120407261962387),(1396,120410617782426),(1397,10551929440923711389721),(1398,102815948423322),(1399,133605831098555),(1400,2842911),(1401,12802463743113668280334),(1402,123709823754385),(1403,576529479498448984),(1404,4722803383716721393696),(1405,4722875449007474868272),(1406,4868357713407782542436868486037550),(1407,38689574254288856049926223),(1409,1292566082363932698),(1410,8302025742749292691656),(1411,8634067138824709439682),(1412,133605831123122),(1413,4722789853673566847002),(1414,138550143098926),(1415,13356005721448725102666),(1416,19109680905699008494701080303833989126),(1417,8043618171440365387911),(1418,856686849419560108616812060701),(1419,264948790558054204299589312554),(1420,86441664356061815668711446),(1421,68916704768357243251392650),(1422,702640708921843736),(1423,232756606401022273084432007182),(1424,37388066919366900080389979167560941599),(1425,134156727894203),(1426,986376289995956366),(1427,236863114533302245736939060282692880154653),(1428,103369577467374644593475630),(1429,111225898279994892219064399),(1431,106390194929471084095078425),(1432,104575551798932479471476767),(1433,13023824671998182899734),(1434,27918336094),(1435,38690238350587407785787421),(1436,25569525854),(1437,4722929496601989464156),(1438,846817485871376203669716557846),(1439,132503030841390),(1441,134698765107288),(1443,123709823844433),(1444,594280738511653835310335975470),(1445,1139544312227045589),(1446,316950432973831391612175204378),(1447,279802861550175732975517507601),(1448,104576031423286146071412815),(1450,118761685926023),(1451,96768634388637),(1452,8486475169637500256450),(1453,118211594469465),(1454,557125611892002464243638788142),(1455,11678351406),(1456,23287824478),(1457,4722888962555740143704),(1458,139104060407995),(1459,968389378673074311),(1460,118761685827607),(1463,11584965138294637936671),(1464,123709555318943),(1465,4722875449008146071632),(1466,1058469622188753101),(1467,38690238422652149052342320),(1469,28455207006),(1470,38689094629935189986861085),(1471,123709354016928),(1472,102816283877533),(1473,12618523257621661278230),(1474,981902380739747991),(1475,123156980310062),(1477,38689094607384752834166809),(1479,97866602373255),(1480,720663361621205127),(1481,87971601760395),(1482,69521315274641193637052610),(1483,38689094571355955815170065),(1485,120960976511003),(1486,977351496273125470),(1487,4563973012618029776956730972160017),(1488,4564064624112417704078441575727121),(1489,66499000725603518570479662),(1490,4868360189287861113208963290824750),(1491,8892321555856643162306),(1492,123709823385681),(1494,10551929440373620023313),(1495,118761685434451),(1496,104576695506072249255059485),(1498,1139543762471190740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305694,get4 s1305694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc2c682c70919 0x219c2ae886115fa 0x285425c8857109a 0x13044318b351502) (w 0x12e62508666858f 0x19044b584ad058e 0x216442681eb012a 0xcac58241eb804a)) (q (w 0x2bfa163c21f07d2 0x1284262885707fa 0x87c2da8861058e 0x219442a802510b2) (w 0x147422e894c858f 0x1e6c0898a16895b 0x79c0f787ff0f7e 0x17ec42a84ad0392))) (q (q (w 0x9442c83ed10ca 0x19044b58867058e 0x130619d8442858f 0x2ca22aec3f70885) (w 0x14a419d878907ee 0x26fc4ea85b710be 0x215442e88510b6a 0x21641638095064e)) (q (w 0x44c51c42c7804a 0x1ffc2edc09d0b2b 0x5c420d46078f7e 0x2c141cf8497093a) (w 0x188610f832b098a 0xcac310847b0f1d 0x7ac0128859043e 0x194607e8a4a8c43)))) (q (q (q (w 0x2d242dd8b070836 0x21942fd885510a2 0x293a347c327064a 0x164c10387690ec2) (w 0x189c3f0825705d6 0x1a3c25084c90c56 0x2074427885b0946 0x26fc496886310aa)) (q (w 0x21942fd8b3513d6 0x2162347c34f10ce 0x1a6642a80251126 0x199c250892b0c55) (w 0xff42f182a10d32 0x2164310868f10ae 0x1d6c0f58855004a 0x2cd44f58a15137e))) (q (q (w 0x219c43285fb058e 0x1ffc2ed879a8c43 0x1efc2edc1e703de 0x215401288590d1f) (w 0x79c30346998392 0x25434c86668c0f 0x1a7601288590c42 0x226a353c33b088d)) (q (w 0xb6418482db04b6 0x1bce57e82e1055e 0xcec20083c900b1 0x180437985bb10be) (w 0x213c28e845d095a 0x7ac42a8867103a 0x25dc37589bf13aa 0x18842ec82c710c6))))) (q (q (q (q (w 0x216434e84810942 0xb841624059804a 0x218c4308afd0b1a 0x1d82162cb7b0cc2) (w 0x171c4cf87290726 0xcec2ad8527077a 0x15b42dd885f0ae2 0x216c02c83c5058a)) (q (w 0x251442a8867109e 0x2dec33089770dd6 0x18842ec82c710c6 0x1a3a02cc69d0942) (w 0x216402c84018392 0x1bca02cc855004a 0x117430d855b13be 0x12064df892d10c6))) (q (q (w 0xb142e685bb126d 0xa0c240851d078a 0x7ac43382ef0612 0xb1c4318b7b0cc2) (w 0xc9c34e84e70942 0x21643108095064a 0x139c0f68059004a 0xc9c192869d00b2)) (q (w 0x9442c8621012a 0xbb411f82dc80b3 0xb162c985c683d7 0x11d428c42c78792) (w 0xfa410f44818a02 0x137a256c51707da 0x269a2c9c32706b2 0x2eba310c84708ee)))) (q (q (q (w 0xd1c4a3468f8216 0x1e24229851f0666 0x1a76193885d0822 0x87c3c784c50959) (w 0x1c4e1fb85e28de7 0x1bcc22e81a510cd 0x1c4a0d2c02510b2 0x1bce16d84550542)) (q (w 0x1e1c170884d0272 0x27b4085862b051e 0x25dc51c875b13d6 0x1e6c04e89bf166a) (w 0x7240f381ef0ffe 0x11dc25689a70942 0x9442c8059034a 0x69643388650bf6))) (q (q (w 0xefa147cb9d0a31 0x1ffc04e87871736 0x216414781c903ce 0x25dc37589ed004a) (w 0x218c1ea886710ca 0x26d4423428f834a 0x2bd43cd828f10ae 0x12b60128859043e)) (q (w 0x131442385110f1d 0x9442c821f095a 0xa3c0a08856895b 0x1f843ff879b0f0e) (w 0x7240f681e703de 0x27b401288590cce 0x1da2147c4ad12ee 0x1efc5d2846d0946)))))) (q (q (q (q (q (w 0x216c26487e105d6 0x26fc496881d109e 0x9442c84ad069e 0x18ac02388610c4e) (w 0x2cd44f5828f0942 0x21942fd81a510c6 0x164c28e41a590ce 0x69427381ed0947)) (q (w 0xc941938477051e 0x9442c8059095a 0x267c23687be834b 0x207442d815313ba) (w 0x2134568830882a7 0x2642e6828302a6 0x1bac330848b0912 0x25dc5bd8945142a))) (q (q (w 0x215c250855b166a 0x49439083be82a7 0xddc244870d1346 0x54c42f85bb10c2) (w 0x114c1fb841110ae 0xfbc1ac898d0f36 0x14742508863078a 0xc9c1928519134e)) (q (w 0x69404a8477069e 0xa3e012885900b2 0xfdc3438a151761 0xd640a084530f0e) (w 0x11dc0df851710ae 0x16d434e44ad812a 0x14a40d886891556 0x114c22a83470216)))) (q (q (q (w 0x12b427384110f12 0x1f843ff879b013a 0x7240f681e703de 0xc941938477051e) (w 0x219c02c81a5012a 0x9442c885d10a2 0xe9c1958bb480b3 0x199c28d821f034b)) (q (w 0x12b619e89dc851f 0x42c222844908be 0x5040a287ff0382 0x285424584890272) (w 0xff44df8b3513aa 0x5161a7881d10b6 0x51442a84770945 0x137426387e110ae))) (q (q (w 0x214414784a11382 0x9442c805910ba 0x1e1c3cd414590ca 0x27b40f381ef0ffe) (w 0xe8c24e89770272 0x9442c8059176a 0xa3e19581450392 0x2a9a224c5a51769)) (q (w 0x7b43f081e703de 0xa3c42b897713da 0x7240128859043e 0x724303421f828a) (w 0xe2c24e428f8f36 0x2c1c20d801101f6 0x942ed88588913 0x21540a287bf0392))))) (q (q (q (q (w 0x79c3c187fe8947 0xf140a281c90bb7 0x11dc28b83ef0f36 0x9442c821f0946) (w 0x100c08889dc843f 0x122c24681ad07f6 0x7943ff87bf0282 0x100e0e4881d10b6)) (q (w 0x1c3c20189b50f35 0x1f8442b897713da 0x270426e84c7069e 0x21440a2821f0942) (w 0x9442c805910ba 0x42c353414590ca 0x1ffc2db81c110be 0x28542468b150272))) (q (q (w 0xddc4df8b3513aa 0x16d422e885510c2 0x1f8425089a70c42 0x199c263885709ba) (w 0x9442c8145012a 0x1cfc48b421f80b2 0x149c1de869106e2 0x16430f85710676)) (q (w 0x100e42f81450bb2 0x100c42a874102a5 0x156c2e385cd04aa 0x1e6c43085bb10be) (w 0xf141f78359164e 0xd3c19383250a3a 0x215c26e87e10942 0x51404a8667098e)))) (q (q (q (w 0x268c02c802510b2 0x87c4318b7b0cc2 0x26fc49686dc82a7 0x51c531440390c6) (w 0x2c9c1a2848d0792 0x100c430837715fe 0x54c22e847710aa 0x2dec4ea8a151346)) (q (w 0x207442d89bf166a 0x13743f084a1069e 0x25433384c710ae 0x1640128859028a) (w 0x8da0a3c21f10c6 0xa3c42a41538a3e 0x25428b81bf07de 0x9442c8147028a))) (q (q (w 0x6fc23b8698837f 0x9442c8145012a 0x2d7442b41bf828e 0x9442c8147037e) (w 0xfbc2ed879a843f 0x87c42a8517078a 0x9442c8145012a 0xefa10fc1470392)) (q (w 0x2d7442a4237943a 0x6fc42b821f08ee 0x5140128859012a 0x10040a34145828e) (w 0x51a0dfc02510b2 0x87e012885903ce 0x504169868f0915 0x2cd450a821f0ffe))))))) (q (q (q (q (q (q (w 0x1f8428884a10392 0x514263885709ba 0x1640128859028e 0xcc2012c1bf10aa) (w 0x25da02cc4d1099a 0x23c0e1414593de 0xfdc1b78a6a828f 0xb020dfc49b093a)) (q (w 0x48410e821f8566 0xd16093839a851f 0x100621983a5123d 0x100e065812f0361) (w 0x128e22c82bf0aad 0x13362d082f30c79 0x177a268c5bb0a55 0x146a2b8c9bf0eb6))) (q (q (w 0xbf431e45db83ce 0xfec58842fd8b42 0x13061fe84c087f7 0x105c2fb46078f1a) (w 0xeac1d18496882f 0x1a3e13281a08c43 0x17ba34cc2af05b5 0x169c31c455d8aba)) (q (w 0x1a9e3fe85ee8d3b 0x18e236ec1a70915 0x4f408b47138b42 0x167c5da4117835e) (w 0x17ec31547158662 0x1b6633986d88e43 0x26ea398c32709c9 0x42c5c147418ab6)))) (q (q (q (w 0x25dc387848c8ec3 0x105408f84548ecf 0x1e0e15e85f48ee3 0x6ca3c6c41508a9) (w 0x544246878f95e2 0x209615085f08ffb 0x210e2e387530a15 0x1072423c4630a15)) (q (w 0xcac224484d885a 0x224e19585ae8893 0xf8c44487530b99 0x225e1fe84448ea7) (w 0x2b9244dc3fd0885 0x26bc167415582aa 0x1ffc08981b0923f 0x1c52495c1c903ce))) (q (q (w 0x9442947159382 0x112249bc643004b 0x215423b8ab5012a 0x79c3ff8b210676) (w 0x218c42e88510a36 0x1d7a4a3c0250c92 0x14841fe87350c1e 0x2cfc2eb460f86ee)) (q (w 0x183c43286a70c5e 0x270423b836710aa 0xddc4a384a109aa 0x16d442f88610a52) (w 0x214432488630b6e 0x2e1c49b886710ba 0x14a642b8853004a 0x2740a08af31629))))) (q (q (q (q (w 0x16d43cd87ff10c2 0x192443181ef03ce 0x72425084dd0fc2 0x219c294851d0a2e) (w 0x2e1c4298857126e 0x19941674529804a 0x2144399865c8c1f 0x24dc433802510ba)) (q (w 0x79c0a687fe8e67 0x18f41bb85190392 0x173c43084d50f36 0x218c2da8ad507e2) (w 0x24dc43387330c92 0x214c5c38529078a 0x215c012885d10a2 0x14a63258024829b))) (q (q (w 0xcc4399c42d160d 0x25406685a50b36 0x256263885d10a2 0x16d45838ba110a9) (w 0x1e6c04a832508ee 0x146c324886303de 0x190c43384c710a2 0x94429852910b2)) (q (w 0x25432e4735829a 0x190c433873506c2 0x534012852910b2 0x145c2638b0c812b) (w 0x534012864b10b2 0x268c10a4529812a 0x24ac1fb868b092e 0x2743df83c5173e)))) (q (q (q (w 0x131c28c81e70ffe 0x2540a6864310ce 0x218c1f8879b10a6 0x192c42c85290c92) (w 0x131c56a8ba3004a 0x192442c886710c6 0x2144294864b0c86 0x2540a6802510ba)) (q (w 0x2561338638804b 0x53630186010ed1 0x162210ac1490915 0x3dc0fd45298bd2) (w 0x284c2814037806e 0x140e50783c081ef 0x17a650786c708b1 0x18b232ec06b03f9))) (q (q (w 0x15943b446c785d2 0x39c35b47358ac6 0x136c26b83308ebf 0x21761cb859890a3) (w 0x217e21a842d0bdd 0x24ae44d83fd1431 0x125a49bc4331559 0x28924a3c49d01f6)) (q (w 0x10b45c2494b8226 0xcec3f284c09317 0x26a650883be8fcb 0x11e623c832708f9) (w 0x152a23ec29916ad 0xaa4a9c61b12a6 0x116206bc0d706d6 0x3e416c436b806a)))))) (q (q (q (q (q (w 0x52451f49af85ba 0x50427a81ae936b 0x277e55d82d0939b 0xba451f8a5f1545) (w 0x18ec3ad8ae093df 0x126a505c2e10e76 0x1d640df4a1193d2 0xdc22c4a139502)) (q (w 0xc40ff403788a6 0x29442ef4a1781ea 0x1ad413b4a198f0a 0x1ce41188970944b) (w 0xcc4219849a92e3 0x4740b481c69457 0x292e4268458948f 0xb0207ac0f503fd))) (q (q (w 0x5b45414a5181f2 0x291c0e281c30246 0x297e4e48a4914d2 0x2a0c506c11d1419) (w 0x29a452f80b3016a 0xd32535c9c91492 0x116c22a8a6d86b6 0x2a0c552c413153f)) (q (w 0x29a405980b50372 0x29ac4e48a490b7e 0x2ab64968614954f 0x291c541816d130d) (w 0x29a44e48a49154e 0x2b4620885f6959f 0x864570c3070501 0x29ae5538acf14d6)))) (q (q (q (w 0x115421a834908fd 0xacc20885ef08b6 0x2bce53481230582 0x5bc13eca6b04fa) (w 0x291c5678123038e 0x1bdc52489c9154e 0x2a0a091ca691122 0x2924534816d02d2)) (q (w 0x28ae5748a2a94d7 0x71c0b7827d14d5 0x292437b8aa7148e 0x22a4534812514de) (w 0x48e09184eb09da 0x9f613b8a590595 0x2a9e5348ad71391 0xd422d8411043d))) (q (q (w 0x5a453581bb0066 0x272452f8aa702de 0x15ea0ddca691492 0x4740e04a5794ae) (w 0x2a9e0b681c294bf 0x87a567c1250389 0x78c48a4ad7946a 0x2bf609181bb14d2)) (q (w 0x2c0610982111499 0x18ec31c83ab09c9 0xb3c52085de960b 0x2c3629085de9483) (w 0x2902588c28d0f39 0x18f431b82e10bf2 0xc2c36c83409483 0x2c8635a82748db3))))) (q (q (q (q (w 0x2c9e45884ed11c1 0x2ca61b3835d08b1 0x1af411885b50cbd 0x29240b788730246) (w 0x2a043974b2d94d2 0xeec1dc854d0afa 0x104452d83b70a42 0x1af4524820f155e)) (q (w 0x197c36f8af30246 0x2cb42db8a970b6a 0x29a40b788ad10e6 0x26aa1dcca4914d6) (w 0x1b7c23f83bb8b0a 0x115402b8af30692 0x1cbe10f841108b6 0x1ea435a809f04f1))) (q (q (w 0x29a455081e30ede 0x22b409186bd0376 0x2a5c10788e715fa 0x29bc01c803708ba) (w 0xee4524872f043a 0x71c0b6816f14d6 0x17021dcca4914d2 0x1afc1674af38246)) (q (w 0x97431e8a5d05d2 0x91e09182470b06 0x18fc25d82e91699 0x2bf62d0800c8d7f) (w 0x16242c586bf1176 0x117454b8b27048e 0x22dc5378039006e 0x2abc208852b15e6)))) (q (q (q (w 0x13b4436872f043a 0x2c9c57e42479492 0x1c337807a95fb 0xe6406f83e3000f) (w 0x62c0c482cd0a1a 0x1dfc34186651342 0x12ec174862d0f02 0x16242c58afd14ba)) (q (w 0x91c115822d045e 0x72431f88b715e6 0x7409186bd0376 0xdc22e88271106) (w 0x10442958a6f0072 0x21b4397821d155e 0x22ea03dca4909da 0x1afc2bc8a791416))) (q (q (w 0x34c3d1424789da 0xa0c0618073078a 0x9d413d818b0a1a 0x1b144e386811342) (w 0x12ec1748a3f0d86 0x91c2c58a4114ba 0x16d432f82310a42 0x104422e8a5b00f6)) (q (w 0x2a5c1fb84950922 0x87401c8aaf006e 0x18fc397820f005a 0x1af453781bb0392) (w 0x5b453581390246 0x13b43f3816f10da 0x29240e3815b0772 0x29245348a4714d2)))))))) (q (q (q (q (q (q (q (w 0x984136807080f7 0x239c27688b680e3 0x29a4092807a8187 0x1f9c27687ec80f7) (w 0x6ec53482e903be 0x1d6c2fd85e0848f 0x1af411882cb0d82 0x2b221dcc2470246)) (q (w 0xee41508abb0066 0x6ec03d81b90246 0xee654b852114d2 0x116c22a803514d9) (w 0x6dc18182dc892b 0x29a452e83b91522 0x143652d807b0376 0x185a337c63f0e41))) (q (q (w 0x128422e866f0c46 0xdbc01a849d08b2 0x19c2be85791506 0x1d8c3ba850d0456) (w 0x17943ae8a4314ee 0x104c1fb81b70c7e 0x6ec53481b9092a 0x296c54b852100f6)) (q (w 0x25b2286ca4914ba 0xee4548850d0542 0x1ec0db812314b6 0x15b452e8a690376) (w 0x19c5c78a828773 0x104c0db82a105be 0x6ec53481b9092a 0x2a0a286ca4900f6)))) (q (q (q (w 0x2c9c033823f001a 0x10441dc865f0826 0x6ec53481b9092a 0x1e12311ca4900f6) (w 0xd4061845908ba 0x12840718a830b6a 0x290c3b187750e42 0x2a5c31f85fb0bc6)) (q (w 0x297452d841307ee 0x188c16e82e10a1a 0x125420883b90cbe 0x1ec0db8a490372) (w 0x16221dcca690376 0x14361bf849d0756 0x87a311c26b0b65 0xee4337cad70066))) (q (q (w 0x125420884130246 0x1ec0dd8a690372 0x48c33743b99492 0x6e424a84110826) (w 0x292403d81bb14d2 0x160c38b86388d7f 0x2bcc17882dd05b6 0x125435f83b9036e)) (q (w 0x6ec534807b0372 0x92438b89968d83 0xbc416e82db00ce 0xee435f86c10b6a) (w 0x6e40db8123092a 0xee60dd8a6900f6 0x13b43d146bf8b6e 0xd1c51546c18f52))))) (q (q (q (q (w 0x1cbe504845b08aa 0x22b23aec34708b1 0x25b61f1877f87aa 0x162c30583030c71) (w 0x9e449a87490b96 0x2ca41a38557041e 0x2c9c047863f13d2 0x25b409186bd051a)) (q (w 0x1afc06180ab0d82 0x14b424f840b093a 0x1a435783b90b76 0x6e45048a49036e) (w 0x1abe0dd8a6900f6 0x8c417082dd1521 0x1ad44f582771546 0x297439c87550e96))) (q (q (w 0x12842dd865f0d5e 0x6dc047863f093a 0x1a41dc8a490376 0x48c35e828d00ce) (w 0x30c05586c112da 0x1abe534807b0d7e 0x9f411885bb0cbd 0xcc04782471576)) (q (w 0x2a0c05686c1051a 0x2c9c1dc872f0826 0x29240dd81b70372 0x30c03d8a690d5e) (w 0x91e09186bd0d7e 0x8ac16f82a114a9 0x1d2435a8a4304ee 0x155c2ac85c90eaa)))) (q (q (q (w 0x16ec32f852d0b1a 0x18fc52e82471522 0x296c1fb8a09011e 0xa3401a80330822) (w 0x104c54180ad0d82 0x6e459383b90e5e 0x1abc52481bb036e 0x1afc061807b14d2)) (q (w 0x2ed2061c1230d7a 0xcc44f4849d0746 0x282429685571652 0x30c2dd80350066) (w 0x104420584131506 0x2c9c1dc86af0e5e 0x1ec0dc81b71492 0x115203dc1bb14d2))) (q (q (w 0x106c24f40c388fe 0x48408d899c8247 0x106c217849c8373 0x40c09b41bb93c2) (w 0x9f618182da848f 0x284203dc07b1391 0x18f21dcc331081e 0x79c03d441b8b56)) (q (w 0x1abe13780128cbf 0x1ea35ec58d0c51 0x1a6c10b427f84fe 0x1dc52646538ca6) (w 0x14842f046bf80ea 0x27c05487948d83 0x201c04d87a28e97 0x289c01249358e96)))))) (q (q (q (q (q (w 0x272619d83c092db 0x210a4f0c3d50b99 0x28e2421c64d07a2 0x26a42854a0b8152) (w 0x1272515c64d07a2 0x1f9a520c37f098a 0x291e4368807027e 0x21f440b813f0fe9)) (q (w 0x293625d85069493 0x22dc480833b0785 0x29763268b2a94b7 0x1902311c62305b9) (w 0x343674a69951a 0x32535c8f90026 0x344114a6d8526 0xefa537c8770026))) (q (q (w 0x5c5374a798f32 0x1244217841c94df 0x3400986c89507 0x25941df4a8d9022) (w 0x2a461ea83770e72 0x2a3640880171519 0x2a5e31c84390c15 0x2c243064abb8c7a)) (q (w 0xff43554af38be2 0x168454b84cc8d57 0x2ba41c544cd85e6 0x2a4c3054a97893e) (w 0xeac2dc85ae9527 0x265c31d86390492 0x16bc2dc824895fb 0xcac21c863d04c2)))) (q (q (q (w 0x2a4c3044b2795fa 0xf4c1f188b68c13 0x129c25487f89527 0x59c43b80169657) (w 0x2cfe208817c965b 0x2e25a0c25b0611 0x1bdc2f84b458436 0x2d3623887b69693)) (q (w 0x14e25a9c4710f95 0xf8c49d4b5d9652 0x1cac2924b6b83ba 0xddc1de4b6d8cb6) (w 0x2e0e1bb83be96f3 0x136c28d83a90341 0x297e0b38a5e8753 0xb0216ac2d515c1))) (q (q (w 0xda40264ae18432 0x2ac0568a06809b 0x292c5b340ad824a 0x5ac0b78a07006a) (w 0x2e1e0b782dc970b 0x3d607a80b9038d 0xc94195841d0185 0x2e2611e82dc8187)) (q (w 0x2cac3f584bb11b9 0x2a6e54d88b89657 0x1eca5c6c5fb1211 0x18ea5ccc7b50bf6) (w 0x19c16e4b9b8866 0x1b7a5cec16b0386 0x139a5cfc5b50b6e 0xb6a5d0c51915b6))))) (q (q (q (q (w 0x225a50bc1c3142e 0x2e7450b46ff8dfe 0xde41b88a62942f 0x2e8e1d585ae94c7) (w 0x139a077c5f901dd 0x28f25d2c325064e 0x2e943334a3d9656 0x18e45d1863a9657)) (q (w 0x128422e85189747 0xfac1f783309757 0x27044f484e49767 0x2ede21c838d074a) (w 0x14225dcc3c50a39 0x156c2e44bbb87a2 0x110c4f183bc977b 0x18e45db863c93c7))) (q (q (w 0x175c2db8538976f 0x2f060368174977f 0x12325e1cad50a2d 0x59424d4bc586ee) (w 0x19142c68b72978f 0x2f261b3856a96e7 0x202a5e5c2310af1 0x128431e4bcd894e)) (q (w 0x190c32588ea979f 0x14844ae8b7a97a3 0x1d9e0a4876692bb 0x1f023a7c74f10b1) (w 0xd8c2b54bd388d2 0x2f5e23487bc97ab 0x2f6623184690f99 0x2f6e45f84710f91)))) (q (q (q (w 0x294608d8a5115c9 0x17ac5eec0fd0565 0x2f8633089e097bf 0x2f8e193832b07e9) (w 0x22a25edcbd917b5 0x26725f2c7c708ca 0x131c5094be7940e 0x114c1ae8b589427)) (q (w 0x1d163a2848e86bb 0xbdc5464be9877a 0x2fb614d8a8c97d7 0x1d242508a8b0b95) (w 0x2fbe1e889450906 0x2fc656a8bb3053d 0x14b25f9c3d10a15 0xc6437b452d8632))) (q (q (w 0x175613385d48def 0x2a0a4c5c44d1315 0x14ec2d84a8381f6 0x6e609281b88b63) (w 0x1ce2598c4f51661 0x5c40f47398c8a 0x1c863218720903f 0x225a551c6451545)) (q (w 0x49c570489789e2 0x2c562798b1495c3 0x2ec23bcc3170ef1 0x13ec3c34bb189ea) (w 0x164e1b085928f0f 0x13024bfc4f512fd 0x72c05344c189e6 0x2fd603d8024814f))))))) (q (q (q (q (q (q (w 0x2eea421c4ed1085 0x273c5834bbb8c9a 0x1e26519878897ef 0xa3a203c30f080d) (w 0x13cc303428f8016 0x27be32289ee8c0f 0x2d8a5b3c03116cd 0x190c57b4b638c92)) (q (w 0x2c5e2798b1697f3 0x462241c64d0905 0x13e438e411989f6 0x1da629987688e3b) (w 0x53239ac5310e69 0x7cc580414d8a66 0x20de29888369603 0x278a4a5c4f91295))) (q (q (w 0x273c24449e389ee 0x2ade5048ab68913 0x2fba4cfc649133d 0x2405e4bef89da) (w 0x83440f40bb8176 0xb1e32282c6817b 0x2eea40fc4f11135 0x1924023489b89da)) (q (w 0x28ae2768a2a808f 0x120a3fec4f50ff9 0x13cc57f448389da 0x2bfe27d8b4e89db) (w 0x1f92278c4f11255 0x19144b847e589ee 0x25c63268bee9257 0xcec1e9809f0781)))) (q (q (q (w 0xbc430644eb89d6 0x29be43b8a6e969f 0x5d25ddc219043d 0x2c4a5f7c0090016) (w 0x2fee0e38b138012 0x1db425d89a10a0d 0x22ec1e987b497fb 0x1e4c1e987e697ff)) (q (w 0x22ec19d89049803 0x130626088089807 0x7145c980b50da1 0x20340f78794980b) (w 0x30261e883d5180f 0x1ea2605c55b1209 0x12a43d3477f8efe 0xcac21786e6981b))) (q (q (w 0x17f436b46e7864e 0x30461748720981f 0x1b2a609c55b1205 0xa4c5368013002e) (w 0x225c45f4a6d91de 0x18b260ac8e9119e 0x233260bc62b029a 0x15f260cc8cb0bf6)) (q (w 0x5c3684c1b86ee 0x307e2188454983b 0x6ae0d58377046d 0x2bca11bc2bb05b1) (w 0x1cf42be4c21855e 0x169c304869c8e7b 0x132e26586149847 0x2782612c4db1569))))) (q (q (q (q (w 0x1bdc6104c278ab6 0x23e42fd88fc8def 0x26dc2fd8a6a9853 0x30a40068013002e) (w 0x226044826e9857 0x8dc1404c2d8b5a 0x4c00b8200846f 0x2432617c537001a)) (q (w 0x1852618c90f0bf6 0x40c35f4c338ab6 0x1afe0c581890202 0x2d5261ac4110bdd) (w 0x4ec32c4c378822 0x252439c413b827a 0x162261ccaa31293 0x57416b44d189a2))) (q (q (w 0x2a0c31d4c3b85de 0xd6c5584c3d8e2e 0x2ac622a845b1412 0x133261fcbe30a2d) (w 0x3106176823f12e6 0x1062621c469112d 0x224c3054c458922 0x30e2449cba31576)) (q (w 0x99c55d4c4787aa 0xa343ca4c499126 0x190c59c87209897 0x122c077862a989b) (w 0x2514387877501df 0xcec4034c4f92ee 0x16fc2c1824898a3 0x5c3de458384c2)))) (q (q (q (w 0x1f4400687d10026 0x4c00686d498a7 0x26ba62ac8f3002e 0x340fe49af8476) (w 0x30bc5794c57802e 0x4c0068a2c98b3 0x141262dc8b1002e 0x141604f83771352)) (q (w 0x25fc4d4c13f0fd5 0x295c4c14c5d835e 0x1ad44c14a578462 0x8c409f87f298bf) (w 0x1a1c4d882cb059a 0x8c453f4c6198ba 0x21b4254850494ff 0x1f8c43988710f3a))) (q (q (w 0x233a282c07b10f6 0x26a2631c8ad06ee 0xddc39349a982a2 0x319e17882d898cb) (w 0x22e2044c24b0111 0x192c0a24c69813e 0x26e4254883098d7 0x4c00b800d0da6)) (q (w 0x5c00689b898db 0x7643c84c6f8026 0x18c0454c7183b6 0x2542045c1a10336) (w 0x5443ee4c738c96 0x13d44034c758292 0x44c4374c7789e6 0x1ea263cc7c11002)))))) (q (q (q (q (q (w 0x25fa63dc1d103a6 0x6a63ec27712f6 0x23846374c7f8026 0x5c00686ca98df) (w 0x320e4778c818026 0xefa535c01714d5 0x31f2359c2770d66 0x2c843204c858136)) (q (w 0x21b41e985049643 0x1f8c3ce81db09fa 0x141662f864083b7 0x10445748ab10935) (w 0xd641b0891298bf 0x226c054894286c3 0x2c7e27d8b1e990f 0xf0a644c64516f5))) (q (q (w 0xc22645c33b0152 0x8fc4b94c8d83c6 0x324621a860c991f 0x66c0cb808509c5) (w 0x66e3818c14810b 0x19e03380610d5d 0xc22357c58d1795 0xc8c3c44c15852a)) (q (w 0x25ca191c319062e 0xc22649c2ed047a 0xf545bb4c958532 0x247c2464c978c8a) (w 0x326604d81ae923f 0x79c0e14c9b82a2 0x327e1188c84993b 0x1aea650c95f0c29)))) (q (q (q (w 0x285c0e044b38966 0xb161eb82c4942f 0x20921ebc4b7106d 0x12dc25948258bf2) (w 0x17ec3018b6c8967 0x9dc0118216896f 0x12cc313402384ea 0x5760ae899c9947)) (q (w 0x329632a86930045 0x171a653c55b1189 0x55c56c4ca9829a 0x32ae09f87e895b3) (w 0x1062307c60f0c81 0x512656c5f71612 0x5163f484bb07a6 0x32be31685730919))) (q (q (w 0x3ba5d4cba90e71 0x27da077c9eb142a 0x26cc0d94cb185ee 0x19846444cb3859e) (w 0x841a986cc996b 0xe64028842b01b6 0x6b428385090c56 0x1dd40c58189035e)) (q (w 0x255c34089ed1342 0x4fc25d82cd0d8a 0x8632384ef05d2 0x2c52028c265032d) (w 0x2a142e440db95e2 0x285439143998c2a 0x13be25482148857 0x1a0603d8bdb1299))))) (q (q (q (q (w 0x24ea391c4370341 0xbe44fb495787a2 0x2c561bb8a7e950b 0x175a65bc58b1795) (w 0x54c31440d781ae 0x149c2a441539796 0x29a61188a689973 0x178265dc28b0299)) (q (w 0x1ca410385230bfe 0x29405086568a47 0x7941f8851a8143 0x32fe32488c8997b) (w 0x3292660c9c10a31 0xddc5984ca58462 0x331611882ca9987 0x1662663c4a115f1))) (q (q (w 0x4e44ef46a98d52 0x9d4047820f037a 0x1ad433282311306 0x2cd4540857c837b) (w 0x2a44bf42758a42 0x105e158841693bf 0xb3a53ec37714f9 0x2966118898314b2)) (q (w 0x191c2538a451935 0x14c12c80069993 0x18b40868111073a 0x27ac58c818b059e) (w 0x1c6c4b586830cca 0x1e09f82e90e4a 0x14e4fb8a851929 0x9663fb85fb0ff1)))) (q (q (q (w 0x142a1cec3d312d1 0x118c283471b9286 0x6c44bd827a92d3 0x332e600884692f7) (w 0x332c25d8bff108d 0xf443d8484792d2 0xf024b4ca930f46 0x254451c86eb0882)) (q (w 0x4e45994a9392ee 0x129c1e988aa9667 0x6c2665c5070a16 0x4c62b4ccd8152) (w 0x14ec31c4c57841a 0x334609d86d6999f 0xb4c387843f0915 0x1112669caf912ee))) (q (q (w 0x2be41698703090a 0x2804124448592ee 0x23e45354a0185b2 0x1ed425387a694d7) (w 0x2f365e6881a99ab 0x335e3fa814111b1 0x2a40d784a901b5 0x205c66b88d9120e)) (q (w 0x36c4e64cd98fea 0x334e0a88cd281b7 0x336e45581490fcd 0x337645b85b51169) (w 0x337e29a85310c25 0x5da0aec16102b9 0x31fa670c0090016 0x5fa63fc00d002e))))))))) (q (q (q (q (q (q (q (q (w 0x28b2671c0090016 0xd320afc16302be 0xc3458f4ce58012 0x1cd42e64ce78616) (w 0x12341fd848a99d3 0x22d42c688b699d7 0x3400b86d299db 0xcec3f84cef8026)) (q (w 0x33ce269863c99e3 0xf3623083cd12a1 0x1186009800d1839 0x2344417888b1051) (w 0x23d444e8828983b 0x8c45b74cf59082 0x8c439e8b3096df 0x33de272863c8e7b))) (q (q (w 0x2f267cc25b18ad 0x308a67dc2f113f6 0x4fc0d74cfd85f2 0x2332680c1cf19ff) (w 0x4620a2c7a5028a 0x253208cc3770282 0x326c3d74d0388c6 0x1e8a682c87b102a)) (q (w 0x3402683c8071936 0x22d440a87f30152 0x73c62e4d0190f6 0x22ac40587eb0152) (w 0x13ac3d74d0990e2 0x13ac3ce4d0b91fe 0x30cc43e44eb90f2 0xbe46174d0d90f2)))) (q (q (q (w 0x34462fc8d029a1f 0x115a625cc4b102d 0x6bc62544578bce 0x344e35a896b04f2) (w 0x342268ac13f147d 0x260c45a4d17939a 0x8c44834d1990da 0x25fc40d4d1b90fa)) (q (w 0x2f462c4d1d9102 0x348614687b49a3f 0x1ea43bf809f1255 0x2a44004d23915a) (w 0x24ac40b4d2590da 0x21f2693c8011036 0xa343d14b119622 0x345c3f14d29916e))) (q (q (w 0x226a695cc5d1a2f 0x4fc3c94d2d8976 0x34be524828d0f3a 0x2692655ccab10dd) (w 0x23ac471877f0c8a 0x269645688e7117e 0x2f2a698cd0511ad 0xbb464a4d338a42)) (q (w 0x33260ea8cc89a6b 0x1f2c3e089df0f71 0x44c2424d378f8e 0x34418448588ca) (w 0x254269cc0170026 0x73c3db4d3b87c6 0x7643ee41cf83a6 0x118269ec1cf0f72))))) (q (q (q (q (w 0x11c43e3446191ee 0x34241bb8d009a7f 0x28ac285872512d6 0x2a466cccd907a2) (w 0x2f462b82d89a03 0x1e744ef87a69a83 0x15940f986529a87 0x194e14685cd04f2)) (q (w 0x351643e89df11b1 0x34da69cc8d31a71 0x11c46294d4788e2 0xf4c23887909a93) (w 0x352e28385091a7e 0x100e4b586710805 0x32326a6cc490611 0x315c6334d4f8532))) (q (q (w 0x354e4fd8d51817a 0x7743d24d5585e2 0x3400d4d578f92 0x1eac63f4d598026) (w 0x1edc0ee879298ff 0x7646774c7198e2 0xbe46a74d5b98a6 0x357e23887da9abb)) (q (w 0x345e4008d251a2d 0x28e26b0c4710f81 0x291c5754d63926a 0x12ec45d4d658f8e) (w 0x26c0d84d678fce 0x141c2538bfe9ad3 0x44c5054d6b8a16 0x22ec41380069adb)))) (q (q (q (w 0x1c944b589df0fce 0x352c2538d5e800f 0xa6414e8460904f 0x209e4138d6a9adf) (w 0x1e426b4c1131ad1 0x2bae0d78aeb0136 0x35c63d28c991011 0x141a6b9cbf91031)) (q (w 0x1f5a5f2cbe51ace 0x622696c7b71a5a 0x2a44e6412b8256 0x1fe20c4c7f91176) (w 0x35d63ed88cd014e 0x142469f83d11251 0x1ee2284c4fd0a0e 0x1e9a6bbc1d503ba))) (q (q (w 0x9e26bcc8ab013e 0x23643d38d79051a 0x1f1c0ec87e69af7 0x1f2c25387da9afb) (w 0x25a43968cd503ba 0x29aa6bfc4fd17b6 0x7643fa4d8197f2 0x35f42418d838fae)) (q (w 0x30bc6108d809afb 0x7643f74d859096 0xefa0eccd5b18a6 0x356e24688ab1af2) (w 0x1e8c45b8b6b1165 0x33b43164d878f8e 0x30643154ced9176 0x88410b4d89919a)))))) (q (q (q (q (q (w 0x67421d81089b17 0x29141af419d832e 0x42c643443b894e 0xa6414d8968948b) (w 0x36366b68a8c990f 0x1f726c7cd6d0f29 0x7a46b14d6d9ada 0x44c64382f70612)) (q (w 0x10f44038be518b6 0x109617b842497cb 0x35b46c68d8f190e 0x12ec2858be507a6) (w 0xbdc5354be5929e 0xb4c4ea8b3c9ac7 0x35b60898b3d937e 0x36363f9842518a9))) (q (q (w 0x2a326c7c4a11ad9 0x35dc0e9879508fa 0x2f965f281c91a7a 0x120c4034d9195f2) (w 0x2fac3ca8919102e 0x72469e8d7703a6 0x35b25f2cbe51b22 0x35b60e98cc703a6)) (q (w 0x34e25f2cbe51036 0x10ec4554d9185ee 0x25a438d443b90da 0x291c1694d93926a) (w 0x11946b64d959416 0x35b619d894a88cb 0x44c2328a0b1155 0x3082242c1d3090a)))) (q (q (q (w 0xbb46474d97973e 0x27ec67e8d409b33 0x25042844d4185e2 0x125c09c84a1035a) (w 0x366e2aa845a9283 0x291a4a0c941093d 0x36760d881ad0152 0x367e193843516b1)) (q (w 0x16143068439092d 0x125a6d0caf30be6 0x11fc02c885f0b0a 0x115454f8bef0692) (w 0x368415e8c5f08b6 0x104451983230b76 0x183421a891280b3 0x104457985f30a9e))) (q (q (w 0x153c42f847e9b43 0xaf422d8455068e 0x367e6cf860c9b47 0x1834195843917ed) (w 0x2be43128a688873 0x21bc5ed88c7129a 0x30d26d2c4fd119a 0x36946d3c4111b3e)) (q (w 0x16d436f8af30542 0x25426d2c3230b6e 0x23245ed8da987a2 0x1626d5c4fd1152) (w 0x26ac23f405989fa 0x1154503834700da 0xaf402b8c5f08b6 0x17bc2f986df0562))))) (q (q (q (q (w 0x104451980590872 0x74c27e8da51b56 0xa3449549ab890a 0x23226d5c09b07c6) (w 0x226c4638dad8b6a 0x248c50a8719178a 0x54425389df0d0e 0x22f4466886f1152)) (q (w 0x345c1af8d089137 0x1c9a6d7c72512d6 0x34e44258a6f094e 0x28f46d785088e4f) (w 0x9bc18381a09b5f 0x36ba6d8c2f700fe 0x4e42434daf89fa 0x12841838c87032e))) (q (q (w 0xbdc03f8db104de 0x2b24100810b1b5e 0xa346a2448784e2 0x1ad44b582791a86) (w 0x25a46c3850b0e4a 0x1b746844c87926a 0x1c644b587071a56 0x28f46d785090e4a)) (q (w 0x7a404246dd89fa 0xe422c845d190e 0x338c09382c1041e 0x161c2bf82f7090e) (w 0x16d427e8af318b2 0x255c47740858212 0x121e05e8c5b08c2 0x1c64285882716a5)))) (q (q (q (w 0x24d44b481af1246 0x67c0d0813903d2 0x138c1d5838299c7 0x13f403f824119c6) (w 0xe242c4424185ee 0x97e12f808704da 0x361c38c847f0bd1 0x1424192893512d2)) (q (w 0x65c25084e303d2 0x9040bf825f19c6 0x17b415e848705ee 0x103408486dd010a) (w 0x16d427e83f7082a 0x26ac242889b0b76 0x25546c3408583a6 0x34220bfc93512d2))) (q (q (w 0x1c944b58d17000e 0x28f436e8509061e 0x30414c80d30106 0x11fc19583f302fe) (w 0xccc1a4802f08ba 0x2a7c24a845b08aa 0x17bc2f98c2f057a 0x16ec19180851b3e)) (q (w 0x26ac44d84fd0b6a 0x1c9a003c1d3090a 0x34e462d8c5506ee 0x212c25384ec8107) (w 0x21669c8c5b18aa 0x35ac5ff8ccb0f4d 0x6bc49187190a16 0x7fc1c380710272))))))) (q (q (q (q (q (q (w 0x24cc01d83250bae 0x1174026844b08fe 0x2d4c665403b89fa 0x352c4138cd511ba) (w 0xc94271819e809b 0x3060ff834d00fe 0xcc42d4808704dd 0x30400483490496)) (q (w 0x1c944b581af0272 0x2ec01d8459009a 0xbdc18481e9126a 0xa6c10584fd04e2) (w 0x23c4b58d2a8077 0xda428380d30e4a 0x1c6459740bb88ba 0x30627e8a3d1246))) (q (q (w 0x345c68481511511 0x13f451e80c11a8e 0x11c4544417f83a6 0x28120cbc4a702a2) (w 0x6c46c9808f0532 0x1c94025896b1a8e 0x12842718509064a 0x49c104807f19c6)) (q (w 0x154417b82c10216 0xc8c27e8af318b2 0x29ba120c1090b6e 0x74c69c884b032e) (w 0x92e68e88dc832f 0x14617b830700a1 0xccc13b83c11a51 0x15ac13785570456)))) (q (q (q (w 0x338c27183250756 0x25a449a82f709fa 0x1c6450787250d6a 0x2ca42ab425f809a) (w 0x1fc1988779061f 0x142043c20b010e 0x24d412f81af0272 0x1284284872512d6)) (q (w 0xaa028c2f719c6 0xc94028829903d2 0x21c67184e3074a 0xaec15e819705ee) (w 0x16dc08482410bda 0x103420a832309fa 0x121444d83f702fe 0xea028c9ab03a6))) (q (q (w 0xaf4042810916ba 0x170436f8af30576 0x1054206817f00a2 0x226c003832307ee) (w 0x9c44d581d3090a 0x183421a84528077 0x368c57985f30a9e 0x74c242889b09fa)) (q (w 0x2d62028c03b1356 0x1b7c3c4832710be 0x1c191803b00a2 0x74c24289ab1136) (w 0x24d44a1804c800f 0x22ec69f843a8077 0x6c421280c080a3 0x14404182990152))))) (q (q (q (q (w 0x17d201dc1d30076 0x1b7c5794051886a 0xbdc03f819e8107 0x2160f4847c80ff) (w 0x12c017836908b1 0x1e9c0a8879c805f 0x21e0d881ad0136 0x3061578d9918b1)) (q (w 0x22a44648bdb17e5 0x80449181270e32 0xb6c09c80f3035a 0x2bcc61782ed1926) (w 0xabc27e810b1b2e 0x65e2a886de82ff 0x5fc0cfcadf1842 0x49c100417f8182))) (q (q (w 0x5fc0034241823e 0x2b12003c48503a6 0x22a212fcae90702 0x11c46c943699416) (w 0x3604425438383a6 0xe144c080d287e7 0xf144e7820900fa 0x1424285803d0942)) (q (w 0x248c33c8719026a 0xa640428d9d0d12 0x36ba212c1d307e6 0x11c41f98425010a) (w 0x49c2da81d30706 0x12140e98369023e 0x28e21c1c10b000e 0x10d63d284258136)))) (q (q (q (w 0x273c104816300fd 0x3fc5ff84bb1802 0x11c409983f30a16 0x19e438c8d4b0942) (w 0x49c0d886891246 0xda401d8935023e 0xe0c085848503a6 0x2146ca403b800e)) (q (w 0x42c0e9847107e6 0x126201dc0070076 0xf4c3d940ff86de 0x341c45541639172) (w 0x2fe4465436990da 0x10ee4668bdb0707 0x2c07e85b7153d 0xfca225c21f0582))) (q (q (w 0x2fe40b1447d88e2 0x34c4a7850b17fe 0x10b449985d704da 0x2abc14d845908ba) (w 0x11f401680390066 0x112c2db8a3516ba 0xec27e82710876 0xb60e98485000e)) (q (w 0xee4878bf91219 0x141c28583d11acd 0x13b64b4895082c7 0x28aa0b1c1630075) (w 0x2fe445d456b8152 0x3f439745e99172 0x13b236ec21f0582 0x1c9e0e9802d08e2)))))) (q (q (q (q (q (w 0x87c16080f90db9 0x253c23881628dbb 0x1c0e9847d010a 0x302a016c727005a) (w 0x253430d82590976 0x242a393c9bf125a 0xea397c8810462 0x2f9a393c5070e4e)) (q (w 0x2b5a3bcc21f043a 0x209e3b9821f0072 0x250e22a889b88b2 0x2a6c4a6495588ba) (w 0x26060e9810b1416 0x2a449a80851acd 0x98416e8139035e 0x25dc1e289ed0bae))) (q (q (w 0xa6c1768c7315f2 0x260421d847d16ba 0x16dc24281d309fa 0x1c6a4c0c007005a) (w 0x232445480a907a2 0xb6c59981628e37 0xaf423e82ed010a 0x26040e9810b1b26)) (q (w 0x155a4d5c007005a 0xd2c1cd8a059792 0xab415d823d17ce 0x4e4515c2db05ba) (w 0x25ac557c1af1513 0x24d44b4850b0e4a 0xbb427e843b0a5a 0x17a40548aae958b)))) (q (q (q (w 0x2140b1872512d6 0x10ec23e82ed158a 0x13f42dd852d1356 0x74c2428007005a) (w 0x30c2d6402d9302 0x1ec45cc87848187 0x214393416392b2 0x10ee4bb89a108fa)) (q (w 0x10ec0b188890075 0x25dc4a289a10ec6 0x74c4c0802d12a2 0xf4401d4007800e) (w 0x11c4003402d8bd2 0xaf45a185f0800f 0x26345db4163973e 0x10ee2d3829b0bae))) (q (q (w 0x1a0423ec5f90d39 0x2b222d6ca8513ee 0x10ea393c0bd001a 0x2d74504872705f2) (w 0xbec272443b8b6e 0x14ec4e88c350c72 0x15421d853d065a 0x13f413881630b5a)) (q (w 0x12446704163973e 0x81408345ad8322 0x1bc43358675008a 0x10a40c080dd07ce) (w 0x29409a813306aa 0x282c1698a390136 0x19ec1ca85c30216 0x2744393404592ee))))) (q (q (q (q (w 0x15644dd40a599fa 0x128402280a481bb 0x9c42db8af912a2 0x74c242800702c6) (w 0xddc2b5404588e2 0x15a41b080d2814b 0x1f403680690772 0x97c22985f30532)) (q (w 0x153c1208c2f1282 0x2b4420883190a6e 0x32dc45a407d8216 0x25d41e8863d10da) (w 0x1c64283850b0942 0x367434389231502 0x364c28f8c2f010a 0x34940a888aa820f))) (q (q (w 0x58e0d881ad0152 0x114430e85590945 0x18ec2fb85f9089a 0x1a2449685bb020e) (w 0x248c38c85070942 0x31b2083c10b02c6 0x41c0c0c2fb05f2 0x1c6428384a113a2)) (q (w 0x364c03e81631246 0x13f408582bd0e36 0x9ec6c5827680fb 0x1c9432b86b50d3e) (w 0xf442b5850b06f6 0x43408882310152 0x1c6c43788c71152 0x74c41588871192)))) (q (q (q (w 0x153c02a847e820f 0x81622a845b06b6 0x1fc39281391a25 0x25a40f889350a16) (w 0x12a43f3407f89fa 0x2ec0478cd91156 0x9b403f808501a6 0xbe44e1863d060e)) (q (w 0x34c45c1836880ff 0x1ad44b58a0f1af6 0x1c9438c8969126a 0x12842728507010a) (w 0x14f4192801300fe 0xbc2f8847f1266 0x8742a881fb1326 0x28242dd82c1041e))) (q (q (w 0x105420681090822 0x3402017c4fd040a 0x1fe5d18c5b05f6 0xeac1988347061d) (w 0x82c17c863b0c72 0xaec2f68bdf00fe 0x8142068411005e 0x16ec03e81071412)) (q (w 0x12140e984fd0a7e 0x2e8a017c007008a 0x16144a0407d812a 0x18f203fc41115a2) (w 0x18f204acd0f0afe 0xdb4198859f0302 0x2c2418b844d08a2 0xf144e880950bee)))))))) (q (q (q (q (q (q (q (w 0x141c285803d0942 0x248c33c8719026a 0x1c6c03f81630d12 0x74c27e82710b82) (w 0x121415e85670216 0xf60178007008a 0x116a03fc2f90e25 0x22a202dc45500b6)) (q (w 0x2ee46288c912ae 0xd6c5f789e905f9 0x115422d8c5f0e4e 0x28242088a33153e) (w 0x16840428cf681a7 0xc94194872705f2 0xe4643803708fe 0xb04564820f0012))) (q (q (w 0x17040698a0909fa 0x2f7c03f403784e2 0xf42068037090e 0x2ec00382710b82) (w 0x74c2428045005e 0xd6c2d084a4806f 0x28cc22a845b0e4e 0x9c42e080bb006e)) (q (w 0x11424281d309fa 0xbe01e802f000e 0x21e443e8b6b0f39 0xbe238802e806f) (w 0x114422680dd0945 0x2ee2278a04807b 0x2842069ca0b116d 0x15ac4588a2d00da)))) (q (q (q (w 0x2ec229834701a6 0xf44a0836f062a 0x42c38d85bb0a5a 0x25e40b1403d83a6) (w 0x49c08f82bf007a 0x1c24281d30e36 0xf6085802f008a 0x34e423080a518a9)) (q (w 0x331c31d40a598b6 0xca400982f901bb 0x1de4305899308fe 0x13f4209840b043e) (w 0x155419786dc82c7 0x13f40b1845b00b6 0x264c37d80dc82c7 0x37617c8bdd0582))) (q (q (w 0x115402d86fb1735 0x58c05282f901ba 0x12140e984fd020e 0x16ec29f802f008a) (w 0x2fda01ec03d000e 0x18f430585ab0862 0x11c401e40a58c76 0x1684304807e807b)) (q (w 0x36a423040dd85f2 0x3742e0410798b6 0x74c2388271020e 0xf40178045000e) (w 0x1bec60f860a805f 0x7ec328805a807b 0x2b7c4548885043a 0x6b40d7810b0152))))) (q (q (q (q (w 0x1284283872512d6 0x16ec2c18b2716ca 0x1ac09c84fd04e2 0xbc44b982af05b6) (w 0x17046cc8c5682c7 0x606178897313f6 0x9c40c0847102c5 0x16b40fe416383a6)) (q (w 0x58a0d6cb650612 0x1c0178045090a 0x23246d488a882c7 0xf4558863a84bf) (w 0xaf461e825f04db 0x16ac13082d9151e 0xbc44fd88931576 0x30f422a425f8b76))) (q (q (w 0x98416c8a8f057a 0x11744498abb17b6 0xbc427e85bb04be 0x17042668d5084bf) (w 0x97c17889fb04e2 0xbc022848503a6 0x2f32003c163000e 0x1c4a7850717ca)) (q (w 0x1d446d2880a805f 0x35cc003802f1036 0x205a017c0071036 0x1c403802f1b52) (w 0x1c0428a8c805f 0xbc69e8d770f2a 0x2612017c471000e 0x1161388c4b126a)))) (q (q (q (w 0x201c1e8847118e5 0x58e00385b7102e 0x34f46bb80850f29 0x1c546816303a7) (w 0x169c663863c82c7 0x1d0440b425f85f2 0x2a34238825f061f 0x204c0178a8d03a6)) (q (w 0x31ca017c00702c6 0x365c40b880707a2 0xbc40d8bf91032 0x2a340e9800708e2) (w 0x1b7c6104163800e 0x24f212fcc8f03a7 0x96c2fc83090392 0xbc4649897315fa))) (q (q (w 0x205c40383d11882 0x7244a843158b6e 0xf4418a8c490612 0xbc42db8807102e) (w 0x3ec0d643159882 0x2bbc16d825b04c2 0xbc41578c9312e6 0x6b46a0830e835b)) (q (w 0x310418a88130dbe 0xbc0b18a8d08e2 0x2962003c007100a 0x1fd43d882e90136) (w 0x243c43e89071492 0x58e133829e805f 0x1dd454082a102a5 0x54e4a28b3514d2)))))) (q (q (q (q (q (w 0x172a187ccab1ae1 0xa94291431599d2 0x9e013865286ab 0x1f5c3ea8dab0f21) (w 0x27821adc7c10fb6 0x29921dcc28d12ce 0x16d43eb43e78ab6 0x1f4c4a2874907ce)) (q (w 0x28d2214c0070f22 0x26c67f444f8072 0x241c61886c0890b 0x16345c64487921a) (w 0x12962fd86bc8947 0x2404482890311fe 0xdd407584068a0f 0x28545b7878b0916))) (q (q (w 0x11ac23786871362 0x33240a88c9b19a6 0x2a4c6d24407894e 0x101c3e587c707a6) (w 0xc243c881c90136 0x16d414d80850faa 0x1f043ed87b90f9e 0x17640038c5305ee)) (q (w 0x16ec042835a880f 0x1c2038c530f72 0x9e400f804286b7 0x81c108828b0452) (w 0x19cc35d86030cd2 0x11bc1f382c50c2a 0x1d243b186b508d6 0x251432089bf1376)))) (q (q (q (w 0x1f5c1ad87d30ab6 0x1f0c3dd87cf080e 0x1c3ed8c53049a 0x9ec107844a803f) (w 0x28e411886b50216 0x10a43ea86410d02 0x1e440e4809b0b6e 0x13f414d80850612)) (q (w 0x314c17b87c10f72 0x1f6c00f87d90bf6 0x52c0134043800e 0x28e40d78279029e) (w 0x75404d828d07c6 0x1da2013c97713da 0x313431484b306aa 0x1d644a287750bf6))) (q (q (w 0x1da4651414b966a 0x16340a5414f840e 0x15940a782e51312 0x1d8c3ba86150ab6) (w 0x2fe44a2846b08de 0x1f642fd80430fae 0x1f0c3dd87cf003e 0x1f043ed8c53049a)) (q (w 0x8c4307401f800e 0x1643e5404385d2 0x1f6457c8c4f17b6 0xa8402187d5189a) (w 0x12ec1748021027e 0x1f6c00f81cf0f6e 0x1eec3e187b90f82 0x7e00384fd0f9e))))) (q (q (q (q (w 0x314c69b85a719e5 0x9dc14183090392 0x25dc32089ed0d6a 0x1f543e382310152) (w 0x1f043dc82fb0b6a 0x9a00fc01f000e 0x19043a486b507ce 0x314c0428791128a)) (q (w 0x1ee43e0801f0fae 0x1f1a00fc0070f86 0x9e0d780218152 0x1edc09f897713da) (w 0x1c3dc87c1039e 0x4fc346401f803e 0x16614687528087 0x52e58c835f0fd5))) (q (q (w 0x2be20a7c58d1675 0x7c27e817f17b2 0x365c5ec84ec8453 0xf020bfc4fd02fe) (w 0x116419987c707a6 0x28e422e86eb0216 0x17ec5fc868112ee 0x1e4404d817f0fb2)) (q (w 0x1c3ed801f09fa 0x53c2db87d682ff 0x12ec11487d90bf6 0x1f540bf80850f6e) (w 0x1c62987db0b76 0x308406086de82ff 0x177c29087d48453 0x115409c83f703d6)))) (q (q (q (w 0x27b451c810b035e 0x8459a875912ee 0x17ec5fc868108ba 0x5fc3e982290fb2) (w 0x314c3ed801f09fa 0x2146294021800e 0x840ea81cf0f22 0x5144544021800e)) (q (w 0x5164a28719108e 0x33ba0bfc99504ed 0xa340bf41cf8fde 0x8ac3eb8139058b) (w 0x25cc0d68b9f05b6 0x26c3e282f1055e 0xa341f18afa86ab 0x350455d87d70b16))) (q (q (w 0x314c17881d506aa 0x7560038021003e 0x12843e38a4515bd 0x1b7c3eb8b650aa2) (w 0x25cc0d68b9f04c2 0x9a1aac7c505e2 0x25dc54789ed0272 0x34f41aa8abb04c2)) (q (w 0x31040ea8791010a 0x1c01082f118a6 0x1e00387b9003e 0x25445ff84bb1801) (w 0x12ec5a6401f95f2 0x31c400f8d4b1abe 0x1fd200fc9450e32 0x2542010c79307c6))))))) (q (q (q (q (w 0x21b2013c9691afe 0x243a0eac86f09d6 0x243a1aac7b51a76 0x8202cc7b500b2) (w 0xd6e57c89510976 0x1664878c0b00b1 0x2a9a1aac35b06a9 0x4845c844078156)) (q (w 0x1b4c25d8c4c8853 0x1b4c17486cf136e 0x2b3a225c823136e 0x35f457c44a7815a) (w 0x80415e8af289d7 0x56c3a888308a6f 0x11c40ee85370382 0x5543de801b136e))) (q (q (w 0x316229bc00703be 0xaf4030819d05ee 0x5540ab81c10386 0x342c45a455583be) (w 0xb4402682311aae 0x268c332871903aa 0x16dc5bd8641128a 0x7040ad81390b6a)) (q (w 0x71401982c10542 0x155429b812103be 0x13f45ed8027000e 0x14dc09081c102b6) (w 0x13600381df0aaa 0x3417b868f0611 0x424192832909c6 0x11645b3840d08fe)))) (q (q (q (w 0x56c0aa84fd009a 0x4840e280350382 0x1c2aa853703be 0xde01b87c0809b) (w 0x20e2da85b70105 0x162194cc7106a9 0x154c028405986b6 0x512028c45b00b6)) (q (w 0x29f43f3414598e2 0x369a1adc7eb0fe6 0x2bca29bc5b50dbe 0x1622a8c2c10aa2) (w 0x16663884fd17b6 0x217a2aac5ed0aad 0x104461b805b0776 0x1fd449d87f08777))) (w 0x5698f6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,711639116379045935),(6,15302230151),(9,15302230155),(11,15302230163),(13,657604719695413264),(15,9297861653864911741022),(16,8855139796093801996316),(17,91284746525813397331984424),(18,11677712430),(19,5111761497233430953416218209140824),(21,7674746351356409421964),(22,76171255940770556621291601),(23,343044507442723927354699666677722037739551),(27,72544035516900358914555962),(29,9298249016208349970520),(30,134706416509078),(32,381132868086438622483239765877504878977034),(33,38689094481283963267817486),(34,747788326140447007122649374750),(35,14020088509202183315548),(38,5111768915200157179956431317352495),(40,4929197529693358512442789739159702),(41,1139528364207513686),(42,1139544311555875029),(43,127008023134343),(44,41875550215046827756028718572559384623),(45,1008924528259776662),(47,126033247002113479417102347),(51,8707890126871854178443),(56,8744666513181148037259),(61,1835103),(62,9335151511563211866289),(63,139104597401773),(64,118761685434439),(65,138554774528178),(66,11611119761),(67,5801308944721869864786460504481814),(68,321265438430319699119964784956359499186314),(69,544755279439118145865691332752),(74,139103993356508),(76,100949106390483070995275783),(80,122406174417886809864421391),(82,76473487368720244505280685),(83,10551947485558790660121),(86,968361340858146959),(93,72544072590572631522328727),(94,15302287532),(96,138554774479035),(97,41875590804631790046592369037621248146),(102,1139543762471190745),(105,594249908615704236801753604118),(107,72846488431829688939323532),(109,264946977058585738679398146062),(110,139104463184045),(113,1058466873409495179),(114,1630361895557636173),(116,6937420966373282454330931436748870),(118,126033542186047456325828627),(119,69290938346567771454956415572857290778),(120,66498742345056558871912588),(122,480374841093338395980164317318),(123,2596388618048186536252679733690382),(127,990912328638873675),(131,72541895433353191494451232),(139,67962582286409492337299852447543697422),(140,279806791001833856837592784913),(145,73148092724476231900414098),(149,5760432135305116150217077826986007),(157,123615100178952994481725446),(162,76170222544825900992307294),(163,87971601793039),(165,708167594684214036332414230550),(166,309520375071023889232731373602),(167,38690238436166247341867100),(169,4928942484120329811983480413184047),(170,87971601817747),(174,7896048723000072126550),(175,986374640459890766),(177,1080994214576504976),(188,981886983952629915),(189,14362591327),(191,232747236229669978938445873166),(192,9335147007963316052142),(196,708177870553815886262413033503),(203,15705333927),(204,13097485548602093813766),(205,1062225701984066208323351543830),(206,6936696433977169428620),(207,1135040712465146006),(210,1139543761397358797),(213,17780331215455261638169468966365478926),(214,76473524226165299106652318),(220,87421308977238),(221,599229175598864247485581377675),(222,1072104436920664117441204715567),(223,7505387898412236316570225952514146),(231,11544002588),(233,1135040712465498299),(234,827013467373306077059886825519),(236,94568469766177),(237,4746623645332425949806445384384559),(245,129205167038618),(253,873790146729820294),(254,873792345753075846),(255,873796743799586950),(256,124804368777350),(258,76473524248699791797272726),(259,14905419600110310195234),(260,873793445264703622),(262,1597612),(266,104575551798932480008347677),(267,1324114368224616454),(271,1089973375546343570),(273,3813582614325309221811945441273082303073534018),(276,138554774438075),(283,6936818041613878378638),(284,10994736881380184383498),(288,124808999395466),(291,84628054238689389493559304),(292,1053937981860438154),(293,708177872841491411418101317646),(295,1040450275608510665),(300,1135040157474267164),(303,9298253514315520237741),(310,626470808303172791157879439510),(314,38689869460746878073782314),(318,102816283893914),(319,1302623),(327,1089998115900219527),(331,1135004421198839854),(340,1378133375302656018),(341,1378164161628233746),(345,133053390676114),(348,15385107008019447037972),(354,2292145032146452460504037086863374),(355,13577366650333038239821),(361,4722789838828884672534),(362,56523886789583506997731470),(378,12064467880474358923270),(382,1139539913106366621),(391,389318588379360271186745657411275487182879),(394,61147084264054562642551900660795047970),(397,12323321336185217474634),(398,14794739153262386675778),(401,16913424579),(404,623994321105041276018616942680),(416,12027664488512367419398),(417,12027736546106405347334),(418,127008090284167),(422,126457260597382),(426,5111761478492498133144509994434592),(427,134156727763131),(429,896339318646545811890508259356),(430,8597218685024632193218),(431,10551947470165694996502),(432,1094495120404390089),(436,5801308944722386598826347350843424),(437,972895727079514247),(446,12175256455500821782538),(449,8929187970721465958486),(451,128657491853515),(452,119860459298954),(453,128656552321162),(454,9335079443521531822237),(456,139104529899674),(460,931042140052909761011521486896),(461,1040450275608019079),(462,1020101281576472751698908282897),(468,8301958174457740894356),(475,2332742054721694262400277683683342),(476,38689795660254835544285201),(477,73450914520230093336526983),(483,972895730502123655),(486,38689205319404632274444320),(491,20771317342192661914903227531021090850),(499,111225898279992142969823249),(505,1135040158547820632),(509,2332724719933924086383570313297926),(512,1026942225639678146),(513,71946372038738822158159953003133673486),(514,12470404365078758055954),(515,986376289995858059),(516,12470512453668838203410),(523,133605831172243),(524,981902380739747986),(525,1139531665762648237),(526,1089990970819895442),(530,38689094427240767739314193),(531,68916704772860842610278535),(532,87971601719431),(533,15385534868678362488858),(538,4340792220601866263133282334138390),(540,1135041811977035986),(541,9335137994165984805014),(548,1139543762806735053),(549,5111766439320041724720433395933278),(551,126457193283751),(555,74055672591451736891768982),(560,16107536496),(562,66193411427284663700545561),(572,15034163414),(574,1139543209493766261),(576,72846193360509896198996128),(577,508960090381549647),(578,708130114404925948502384812049),(579,916151800327122249299727802418),(580,73148646153823890047664332),(586,1035946125889290383),(593,8929278042715557077101),(594,114852675792885824166387772),(595,968361891486384273),(598,16617195862012337906097615703833329682),(601,122408351372412926619615298),(603,309520374665155002056405483554),(604,123708548317277),(608,6937113970542498517583217667203102),(613,4722888962556075769936),(614,1139543762403811501),(616,1090000867967975594),(623,8929206035155875692742),(629,72541305137542832788832344),(630,72540862415685063759560736),(631,104575662488404121520398365),(632,34760011924706101771681818),(640,72846193360509895997669536),(641,15237433987234829746190),(642,38689574254270711222099982),(643,7707939644316302170567715534454844),(644,106394327139756832885276704),(646,8670987648569556943002),(657,67133518563449852033142546417290903586),(658,194621209362531),(659,194621209395299),(660,74055672631994578025996458),(661,16242229475),(662,16242262243),(667,76171292838835429580660930),(668,15638249672),(680,1135040712263745686),(682,73450803871286449283686566),(686,846824740312332085432238661702),(691,16108036326),(692,594280737847431424972775751708),(695,4650209049288385189583074884517069763633700946),(696,4722888963654916227154),(704,1612350795918622790),(713,1089990971021205705),(714,38689094607384752834158606),(715,13577744987887720341608),(716,13429788193594314162220),(718,130307229155533),(727,1080994218401956012),(728,1135037413930541228),(729,1135039063399170220),(746,130307833077937),(749,123709823778975),(756,1135040153313280078),(771,38689869442725882091987023),(773,16443654356),(774,16913440980),(775,4722789854223926640666),(784,130306826453197),(785,76171182140342293014855834),(793,16443482301),(800,28992077918),(807,14351864145614343323654),(808,1053958323832209555),(809,33617905245379094520743948203652387379519288328198),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,873792346357121158),(815,10805829727),(816,3481969),(817,1053937981860438159),(818,3547451),(819,123709823721632),(822,14499591230488700059682),(823,73148498426724169733521551),(824,3547409),(825,14499591248083033849922),(828,3449113),(830,3547417),(831,3416349),(832,123159664656500),(833,3547421),(834,10589007621190972997680),(838,4722789838828884672526),(839,66497856851808571939332244),(840,3187043),(841,3186983),(842,3219755),(843,1040450275608248470),(844,133603280773274),(846,1139544862318100653),(848,10884029409635961733186),(849,3318087),(850,3318099),(851,9003105606939157643476),(852,2515296122368525333366585419956258),(853,2596457949340327102683570799861789),(855,109412398870107956040917039),(856,20335034462),(857,232756908816962640674497576974),(858,3547439),(859,34458075442046894512341010),(861,14942313105852063088706),(863,25942769225118331704186684376394212782683042488326),(864,13651113095330943262770),(867,114852675792881974466011165),(868,711649014735487006),(869,1035908187906162790),(870,2028448957264014187361744988487686),(871,1089951383434608754),(872,1080944184179867760),(874,1053922586415644778),(875,15052993570294320398402),(876,247614002861602096447494873094),(877,125903880405126),(878,599232802892908502025948676246),(879,15705358563),(881,38689094571355955815202833),(883,8855450584058294853776),(884,1103514963975757970),(885,3514703),(889,7505026408434788963455075110256755),(891,138554774085807),(893,16443654361),(895,21269980649851854681295169527417667606),(897,3514711),(899,3383643),(900,24181431293125797785845777),(903,3514715),(906,626470808561485763231843156162),(907,16443400371),(910,3210102781039014453262),(912,1711436585595797564),(913,66498926925102680015872140),(915,1035953270299132054),(918,4722803383716721393744),(919,9298212957725321977899),(920,8265136760399987286172),(921,70730278001255868624634050),(922,309519165997612314212440637474),(923,3383659),(924,13577366650333239574576),(926,264948790484262715057731133471),(928,576522881623375960),(930,856719797112265680298453819418),(931,26296350451642499535708185),(933,711647911263723535),(935,1008923975952834606),(936,563003285842886688),(937,2596428235151942711924780267995153),(939,13688060632172052840508),(940,3416435),(941,3449203),(942,1040450275608436886),(943,34458075442046894512341019),(944,12618523288958145331287),(947,38689094629935189449990173),(948,2535581007851665260734022372622370),(952,133605160050835),(953,126457998590099),(955,4722929496601989464124),(956,73148535320199122744590422),(959,1008885488952279121),(961,1099011914909499543),(962,1693417239149863000),(963,10551893412126692425745),(964,1135040711928479954),(966,1094493471136465043),(967,12802463742563576889358),(972,2842959),(976,11585118278274758623261),(990,80273610948632),(1007,231455788433496),(1010,284757342233196325944452268046),(1022,27808651491856696255627278),(1039,12618090910408166268998),(1042,133605830336563),(1043,73148498539327906729279638),(1044,2028448957264014187371642338213922),(1046,139098959618097),(1048,981864992377716826),(1050,1008894285783498798),(1051,259998541189180248672323338274),(1053,123709018079325),(1055,11812470845),(1057,34156139369260888915304480),(1061,16912842876),(1062,1089990971155439762),(1064,8412728729037172129949),(1070,13429788193594314203180),(1071,133605831155925),(1092,106389641527148872540094481),(1097,9335142504363957125292),(1099,12618090910408166268950),(1101,599232500218713724002093088918),(1121,123705729695894),(1161,1094495120471548102),(1162,8264925050529462878257),(1163,13429788191944845393964),(1164,132503768924305),(1165,196819561537603),(1166,196819561537571),(1167,232760536037143348928926007322),(1168,3383655),(1169,3383583),(1170,1035951067181686880),(1171,126458870415449),(1172,131956428636249),(1173,309519165923712734181814820878),(1174,3449209),(1175,3088753),(1176,13909421554458692288560),(1178,86871082655759),(1179,68917073748282960992862402),(1180,10737918001),(1182,38689906309194081014251552),(1183,1657386792527454249),(1185,73148498561854700959154326),(1186,27717009502),(1187,120960977551507),(1188,14056981996249687916592),(1189,26599578080260235488075790),(1190,70376529576024),(1192,4722803383716452892704),(1193,4722834913861646729254),(1194,73148498557335157607678041),(1196,8855473062466563088465),(1197,3481959),(1198,38689869460746878073749542),(1199,25301090398),(1200,1094495670428688586),(1201,8412728728488221696160),(1202,3023183),(1203,24764219486),(1204,131951059804241),(1205,3547423),(1206,11678236718),(1207,103366643630123),(1208,76471494575357100204613680),(1209,133603280773290),(1210,8855419025868775497821),(1211,28723642462),(1212,19261292638),(1213,232746933813729620145547165710),(1214,11946606631),(1215,10551947470165694996494),(1217,11142315338119512449038),(1218,747772005199160331514836926478),(1219,118208171557006),(1220,1711436585125765173),(1221,119861331779735),(1222,118211527385238),(1223,4722875449008146022448),(1224,4612194984016065790000),(1225,1040450275608158358),(1227,139104596893867),(1228,123705729663118),(1229,68917073743779359821660314),(1230,963850593868234838),(1231,226506979475544),(1232,3514721),(1233,3481935),(1234,5111761500860577662402349866139662),(1235,1085491219751575712),(1236,981870484633411611),(1238,2892123),(1239,846779546028318867),(1240,3416379),(1241,2580767),(1242,94905289007702009469853725),(1243,1134987379708313724),(1244,1008886590141939808),(1245,70375724269656),(1246,133605831188693),(1247,28186771550),(1248,9335079445721964413122),(1249,139102986281120),(1250,1139544861244612796),(1251,3481903),(1252,100949106390486919353589774),(1253,539798683541831705747122258066),(1254,10551947455322220896270),(1255,14765744323),(1256,16980418780),(1257,626465670036407043956284080288),(1258,3449175),(1259,103668857163972541377855502),(1260,232759326963731751916523438102),(1261,3383639),(1262,2028466290842674116885172300431366),(1263,86441553765684210439553055),(1264,111225898279992691517685777),(1265,26599578134329822517215302),(1266,103365838479520),(1267,139099966382240),(1268,9335079443522806939842),(1269,3416445),(1270,3514655),(1271,309519165923766777377276010522),(1272,132503769030816),(1273,138550344384558),(1274,76472860116370792163573914),(1275,14362706006),(1276,14315123807345938333762),(1277,16980418748),(1278,139104395567264),(1279,133606032556210),(1280,8633923006042299809964),(1281,986407080079573139),(1283,968356393055764614),(1284,14430003350),(1285,38689094571364202219560982),(1286,986406526632845459),(1287,3383631),(1289,1032518465624118980718975869026),(1290,3416411),(1291,7158183480144327598234),(1292,35063092028924588582436946),(1293,138549069357086),(1294,2744607),(1295,316941969755170293510409076768),(1296,123155906568222),(1297,132503701921952),(1298,1950085030084952078),(1299,95668115595310),(1300,1612350795918393382),(1301,39881525669779804179596354159203500118),(1302,80273610948686),(1303,8929278060856559296542),(1304,8265123215508995563547),(1305,16309330130),(1307,8486340030308973068315),(1308,4722789838828884639758),(1309,16107962497),(1310,1135030266030686301),(1311,94905289007684416478355482),(1312,1058469622188712090),(1313,3383667),(1315,837756402579128347),(1316,8855274911783164182555),(1317,73148055835491134084399250),(1318,871548477895258300936769241117),(1319,1693423836353724501),(1320,91270203826323),(1321,1134993975368638494),(1322,1666400589322010674),(1323,32644945066125572801159182),(1324,32340979549718945017839630),(1325,827016490277817630130642173966),(1326,13577312604388730871887),(1327,968376734960574611),(1328,114852675792886373586575389),(1329,2028466291749516073564784185065478),(1331,1693423836219629656),(1332,38689574254271261716135983),(1333,16241754226),(1334,126455716896870),(1335,12483657786),(1336,8264789916147932979215),(1337,139102986403957),(1338,990912328639144083),(1339,3481963),(1340,12802463769505168965646),(1341,9335142502164531478740),(1342,109411771653779054783848495),(1343,32644945066126123295170586),(1344,3416427),(1345,133055739748507),(1346,139102583758934),(1347,139104597278907),(1348,39881525669779804179596354158934540315),(1349,139102986403949),(1350,11544018974),(1351,139100771664026),(1352,21270183513565901537832296685938810894),(1354,14698438810),(1355,1053962723422060682),(1356,206724628742232),(1357,138554706403406),(1358,65591900464948588764602508),(1359,1035946125889290374),(1360,1693415589211267160),(1361,14020088508102268911676),(1362,8486488680432355401862),(1364,68010157995616555272192150),(1365,3449191),(1366,231455788531816),(1368,8412710711340798935190),(1369,86441553675596823252877329),(1370,8412728726839155589314),(1371,564568668109027016408521334934),(1372,203967997837400),(1373,139104463192252),(1374,68917073721253115616313494),(1375,8412728729038447247554),(1376,1693423836420825113),(1377,206724628742248),(1379,13087531094),(1380,1035925782508257414),(1381,1035923582545551507),(1382,15369715807),(1383,118208238706830),(1384,1094498968963571890),(1385,8302007728900605739158),(1386,8892357587952331268290),(1387,73148498426724169733521542),(1388,720663362090967179),(1389,123709555318944),(1390,123709421101216),(1391,133603213492374),(1392,118209446797447),(1393,1013397887760097422),(1394,87971601793171),(1395,120407261962387),(1397,708145227269123368758236405786),(1398,102815948423322),(1399,133605831098555),(1400,2842911),(1401,138554774405298),(1402,123709823754385),(1403,576529479498448984),(1404,4722803383716721393696),(1406,9335151508261589835914),(1407,34155069322960336895287313),(1408,2089335797133173826439968242941962),(1409,1292566082363932698),(1410,76473561110659443088392348),(1411,8634067138824709439682),(1412,133605831123122),(1413,4722789853673566847002),(1414,13651113095330943262802),(1415,13356005721448725102666),(1416,8855274904080005603375),(1417,981886983818403975),(1418,267427390608980069483643527194),(1419,32342381650910976496230442),(1420,86441664356061815668711446),(1421,68916704768357243251392650),(1422,702640708921843736),(1423,23879015370781403396653070),(1424,4722789847626051567654),(1425,134156727894203),(1426,986376289995956366),(1429,9298172442926029996188),(1430,774706557485211706),(1432,12765561280205473407007),(1434,27918336094),(1435,38690238350587407785787421),(1436,25569525854),(1437,4722929496601989464156),(1438,4462672369229669101747390197784598),(1439,601703846640862854327546560650),(1440,103365704245408),(1442,8523147942366018617478),(1443,123709823844433),(1444,1099011912761753775),(1445,1139544312227045589),(1446,85768417255452),(1447,134704403030203),(1448,104576031423286146071412815),(1449,119853277724761),(1450,118761685926023),(1451,96768634388637),(1452,8486475169637500256450),(1453,118211594469465),(1454,128108541436054),(1455,11678351406),(1456,23287824478),(1457,522479686094930008),(1458,139104060407995),(1459,118211594018951),(1460,118761685827607),(1462,282281160255261575416230772770),(1463,94904624852840169098043423),(1464,123709555318943),(1465,4612194984016132948048),(1466,1058469622188753101),(1467,38690238422652149052342320),(1468,100949253964441708053258310),(1469,28455207006),(1470,38689094629935189986861085),(1471,123709354016928),(1472,102816283877533),(1473,100949253964441708053258254),(1474,599227965676726780499659473039),(1475,986391685037899935),(1476,846779545893945483),(1477,38689094607384752834166809),(1479,97866602373255),(1481,87971601760395),(1482,69521315274641193637052610),(1483,38689094571355955815170065),(1484,1135040156668960784),(1486,846779545021571211),(1487,1974499),(1488,76170628652458287555674268),(1489,9335151511563211866284),(1490,1135028616763613340),(1491,8892321555856643162306),(1492,911191879108681242316475555888),(1493,123705796304985),(1494,10551929440373620023313),(1495,118761685434451),(1496,12765709898993713274909),(1497,8412728724089973784721),(1498,1139543762471190740),(1499,76473265980763713637466300),(1500,123709554950225),(1501,8929061897423448850567),(1502,13577380161132188983344),(1503,1085497266528649392),(1504,7490215850328657715346),(1505,72846193360509896266252482),(1506,104576031423286146071388186),(1507,990912328639144093),(1508,16108036313),(1509,13355929156955920621615),(1511,139104060145757),(1512,16913268865),(1513,102260554784826),(1514,16108036305),(1515,657601420891725911),(1516,15033114711),(1517,15034138713),(1520,128453091209501157257248785),(1521,131955691233424),(1523,675620217716523094),(1524,57495885677360311363497576222870290458),(1525,103914453311518),(1526,132503030710302),(1527,837756402579759239),(1528,564568667813847574484555776172),(1530,15033810990),(1531,1053963273782313164),(1532,68727195025496),(1533,65893320073950822701056135),(1534,933445479859527314681725452317),(1536,702640713217220636),(1537,1135033558256771143),(1538,72542006257966910446649456),(1539,725166407867940880),(1540,5940563222603443593246),(1541,1135033558256984169),(1542,8043428987816261165072),(1543,123314750656774361684967490),(1544,14020088509200773636125),(1545,1089997561312190569),(1546,103365838373009),(1547,63140926257731936747019487634086232098),(1548,1135040161366581334),(1549,13355924648408021327914),(1550,539769061058762446553242501160),(1552,138554774405307),(1553,1139543762806472877),(1554,68917073748281861346967709),(1555,111225898279992141761871889),(1556,138554707320949),(1557,138554706854005),(1558,343044507442768502263795587876567878074506),(1559,1859756),(1560,1135040163111411824),(1561,1693423836421038183),(1562,1099011914909573335),(1563,1094495120471548039),(1564,37783101309053563100954672),(1565,842270998262947987),(1566,9335142488417951441051),(1567,8855450586257519452304),(1568,139103993028781),(1569,12618090910408098652182),(1570,8154424767462272884882),(1571,309519165923766788373264859153),(1572,9335142504363957125297),(1573,8855148803289835233310),(1574,563013181648896060),(1575,4929066279031579845472555744329754),(1576,711625371812421662),(1577,1409048),(1578,15704883306),(1579,15302230187),(1580,138554774012076),(1581,1409102),(1582,708167594684214036332414230542),(1583,8966144560948835467414),(1584,318540520065172189792365734151937308483598),(1585,1008926170479853643),(1586,264946977058585753522872246294),(1587,139100771729578),(1588,1089933785140699151),(1589,436900847076114464),(1591,15033794656),(1592,85771571437601),(1594,711654509138894875),(1595,10603978843),(1596,963872585442344983),(1597,1008885483583037465),(1598,225322920576877649162462814222),(1599,11543904272),(1600,126459139424358),(1601,15436447846),(1602,225322920576877649162462814225),(1604,233104854622302),(1605,826975079550868842794516340767),(1606,103365905473681),(1607,1094503914685292717),(1608,16913440985),(1609,133603213549707),(1610,103365704155281),(1611,37783101309054662545375249),(1612,86441664302018620140240913),(1613,708130115585571620661728894993),(1614,123705729695886),(1615,264946673646399610962649014289),(1616,70376529657950),(1618,411078879733990672527458590392676415504418),(1619,1035945569623547990),(1620,500916914291144889453697152238422908534818),(1621,7896044218846057586715),(1622,8966135553199758000274),(1623,517286689427102108695301729244003095109658),(1624,117660429033558),(1625,232750863449850680044907839502),(1626,202868284858462),(1627,13356510121307851415599),(1628,108211921663782136115421222),(1629,2535590912581827700594536016633890),(1630,1085491220019667089),(1631,131955757686870),(1632,76472970819351583693226144),(1633,104576031414278396255363103),(1634,11585037196439035723823),(1638,86441664446142054620454934),(1639,139104597352636),(1640,16617053857906804222867422093791944710),(1643,8855419025868774957083),(1645,981870485908709403),(1646,7517061198),(1647,206716776783960),(1650,126457260597387),(1651,2914887322415409610766),(1653,470969905499491962500187657180306317983750),(1654,940910601039015798629649203260),(1656,8486204883282321530908),(1658,594245071879327059109264850984),(1660,15302271147),(1661,139100771737772),(1662,139104463233197),(1665,576524530488164439),(1666,47524647393719449444366272648704286752),(1670,113647882516860700474638394),(1671,16980402365),(1672,1103452283960279127),(1674,94905289007684416478371869),(1676,91282533294843413626478606),(1677,8855491099955487432747),(1679,138554774421676),(1680,9297807599673259991087),(1681,4543616315732389673539115950669871),(1682,837756396002205711),(1683,41875550106091177529371455989481717774),(1684,1080943080641011759),(1686,871582328962031745561883050008),(1687,4868238866329340970683740094455835),(1688,47524647472956074956047890093449797664),(1689,109412029912708484048576559),(1690,102815948341393),(1692,14631141466),(1694,86871888371745),(1695,6510288974),(1696,139104463233211),(1698,5801363423756554586020167551287327),(1700,11543519321),(1702,9335142504363957125280),(1703,103365704147089),(1704,139103523266732),(1705,139100838912172),(1706,16980074668),(1708,1026915282839535632),(1709,57495885682290613087345441253907357722),(1710,139099832049809),(1711,138546787393625),(1712,102261091672122),(1713,133053591822450),(1714,708157923351723334167001563167),(1716,708130115437943616630119669777),(1718,255042247670909129261354000398),(1719,11879456880),(1720,5801299032739074844463298571927578),(1722,86447494225315226092003359),(1724,981863889644150799),(1725,91282754799923772919242790),(1729,1080949679992872993),(1730,1135009921978056792),(1732,940910601112712702931940065340),(1734,1053939079559594012),(1735,4442164644262961131900915901784089),(1736,119859452289114),(1738,3772919422484454633838669965025302),(1739,138554774528187),(1741,1040449725516800150),(1742,5801229708097317585004231766827030),(1744,9298253514867356655794),(1748,38689795628729638756933664),(1750,129206978478166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ae20884391869 0x2e2026c04d003d 0x1940be457f80ca 0x16160e081c50b07) (w 0x1b6c19182091a3d 0x10a40aa8ad90b5b 0x2b9c2d6460983c6 0x18760f18429080e)) (q (w 0x2f6c275ca3d09d5 0x134304861d09fa 0x12a304c5b7000e 0x12e06880d506ca) (w 0x10543b8805114a1 0x182409284a70562 0x1c02681e309fa 0x16b415e8b9280a3))) (q (q (w 0x10a42da86df15e6 0x78c13880511596 0x1b42068c007009a 0x34e21b2c6cb0e82) (w 0xa6442581d90ea2 0x2b640e180630096 0x2f6c06883650156 0x18740288acb094e)) (q (w 0x9c402681e30852 0x26da026c00709fa 0x7a028c6cf17f2 0x182600380d183be) (w 0x712334c2f713e1 0x19ae09281c10afe 0x1840ce82f707e5 0x55402881570386)))) (q (q (q (w 0x2f6c2db83290ceb 0x13f4138828f0cd6 0xca6304804d000e 0x314c61584711299) (w 0x51402686090cd2 0x2b2c33781c4828b 0x56c013467b824a 0x16433a81210382)) (q (w 0xca433d8bdb028a 0x1c27e82710c12 0x2b640284027809a 0x14202cc42902aa) (w 0x9a402580ab1596 0x19ec5ed805905fe 0x9c448c829d0b6e 0x78c214804d09fa))) (q (q (w 0x2f6a02cc007004e 0x10a40aa8675094e 0x5a4275414583c6 0x1640a281e315ca) (w 0x13f45ed8007004e 0xa641f9415b809a 0x2ac0e180630096 0x10a45ed815b0896)) (q (w 0x1c013814503c6 0x3da0adc04d09fa 0xccc22e85e9005a 0x28f407d845b08aa) (w 0x7040e28a0d011e 0x5140ad8125094e 0x13401381e300b2 0x20c2013c00709fa))))) (q (q (q (q (w 0x42c36781b90dfe 0x31a43d9402d8236 0x16627b89c8809b 0x13ba07bc4f316f1) (w 0x13dc645414589d2 0xca63238a6082b7 0xf9a225c6491779 0x16e460243e78c92)) (q (w 0x13ae21686e689d3 0x4620fcc1f9096d 0x34bc6254119839a 0x13be29986a8896f) (w 0x1d4a27bc64b1279 0x13ec50545e98c9a 0x191e27d86e28c13 0x100a08bc4f9022d))) (q (q (w 0x190c18a440383a2 0x13e60eb86be862b 0x2f12326c1e715c5 0x14d40fc469f89e6) (w 0x13d627a8c9a83f3 0x33aa29ac64516ed 0x1a40dd44f389e6 0x1c0f180d08377)) (q (w 0x73c0ec8a4c81a3 0x1840fe82d68c8b 0x7040ce8031057a 0x56417781550386) (w 0x185c3b689a10c8a 0x8344258c2b17b6 0x288c27e80071b2e 0x712354c02701a2)))) (q (q (q (w 0x1af652f81c1170a 0x365c06886a9024a 0x67a354c027000e 0xc0c64782db036a) (w 0xca235fc2af18b2 0x212c61581cf0b1a 0x7f2194cc5508c2 0x240208dc1210236)) (q (w 0x7241aa4487890e 0x1aa45ed81e303be 0xd52369c4fd000e 0x221a1aac4fd17b6) (w 0xc2e18588a1103e 0x1f5c4648c311581 0x2ac5ed802c8db7 0x10a427e81c30382))) (q (q (w 0x46c0ff82de805b 0x70457280310376 0x46e0b78a950386 0x59c4ce846315f1) (w 0xb6214802d02d6 0xa7a0b5cc7106a9 0x5540ce830904ca 0x5ac0ddc15905de)) (q (w 0x9c36986a904e2 0xbb46a7416b800e 0x28f401681d906ab 0x5ac013811b09fa) (w 0x702016c0070da6 0xb40ac8b81057a 0xb63698027000e 0x31641768b4112e5)))))) (q (q (q (q (q (w 0x9c369802d055e 0x198c51585c0805b 0x261c092843d05ba 0x198e01a8a4a82d7) (w 0x49401380d10d79 0x16b2068c007005a 0x97c16d821d02ce 0x2b7c62c82ed1926)) (q (w 0xb409280d1055e 0xb62013c007004e 0x2aec133824919f6 0x98462b402d85e2) (w 0x841f18c0c81a3 0x169c57c895112ea 0x34416c8b87017a 0x77c0f18abb17b6))) (q (q (w 0x27ec00384fd0392 0x3542010c02705e2 0x2e74184802d1882 0x9c417889fb0042) (w 0x17a2010c027000e 0x21e43ce828d0ab6 0x724276402d90fa 0x1c5ed825f83c6)) (q (w 0x283c1ce45e989fa 0x340a0eac1d510da 0x128461189f714e6 0x2f6c2f4830315f2) (w 0xe7601384fd0392 0x4c00683e30035 0x270c4e88461002e 0x1aa657c89510942)))) (q (q (q (w 0x2f6c3548d5d020d 0xbec6a646bd89fa 0x17e45d146d398e2 0x35740ec8d0305f6) (w 0x1c35e86d300a6 0x316a35ec39d004e 0xbec184828312e2 0x11845ed810703b2)) (q (w 0x9c27e86bd01ba 0x34cc36546bd873a 0x5c009800d0b16 0x12842db89d10c6e) (w 0x2cd457c85f91502 0x27dc5358c551a06 0x1af42da8bdb14de 0x1b4e27e80270042))) (q (q (w 0x24643d6858b1a65 0x77417d85b70c72 0x1b4c2fc8a8103b2 0x31546298d03166a) (w 0x27f453789f714d6 0x9c1ce86bd0b6a 0x161c0cb40218042 0x5bc0b382c1195a)) (q (w 0xabc4b982db036a 0x7543ce41b585e2 0xf3419d822283ab 0x1e943cf87ad0f46) (w 0x1c0c57c8951072a 0x18c42f841d992ee 0x337453482a10bae 0x88e2e182e1060a))))) (q (q (q (q (w 0x22d42a08cb70c79 0x156437a80e90446 0x22cc441861b063a 0x7641e983df1152) (w 0x128425484b519be 0x30043b187031502 0x2cd457c83c5072a 0x17644a8894512ee)) (q (w 0x16dc5cf81d50392 0x6d40f181df0392 0x1c5ed80270042 0x13b2074c5e909fa) (w 0x13f45ed80e90b6a 0x3a600381e30392 0xc245ce825b0491 0x1aa20eac2f112e6))) (q (q (w 0x17020ecc02701d2 0x25a4396422384e2 0xc2414f89c30942 0x2f6c0ec8c7105f6) (w 0x9c401380e909fa 0x27441e98d5883b3 0x2be42508acb18b6 0x3a42db89fd12a2)) (q (w 0xc160138271000e 0x18e418ec5d10611 0x340c63885f905f6 0x27f44fb8463060a) (w 0x76601380e903b2 0x274405e8d110be1 0x118462d84830942 0xc160298463185e)))) (q (q (q (w 0xb8416588251a05 0x8c433283051232 0x29bc6178c550c82 0x7540ec80531aba) (w 0x3a4010800704e2 0x4c3654021804e 0x267c250855b13a2 0x2b2c62d89450906)) (q (w 0x7642148d5d08c2 0x842dd85b517b6 0x3a400384fd04e2 0x2a0c5584021804e) (w 0x14b431d83ab02d6 0x27ec092803d1576 0x8742e0405385e2 0xb6c0358167140e))) (q (q (w 0x14c1578adf12e6 0x18ea029c12505e2 0x3e407a40e98606 0x1a07ac2b30022) (w 0x26b4284416b84be 0x7665a984a9028a 0x209c14780f50d2d 0x5ac22e845908aa)) (q (w 0x78c21e8ac7024a 0x1c013802100a6 0x139454540f584e2 0x11fc0a2832506b6) (w 0xb0410789931af6 0x1cdc1818b050e2e 0x1c9438c86b50e0e 0x10344b481db0a16))))))) (q (q (q (q (q (q (w 0x88c10283f70822 0x78c0ef81c9024a 0x9c427e800700a6 0x5ae013802101ea) (w 0x10445a98b610289 0x2d346b0845507ee 0x14c07a816b08ba 0x84092802704e2)) (q (w 0x1c9a07ac00703be 0x5ae17889fb1882 0x3d406e81c9020d 0x16ec0b58955004e) (w 0x84003812501ea 0x23620edc271004e 0x97e46a87a707ce 0xace20883bb153d))) (q (q (w 0xc1624a8bfb153d 0x19842b4814504bd 0x142c38c871f0e0e 0x3582016c969005a) (w 0xfdc0168b4d03b2 0x5ac0ed82b3060a 0x13f413880f50b76 0x7240108125004e)) (q (w 0xb600381e303be 0x3d617889fb0875 0xf41818ccf0e4d 0x2c120ecccfd028b) (w 0x1044181843b0a7a 0x1b7c0ec805500b6 0xb42da81df09fa 0x9c0108007024a)))) (q (q (q (w 0xb601685b704e2 0xc2413380ad053d 0x76e1788abb14be 0x357402d832f002d) (w 0xa3c3bc857f01f6 0x19421e81db0cf6 0x76e09281c1038a 0x4940ea85bb02d5)) (q (w 0x18e40b1830882d7 0xb040be85eb05f6 0x281c5b380330822 0x7040e28065015a) (w 0x8145654033824a 0x76c0b58033082a 0x16dc33d416b824a 0x18e40c984e483ab))) (q (q (w 0xcb429d89d1186a 0x75421d80550a7a 0x5ac4fe80f5185e 0xb40b5c1250382) (w 0x13f400380270042 0x1634472400784e2 0x19844f088ac8043 0x9e49286130ed6)) (q (w 0x24543d48c971159 0x9c2dd88e504e2 0x17ec13889150f52 0x2f6447481e311d6) (w 0x239c0f38007117e 0x54a013c1e7000e 0x2392016c2e90b1a 0x186c492802d0b76))))) (q (q (q (q (w 0x1afc43989bf125a 0x77c3f688e7004e 0x79c47588bf17b2 0x318c3f24027800e) (w 0x23a2016c8ad119e 0x1c0f388eb17f2 0x28543ac856e82a7 0x22fc5ec81528327)) (q (w 0x20a0a9c00703ce 0x21cc1748a690542 0x54c2da8d9711ca 0x77c3f688eb004e) (w 0x278a013c00703ce 0x22b43bf8c630666 0x263c2ac89250aae 0x233c472852d07fa))) (q (q (w 0xb645c384cd0576 0x2aec2c580d118de 0x23a45ec88e105e2 0x79c0f188e7122a) (w 0x54e04f88ac8107 0x16ec47281d59306 0x190435a89bb124a 0x239c48a808310e6)) (q (w 0x2f640f187a904e2 0x31ba041c00703ce 0x175a0edc2f11846 0x151c14183c50ab2) (w 0x27c19d898300b2 0x15e42c588ad04bf 0x1ad411888bf0a42 0x2a044df8aab0c82)))) (q (q (q (w 0x23945bd89a3166a 0x238a182c8e90b6a 0x76c43983050b6e 0x22fc0f187a90106) (w 0x20e00381e7004e 0x7520edc9251375 0x1620eacb7b138e 0x27c2e6830592ca)) (q (w 0x22b43bf88e3124a 0x24540ea88e50b76 0x1a020eac7a904e2 0x110c1fb85ef0bf2) (w 0x238c19d89bf13aa 0x239c2db8b9f115a 0x20c0da887303aa 0x78c45f8bd9004e))) (q (q (w 0x23a2013c00703ce 0x2f6c00388eb15ee 0xe7605488ac8107 0xaa21ddc1130f99) (w 0x16543ed43cd85d6 0x294c5cc85fb0136 0x1ec46b4881687a7 0x26c2ca43df8fae)) (q (w 0x118e3c987b707cf 0x163402381830c51 0x120e1e9894c8307 0x20643d983e70fb1) (w 0xe0c46643e78906 0xb7c5e9438387ce 0x8ac09c813f0542 0x10fc13b8aeb0bc6)))))) (q (q (q (q (q (w 0x28e44e3896b0eb6 0xa345bd8641137e 0x1f5c3c885fb0136 0x1edc3dc87d90fb6) (w 0x33446b8448388d2 0x100c4b5811107b6 0x26c1468641086a 0x1e94464846d08e6)) (q (w 0x230444387e91012 0xe0c24187c91056 0xb6c1708c4c8707 0x4fc36b8bd3097e) (w 0x2bac08b82a10272 0x10fc4f6875b0bc6 0x117c51c8977137e 0x1eec3e787c308ce))) (q (q (w 0x11a43c8809b0bf6 0x10d635587ca822f 0x1ee43ec81170fb5 0x45e1f384690f6e) (w 0x12fc2f183cd1b11 0x1be436b86b9080a 0x4f409f813b0cae 0x11b42398d71139a)) (q (w 0x4344f687750eb6 0x25144df8bf90222 0x1e9404d8a3912ee 0x30643f488091196) (w 0x233441588c1110e 0x7bc08bc1170f92 0x9c0e4808303da 0xf3631982da8277)))) (q (q (q (w 0x21cc1fb82af06ae 0x28c409f8445167a 0x25dc16987030272 0x7a43d443e78fda) (w 0x44c51c83e70136 0xf9e0e48bdb0f9a 0x4ec013880d117e 0x325c4034405800e)) (q (w 0x1e541ef8c4b087f 0x12a662888128907 0x12a2241c4830b6e 0x120e24188150b76) (w 0x12a62f984c30c19 0x4e440582a10936 0x28fc4da82e90596 0x20540cf88010462))) (q (q (w 0x299c1ef42cb9036 0xb2c2dd85b51026 0x111c221810b07ee 0x1c0c33287630906) (w 0x25dc320894513da 0x1f743dc84691036 0xabc1e642cb9012 0x1e9c3ce8357167a)) (q (w 0x6c4222809b07ee 0xd5e4bb870313da 0xf3663c82af04f9 0xd5c04d84690f21) (w 0x50409f83cd0362 0x118c4f68aeb0272 0x7b40f782cb12ee 0x724013813b080a))))) (q (q (q (q (w 0xf3623487da86af 0x42c18780c1033d 0x26c4bb8a3913da 0x72416583570f4a) (w 0x7bc0f6813b004e 0x2a644e240c1880a 0x17742be413b85e2 0x4ec40082311616)) (q (w 0x126c24b813906de 0x111440583f7098e 0x1d8c003880d112e 0x29dc4bb8703128a) (w 0x4ee40c881516f6 0xff42fc89c51015 0x319c15085e50bc2 0xb2e17885790456))) (q (q (w 0x205c4038c090b95 0x28bc40985b71896 0xbc455d858b0596 0xb2e40a881903de) (w 0x1e54625825f100d 0x15c419c8c0e84bf 0x1b841be83fd103e 0x9dc04f80930cb2)) (q (w 0x2f2c2c5839304be 0x200c3fd8a2f04ea 0x1ee42348795101e 0x25dc38186eb1012) (w 0x29dc4ad86410d6a 0x2054118881916f6 0x97e2db80448127 0xb2c40080931026)))) (q (q (q (w 0x1ad44a2874903de 0x1d6c5bd8a770c82 0x4540878815137e 0x1ee406084690276) (w 0x9c4048007101a 0x24c06e8a8c8127 0x2892049c0270182 0x2b04625876f126a)) (q (w 0x9242fc81ad173e 0xb6c115806b15fa 0x9c417882af12e6 0x131c353413b900a) (w 0x17e45a5863704eb 0x205c2258b630b16 0x11f454642cb9896 0x204c1658303129a))) (q (q (w 0x25143a484690dbe 0x20340f787b90126 0x9c0608809000e 0x4ec32086b504be) (w 0x1ee40f78809102a 0x9c0498007101a 0xc144f040938182 0x201c49a855b1812)) (q (w 0x16d44098c4b102e 0x7bc3ca80930b76 0x9c0038809101a 0x7241dd8a388127) (w 0x4ee00388bf073a 0x2aec4fd80d1151d 0x16745fb425f85e2 0x5c44e286fb0dd2)))))))) (q (q (q (q (q (q (q (w 0x97c1788abb098e 0x27b45758d708597 0x72412f813912ee 0x304049813b03de) (w 0x10943ce4305804e 0xd5e09f8c790673 0x27b41878aeb08c6 0x7bc182837d92ee)) (q (w 0x9c0e4813b03da 0x27ec068413b8126 0x2f4633430585e2 0x30fc3054305860a) (w 0xeee26389c50df6 0x118c4f6835715d5 0x16ec471435792ee 0xf9c049440591ca))) (q (q (w 0xf9e00388bf0276 0x3cc0d681970581 0x2d9426381770032 0xb6c035824904c2) (w 0x3ce17882af12e6 0x126c24b82b11781 0x3cc1be41978bee 0xa345f0442584e2)) (q (w 0x22a4345855b08c7 0x1e9418788c9118a 0x16d42dd818106ae 0xf9c0f681ef084a) (w 0x72413880930276 0x2692013c0c1004e 0x1ea42da85bb02a6 0x3060898b188127)))) (q (q (q (w 0x1e5462589e1100d 0x54e2508b468277 0x1eba187c2e914b1 0xd5e1188d1b051a) (w 0xb8434389b1059e 0x16344b3844a87cf 0x23ac2fd8680884b 0x120e5118c6e88fb)) (q (w 0x2fe223ec00708f9 0x12d61768c5308d2 0x133630d83c51261 0x142e28e8b7f08f5) (w 0x6ec595856987ea 0x20c1388add0236 0x109436a41bb804e 0x2b742b4456f8d96))) (q (q (w 0x32244e389828ad3 0x21fc488890d1212 0x232421288c68af3 0x11a212c8cd118a) (w 0x2cac2b445879292 0x31345d58bf88b2b 0xa0c18482e10b3b 0x17a64af86da8ba3)) (q (w 0x1f6c60584691375 0xe261c484d08bd7 0x99412d819d02ae 0x1966184829f02c6) (w 0x314c2348bf91095 0x55432c82f71962 0x20c56e82230b2a 0x1ce2111c271004e))))) (q (q (q (q (w 0x117423487d51772 0x17ec644894d0cc2 0x3482212c4250bd6 0x10962f484250ba2) (w 0x2b942cac0310411 0x124c1c281c31186 0xa7c0b1825b09a2 0x19665e9886e8bd3)) (q (w 0x2b2c0e185951185 0x9ac2c48493070a 0x17a418482ff04ba 0x15a418f86670992) (w 0x9c0418223084a 0x88e29581bb04e2 0x24342348c131375 0x88e11187d91196))) (q (q (w 0x2e419380690245 0x142091c1c30ad2 0x48c0b6805197ae 0x2672212c271051e) (w 0x2b9c091842502da 0x7ea091c271051e 0xd8c2ab82bf1726 0x19d422e851d06b2)) (q (w 0x15a418f8b2b02aa 0x48e147852d0246 0x11a45e984350f6d 0x31320fdcbf90bf6) (w 0x32c43f4831f8962 0xb84212c8cd117a 0x88c2dd8122886b 0x48e04180270376)))) (q (q (q (w 0x23bc00980170add 0x27dc62a84691322 0xa0c6b7884b18a6 0x27da0ddc3091a9e) (w 0x88e176884b096a 0x285c1c4816703f9 0x6ec2d9820d173a 0x2ea20b3c2231a9e)) (q (w 0x64c33082830942 0x1d943b58c550612 0x2b041fe85bb0446 0x30ac69c89f702ce) (w 0x29ac4258c5308c2 0x9c08d842915ba 0x59e041812306aa 0x1f8a0c9c1490ff1))) (q (q (w 0xc520ddc8710962 0x322429a86611132 0x27dc234894c8447 0xd921aacc531856) (w 0x353c1aa438997ae 0xf0425683be8927 0x2dec4dd89a30ac6 0x243c46e88bb08d2)) (q (w 0x7ec42488fb0fb6 0x6406c8331083e 0x23c05583c500a2 0x9a4595804b0056) (w 0x10a41aa820b010a 0x124c21a830115ba 0x9c041812302ce 0x12b6134804a8927)))))) (q (q (q (q (q (w 0x101c57380511339 0x1cd436340518852 0x25344dd87750c06 0x11a4258841f128a) (w 0x243446d87f70662 0x1f64465887f1222 0x124c45088a3108a 0x82c04280511656)) (q (w 0x48c56e816706aa 0x73a028c083004e 0x4e40ac848b0962 0x1c1c621810b1186) (w 0x2b041fe876313b6 0x314c6158d3913ee 0x288c08d8a6b1096 0xc2414d83548237))) (q (q (w 0x2412091c02700a2 0x11a430381678b6e 0x7ec3ed88dd1176 0xb8421283550cd2) (w 0xdbc268890883f7 0x12c430787670462 0x97413587f70292 0x244453588db0cd2)) (q (w 0x14408d81fb10fe 0x48c17080270106 0x7ee21684988247 0x14742eb83670a15) (w 0x233402c816684bb 0x16743da88bb013e 0x14620b3c25d078a 0x5b4261836f03f6)))) (q (q (q (w 0x59a0fdcad5077e 0x26620b3cb7b1346 0x48414784078cde 0x22e44d181fa884b) (w 0x2dec45186cf009a 0xfc412e83c502ce 0xb84135825d084a 0xd54105829b0612)) (q (w 0x14408d812315ce 0x13601382710106 0x1f34089819b12ed 0x14645f880d17b6) (w 0x302a08dc2ad1875 0x1f6a091c9bb17f2 0x59e5fc8a53175a 0x59c3ec8bad1031))) (q (q (w 0x4e44a68c191732 0x1174273811b033a 0x2b7428e851b16fe 0x23720b3c97713da) (w 0x1eba0cdc81b1aea 0xfd20fdc7d503a2 0x2baa212cadd1656 0x1b243de801b03a2)) (q (w 0x5760b0813902ba 0x124e26b87230a31 0x15cc34d86950471 0x9e46ad821700ba) (w 0x199c49a84a104ee 0x3c00e84930662 0x46c0ce813902ba 0x172c2b2855b084a))))) (q (q (q (q (w 0x96c0b383c50b9a 0xa7c105824d04ca 0xa0c56e82c304e2 0x2cd450a87490612) (w 0x27b45bd89a3138e 0x25143b186db12ee 0x9c003804d00a2 0x5760898c42803b)) (q (w 0x34e45358c5313ee 0x275400e8299151a 0x9c0268309137e 0x1e9c0e887ca803b) (w 0x29c3fb41679016 0x8e63ec88cb1032 0x1edc212c1d10f25 0x8e462684b10fba))) (q (q (w 0x27b40cd838302ce 0x29c0e7416792ee 0x2a3469c8c5313ee 0x744f682ed05de) (w 0x313200ec04d12ee 0x126647488eb147a 0x73604d81cd1399 0x206c3da88dd0ff2)) (q (w 0x236c0e687f6896b 0xc520e6c8190f66 0x1f0c3dd856f878a 0x11a422f82e50a3a) (w 0x2fe42ce845d17a6 0x15ce0898ab288bf 0x1ed43ed888111ba 0x13d22cac45f1036)))) (q (q (q (w 0x1e9443788bd03a2 0x236a2f4c7c91012 0x20643d9887f0ae6 0xa642f485950fb2) (w 0xc2414186db06aa 0x1c028801d004e 0x27b44a287630e92 0xd522b9c04d12ee)) (q (w 0x1340b3859585ee 0x314a0b3c57305c2 0xbfc5f58d9102ba 0x66a0aec9bf13aa) (w 0x27b40ae80850b3a 0x57621a82e112ee 0x57446d8d630471 0x25dc4f6857302ce))) (q (q (w 0x134028801d004e 0x54452c401d800e 0x57658e87b880a3 0x59e40d81cb0ff1) (w 0x11a440481cb0fd1 0xe0c0ae816717f2 0xa7c12d8aed02ca 0x7401382710612)) (q (w 0x199c2b4419b809a 0x5740b38c4d0942 0x66c17082ef0706 0x66e041804d004e) (w 0xfcc629846913ed 0x10d618482990473 0x72c62684691b1d 0x314c546884b13ee))))))) (q (q (q (q (q (q (w 0xb8417682ef039e 0x134013819b086a 0xfdc5e3419b803a 0x26c1c1871d0992) (w 0x232c3ec87b303a2 0xbb453543839032 0x9c0cd8383086a 0x20e041801d009a)) (q (w 0x66e4758bdb17f1 0x147423682e50add 0x1f24415888710de 0x16745fc845f08ba) (w 0x7441e98ac085cb 0x206c46687b50fb6 0xc2414186db05ca 0xb964a287630e92))) (q (q (w 0x206c3ed816706f9 0xb841aa859d05ee 0x134041847d05ca 0x59c06042e5804e) (w 0x23343ed88810ff2 0xd542ce80851036 0x25dc4f6843505c2 0xb94026808308fa)) (q (w 0x72c58c42e5804e 0x10d4347808a86fb 0x11ec21b85950612 0x1fdc26485190cce) (w 0x21fc56e811306fa 0x23a43ec88cb1032 0x74013800705ca 0x134041897713da)))) (q (q (q (w 0x20e0cd88e8803b 0x22e184829b0471 0x2fac3ee81d7022d 0x66e02687b90f2a) (w 0x8e60ae81cb0849 0x146a026c04d022e 0x29aa08bc4c90ba6 0x44c08b8d911886)) (q (w 0x66c0268cb118a6 0x7414e8263004e 0x26fc4ea80070106 0x45e013801d0116) (w 0x9741f8804d0335 0x45c1aa866904d6 0x9c00380830116 0xcec46a401d803a))) (q (q (w 0x26642bf88c2809b 0x22e1e280588107 0x1f5c1ef81d1102d 0x33c28d41178f62) (w 0x85408584a11332 0x1462067c3fd1886 0x2a320cdc4c7019a 0xc12053c0a7019e)) (q (w 0x27ec55d8c490b42 0x15942ad8ca4819f 0x26ec47285ff138e 0x93406e868116f6) (w 0x239c4398c6f17b6 0x98e41988df11d2 0x29c31d84dd039d 0x27b4381870f0bf2))))) (q (q (q (q (w 0x34e42348977129a 0x29ac4fb8c5314de 0x1bec31d40a7853e 0x37403e42e58a32) (w 0x182c2638271014e 0x33c13182e509aa 0x7400383090506 0x7d436640a7804e)) (q (w 0x45430784af00ba 0xc2c10a848f021e 0x11a41fe8c430292 0x2cd450a89bf13aa) (w 0x5c2dd8364819f 0x27442d7800d0026 0x33c69c84c70336 0x253429885630bfa))) (q (q (w 0x73c56e84691376 0x29ac2308c5314de 0xbe417d8a8518de 0x1c05382e105e2) (w 0x29ba053c027003a 0x73c1fe8d5316fa 0x128426384dd1a72 0x29ac0038c6f05ca)) (q (w 0x131c4fa40cf93fa 0x183c09c81491a72 0x29bc0e78c550462 0xb8417882fb0b6a) (w 0x31bc10689f7019e 0x7400380a713fa 0x96c62c401d804e 0x2392053c2af12e6)))) (q (q (q (w 0xa6404980cf9a46 0x23ac4738c6f10e6 0xc4435040938506 0x1abc2bd8023071e) (w 0x8e2c682310e72 0x31542dd88ef1a3d 0x156c2b186010046 0x271c53b85310aca)) (q (w 0x32244dd894d0cc2 0x11846298a6f08d2 0x7d600e884b13ee 0x15942b183db1051) (w 0x186c29a86030c02 0x2f4c3ce887b1582 0x21d4434882110fa 0x1d8c43787c11102))) (q (q (w 0x18040114263928a 0x302c2b2855b0ac6 0x1d244dd894d19be 0x2cd454089450ec6) (w 0x14d2182cb7b138e 0x11a428e87db078a 0x1d02185c30508ba 0x1f5447f831188d2)) (q (w 0x1634225430b8616 0x233446288c706ab 0xc2e4a287490616 0x24fc4c4852f16d9) (w 0x22ea1b2c58d0d5e 0x1d241b287b5013e 0x2cd454089450eea 0x2dec4e389830a7e)))))) (q (q (q (q (q (w 0x7ce1188b2103e6 0x81c18a83db0d75 0x180c30085650ac6 0x23c42348ac11376) (w 0x1ebc41e88990faa 0xc2c0f9890b118e 0xe0e4a287630e92 0x1a8c2a183510685)) (q (w 0x25c1128207088e 0x26ec301810b013e 0x2b040de89831642 0x1ec44838d1b08d2) (w 0x210447a87d7022e 0x98c1c1890f1192 0x1d8c4ea89c713da 0x26fc5bd89770c82))) (q (q (w 0xf5418a4097928a 0x22543d688391166 0x25342ad86030c02 0x45e4a287491376) (w 0x1e443e98c270f8d 0x26ec08b8c0a84c7 0x231461388a8822f 0x98c08b84690f4a)) (q (w 0x33d208bc9450e92 0x180c30080590796 0x26ec4a689a30ac2 0x22dc234809f16f6) (w 0x23243eb87b11202 0x15a41a78117121e 0x93414c80970b76 0x24c14185d903ea)))) (q (q (q (w 0x740138309014e 0xd944724093800e 0x17d43b082c0814f 0x266404d8bec8687) (w 0xd0c05e82bd0f56 0x271c1078983011e 0x2dec59085f913aa 0x11a4118894d137e)) (q (w 0x30bc4fb8a6f18aa 0xa0c14d8c5318de 0x16d46cb89190612 0x7401380070126) (w 0x239453488728127 0x21ec623886c86a3 0x29a448343839102 0xf1428543d390fa))) (q (q (w 0x22040dd8b2b1872 0x199c2508c1687bf 0xc0404943fd869e 0xabc1768c58884b) (w 0x15a425c8382886b 0x28e21c1c87d0f3a 0x31e44008d250396 0xb841ef83830c3a)) (q (w 0x21ec43e800710e6 0x29bc17b87e30f82 0x740498027086a 0x81c07286ba8707) (w 0x180c30081f91546 0x2cd44a687751502 0x26ec2ad8563128a 0x2f4c12683830516))))) (q (q (q (q (w 0x208443e8a6f10f6 0x21bc440887510d2 0x74049843505c2 0x2f6c0f9830483f3) (w 0x264204bc09711ca 0xc2c47188e517b6 0x29e41980a683e7 0xc2e53481f706c9)) (q (w 0x15941e283fd0055 0x180c30089bb0446 0x22643ea8ac108d2 0x1d2418588c7107a) (w 0x2a044a287750ec6 0x7cc29f80a7166a 0x2a044a287750e92 0x70c40d40a7966a))) (q (q (w 0x260c3a38139011e 0x1cbc3ed87f9059e 0x25a0f9c8cd1216 0x9342ec8007014e) (w 0x7d417b81f304d2 0x2cd44d88b7b138e 0x109400e843503f2 0x25e013809305c2)) (q (w 0x260c09c81471491 0x25c4838d1b059e 0x26c417081f505ee 0x7e45bd89c7166a) (w 0x740498027086a 0x1ebc1888364812f 0x1d243d287970f22 0x2cd454089450eea)))) (q (q (q (w 0x39c29786b6814f 0x8c416786af1312 0x1b1a0a3c58d14d2 0x1cd435d81f3897e) (w 0x18044dd82070ac6 0x1f5456084690c06 0x20f444c88f11b1a 0x1d8c0538147118e)) (q (w 0x2a044d889450eea 0xadc3af40a7966a 0x1f6c5608a69059e 0x23ec466890b0e5e) (w 0xa341458287014e 0x25143b182e10bb2 0x24c21a8b351362 0x89c35b40a7803a))) (q (q (w 0x11a430180e71376 0x1f5c56082cf049a 0x23d468d83d308c2 0x25c053890f1192) (w 0x251459a87631362 0x10d417085d903f2 0x25e00e8093084a 0x76a053c14913dd)) (q (w 0x53456040e797b6 0x158c3e988951072 0x172c2e685650ab6 0x147454e802a828f) (w 0x17340a38ca68057 0x1d8c073802b078a 0x51e64489450cc2 0x302c01584690999))))))))) (q (q (q (q (q (q (q (q (w 0x51c47588cd0fb6 0x1c0fa8269022e 0x24c0138425086a 0x45e00e80970b76) (w 0xf143b182730a05 0xcec015861b12a6 0x21b458882690ab6 0x21cc5378bd310f2)) (q (w 0xff42b4414790de 0x23ba0fac79f0f2e 0x314c68f84690e82 0x81c25f86ba83f3) (w 0x2624139c6c70447 0x171444a88390fe2 0xade298855b0ac6 0x180c3e187bb0ed1))) (q (q (w 0x18542e3846708d2 0x2ecc20f82b70c36 0xbdc134802b078a 0x322433081f90416) (w 0x7e64a287750ec6 0x18541e284731951 0xff42ad850b0c36 0x1f244158887118a)) (q (w 0x1d8c3ba81f503f2 0x32244a280e70cc2 0x23320fac32305c2 0x51c0fa81f98bd6) (w 0x45c146828b050e 0x9c2128435000e 0x7404b85bb0126 0x10241bc8766822f)))) (q (q (q (w 0x45435284bf0c9e 0x81c32a8cf5021e 0x180c30084470886 0x25344ea85610abe) (w 0xcec4df87f51376 0x22dc12682f708d2 0x21f423087d71202 0x232444e884111ea)) (q (w 0x25c2dd8117121e 0x24c00e85d9086a 0x217c4de8518812f 0x2b542db810f8dbe) (w 0xc04537826b04ba 0x1c439887710d6 0x9c6cb85b50126 0xd0a08ac01d012e))) (q (q (w 0xa842fc8b21041e 0x2f6c1a886810462 0x26fc4ea88bf11ca 0x29a41508c58822f) (w 0xc8c56a414798aa 0x82c135825d021e 0x742da82e1028e 0xc0408a8097004e)) (q (w 0x1d7c307410f8126 0x9344dd82270c06 0xd4408b86810462 0x23ac4728c6f17b6) (w 0x1c36f810f11be 0x365c04982e10bb2 0x45400e80970b6a 0x231c23487d48127))))) (q (q (q (q (w 0x25c2db8092821f 0xc2412d8d528127 0x75204bc2f112e6 0x239c4398c6f0532) (w 0x27c5c14115917e 0x283c438886d07aa 0x270c3b1879d098e 0x29bc3e08ac10532)) (q (w 0x17e4437887d10f6 0x25c184811500fa 0x9c0498007003a 0x4c00b8388822f) (w 0x25320a3c9f7001a 0x34009801717ae 0xffc35b400d93ee 0x183c24588a9056a))) (q (q (w 0x89409c869f1616 0x24d430a81c30a62 0x260c590808f1af2 0x28544a287630462) (w 0x70e5bd89c7166a 0x131c0e1810f1299 0x93414c89c30942 0x1c08a8117001a)) (q (w 0x17e414180970bb2 0x9c184807d0a7a 0x34e2006c093003a 0x52429e86331336) (w 0xa8430785f10272 0x31540e78a690462 0x343c5378c6f041a 0x3417082f905f6)))) (q (q (q (w 0x24c0138007012e 0x98c3eb400d803a 0x23120e1cac1022f 0x1d8c0e188c91866) (w 0x1fc2fc89450e92 0x70e1418271053e 0x18ec4e284d50d4d 0x7d6263851a83ab)) (q (w 0x2f400b8bf1195a 0x8340ea853d0c0a 0x4540e18299185e 0x60401380070612) (w 0x24c00e800d0b76 0x9d44e8411584e2 0x16220e1c53d065e 0x17c4318863312c6))) (q (q (w 0x70c62b80bd1612 0x45417c8d0f18de 0x24c00e8007001a 0x131c280400d804e) (w 0x2f400b8b09195a 0x2e7c637820d0386 0x1c049800d13fa 0x1e12006c01d004e)) (q (w 0x238a00ec44b125e 0x22fc47488e5005a 0xb60a089d6804f 0xb5c19082ad03fd) (w 0x2cc0db80b5185a 0x2862049c23b046e 0x2bc0f840b38a42 0xb740b981650412)))))) (q (q (q (q (q (w 0x8ec4d78b87046e 0x26ec0918c12822b 0x231423487d28387 0x1f642fd87da83ab) (w 0x156c30a8c1908d2 0x1d8c36d81c303aa 0xba42834225928a 0xf344664227920a)) (q (w 0x1f6460887da84bb 0x16f401242638f6e 0x8942df802484eb 0x11042c04225801a) (w 0x1ee43ec8b190a42 0x1fd2156c4690f6e 0xade3eb88170182 0x894185c5b90049))) (q (q (w 0xba43db4225801a 0x21ba190cbd308d2 0xc8619087e905d2 0x252a185c00d0615) (w 0x1f6c45d8c03013a 0x11a4466881b0f6a 0xd0e0e1803a865f 0x2d7a1a8c00d0049)) (q (w 0x1bdc01243838b72 0x186c5fe87e28713 0x21e401b855b03d2 0x724440887d10e6) (w 0x25640f487f0806f 0x302c1e6c951166e 0x26ec0e4855b01ce 0xf5c57c43d397b6)))) (q (q (q (w 0x239c3018601049a 0x2274487890108c2 0x26ec4a683d31082 0x2a8a1e9cbdb0392) (w 0xc840a9cb7302a6 0x156c087825d08ba 0x304409425d8e82 0x231443c87d30fe2)) (q (w 0x232415b887c8643 0x27b4190825d056f 0x79c4a289770eea 0x942de83d303da) (w 0x8940e4800d0712 0xf5e1f086ba87a7 0x72448283cd11c5 0x942df83d2879b))) (q (q (w 0x93410343d3801a 0x23bc57c84b3028e 0x15942b18839112a 0x186c3a080e70c06) (w 0x25143b18cdf0d02 0x1d0448243df97b6 0xf7e5ed83df07c3 0x205c4b480b11649)) (q (w 0x1d443fa88d908ca 0x1f5c4738951166e 0x941ef890f1192 0xf7e5ed83d3001a) (w 0x2c421484ad0c89 0x31c469e8295191a 0x29b45ab81468163 0x2f6c3a083fd91de))))) (q (q (q (q (w 0x3401280e70162 0xf845ed89450e32 0x2c61ef8bdb07a6 0x360c3d8808508c1) (w 0x2c43eb88e703ba 0x93411140b187be 0x1fc40a681470d8e 0x20e444a88ef10f2)) (q (w 0x15942b186030c02 0x337c30d86170e82 0xe244a287750ec6 0x7520eec225001a) (w 0x1dd42de81dd04ba 0x341c48025128a 0x24120eac0b1044a 0x1dd42de81d504ba))) (q (q (w 0x341c48025128a 0x2dca0eac0b1044a 0x1174087851d078a 0x941fe855b0e82) (w 0x16f40ea81f9001a 0x2c41e9800d004a 0x20dc2c781f28163 0x186c3018601049a)) (q (w 0x1d8c3fa8ac1028e 0x227442089450eea 0x21f4480890f11ee 0xe2401285bd120e) (w 0x1f5c2348225001a 0x27920eac0b11192 0x7540a381dd85ee 0x3401280b111ee)))) (q (q (q (w 0x3401285bf07a6 0x51e2da81d28163 0x1d32058c30b0161 0x53c47941d5955a) (w 0xcc461488fd11ee 0x13242c984df0626 0x147428c84a109ae 0x245447341f395b6)) (q (w 0x23920fcc1e303ce 0x23a447388eb094a 0x152401486d88447 0x100c3ef42258b02) (w 0xf544f087550e9a 0x20643d98c131172 0x5bc331425d8fb2 0x285c0e2849517ce))) (q (q (w 0x4945638a5f173a 0x2494650430b887a 0x23a447388eb0bf6 0x204c2ad813a8713) (w 0x4b41a1413b902e 0x6cc4a28749022e 0x7ac09c813b035e 0x1d241418935053e)) (q (w 0x45e4bb89ed128a 0x16245ac80131635 0x16cc1f788ef0456 0x2b6c28e855b04ee) (w 0x2a3422e86150152 0xd0c1068c2b18b6 0x271c08b8d6f0532 0x14ac4a28b7b0ec6))))))) (q (q (q (q (q (q (w 0xc0418583890506 0x1c05885c1060e 0x5bc275841c822f 0x230c52f80ad092a) (w 0x4941c481e71332 0x156c47740ad8162 0x118461587270c2a 0x6c409c810b03d6)) (q (w 0x1d8c4f6813b035e 0x24d44a289770e92 0x1c1c481c903de 0x31342508518825b) (w 0x29ac42581eb88ba 0xc2417082ed1b0a 0x45c0568389025a 0x278208bc5c1000e))) (q (q (w 0x45c012412d83aa 0x24c19441178452 0x79c18383030712 0x25143ba81df03c6) (w 0x56400f80ac8127 0x24c52f81c1094e 0x7e08b80b1024a 0x6aa049c55b0259)) (q (w 0x30c13740ad8282 0xb640c68165057a 0xc240f8811b15da 0xd5423040c38476) (w 0xa4c1418a6d18aa 0x18542ad8c8282b3 0x1f1a0c6c4611856 0x30c23881e91a5a)))) (q (q (q (w 0x1c6400f80b10712 0xbb418481c90686 0x1d240ac8763031a 0x2da061c117128a) (w 0xb6403282bd06d6 0x7bc11d82ed15da 0x56418482370186 0x11743a4801f0162)) (q (w 0x63411d82ed0686 0x2de08b89450ec6 0x151c0d8833316d1 0x206c0e4808f0a42) (w 0x243c48589051816 0xa4c18482371222 0x634176823b016e 0x45c058834308ba))) (q (q (w 0x1d8c320896b003e 0x30844df8aab128a 0x7e08b85bd0dbe 0x27cc2308cb502b1) (w 0xf3205bc29304e2 0x89c3f840c3924e 0x7b40f9411790f2 0x54c174825882b3)) (q (w 0xf141c4851d03da 0x242443f85c708e2 0x1d242fd84a30fb2 0x18541a1845d0eea) (w 0x294a0d5c9450ec6 0x1164085812506fa 0x16040ac833304b2 0x22046af85210712))))) (q (q (q (q (w 0x6ac488890b0fb6 0x25ac058855b0c2a 0x2aac4a287630c82 0x7c1a1845d137e) (w 0x249c0ac81168357 0x45e22e89450eea 0x1fd42c784bf1675 0x11b41528159106e)) (q (w 0x121c43e89290c2a 0x243c61889070fae 0x6ac4868841113a 0x11740c6824d022e) (w 0x2cd41a187630eb2 0x45e00f80b1128a 0x18b42fc8c350375 0x17e461a41598c52))) (q (q (w 0x1b1c258862911aa 0x8447541ab85d2 0x173422e83c50a3a 0x1d242ad87410896) (w 0x80c0114021928a 0xc141b2847308da 0x241443c88ff0fa6 0x2a04010883911da)) (q (w 0x2cd435a87490eea 0x940038641128a 0x45c2ec801f016e 0xda010c3070506) (w 0x1152011c8731ac2 0x2ec41fb80378f06 0x18542fc8c3510e2 0x1d243a68707125a)))) (q (q (q (w 0x156c4c8844b08ba 0x12f431340b78b1a 0xf6c1eb41bb8c02 0x5041ba848c83ab) (w 0x11cc61a86d710e2 0x185430d85f90c4a 0x1d243a68707125a 0x81c32d81d50b8e)) (q (w 0x21a443a858d05d6 0x200405b82911042 0x1f8c0dd815903ce 0x8c0f781ed0f3a) (w 0x9343e0858d0ab6 0xbdc0ac402394de 0x2c4011830905c2 0x163401081170dbe))) (q (q (w 0x81a011c01f14de 0x7bc3ce829103aa 0x117423888730a3a 0x186c1e286010c06) (w 0x24b42e485c70c2a 0x8c3be877b0cc2 0x208453787c1049a 0x156c00f887510d2)) (q (w 0x2d343f640238b1a 0x11c41f18790816f 0x316062897e82b3 0x56446787a9101a) (w 0x6ee0e481e903be 0x6ec51e86c7016d 0x1e4c06287dc8377 0x7bc0f682e90fd6)))))) (q (q (q (q (q (w 0x7240dd81e702a6 0x31622e8b730b1a 0x28f427f82f718dd 0xc2428e82e11546) (w 0x18542fc8c35018a 0x1dd422e83c50b92 0x2dcc330896b0ec6 0x322432089450e82)) (q (w 0x1b7c058858d0046 0x8e2ad8021022e 0x52c17484b10255 0x7b440a87f318ea) (w 0x31646b81c903ce 0x10343d082a10be9 0x146417b84e70fe6 0x235c062830915b6))) (q (q (w 0x185447285f9186a 0x19943b1845d08e2 0x25143a0896b0d06 0x21ec3ea8c550c82) (w 0x7c36f80b10046 0x8e2ad8021022e 0x206c3da809d1175 0x7240f381ef0496)) (q (w 0x139c2068036818b 0xc2456d851905ee 0x23ac2fc8c35018a 0x1d8c22e8d5f0c2a) (w 0x19044a2874112d6 0x2c42ad80231096 0x8408b801f0dbe 0xde0f680c28047)))) (q (q (q (w 0xdc18482f71901 0x25143ba81ab0fe2 0x23bc43c88ff0b1a 0x1b7c0588023120a) (w 0x860108117003e 0x12c40a48caf0c1d 0x243c174856b11b2 0x28544a28775120e)) (q (w 0x24a42764023966a 0x3160e481ed11ce 0x23c04d8acf102d 0xa0c14980251306) (w 0x2143d880c50612 0x1ad401187f505ee 0x241c43e84610c82 0x7c36f80b10042))) (q (q (w 0x1e1c3d84021822e 0x22dc011c8171492 0x12ec47381e703de 0x7243208c4d12d6) (w 0x1a2a062c2e90fea 0x343208bc7b508c6 0x4ae43f85fb12be 0x2064146809b04b9)) (q (w 0x1eb20a9c5fb1732 0x156c4098a371932 0x79c0f781530c2a 0x25ac0e480070712) (w 0x9d44a287630c82 0x1fd20a9c01f0042 0x54c486887d018a 0x32ec2e340c5803e))))) (q (q (q (q (w 0x246c48e86150b9a 0xba462641538ab6 0x11cc0a989030fe2 0x14641e284a104c6) (w 0x117400383890a3a 0x25143ba87630686 0x4ac644895b0cc2 0x8413a801f018a)) (q (w 0x6ee2508c4c8357 0x24343fa851905d2 0xd0c22e81ab1252 0x316062801f0256) (w 0x1ed409f87871175 0x7240f381ef1036 0x6bc08680a08257 0x59c103813f06fa))) (q (q (w 0x9433d828b1036 0x1fe447d88a51092 0xf142e685bd1102 0x23ac2ff812b0a3a) (w 0x11746af896b0c2a 0x48c32087490ec6 0x1f6c488824d128a 0x302c44087f91096)) (q (w 0x7c05880c5121e 0xee43ce40a18042 0x21b4439855b03de 0x84465c40c590f2) (w 0x1b5c35d865b0e52 0x11cc23681238c06 0x1d041268615058e 0x2494456888f1066)))) (q (q (q (w 0x30c46f8c6f0f9a 0x2aa2061c9450ec6 0x6bc08584110272 0x4ec49a8a3918ba) (w 0x25ac06181e703de 0x3224320866112b6 0x15b406281c90bb2 0x14741e281528187)) (q (w 0x11cc3a487631556 0x1d044a289bf08ba 0x21e43e08873018b 0xb1c09186148357) (w 0x11b4330895b0ec6 0x934644894508e6 0x22b444788330e82 0x237c63787cd124a))) (q (q (w 0x1034198412391c6 0xf140a9834f16b2 0x11743e8851d15b6 0x25143b18741018a) (w 0x180c0a68272818b 0x25342b285630c02 0x54e4a287751376 0x180c0a6828b0629)) (q (w 0xf14250862b0d8e 0x11cc236851d0a32 0xba4126815308ba 0x23b43f88c830fa6) (w 0x1dd40628839112a 0x32244a2866112b6 0x54e2068b58829b 0x11dc59583610a39)))))))) (q (q (q (q (w 0x2dd455a8b5883ab 0x53409142038822 0x17642b680c30356 0x9400380b10646) (w 0x7c01080a10b7a 0x79c0f780228187 0xa843d040238392 0x23642588149189e)) (q (w 0x199401181d50406 0x239c174864112d6 0x23dc43e87f5116e 0x1c05883230186) (w 0x8405085bd004a 0x45c09540c3803e 0x54c5d0411783de 0x754101874108ba))) (q (q (w 0x1fe445d88eb022e 0x243c4828c0b1102 0xc8c00380c311fa 0x2c405085bd004a) (w 0x1f62050c021003e 0xe2430a84710bf6 0x25142ad87630386 0x314a01bc1ed006e)) (q (w 0x940e1847103ba 0xc4c19840c3800e 0x135c105859309be 0x147428c818d0992) (w 0xe2422e876315b6 0xdc06181c3128a 0x253201bc0b10142 0x100a061c1ed1252)))) (q (w 0x117404d851d078a 0xd0c320881711ce 0x9433d8283000e 0x1ec406181dd0612) (w 0x11843eb82f7010a 0x28405880371862 0x37803e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,70375254507567),(6,117656334876719),(9,15302230155),(11,15302230163),(13,657604719695413264),(14,4280153591239049674800),(15,9298240003516570533982),(16,9298240005718479470686),(17,708174246322286986213926502479),(18,11677712430),(19,4908922549543589551652459980193806),(21,8301971678659553140876),(22,849255280063983366013995630606),(23,343044507442723927354699666677722037739551),(25,5132051341126447426666900080550034),(27,76171255940843676426543198),(29,9298249016208349970520),(30,134706416509078),(32,381132868086438622483239765877504878977034),(33,38689094481283963267817486),(34,747788326140447007122649374750),(35,14020088509202183315548),(37,6493974569610265067654),(38,8486484108109022879815),(40,264946673683342639256731639822),(41,76473413581741198740406431),(42,1139544311555875029),(43,127008023134343),(44,12322888959833724805134),(45,1008924528259776662),(47,126033247002113479417102347),(51,8707890126871854178443),(56,8744666513181148037259),(61,1835103),(62,9335151511563211866289),(63,139104597401773),(64,118761685434439),(65,8301818546925702611078),(66,11611119761),(67,5801308944721869864786460504481814),(68,321265438430319699119964784956359499186314),(69,12323366350190788861966),(73,38689906381256622250262545),(74,139103993356508),(75,139104529899680),(76,100949106390483070995275783),(80,9298240003514490159198),(82,76473487368720244505280685),(83,309519165923766794970267508765),(86,17780331215455261638169468966566805518),(88,138552827445342),(89,35063092028926787941236818),(91,123155772022812),(93,72544072590572631522328727),(94,15302287532),(96,708130115437997659825648148505),(98,275402996308328321976996843856820316032019146885283887),(102,1139543762471190745),(103,4746638487918032430671427696721967),(104,15906668715),(105,594249908615704236801753604118),(107,72846488431829688939323532),(109,264946977058585738679398146062),(110,139104463184045),(113,1058466873409495179),(114,1630361895557636173),(115,69521499733026896010281054),(116,139104597278881),(118,126033542186047456325828627),(119,69290938346567771454956415572857290778),(120,66498742345056558871912588),(121,626471110756033647049564209308),(122,9335137987017280176278),(123,12322906976431257542726),(127,990912328638873675),(131,72541895433353191494451232),(135,128657222615129),(138,4543802027595020240875718956130465),(140,34156102417216046910119953),(141,102815746990227),(145,38219848455517982515446338547463471151),(150,38689906381257172006076433),(157,911196412949430681897183600670),(162,626470808376959747659360641174),(163,1135040712935260347),(165,708167594684214036332414230550),(167,38690238436166247341867100),(170,87971601817747),(172,648580475258609745),(173,100949106358957323512569887),(174,711654512695451672),(175,986374640459890766),(177,1080994214576504976),(179,9297870667660967288857),(181,9335061425822742347935),(188,981886983952629915),(189,14362591327),(191,232747236229669978938445873166),(192,9335147007963316052142),(193,7707632599820903844008678725492763),(196,708177870553815886262413033503),(198,113648325292791358691836032),(201,9297861642867312123931),(203,601707171519056836361146581148),(204,13097485548602093813766),(205,9335142502164330143904),(206,6936696433977169428620),(207,1135040712465146006),(210,1139543761397358797),(214,76473524226165299106652318),(218,9335146993666778996895),(220,87421308977238),(221,995364244843905084),(222,1072104436920664117441204715567),(223,7505387898412236316570225952514146),(230,708174850526816272957429399599),(231,11544002588),(233,1135040712465498299),(234,76171292766769587997114524),(236,626470808782855693815503921302),(237,69521499345709080578343000),(245,68007980874439659782611004),(249,343044839871536193701070719295413891891294),(250,1139534415481405600),(252,8855220870237104373809),(253,1053921484755705887),(254,873792345753075846),(255,873796743799586950),(256,124804368777350),(258,76473524248699791797272726),(259,14905419600110310195234),(260,873793445264703622),(262,1597612),(266,104575551798932480008347677),(267,1324114368224616454),(271,1089973375546343570),(273,7707939644316302170564416999522364),(274,487303126885849986270885156104091009122376),(283,6936818041613878378638),(284,711654512695451679),(288,124808999395466),(291,84628054238689389493559304),(292,1053937981860438154),(295,1040450275608510665),(303,139104462790810),(310,626470808303172791157879439510),(318,102816283893914),(319,1302623),(327,1089998115900219527),(331,1135004421198839854),(340,1378133375302656018),(341,1378164161628233746),(342,32704288471261929270637577421881500899601084276768),(345,73450914547254440148787350),(347,5801363422547628973613456795877408),(348,15385107008019447037972),(354,2292145032146452460504037086863374),(357,76473487368722993284563131),(361,4722789838828884672534),(362,56523886789583506997731470),(370,9335142496116680392864),(378,12064467880474358923270),(382,1139539913106366621),(391,309517350763951759375514943502),(392,4722875446258695856153),(397,12323321336185217474634),(398,132507057488032),(399,4612203984067689414685),(400,5801338663746843266007958142304288),(401,16913424579),(407,5111736737221653390857635887317017),(412,3772884751699619365161969731756054),(416,12027664488512367419398),(418,127008090284167),(422,126457260597382),(424,117659422163038),(427,594281947880267333963476230187),(429,896339318646545811890508259356),(430,8597218685024632193218),(431,10551947470165694996502),(432,1094495120404390089),(436,5801308944722386598826347350843424),(446,86441664356061265778647062),(449,16174645294),(451,128657491853515),(452,623994928667391450063001354334),(453,128656552321162),(454,9335079443521531822237),(456,139104529899674),(460,931042140052909761011521486896),(461,1040450275608019079),(462,1008859096243494927),(468,8301958174457740894356),(475,2332742054721694262400277683683342),(477,76473487395744591048573072),(483,972895730502123655),(499,47690922706501800334697931714337300506),(505,1135040158547820632),(509,2332724719933924086383570313297926),(512,1026942225639678146),(513,8782516118010110126727959729545230),(514,123152416686176),(515,599232500550624492596894023826),(523,133605831172243),(524,981902380739747986),(525,1139531665762648237),(526,1089990970819895442),(531,68916704772860842610278535),(533,15385534868678362488858),(540,1135041811977035986),(541,9335137994165984805014),(543,391226835515489221528588107793),(548,1139543762806735053),(551,126457193283751),(555,74055672591451736891768982),(560,16107536496),(572,15034163414),(576,72846193360509896198996128),(577,1085490668049268832),(578,708130114404925948502384812049),(579,916151800327122249307646722098),(580,73148646153823890047664332),(585,8301994203254759858316),(586,1035946125889290383),(588,623994928077041559123224412220),(595,968361891486384273),(596,76171292766772887740367026),(602,708177872841365309530366246959),(603,594267439737468380210417491995),(608,6937113970542498517583217667203102),(613,4722888962556075769936),(616,1090000867967975594),(628,6457081089159964278896),(629,1080987619922960528),(630,72540862415685063759560736),(631,307042983687456028022492430370),(632,34760011924706101771681818),(633,57491443542417847953778846112267059206),(634,86441553675605619815735313),(635,4280081525947423653920),(636,3166841946425577600608726120151796729356886022),(640,72846193360509895997669536),(642,38689574254270711222099982),(644,106394327139756832885276704),(646,8670987648569556943002),(657,67133518563449852033142546417290903586),(658,194621209362531),(659,194621209395299),(660,74055672631994578025996458),(661,16242229475),(662,16242262243),(667,76171292838835429580660930),(668,15638249672),(680,1135040712263745686),(682,73450803871286449283686566),(686,846824740312332085432238661702),(691,16108036326),(696,4722888963654916227154),(700,41875590804630881580844762849683562510),(703,783711556978466950),(704,1612350795918622790),(705,8043618171440365453455),(706,65893320078456071998587026),(707,37783175123059702846062640),(715,13577744987887720341608),(716,13429788193594314162220),(726,1135040706559164550),(727,1080994218401956012),(728,1135037413930541228),(744,8301755477836872532017),(746,130307833077937),(749,123709823778975),(772,4722722293080878473238),(773,16443654356),(774,16913440980),(775,4722789854223926640666),(784,130306826453197),(785,76171182140342293014855834),(793,16443482301),(800,28992077918),(803,4722722284834474115089),(806,123705729638542),(807,14351864145614343323654),(808,1053958323832209555),(809,33617905245379094520743948203652387379519288328198),(811,14942159955973048975366),(812,117660227149882),(813,15089887040847405711394),(814,873792346357121158),(815,10805829727),(816,3481969),(818,3547451),(819,123709823721632),(820,132502762291357),(821,7932883666001871372422),(822,14499591230488700059682),(824,3547409),(825,14499591248083033849922),(828,3449113),(829,73148498557335157607760031),(830,3547417),(831,3416349),(832,123159664656500),(833,3547421),(834,10589007621190972997680),(838,4722789838828884672526),(840,3187043),(841,3186983),(844,133603280773274),(846,1139544862318100653),(847,12765628834750780792858),(856,20335034462),(857,232756908816962640674497576974),(858,3547439),(859,34458075442046894512341010),(861,14942313105852063088706),(864,13651113095330943262770),(868,711649014735487006),(869,1035908187906162790),(872,1080944184179867760),(874,1053922586415644778),(875,15052993570294320398402),(876,247614002861602096447494873094),(878,599232802892908502025948676246),(879,15705358563),(884,1103514963975757970),(885,3514703),(889,7505026408434788963455075110256755),(893,16443654361),(897,3514711),(900,24181431293125797785845777),(903,3514715),(906,626470808561485763231843156162),(907,16443400371),(910,3210102781039014453262),(912,1711436585595797564),(915,1035953270299132054),(919,9298212957725321977899),(920,8265136760399987286172),(921,70730278001255868624634050),(923,3383659),(926,264948790484262715057731133471),(928,576522881623375960),(930,856719797112265680298453819418),(933,711647911263723535),(935,1008923975952834606),(939,13688060632172052840508),(940,3416435),(941,3449203),(942,1040450275608436886),(952,133605160050835),(953,126457998590099),(955,4722929496601989464124),(959,1008885488952279121),(962,1693417239149863000),(963,10551893412126692425745),(964,1135040711928479954),(966,1094493471136465043),(967,12802463742563576889358),(972,2842959),(1022,27808651491856696255627278),(1044,2028448957264014187371642338213922),(1046,139098959618097),(1048,981864992377716826),(1050,1008894285783498798),(1051,259998541189180248672323338274),(1053,123709018079325),(1055,11812470845),(1057,34156139369260888915304480),(1061,16912842876),(1062,1089990971155439762),(1064,8412728729037172129949),(1070,13429788193594314203180),(1092,106389641527148872540094481),(1097,9335142504363957125292),(1099,12618090910408166268950),(1101,599232500218713724002093088918),(1121,123705729695894),(1161,1094495120471548102),(1162,8264925050529462878257),(1163,13429788191944845393964),(1164,132503768924305),(1165,196819561537603),(1166,196819561537571),(1167,232760536037143348928926007322),(1168,3383655),(1169,3383583),(1170,1035951067181686880),(1171,126458870415449),(1172,131956428636249),(1173,309519165923712734181814820878),(1174,3449209),(1178,86871082655759),(1179,68917073748282960992862402),(1180,10737918001),(1183,1657386792527454249),(1185,73148498561854700959154326),(1186,27717009502),(1187,120960977551507),(1189,26599578080260235488075790),(1190,70376529576024),(1192,4722803383716452892704),(1197,3481959),(1198,38689869460746878073749542),(1200,1094495670428688586),(1204,131951059804241),(1205,3547423),(1206,11678236718),(1207,103366643630123),(1209,133603280773290),(1210,8855419025868775497821),(1211,28723642462),(1212,19261292638),(1213,232746933813729620145547165710),(1214,11946606631),(1215,10551947470165694996494),(1217,11142315338119512449038),(1218,747772005199160331514836926478),(1219,118208171557006),(1221,119861331779735),(1222,118211527385238),(1227,139104596893867),(1228,123705729663118),(1229,68917073743779359821660314),(1232,3514721),(1233,3481935),(1235,1085491219751575712),(1236,981870484633411611),(1239,846779546028318867),(1240,3416379),(1241,2580767),(1244,1008886590141939808),(1245,70375724269656),(1246,133605831188693),(1247,28186771550),(1248,9335079445721964413122),(1249,139102986281120),(1250,1139544861244612796),(1251,3481903),(1253,539798683541831705747122258066),(1254,10551947455322220896270),(1255,14765744323),(1256,16980418780),(1257,626465670036407043956284080288),(1258,3449175),(1260,232759326963731751916523438102),(1261,3383639),(1262,2028466290842674116885172300431366),(1263,86441553765684210439553055),(1264,111225898279992691517685777),(1267,139099966382240),(1268,9335079443522806939842),(1269,3416445),(1270,3514655),(1271,309519165923766777377276010522),(1275,14362706006),(1276,14315123807345938333762),(1277,16980418748),(1278,139104395567264),(1279,133606032556210),(1280,8633923006042299809964),(1281,986407080079573139),(1283,968356393055764614),(1284,14430003350),(1289,1032518465624118980718975869026),(1290,3416411),(1291,7158183480144327598234),(1293,138549069357086),(1294,2744607),(1295,316941969755170293510409076768),(1296,123155906568222),(1297,132503701921952),(1299,95668115595310),(1300,1612350795918393382),(1302,80273610948686),(1303,8929278060856559296542),(1305,16309330130),(1307,8486340030308973068315),(1308,4722789838828884639758),(1309,16107962497),(1310,1135030266030686301),(1311,94905289007684416478355482),(1312,1058469622188712090),(1313,3383667),(1315,837756402579128347),(1316,8855274911783164182555),(1319,1693423836353724501),(1320,91270203826323),(1321,1134993975368638494),(1322,1666400589322010674),(1323,32644945066125572801159182),(1324,32340979549718945017839630),(1325,827016490277817630130642173966),(1326,13577312604388730871887),(1327,968376734960574611),(1329,2028466291749516073564784185065478),(1332,38689574254271261716135983),(1333,16241754226),(1335,12483657786),(1336,8264789916147932979215),(1338,990912328639144083),(1339,3481963),(1340,12802463769505168965646),(1341,9335142502164531478740),(1342,109411771653779054783848495),(1343,32644945066126123295170586),(1344,3416427),(1345,133055739748507),(1347,139104597278907),(1348,39881525669779804179596354158934540315),(1350,11544018974),(1352,21270183513565901537832296685938810894),(1355,1053962723422060682),(1357,138554706403406),(1359,1035946125889290374),(1360,1693415589211267160),(1362,8486488680432355401862),(1364,68010157995616555272192150),(1365,3449191),(1366,231455788531816),(1370,8412728726839155589314),(1371,564568668109027016408521334934),(1372,203967997837400),(1373,139104463192252),(1374,68917073721253115616313494),(1375,8412728729038447247554),(1377,206724628742248),(1379,13087531094),(1380,1035925782508257414),(1381,1035923582545551507),(1382,15369715807),(1384,1094498968963571890),(1385,8302007728900605739158),(1386,8892357587952331268290),(1387,73148498426724169733521542),(1389,123709555318944),(1390,123709421101216),(1392,118209446797447),(1398,102815948423322),(1399,133605831098555),(1400,2842911),(1401,138554774405298),(1402,123709823754385),(1404,4722803383716721393696),(1406,9335151508261589835914),(1407,34155069322960336895287313),(1408,2089335797133173826439968242941962),(1409,1292566082363932698),(1411,8634067138824709439682),(1412,133605831123122),(1414,13651113095330943262802),(1415,13356005721448725102666),(1416,8855274904080005603375),(1417,981886983818403975),(1418,267427390608980069483643527194),(1419,32342381650910976496230442),(1420,86441664356061815668711446),(1423,23879015370781403396653070),(1425,134156727894203),(1429,9298172442926029996188),(1430,774706557485211706),(1432,12765561280205473407007),(1434,27918336094),(1436,25569525854),(1439,601703846640862854327546560650),(1442,8523147942366018617478),(1444,1099011912761753775),(1447,134704403030203),(1448,104576031423286146071412815),(1450,118761685926023),(1452,8486475169637500256450),(1453,118211594469465),(1454,128108541436054),(1457,522479686094930008),(1458,139104060407995),(1459,118211594018951),(1460,118761685827607),(1463,94904624852840169098043423),(1464,123709555318943),(1466,1058469622188753101),(1469,28455207006),(1476,846779545893945483),(1477,38689094607384752834166809),(1479,97866602373255),(1481,87971601760395),(1482,69521315274641193637052610),(1483,38689094571355955815170065),(1484,1135040156668960784),(1487,1974499),(1489,9335151511563211866284),(1490,1135028616763613340),(1491,8892321555856643162306),(1495,118761685434451),(1497,8412728724089973784721),(1498,1139543762471190740),(1499,76473265980763713637466300),(1501,8929061897423448850567),(1503,1085497266528649392),(1504,7490215850328657715346),(1505,72846193360509896266252482),(1508,16108036313),(1509,13355929156955920621615),(1511,139104060145757),(1512,16913268865),(1514,16108036305),(1517,15034138713),(1521,131955691233424),(1523,675620217716523094),(1524,57495885677360311363497576222870290458),(1527,837756402579759239),(1530,15033810990),(1531,1053963273782313164),(1532,68727195025496),(1539,725166407867940880),(1540,5940563222603443593246),(1541,1135033558256984169),(1545,1089997561312190569),(1546,103365838373009),(1549,13355924648408021327914),(1550,539769061058762446553242501160),(1553,1139543762806472877),(1554,68917073748281861346967709),(1557,138554706854005),(1559,1859756),(1560,1135040163111411824),(1562,1099011914909573335),(1563,1094495120471548039),(1566,9335142488417951441051),(1568,139103993028781),(1569,12618090910408098652182),(1570,8154424767462272884882),(1572,9335142504363957125297),(1573,8855148803289835233310),(1574,563013181648896060),(1577,1409048),(1578,15704883306),(1579,15302230187),(1581,1409102),(1582,708167594684214036332414230542),(1583,8966144560948835467414),(1584,318540520065172189792365734151937308483598),(1585,1008926170479853643),(1586,264946977058585753522872246294),(1587,139100771729578),(1589,436900847076114464),(1591,15033794656),(1594,711654509138894875),(1595,10603978843),(1596,963872585442344983),(1597,1008885483583037465),(1598,225322920576877649162462814222),(1599,11543904272),(1601,15436447846),(1602,225322920576877649162462814225),(1604,233104854622302),(1608,16913440985),(1609,133603213549707),(1610,103365704155281),(1611,37783101309054662545375249),(1612,86441664302018620140240913),(1614,123705729695886),(1615,264946673646399610962649014289),(1621,7896044218846057586715),(1622,8966135553199758000274),(1625,232750863449850680044907839502),(1630,1085491220019667089),(1631,131955757686870),(1632,76472970819351583693226144),(1633,104576031414278396255363103),(1634,11585037196439035723823),(1638,86441664446142054620454934),(1643,8855419025868774957083),(1645,981870485908709403),(1647,206716776783960),(1650,126457260597387),(1651,2914887322415409610766),(1654,940910601039015798629649203260),(1656,8486204883282321530908),(1658,594245071879327059109264850984),(1660,15302271147),(1662,139104463233197),(1666,47524647393719449444366272648704286752),(1674,94905289007684416478371869),(1676,91282533294843413626478606),(1677,8855491099955487432747),(1679,138554774421676),(1683,41875550106091177529371455989481717774),(1684,1080943080641011759),(1688,47524647472956074956047890093449797664),(1690,102815948341393),(1692,14631141466),(1695,6510288974),(1696,139104463233211),(1698,5801363423756554586020167551287327),(1700,11543519321),(1702,9335142504363957125280),(1704,139103523266732),(1705,139100838912172),(1706,16980074668),(1710,139099832049809),(1711,138546787393625),(1714,708157923351723334167001563167),(1718,255042247670909129261354000398),(1736,119859452289114),(1738,3772919422484454633838669965025302),(1741,1040449725516800150),(1742,5801229708097317585004231766827030),(1744,9298253514867356655794),(1748,38689795628729638756933664),(1750,129206978478166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1305694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b428e85970611 0x11746af82f70712 0x1d243b1861b031a 0xdc4878c0b128a) (w 0x48c47340378142 0x19844ad80c48187 0xea455e40c59912 0x26640418109006a)) (q (w 0x20e0f6812502aa 0x6bc229842b0d0d 0x132409c835911aa 0x14640ce83310942) (w 0x23bc3b88adb0a3a 0x3c41d441178926 0x74408b8ab509b6 0x27c24980831026))) (q (q (w 0x21418487ad04ca 0x1f4c4598c8305ee 0x9419180c511de 0x3160f680b10b7a) (w 0x1e1c085813918bd 0x4ec0e886091a8a 0x1d2413284930106 0x251418487b112d6)) (q (w 0x1f5c17b80850c82 0x31447b88b708c2 0x2842b680c303da 0x1c05883230bb2) (w 0x8401b85bd004a 0x100c30d401f803e 0x1d34041892d1036 0x27c4f084930eaa)))) (q (q (q (w 0x1ed4141826507aa 0x1f6c17b80850612 0x22ec47581ed1a3e 0x7c47e890f1816) (w 0x16f40128323000e 0x8405880a1006e 0x312c21f8794803f 0x24d451c8021902a)) (q (w 0x88c175865a806f 0x1d243ba86d7127e 0x2514239846d097e 0x17ec5fc824d029e) (w 0x20cc3e68c6f0b1a 0x1fb447488df111e 0x60c3c9408391ca 0x2863d987af1732))) (q (q (w 0x284146896f04ed 0x1dd401081af0272 0x19044a286b512d6 0x79c0f780c3926a) (w 0xc0c0e480070106 0x44409e8652818b 0xf5435a8749021a 0x19044a28a390c8e)) (q (w 0x7bc3a5881b0f6a 0x1fe445d87db03ce 0x1c06288eb114a 0x16ec0e4853f004a) (w 0xa8413e40c5803e 0x335c55483f70bc6 0x1d6408587870272 0x190459a80d312d6))))) (q (q (q (q (w 0x79c0f788170f62 0x22dc431800711ce 0x724062890d1862 0x31600f85bf0162) (w 0x21cc1748b390445 0x1262078c8eb0fda 0x23ac3f6887305d2 0x48e2dd80f0822f)) (q (w 0x2fe4065812f0fa9 0x2842bc83d5192e 0x1dd40d784b7148e 0x2514010896b0ce2) (w 0xde01b89350c82 0x1ed4050c13f0c8d 0x22043fc88bb1036 0x7bc2dd8037806e))) (q (q (w 0x94003812303ce 0x16fc06281c9003e 0x26c34640cb803e 0x7bc52488170f62) (w 0x9400388e703ce 0x31406585bf0392 0x324c2d640c5803e 0x49c08f8af3185e)) (q (w 0x32e2dd82af033e 0x128451e836f12c1 0x4fc2c689ef14fe 0x21cc40688e505d2) (w 0xf5469341238fda 0x20546258795100e 0x12c4077412b926a 0x318451f82a111ae)))) (q (q (q (w 0x1a1c4d882e9027e 0x16341ad40ef98ba 0x1a1c54080ef0fe6 0x12c405340ef98ba) (w 0x200440a87dd1016 0x1ec44f68c98814f 0x239c51f81ef0d8a 0x1fd44838a49102e)) (q (w 0x26c0bf412f90fa 0x4fc0f787b5051a 0x33c439413b9036 0x78c0fc88e7029b) (w 0x21b20a9c5bb03ce 0x2c442dd887b192e 0x116a0c1c0250f3a 0x10e415e85ef0a9e))) (q (q (w 0x3bc0c6c4111b42 0x4ac0c185bb126a 0x16ec0e4812303de 0x32c012800702a6) (w 0x4bc058801f018a 0x1c2dd81c902a6 0x7c06280cb004a 0x79c09d412f8162)) (q (w 0x22043fc872f11d6 0x94003812f121e 0x31406585bb0392 0x7c2df80b1003e) (w 0x1f640e587f6818b 0x1f7418f880a825f 0xe6a09dc81b1032 0x5bc2bf8b67109a)))))) (q (q (q (q (q (w 0x297c0e081c5094e 0x8440d4153824a 0xc040614021902e 0xfcc0f58a6a8187) (w 0x30c18482e105da 0x20e01082390106 0x2b6c28e898d07e9 0xec069845d0216)) (q (w 0x42c544403b91ce 0x1ed41768b970c8e 0xec041884b1176 0x1c21e80210472) (w 0x16ec2968153004a 0x20e058801f018a 0x1464250814f1095 0x30ac62a8c6f08ba))) (q (q (w 0x20c69a83f308c2 0x7c2dd8025000e 0x3ec6cd4083818a 0x70433584a714a2) (w 0xea061c28f024a 0xde0108239006e 0x163452982e90eed 0x200440a88190fba)) (q (w 0x2962069c8171036 0x29bc174813f0152 0xa640e78c5518b6 0x2ad4569414f8506) (w 0x60e1f58a091766 0x22e409780ad11b5 0x127c62689090fee 0x2fc03484a100ca)))) (q (q (q (w 0x12c28c8451011e 0xafc09380bb0aae 0xf145ea81830216 0xbfc134820b0056) (w 0x940a7830905c2 0x183a05dc0c30a5a 0x4fc14c812f907e 0x22043fc872f1096)) (q (w 0x30c01b80d30176 0x2c4062801f01e2 0xde0418025000e 0x20043ee82e90275) (w 0x16ec01b40839036 0x29c40b4037803e 0x23ac09188e6814f 0x2c59f8b668177))) (q (q (w 0x32442fa40d380ca 0x1dc4158845b0aa6 0x34c5f3841514a2 0x4940e081c500ca) (w 0x325c3ce40d3887a 0x3bc078c87b10da 0xbe0538935005e 0x12dc18483e718b9)) (q (w 0xbc077c2831622 0xbe49a80a70472 0x22ec3da811911b9 0x243c48587f91036) (w 0x16ec0c6402f805e 0x21c40e580ac8247 0x1f8c43d87c110da 0x268c1e08cec831b))))) (q (q (q (q (w 0x67e343868b13d6 0x6340cf89a90365 0x146422984a10666 0x545d98ab5081a) (w 0x49c025808f017e 0xf141f581830216 0xbfc134820b0056 0x29c0a7830905c2)) (q (w 0x12e01280070176 0x1a1c17089b1059d 0xa640b381890612 0x206c3ed88dd027e) (w 0x22043fc872f1096 0x34c091802f0096 0xdc2dd80cb004a 0x16fc062801f0162))) (q (q (w 0x245464b402f803e 0x239445688e70f52 0x2fd400388eb006f 0x1ea2025c1ed03d2) (w 0x239445688e7192e 0x1b5464b86d0814f 0x107402b801b145a 0x191a00dc0a70926)) (q (w 0x22ec3ed87b503a2 0x4e40b281610036 0x99412d811b033a 0xc24141829f0042) (w 0x12c012800702a6 0x7ca00dc2ef0b76 0x29e1f98c6f08ba 0x94003801b010a)))) (q (q (q (w 0x2c42dd80cb0096 0x148a00dc02f003e 0x8b416485650cae 0x9dc0d78615045e) (w 0x1d64088810d1306 0x28e435a896b0ec6 0x17ec3208945166a 0x24542dd80ce8097)) (q (w 0x7a443988eb11ce 0x1c017801f03da 0x2f9a05dc01b004a 0x4940aa81c102ae) (w 0x1f5205fc43d051e 0x226447889090096 0x7ea025c505107a 0x24d4078804b0a0a))) (q (q (w 0x174414687b28097 0x74401d404b8096 0xda01dc7d70f62 0xde01280070096) (w 0x22043da828d0a09 0x8401d80371216 0x2fc003853f126a 0x2ec01280b1005e)) (q (w 0x7c2dd801f0036 0x2ec00380a68043 0x8404280250162 0x8600f85bb005e) (w 0xd2c5e485550581 0x2f9c5b3839b043a 0x5540e08157038a 0x205a01bc43d024a))))))) (q (q (q (q (q (q (w 0x74463e403b8256 0x1cbc3ed87b511ba 0x2a44438404b9102 0x29e43d879d10da) (w 0xea455a875d0661 0x2bcc20a82bd0212 0x2fe30683230bde 0x24ac50a848b11ad)) (q (w 0x6cc25083c50d0e 0x262c09c81a10a3a 0x17cc0ce810907ee 0x124c08582bd023e) (w 0x116c2f68550818b 0x183405f854f018a 0xa7c132820b0926 0xdc49a85bb0602))) (q (q (w 0x14462a40bf8246 0x14617082f71b22 0xc22062c24f0661 0x5340538051017e) (w 0x1c01d8123126a 0x7c2dd80b1006e 0x54458a4051804a 0x1ebc3d382e10b1a)) (q (w 0x2c44694828d0612 0xec09180510506 0x7c2dd80b1006e 0xa340254051804a) (w 0x48c49a80510f6a 0x16ec05880370076 0x327a025c025003e 0xbdc0e883090506)))) (q (q (q (w 0x11843eb87b111b2 0xec025887d120e 0xdc2dd80250246 0x295a025c0b1003e) (w 0x5441bb8a7f1272 0x316c69c858d0152 0x29bc230884b18aa 0x12c0428a8d0246)) (q (w 0x2ec01085bb006e 0x7c058801b004a 0x6e00f85bf005e 0x34a00fc28f0cd5) (w 0x11745d74021806e 0x17ec290894d0ae2 0x1c47188e911ca 0x2c4092801b0b6a))) (q (q (w 0x1c406402f804a 0x1c4754037804a 0x7c4017804b90ce 0xad40b9813a805f) (w 0x13c11e8b0105ae 0x47c19986c912ba 0x93422a845316aa 0xc0c4a68a8d08ba)) (q (w 0x177c15080eb07ee 0x200c5298a2f0bc2 0x204c40a880f1032 0x16d40128b350eb2) (w 0x1bca028c01b0162 0x2162fd8bf908ba 0x102c0688ad50bad 0x7345358aa915da))))) (q (q (q (q (w 0x28245ae808511f2 0x28e40d7810b0272 0x1441838303126a 0x1d644bb89ed0392) (w 0xbc0f38025166a 0xaa2028c01b0162 0xfdc2f285710bfe 0x4f432b8aa90d72)) (q (w 0x42c07081110272 0x148404d8a39035e 0x206c3ed87b5096a 0x242c48287f91222) (w 0x1d640288849114a 0x944bb8b3513da 0x16d4161802f03ce 0xbe0e4801b0162))) (q (q (w 0x6bc08581390109 0x26c4f687591472 0x1ea44748977166a 0x12c0128037000e) (w 0xbc0f682ef03be 0x1822017c1c90162 0x117445684550216 0x1d642ef83f717f2)) (q (w 0x239459a85fb0a42 0xdc00388e311d2 0x7bc0f1804b004a 0x2c42da81c9005e) (w 0xfdc5ac402f8036 0x11742908571134e 0x31545358c2b1906 0x120c01bc3f3041a)))) (q (q (q (w 0xbc5118383000e 0xbe00d80b10b6a 0x15f409c83f701fd 0x14841188a3f0ae2) (w 0x2cd454086410cca 0x1442da88e480a3 0xba408b8c4d0942 0x238c47487ed0bf6)) (q (w 0x79c0ef88730096 0x20da042c025000e 0x2fe430a87cd08da 0x17842be8393054a) (w 0x14841188bcb0b22 0x20cc47488e50bf6 0x21cc02588e3111e 0x2a044a28763000e))) (q (q (w 0x29e0128b350eb2 0x20c17481bb00a1 0x200440987dd102a 0x42c4a140518bf6) (w 0x2fe422e80511b3a 0x146012897713da 0x21fc4848d151031 0x190433280510fee)) (q (w 0x72405381ed004a 0x206c24287b48107 0x7bc04188810ff2 0x25dc4f680a703da) (w 0x2142da81c9004a 0x20e017801b0162 0x4fc0e5839d035d 0x19a4637408590e6)))))) (q (q (q (q (q (w 0x27b43e680850fda 0x6c003880d12ee 0xba40dd8480810b 0x204440288191036) (w 0x2422053c8010fba 0x2ee3fb887f1a2a 0x9405d823900a1 0xb840dd851a80a3)) (q (w 0x2ec028891907e2 0x29c3208665004a 0x21400d85b50cf6 0x9404180b10cf6) (w 0x2a445d4051805e 0x1f6c09f8167035e 0x29c02888810ff2 0x21400d897713da))) (q (q (w 0x20c01780250cf6 0xdc05840518162 0x2142da801b0cd2 0x2c401780250cf6) (w 0x16dc00d808300a2 0x2b44467402f8036 0x29a430782a10292 0x1fb447282e90462)) (q (w 0x1c36f88730096 0x31d43074037804a 0x205440582e90462 0x12e40087dd1036) (w 0x1f8c3ce809b1399 0x24d462e405190e2 0x7244bb89ed00a2 0x79c02581e703de)))) (q (q (q (w 0x65c4de87888107 0x79c04180858822 0x2c42da86df006e 0xbc00d8147004a) (w 0x29e62f88ce8107 0x42c0d784f50272 0x26c4bb8a3913da 0x21cc40688e10f52)) (q (w 0x20c0f681e903be 0xbc0a38025000e 0x20e0e4801b0162 0x71456585370b05) (w 0x10f40928ac70382 0x69c51f87928177 0x21c0288c5d0136 0x27b433284b51a62))) (q (q (w 0x12c11c89770c82 0x2efc13582fe8097 0x12c48c829d07e2 0x214012803703aa) (w 0x16d436f80830176 0x2c4017801b028e 0x4e4141812e806f 0x8c409281c1037a)) (q (w 0xa84579404b8c82 0x19043328b6f010b 0x2b4451980bc810f 0x2a340438d390822) (w 0x19a45378c550096 0x1b7c0128083006e 0x2c401785b5028e 0xc10b402f8036))))) (q (q (q (q (w 0x7dc33686b70d36 0x14bc2998bca8007 0x94c15a82210006 0x260c5b782cf04f6) (w 0x2a044e380378462 0x544343868b1362 0x6c2db802e8107 0x9b200dc01b0b72)) (q (w 0x34463382bd187a 0x97c4498abb0b56 0x354a017c2f113f6 0xbc41a8802f01ba) (w 0x21e00d81810036 0x6b409080f50369 0x92418b877303fa 0x1b7c16d85f700d6))) (q (q (w 0x16d41578973012e 0x6c17880871a82 0x2c61788c48810f 0x97c06881b7046d) (w 0xc1c17889fb1576 0x28b42ad88428177 0x2fe36886cb1372 0x25a431d85f909ed)) (q (w 0x4540f880270322 0x2f6c05f800f015e 0x19404789af0392 0x2be26380a4804f) (w 0x19401381ed02ee 0x162c06889af046e 0xc1c55d8d5304be 0x6c17889fb0176)))) (q (q (q (w 0x30f424a4027810e 0x3446338237057a 0x27ec0588abb04be 0x3532058c5bd05e2) (w 0x16f417880b1004e 0x354a013c01b010e 0x16e401389730476 0x9e00d82f1010e)) (q (w 0x20344c1829914e1 0xa0c4398c6f11ca 0x2c64c28814810f 0x4940f68d951519) (w 0x7240a28c6f0216 0x342e080dd000e 0x2ee00d8027004a 0x156c3a487630731))) (q (q (w 0xa0c2308c83128a 0x170406e80bb0612 0x72c02140bf8036 0x316c54681cf0152) (w 0x32e537804398a6 0x2fc17d80bb0cf6 0x3400d85c101ba 0x65a05dc027004a)) (q (w 0xa845b740bf898e 0x2fe20880be819f 0x204c3ca8093100d 0x24c43640d3902e) (w 0x17e4096409390fa 0x31bc3d4892500fe 0x78c0fc88e7115a 0x42c15940e183ce)))))))) (q (q (q (q (q (q (q (w 0x25ac4ef81b1119e 0x1fc2fc86150ede 0x203463789250152 0x3ae43988e7115a) (w 0x30bc29d80bd0be1 0x34a078c07f0c72 0x24c3ce40d39896 0x25405f40939622)) (q (w 0x25e462e4095898e 0x191c3d640938126 0x24c07ac8b3146e 0x254049c93501a6) (w 0x7b40f780f10bf2 0x1c2e080e101d6 0x2ec0138025001a 0x38618181c90036))) (q (q (w 0x1e5207fcacb0065 0x8e40ae87dd03ae 0x1f3414c8c7a822b 0x3ae4068c6f01d6) (w 0x1c9c09f810b05a5 0xa6453781cf151a 0x9400680950126 0x58c1068bb28127)) (q (w 0x137431e851b05fa 0x73c0e58a8c812b 0x45e08a829918a6 0x181407580950126) (w 0xc2407885f90a7a 0x38407f85c1000e 0x9c012800d0176 0xbe406540938036)))) (q (q (q (w 0x38407f809305f6 0x6c012800d0176 0x39c4734093804e 0x79c0f18bdb09da) (w 0xc4464140958392 0x279c62989f708c2 0x24c00d80950177 0x32e0838c6e812b)) (q (w 0x38615b87410641 0x39c3a088890f59 0x39e5ed89771342 0x17fc4a883d919e9) (w 0x1ec42af8561149e 0x39c480890d11ce 0x26fc49686811376 0x93407081e917b6))) (q (q (w 0x27b40e48bdb0196 0xbd41a040cb92ee 0x191c088810d0122 0x2c6462e84730b02) (w 0x1f244e285211956 0x232c40487e90f4a 0x247430a82ad0bf2 0x156c32c810f1236)) (q (w 0x7bc15b832101c2 0x2aac18180cb03da 0x25dc4df89ed125a 0x72404a80270036) (w 0x32e6b288068123 0x24604985bd0121 0x1572016c02d1885 0x32c5b1833b0bf2))))) (q (q (q (q (w 0x7a407340e18642 0x27b436f81c901c2 0x2312073c9770e06 0xada073c0e70e82) (w 0x25dc4b489ed03d2 0x72407388e712a2 0x1c0c07040e797b6 0x191a070c97713da)) (q (w 0x202445487a51956 0x1f5a070c0e101d7 0x232440b8a491716 0x7b436f81c901c2) (w 0x2442de80e703de 0x3860138093012a 0x1ee43c880a10f6d 0x25dc4f684690196))) (q (q (w 0x7bc07080eb0cb2 0x2442de80e703da 0x25404980270392 0x246049801b0176) (w 0x1e1429085fd0449 0x320c5358c550ab6 0x20e444a8828812b 0x159460985ff0bfa)) (q (w 0x9344dd894d0e82 0xe541e883dd012a 0x337c0ed8af912a2 0x7244df8aab125a) (w 0x20da04ac091087a 0x26ec4a68a4f0bfe 0x1d8c1ca8461049a 0x239c4a28af912a2)))) (q (q (q (w 0x210444e8901121a 0x72404985bd012a 0x36a43a088b2812b 0x65a05dc1c903b6) (w 0x7a40f189750822 0x2be44a884a112d2 0x72404a80bb11ce 0x2442de86df004e)) (q (w 0x1d0423040958126 0x24c04a89e71906 0x14842a340958036 0x11643ec87d50666) (w 0x2042a340bb824a 0x1f5458c85210216 0x117405b87b90fb2 0x42c5cb86d88103))) (q (q (w 0xa4635845901ca 0x15240ac87910666 0x20429081e90a8e 0x1ee43ec87d50f9e) (w 0x117421e855b0176 0x11bc23584710392 0x2cd4540897713da 0x1f0449389bf1556)) (q (w 0x2442de809508e2 0x6fa040c0270126 0x1fb4467813909a6 0x20341be835f05a6) (w 0xccc22c810b024a 0x1d6455585470f9a 0x2cd44df89ed1502 0x2494474852112ee)))))) (q (q (q (q (q (w 0x20443988e311ca 0x16f40e4809508ba 0x9c00d80930122 0x162c56186368103) (w 0x34fc2848a5d0942 0x2dec4d0892d0cc2 0x6c0e48977137e 0x3dc46740b78ab6)) (q (w 0x11643bf84110666 0x22b409281e308aa 0x318c1e483bc8177 0x193c208833313f2) (w 0x444051845508b2 0x2c640d7810b021a 0x20cc44788df027e 0x42c05340a3915a))) (q (q (w 0x191c5cb813902a2 0x28c3f681e90f52 0x11b423980bb101a 0x25dc4f686eb0f9a) (w 0x238443988e5115a 0x72422e85bd016e 0x2b4415e84548147 0x28c49340a78822)) (q (w 0x24c04880270102 0x352441a4081812a 0x254494808113ce 0x6c04982710c3e) (w 0x25607a88128103 0x7b40f381c90e82 0x28e013808103de 0x1eb446a81191165)))) (q (q (q (w 0x2de47f88130fe2 0x2962d782f90149 0x2cd443881391425 0x148443681190c8e) (w 0x21ec40087e30f3a 0x7b40f381c910fe 0x24c2de808103de 0x160205dc0270036)) (q (w 0x201c63a83770e8a 0x32e40a880b145e 0x107451480fd12f9 0x115422c84eb0666) (w 0x32e065814b0216 0x2f8c2e3858b1769 0x32c2638517078a 0x27b43878aab0cc2))) (q (q (w 0x2ec4bb89bf16f6 0x7b40f381c90ab6 0x28c22e808103de 0x6c04980910b7a) (w 0x79c0e48027012a 0x25604081ef03da 0x1e74438811910d9 0x2ee43d88010fc6)) (q (w 0x31d41bb83d517d1 0x20543ca880b100e 0xa044cb8ba28197 0xb0418383030e2e) (w 0x11641998a29041e 0x3174085808f08aa 0x1c3c55580cb0296 0x25dc4df89ed0dd6))))) (q (q (q (q (w 0x16f422e81c90176 0x25405f80b70036 0x79c0f681ef0146 0x2442de86df004e) (w 0x256040801b0126 0x47c26384d50839 0x117422c84530a32 0x14842c089bb0666)) (q (w 0x2aac2ad8c5514d6 0x52434f40a3937e 0x128426e8d39039e 0x1d0422e8519014e) (w 0x25dc38780a318b6 0x279c6418c5514de 0x16f436f8027012a 0x20400d80930122))) (q (q (w 0x2564f384608123 0x22dc04a81ed0045 0x204048897713da 0x206013801b0126) (w 0x49440686091159 0x23840e4843b0216 0x1c040801b001a 0x27f46374091804a)) (q (w 0x1c040801b0122 0xce44004091804a 0xb8c08182b88127 0xe4c27785ff054a) (w 0xa241188bcb0afa 0x1ee43ca8a2f050a 0x1f7440c87fb102a 0x187c49a8d9d0162)))) (q (q (q (w 0x79c0e480250b86 0x2a042da81ef03da 0x204c58c87f0812b 0x27b435a8093012a) (w 0x25dc3208b350216 0x724012800d03b2 0x24e0f381ef03da 0x2f3a028c0511001)) (q (w 0x29f40a4869f0b16 0x31743ee880b0606 0x2a04698836900a2 0x25dc59a89ed0e1e) (w 0x7bc49a81ed0392 0x7b404980bf03ce 0x342da86df03ce 0x9c01280810036))) (q (q (w 0xddc62d40518122 0x15f42c5819b1a72 0x320c53585211796 0x24e2da8c550462) (w 0xbec16780bf1351 0x260c141830905c2 0x2a340498c5b0152 0x12c35a86651502)) (q (w 0x29bc1188641166a 0x24402889fd18aa 0x9400685b50dbe 0x16e404080270036) (w 0xdcc50f40278102 0x155c32d86d70666 0x15942b185ff0bfa 0x210c27b82bb0ab2))))))) (q (q (q (q (q (q (w 0x214c4328c6707a2 0x218c430874f10b2 0x98442d881d109e 0x224c006858b049a) (w 0xbc4296802f1576 0x146013801b0b76 0x153c12085e708b5 0x940038891035a)) (q (w 0x92457e835100a6 0xabc4b982db00d6 0x9c2dd82f100a2 0x260a028c1c90036) (w 0x78c0fc87a9013e 0x233c10786dc80a7 0x18244bf827b0216 0x1ad4029880d0152))) (q (q (w 0x22b44bb864113da 0x21cc11888e10392 0x1aca029c025000e 0x1dfc208809f18c6) (w 0x78c0fc82050f52 0x20645688e7024a 0x246054808313bd 0xb3c16882e30005)) (q (w 0xa1c0f487ed027e 0x271c13b828b122a 0x25ec343868b1362 0x1044102810b0362) (w 0x20340548091119e 0x14c2ec88ad0102 0x101443988df0462 0x94003800d11ce)))) (q (q (q (w 0x9c29f81c900a2 0x25c62440038036 0x21a028c2f10612 0xbe432083090d6a) (w 0x31ba029c00718de 0x5ac029408185f2 0xc0288025001a 0xe00d80270b76)) (q (w 0x215c089809d0059 0x1f843df87ff0f36 0x2154165885310ca 0x16ec079802f001a) (w 0x79c0e4801b004e 0x14e00181ef03da 0x46417c80af10e1 0x1f8c3ce8a6f10da))) (q (q (w 0x21e43e887b1002 0x5fa022c6b10089 0x24e49a8a471a52 0x1ad40d784b704ed) (w 0x1144bb864113da 0x11601289350462 0x20543f980a10f5d 0x21c022c045116a)) (q (w 0x7b40e480270b76 0xc0f3801b03de 0xdbc57f409580a6 0x131c24d84970272) (w 0x21b408c88710822 0x20043f187c10f3a 0x125a050c87d10f6 0xddc4058411098e))))) (q (q (q (q (w 0x302462586b306de 0x7bc49a8817100e 0xb143d340a383ce 0x90422d40a79352) (w 0x126c24b854f00da 0x2be20884c7017e 0x24c04880a711b1 0x7b40e482310146)) (q (w 0x79c0f789350bb2 0x85c349873e8123 0x9e401489170aca 0x8b41b889e10b96) (w 0x2bfc33089c70e12 0xa341ea8c850053 0x1f543d781510d16 0x34c448388b5102a))) (q (q (w 0x284057809111ae 0x940068095126a 0x79c0f681ef00a6 0x16ec29f861f0392) (w 0x14e001801b004e 0x3574596804b18a9 0x49400f88c3094e 0x6c2dd8025001a)) (q (w 0x1374043401f804e 0xbe418482e50532 0xbec172408794de 0xbe464a409189ba) (w 0x24c08a80448127 0x7c04380910086 0x14c02880250006 0x7e00d80270b76)))) (q (q (q (w 0xcc20a8d9b14a1 0xe9c55a4043824a 0xbec28c851b0c7a 0x24c537404589ba) (w 0x21dc43580450142 0xddc35940458b76 0x1e54625880b07aa 0x21e49a8817100e)) (q (w 0x21c07789a902fd 0x1a2a043c9350462 0x26a41ea8c850052 0x1ebc46b8d3101de) (w 0x241c45a88150faa 0x187c0578115010e 0x10c49a80450a7e 0x14c0288025001a))) (q (q (w 0x7c00180270b76 0x175431e40298036 0x137417d851b0612 0x72c0418c5c810f) (w 0x314c5468d390152 0x24c62a8c5b039e 0x11404380af0052 0x3400f85d90086)) (q (w 0xc0298051004a 0x6c01385bb0a7e 0x9c2db80270b7e 0x3608987d68007) (w 0x170200fc11f1405 0x14343114027870a 0x5cc013824509a2 0x6e450340278a56)))))) (q (q (q (q (q (w 0x15141e1402982d2 0xcec45c404384f6 0x11644b84471206 0x14e15887730bed) (w 0x2b22041c77315ad 0x16e456b40918b72 0x10f40b68028812b 0x3e407d85f68053)) (q (w 0x28e1528b008143 0x22aa053c27f02f5 0x2c663b880b09f6 0x21a05bc16f1185) (w 0x163400e408783da 0x63c13f8bee803b 0x2a5c310863d13a6 0x11dc55a89370c1a))) (q (q (w 0x30d45778a3308ea 0x2403d8411186e 0xfd205dc0a7001e 0x145c20583491766) (w 0x1ec55a8bf708b2 0x2b842e040bf801e 0x12745f7818f187a 0x18841d383a30a36)) (q (w 0x274405f832b176a 0x29c093807b098e 0x22c205fc6df0176 0x109a065c81109f6) (w 0x2ad45aa84590816 0x22ca070c00f00f6 0x72072c81309f6 0x22dc54d88bb1a52)))) (q (q (q (w 0x2bd401d84fb116a 0x2d5200ec07b08ba 0x394093801d1136 0x3842628bbb144e) (w 0x2c03d80bf0196 0x1b7c05d80a7024e 0x2ec01780a6803b 0x121a017c01d0dbe)) (q (w 0x2fe31f8c311572 0x206440a8a530d81 0x22e454d86c081cf 0x290c07384fb116a) (w 0xa8405f8aa10ec6 0x39422e85c115c2 0x205c27d88b6817f 0x2adc16a849c81cf))) (q (q (w 0xd416085c115b6 0x131405f84590072 0xbc06580e10656 0x29c093807b003a) (w 0x261a00ec6df0176 0x86405a821f02de 0x742e081270016 0x7636f80bb014e)) (q (w 0xbe3dc84fb0f8d 0xc1c5df85a90e4d 0x14041f48127064a 0x384195800f098a) (w 0x1ec06580a7024e 0x2c203400f803a 0x3c36f80bb024e 0x29c00e807b0b72))))) (q (q (q (q (w 0x742dc800f016e 0x3e053812700f6 0x14b42ab85b71791 0x15c1a2834b0822) (w 0x3e053800f043a 0x10445ba8a3301c1 0xbdc1d4401d80f6 0x1ec0f687270212)) (q (w 0x3845208bef0656 0x3c005807b0196 0x38201cc0a7024e 0x168c26840578196) (w 0xcb439340b5847e 0x49c00e837f016a 0xe402b800f014e 0x3c2de80a7024e))) (q (q (w 0x2c400785bb04fe 0x9fc058400f84fe 0x1b2427d8a2c803b 0x17dc15e8a9e8073) (w 0x22ea02bc411001e 0x12a205ac81b09f6 0x8041c28497098e 0x2dd455a800f0ee2)) (q (w 0x1ec02b83190dbe 0xaf405384111466 0x1b7c5ba8ab508aa 0x28cc03d80570632) (w 0x17da05bc0a70822 0x7205dc2b1082a 0x3c01c401d816e 0x2fe08f8aa4816f)))) (q (q (q (w 0x2c40bd800f016e 0xccc1fb8b5a816f 0x24b42c08b0d0c26 0x1dd43bd89211486) (w 0x3862ad85210c7e 0x113455a86210199 0x3ae03d84c713a2 0x2c1c20580a51769)) (q (w 0x694052c07b098e 0x1ec26380eb0a2e 0x740bd80b7002a 0x2ed42d5801281d7) (w 0x131c4e88015014a 0x3ac54f840b00f6 0x5ec00e80b7001e 0x159c024836c81d7))) (q (q (w 0x38607080468093 0x2ad4077c381092d 0x3c600a807b089a 0x1484079c4fb1171) (w 0x1d2439b8b0f145e 0x3d631f858d0b8e 0x3de40a84fb1169 0x2c32079c0f31031)) (q (w 0x125c52180fb87ee 0x3d42e3836f0e92 0x163431f855b0bf6 0x145c1e280f301ee) (w 0x2d407380e500f6 0x2dc0bd80f101eb 0x3fe00e80eb0196 0x3d422e85fb0165))))))))) (q (q (q (q (q (q (q (q (w 0x3c07f8a9f07ee 0x3ac05a80e702f6 0x39407b801d01e6 0x12842fd80e08167) (w 0x3dc00e80f30166 0x39407380eb016a 0x168400940b382f6 0x131c24e806b09a2)) (q (w 0x32c1c2801d00f6 0x132a070c0b70166 0x145c1e2855b0bf6 0x16f42c5808301e2) (w 0x125c24e806b09a2 0x3c03d863f01c6 0x39c07280cb070a 0x38405a801d01e6))) (q (q (w 0x20e0bd80b70166 0x18fc3138aad0ef5 0x114402440e38ab6 0x1344035849f03de) (w 0x39428e80e30b16 0xcc455a84a101ce 0x1ec2618015098a 0x440138ad70196)) (q (w 0x3c1c280830b7a 0x2d400e80f30bf6 0x5ec05b80b301c2 0x34a434281a881c7) (w 0x24d406984fb148e 0x38c1e28bb3022a 0x5431f855b0bf6 0x3cc07380e50196)))) (q (q (q (w 0x1ec26484c3016a 0x9c56b810b144e 0x2dc04185bd0022 0x3c059801d01c2) (w 0xc4c229401d8162 0x1bec4e24027862e 0x20e26380cd04d6 0x12742098069140d)) (q (w 0x4940148a9f038e 0x7613f801c80d3 0xa609280291185 0x2ce1c081730939) (w 0x145c0788ab515ae 0xe400a80cb00f6 0x15c2dc800f017e 0x29c058801d173e))) (q (q (w 0x28fc4d981a8816f 0x201c3f3886d148e 0x9540a180a281a7 0x261427c8cc51796) (w 0x1ad434186650e6e 0x84c10887810eea 0x1e5417483b70c56 0x200c3fd87dd1002)) (q (w 0x24d406984fb101e 0x254085802f03de 0xe4027807b0c7e 0x16e4513800f017e) (w 0x16d407b80e50a42 0x3cc05a85fb0392 0x2c400e8b9f00ae 0x1d5c360402f814e))))) (q (q (q (q (w 0xb7c16e82a105c2 0x2f416d40958c7e 0x290c3ba872105c2 0x8f424f83f7161a) (w 0xbc0b9809500de 0x2d455a851d0bf6 0x128426384c50992 0x3dc02b80f3016e)) (q (w 0x1ec00e85b5173e 0xe400a80e50196 0x3c05380b1017e 0x2ad45ca402f84fe) (w 0x2fc01c801515aa 0x29c00780cb0162 0x7401783e907da 0x1a4566405780f6))) (q (q (w 0x2b1c22c8ab50a1e 0xfa41a68057024a 0x29c21e802f07da 0x76007807b003a) (w 0x5c407c80af0aa1 0x125c0368039023e 0x3c03d84110936 0xe2017c0a7003a)) (q (w 0x20c1d189470026 0x2ad423a800f14f6 0x32c05389cf0a2e 0x1ec28d81ed005e) (w 0x34a4187886c805f 0x4ac27d8a470fce 0x2d449a80f701ce 0xe42098a7480af)))) (q (q (q (w 0xbc02b40698166 0x289c2dd81ed03de 0x1a428d801d0b7e 0x1ec4e78517156a) (w 0xbe00780a70196 0x1ec0f7827d00ad 0x1dd45218a550542 0x3cc1fb8a83008e)) (q (w 0xcc41a3891308a6 0x29c00e8511004e 0x128407b80e70196 0x2d426484c3098a) (w 0xe2023c07b098e 0x200200ac0150032 0x2fda00cc86d09f6 0x11c513406f81de))) (q (q (w 0x742df85bb0a3a 0x3c00a84c5156a 0xbc065807b014e 0x29c007807b0052) (w 0x1ec2ed80b08053 0x2d14160402f8052 0x10744c3801101fa 0x144422a8a83085e)) (q (w 0x74007807b03ca 0x29c01480b1024a 0x86c0614047805e 0x1945038a5114be) (w 0x3c02381c1038a 0x29c01480b1024a 0x197c0584047803a 0x297c01040838052)))))) (q (q (q (q (q (w 0x11dc03289c1140e 0x20c28e81c1038a 0x2b34007807b008e 0xa40588ac7024a) (w 0xbc00e80a7087a 0x842db801c8043 0x1e8c27d87948043 0x2fdc1c284968053)) (q (w 0x130c205801f0072 0x2c400a8331156a 0xfb41f4817b0196 0xbe010800f00f6) (w 0xec02b84fb02bd 0xd8c2ab403b8162 0x9e41fa820f068e 0x1d5400c86b50166))) (q (q (w 0x24d414685cb1256 0x16342058bb30052 0x289c07b852d00de 0x7c2df80390b76) (w 0x7403d863f0a2a 0x32c0bd8021078a 0x39c00780150162 0xea023c0b5005e)) (q (w 0x11d455a8bb300d2 0x266c28c85bb144e 0x8400e807b0b7e 0x2c4065817b005e) (w 0xee023800f002a 0x18fc2e5858b14f5 0x2ecc014828d078a 0x7c01c806f0816)))) (q (q (q (w 0x8406585bb0a2a 0xbc073800f002a 0xec03d85bf144e 0x11e00e817b0162) (w 0x260c00c80b30149 0xa3402387550d6a 0x102c5d98029126a 0x145400f803900de)) (q (w 0x3c00a80cb0042 0x16ec07b802f01ce 0xec03d85bf144e 0x6600e817b0162) (w 0x146455a83a70199 0x8403d803b0032 0x3c00a80cb02f6 0xe455a801e8033))) (q (q (w 0x126c24b806d073e 0x8403d80190822 0x5405880cb02f6 0x16ec07b4019801e) (w 0x3cc513828d0b0e 0xcc401483610b7e 0x131426180b51766 0x39c00c84a1098e)) (q (w 0x5ec06580b1002a 0xf1400e800f00f6 0x3e13f802f0042 0x1c5455a841116e9) (w 0x2fda00ac47513a2 0x1e3200cc32b081e 0x227c198401d823a 0x10bc5ac401f91ee))))) (q (q (q (q (w 0xa60f3899a8043 0xbe3248643121d 0x242c45d869f11b9 0xee0c988dc8073) (w 0x1162023c3a1070d 0x20c201ac0350062 0x1b2436a8a2d18ca 0x122a02bc10b024e)) (q (w 0x2bc4032c00f02a2 0x29e434f406986be 0x1eac0a88377013a 0x234c458881111e6) (w 0x3c1e28ad507e2 0x1b40f6851c80db 0xd32036c4d70942 0x4944c38459006a))) (q (q (w 0x1be5e88002806b 0x3c1bb8c75123d 0x20e017800280f7 0x205a04ac00f0005) (w 0x252051c8d91986 0x7844d340a58c86 0x8427340a790a2 0x865d28b710b6e)) (q (w 0x23cc47e86430095 0x940f38021014e 0x862da800f0b72 0x8541fb85b716b1) (w 0x25b451f86c50e1e 0x1f9c66d88b50b72 0x12e00788bb1156 0xc2203dc23100f5)))) (q (q (q (w 0x12d4170828303de 0x25b403d80a91306 0x1c4435a896b0b72 0x237440d803b0d3e) (w 0x128402580a51216 0x12e2da8ba50042 0x8402585b500d9 0xc9419384e28043)) (q (w 0x1b6007806e8097 0x2bc434f40218042 0x29e51980c480df 0x147c33280cf0be1) (w 0xddc34f873d0e22 0x192404a40af82a2 0x860528021121e 0x11fa058cb511029))) (q (q (w 0x28c483404b8096 0xb4428f80848147 0x16e4012872f0afa 0x3c485803b0586) (w 0x1c343328a770106 0x242c01c83770e22 0x3c01d88dd1176 0x2162da80828073)) (q (w 0x842508c250072 0x12c00780a511fa 0x201a010c0210866 0x147201cc8ab00d2) (w 0x339422c404b87de 0xd601a812502fa 0x2c600780650161 0xf1a059c3250e61))))))) (q (q (q (q (q (q (w 0x2bc40640b5824e 0x2be47288cf115a 0xddc11882e1123d 0x1fbc47986390292) (w 0x3c29d88d31162 0x2fe32580ae816f 0x10544e08003006a 0x2dc2db86df0bde)) (q (w 0x8416185b9004a 0xb4201ac00f0942 0x199469880c38462 0x31d4245871112d6) (w 0xb42062c00f0586 0x8c44d48c5d1366 0x24d406288d71016 0x269c0e481e703de))) (q (q (w 0xa841fb80350166 0x16dc36f85f10bde 0x3c25085b9004a 0x7c3248002806b) (w 0x7e00784d909aa 0x7c062ca3b0005 0x32e0078021006a 0x22da067c231162d)) (q (w 0x192448340d38c92 0x38e32488d881c3 0x3960f381250b09 0x1b7a073c2c3003a) (w 0xc9c19285ef014e 0x7bc18d8048814f 0x2e8c18480710a26 0x268c16682e10c72)))) (q (q (q (w 0xddc388870d0cca 0x3c2508c750162 0x147c06780248093 0x1c600785f11692) (w 0x1f401285bf0091 0xb3416882e10462 0x199403882a103fe 0x38c63a80b10e22)) (q (w 0x34c07080a707ee 0x5e40018771016a 0xd406580b301ce 0xb0c02380210942) (w 0x77c18e4035801e 0x2fc003404785f6 0x16e40128047015e 0xbec31c84dd0942))) (q (q (w 0x31400780350042 0x3c010803509ba 0x11e32588ac806b 0x204a024c64b18dd) (w 0x8c41bb80cf0086 0x268c6828369035e 0x1c4438686b512d6 0x24d41618c750916)) (q (w 0x1a469c4043801e 0x288414d811707ee 0x2edc4e08bbf16b2 0x16dc001862f0942) (w 0x18cc21d81250216 0x8401a853d0b72 0x1e40c34069801e 0x1adc2368101183a))))) (q (q (q (q (w 0x88417182d10c32 0x32cc33f89b1125a 0x1a1c344897b02fe 0x1f2c66682311352) (w 0x235c3f5880b0f4e 0xfdc021803911a2 0xa6c2eb855906ba 0x15c49a8013049a)) (q (w 0x2b544d381c903de 0x494034834f0166 0x1dc42db843b0216 0x176425085b9004a) (w 0x18bc302853d0bf2 0x4e0078021006a 0xd429e89c10189 0xe600780210026))) (q (q (w 0x7401c80e50165 0x192440b401d8586 0x147432480228087 0xb0c632810b131a) (w 0x14745d981148047 0x1c444b580230392 0x38c02183771662 0x2cc00180d301c2)) (q (w 0x1284009801d0072 0x8401a86050a7a 0x192c4674013801e 0x8e14d85d6803b) (w 0x17dc1ae8359017a 0x1e3a01cc5b708a6 0x7400780b102a2 0x2884054803907ee)))) (q (q (q (w 0x9421d810b024a 0x28ec0238b9f0b72 0x4c26e838d0006 0x128401a853d0c5e) (w 0x12a009c00f0042 0x1924480401d83de 0xe63088040806b 0x1cac17382e30cb5)) (q (w 0x84c108852709f2 0x1ec401c854b0a8e 0x23d442087f50fae 0x19fc33c8aab0c92) (w 0x1a1c344837106f2 0x4540d987fd19ce 0xccc0218c75126a 0x1154229810b024a))) (q (q (w 0x12e00780d30bb2 0x25fa019c1e70065 0x194388896b022a 0xfdc0198043126a) (w 0x137400f801d0096 0x16d451d80e3006a 0x9400187710b76 0x1284009856d0b7a)) (q (w 0x4e00780210586 0x2da019c4771381 0xa6c5df404b8a7a 0x2cc27283ab18de) (w 0x9402584010066 0x4c21984a10b72 0x8a025c00f0042 0x137463740578b4e)))))) (q (q (q (q (q (w 0xcc4200836700ae 0x12c26e84e111c2 0x12e01080130866 0x25200fc477003d) (w 0x12c00f80659476 0x7a025c0210026 0x16ec0ed401f8b6a 0x16d44738a3b08ba)) (q (w 0x84009804b003e 0x192c04a4013801e 0xaf450440138026 0x4c18c83170bee) (w 0x2204321801a8027 0x74a00dc00f0026 0x3c041801b0b6e 0x6ba00dc00f010a))) (q (q (w 0x20a00fc00f00de 0x10cc5ac4021801e 0xa6c6a8404b885e 0x13941d283ab177e) (w 0x27ec4e0804b0b82 0x319a025c01b05e2 0x1972034c2f11396 0xcc34c8973016a)) (q (w 0x2c8c29e86331382 0x1ac4b9406f8176 0x36c400406b8d32 0x940e481e7126a) (w 0x16e44d387e3003a 0x21f426e89c10066 0xc325864910e6 0x3c43688770942)))) (q (q (q (w 0x1e6324887c80e3 0x21ec00785b50006 0x6c009887100e2 0x153c120845680e3) (w 0x1be03780330dbe 0x16dc2dc80b30095 0x319c57e806f1476 0xbc403589fb055e)) (q (w 0x3c03880030036 0xc0c880968007 0x1c417882af05b6 0x16ec0c040038036) (w 0xabc63382430b6a 0x6c03880030097 0xc5c577886a8007 0xe00980030632))) (q (q (w 0x110a009c00f0361 0x3c0d7401b801e 0x1be007848c80d7 0x111a038c00f0915) (w 0x3c222407d801e 0x216007848e8107 0xf0204bc00f077d 0x3c1e140a7801e)) (q (w 0x2660078098815f 0x296a012c00f0049 0x3c35940b1801e 0x2ee007891e816f) (w 0x34c205fc00f1965 0x3c0bf40c5801e 0x1e00780068197 0x302056c00f0159))))) (q (q (q (q (w 0x3c02240c1801e 0xb6007802c808b 0x1ba007c00f13b1 0x44c00740cf942a) (w 0x8e2d48022801f 0x2ea056c1130159 0x27400940bb8292 0xddc11880b681b7)) (q (w 0x29e50e80a6816f 0x4a2072c13f00d5 0x2a7a004c0090022 0x2b22073c00b0ee6) (w 0x1e6404b40eb971e 0x1bb44b5806a81df 0x27405380da81e3 0x36e2638488814f))) (q (q (w 0x25a079c4d90891 0x27544d1808314c6 0x1a24345833d066a 0x3d604e8013014e) (w 0x3302053c113014d 0x166c5fb40f7934e 0x28743c340f98b4a 0x3c404b40ff812e)) (q (w 0x29e19d80a681e3 0x145c081c3c5012d 0x7c34584a11346 0x20a00fc37700d6) (w 0x106a083c4690226 0x284622410985e6 0x1cca08ac2db0bee 0x2c4208bc331157e)))) (q (q (q (w 0x46613c827b06ae 0x3fa066c0330199 0x33e418440ff813a 0x4761f68abe8237) (w 0x227c090c9c1005d 0x33c071412391ee 0xbc03e84c70dfa 0xecc09184771192)) (q (w 0x27445b40cf876a 0x79c0f788170f62 0x35413484608247 0x1ec44318295182a) (w 0x23c45b809d0152 0x4e406741258246 0x266464e88b70216 0x128422e8125102e))) (q (q (w 0x23c091851b0a3a 0x84c2a640cf878a 0x1a4448088630a4e 0x3844fc85bb0b7a) (w 0x1a7c1c783f914c6 0x256c50a80af00e2 0x13c438086fd1346 0x23d4420889d00fa)) (q (w 0x14941198c1a80fb 0x662091c6910c9e 0x15dc2bd85250466 0xffc09189f9072e) (w 0x2754041889707f2 0x1c2c483886314ee 0x1bc2dd85bf0e1a 0xcf419d83b11202)))))))) (q (q (q (w 0xbc26380e300fa 0x22741a784771192 0x128406788f51082 0x4e4090807d88ba) (w 0x266464e88b70216 0xba041c8f7113e 0x1f2091c51b09ba 0x227c090800d801a)) (q (w 0xba090c81711ee 0x335c0904125898e 0xba090c817024a 0xce47b889f0066) (w 0x23240418121116d 0x3445b40838066 0x13a2006c0331192 0x7042e086df0142))) (q (q (w 0x3ac158817c8143 0x243405085bd0096 0x236429f833b09e2 0x2860e08b93116e) (w 0x2c4c23080930171 0x24042dd85bf00a2 0x42c5c981c10142 0x3440b88b700fa)) (q (w 0x2324092845d0942 0x270409180830066 0x147447b889f0a36 0xbc450b400d878a) (w 0x5040a4881710fa 0x1fd444f800d0272 0x146c09288d90246 0x36473802f078a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,133605495619799),(3,8590729263),(4,117658348609675),(6,8855157802246981025873),(7,26599578080260235488083993),(9,1288047087694561294),(10,5132031529552531653110810279477442),(11,15302230163),(12,1094503367077224661),(13,1540279456911474758),(14,123709555286161),(15,4564076983260720467581598351704078),(16,2064624),(17,1085495067505434797),(18,1425454),(19,14497276099),(20,68917073743779359821652122),(21,8301971678659553140876),(22,2332702435802409345830400544653326),(23,16913399937),(26,131956831428710),(27,4036862325767564787853464871448045751810342926),(28,3122279930943764317886368160283726107407163402),(29,9298140883638609731611),(30,134706416509078),(32,381132868086438622483239765877504878977034),(33,131951999590430),(34,103372086837060417840930838),(35,15033442382),(36,15033794689),(37,139104530292923),(38,8486484108109022879815),(41,1094501168456253587),(42,1139544311555875029),(43,1139543212446843053),(44,12322888959833724805134),(45,1008924528259776662),(47,126033247002113479417102347),(50,1966304),(51,8707890126871854178443),(52,76472601713312430122303634),(53,1288047087694594062),(54,2064608),(55,1558296054712582170),(56,1558296054712647706),(60,131953878638650),(61,3205006987011381251101328037863471),(63,139104597401773),(64,139103254847584),(66,1558295504352788506),(67,139103926231197),(68,321265438430319699119964784956359499186314),(69,12323366350190788861966),(72,1085493965980090502),(73,139099832058001),(74,128),(75,1504246261309063182),(76,12322888955985366491143),(81,7018308004812538888719964559761467),(82,125),(83,255041945181199808572126601233),(86,17780270358322930368875154925619978254),(87,1504245711217672206),(88,100954161410866409458188302),(89,1008927827197239452),(90,118761685852295),(91,264946674421302480245042307086),(93,27808651491857247890653213),(94,15302287532),(95,18136064199188363872485390),(96,86441406101644783734988825),(97,11585037195888675905562),(98,5801348568476083368658189708288032),(101,14508844018487257410519054),(102,626470808598379251379597926594),(103,8855450536222759985167),(104,15906668715),(105,16107184206),(107,72846488431829688939323532),(109,626470808524578760987141374156),(110,139104463184045),(112,131957099864170),(113,131956026122330),(114,10551803340134145040398),(115,1035946123473371283),(116,139104597278881),(118,126033542186047456325828627),(119,1562793056464879630),(120,24181431311140196295327758),(121,1139543762806776013),(122,136128068521894909673017908249419734761489),(123,76473450448213247899746464),(124,9335137999114123043026),(125,13651540937845836177511),(127,24181431311140196295327761),(129,1504317179809054734),(131,1540278906819698713),(132,1139531665762640045),(135,128657222615129),(138,601707171555927807610074914994),(139,579424855459297243314144215234),(140,747788327911460538984306098190),(141,125356943433888),(142,72846193360510446223368386),(170,87971601817747),(173,100949106358957323512569887),(177,1080994214576504976),(206,6936696433977169428620),(231,11544002588),(250,1139534415481405600),(259,14905419600110310195234),(260,873793445264703622),(262,1597612),(291,84628054238689389493559304),(331,1135004421198839854),(341,1378164161628233746),(407,5111736737221653390857635887317017),(449,16174645294),(453,128656552321162),(456,139104529899674),(477,76473487395744591048573072),(509,2332724719933924086383570313297926),(523,133605831172243),(524,981902380739747986),(548,1139543762806735053),(551,126457193283751),(560,16107536496),(572,15034163414),(576,72846193360509896198996128),(580,73148646153823890047664332),(586,1035946125889290383),(608,6937113970542498517583217667203102),(629,1080987619922960528),(633,57491443542417847953778846112267059206),(640,72846193360509895997669536),(658,194621209362531),(659,194621209395299),(660,74055672631994578025996458),(668,15638249672),(706,65893320078456071998587026),(716,13429788193594314162220),(728,1135037413930541228),(773,16443654356),(774,16913440980),(806,123705729638542),(807,14351864145614343323654),(808,1053958323832209555),(811,14942159955973048975366),(818,3547451),(819,123709823721632),(820,132502762291357),(825,14499591248083033849922),(828,3449113),(830,3547417),(831,3416349),(844,133603280773274),(846,1139544862318100653),(847,12765628834750780792858),(859,34458075442046894512341010),(861,14942313105852063088706),(879,15705358563),(884,1103514963975757970),(893,16443654361),(900,24181431293125797785845777),(907,16443400371),(910,3210102781039014453262),(919,9298212957725321977899),(933,711647911263723535),(941,3449203),(963,10551893412126692425745),(1046,139098959618097),(1053,123709018079325),(1061,16912842876),(1070,13429788193594314203180),(1121,123705729695894),(1164,132503768924305),(1169,3383583),(1174,3449209),(1178,86871082655759),(1187,120960977551507),(1189,26599578080260235488075790),(1197,3481959),(1200,1094495670428688586),(1205,3547423),(1209,133603280773290),(1217,11142315338119512449038),(1221,119861331779735),(1233,3481935),(1236,981870484633411611),(1240,3416379),(1246,133605831188693),(1249,139102986281120),(1250,1139544861244612796),(1251,3481903),(1254,10551947455322220896270),(1255,14765744323),(1256,16980418780),(1258,3449175),(1261,3383639),(1262,2028466290842674116885172300431366),(1267,139099966382240),(1268,9335079443522806939842),(1275,14362706006),(1276,14315123807345938333762),(1277,16980418748),(1278,139104395567264),(1279,133606032556210),(1280,8633923006042299809964),(1290,3416411),(1293,138549069357086),(1296,123155906568222),(1297,132503701921952),(1303,8929278060856559296542),(1309,16107962497),(1315,837756402579128347),(1316,8855274911783164182555),(1335,12483657786),(1339,3481963),(1344,3416427),(1347,139104597278907),(1350,11544018974),(1355,1053962723422060682),(1365,3449191),(1370,8412728726839155589314),(1373,139104463192252),(1381,1035923582545551507),(1384,1094498968963571890),(1386,8892357587952331268290),(1390,123709421101216),(1399,133605831098555),(1401,138554774405298),(1408,2089335797133173826439968242941962),(1409,1292566082363932698),(1412,133605831123122),(1423,23879015370781403396653070),(1429,9298172442926029996188),(1447,134704403030203),(1452,8486475169637500256450),(1458,139104060407995),(1460,118761685827607),(1463,94904624852840169098043423),(1476,846779545893945483),(1487,1974499),(1491,8892321555856643162306),(1503,1085497266528649392),(1504,7490215850328657715346),(1505,72846193360509896266252482),(1509,13355929156955920621615),(1512,16913268865),(1517,15034138713),(1531,1053963273782313164),(1539,725166407867940880),(1549,13355924648408021327914),(1553,1139543762806472877),(1559,1859756),(1562,1099011914909573335),(1568,139103993028781),(1577,1409048),(1578,15704883306),(1579,15302230187),(1581,1409102),(1587,139100771729578),(1591,15033794656),(1594,711654509138894875),(1596,963872585442344983),(1599,11543904272),(1614,123705729695886),(1622,8966135553199758000274),(1630,1085491220019667089),(1631,131955757686870),(1643,8855419025868774957083),(1656,8486204883282321530908),(1662,139104463233197),(1676,91282533294843413626478606),(1677,8855491099955487432747),(1692,14631141466),(1706,16980074668),(1718,255042247670909129261354000398),(1750,129206978478166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1305694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x131c46c8cd700dd 0x7c45b40338942 0x27741f2405191b2 0x19cc26386ef11b2) (w 0x11741a9846d0a2e 0xf1447a8841113a 0xe3c47387d7005e 0x145c23b801480fb)) (q (w 0x38400784c71192 0xde41bd83b111b2 0x22dc01783c5113e 0x1ac343805f00fa) (w 0x14000813d00ea 0x7bc3d887d70fea 0x7240f681e7102e 0x6473800d019e))) (q (q (w 0xa241428247040d 0x131c24e40058192 0x32a00ac13919ae 0x17e407d4005800a) (w 0x25844e28497121a 0x241c1bb88d9098e 0x16fc2de88b71202 0x19e43ad800510c6)) (q (w 0xbc41b788f51082 0x241c2888050800b 0xf406e863b138a 0xb8c15585d908c2) (w 0x21f416782d105c2 0x42c08988c9000a 0x7bc3d887d70fea 0x1ac34486871362)))) (q (q (q (w 0x7240f6836f002a 0x1635c81e7102e 0x10201ec2e7017d 0x210444e8657000a) (w 0x1ec43eb87f511ea 0x248c33b838f03de 0x7b41b7801500d6 0x160f388170392)) (q (w 0x19dc080810d0265 0x102028c06b1246 0x227402880050222 0x1f5c3fa88f51082) (w 0x19dc1c781ef0f62 0xdbc00a806b1246 0x79c40b81c903da 0xfec109854a800b))) (q (q (w 0x16f4486890110c6 0xec407080030b76 0x23641f2807106ee 0x19cc25084c70dde) (w 0x184423685171192 0x1422e846906a6 0x1a1c3458a1512b6 0xdbc1c7801500d6)) (q (w 0xf1447a8841113a 0x79c40b87d7005e 0x3406781c903da 0x4d2002c00111ce) (w 0x1a2433c8111007e 0xf2c45b401580d6 0x27e41e788b6807f 0x22740648137020a))))) (q (q (q (q (w 0x1dc0c2405f91ea 0x27e42cc8257020a 0x22dc48383cf0af6 0x1d647a889d0b7a) (w 0x1d4431805f0195 0x195c3278743007e 0x145c22e8051002a 0x285454086790066)) (q (w 0x1ac34386890cfe 0x1fd41e28841113a 0x1ec43eb8643005e 0x7b40f3881703de) (w 0xb6a00ac0cf0392 0xbc4543849b0e2e 0x335c524803f898e 0x52028c8170272))) (q (q (w 0xbc0288001000a 0x239c00681e703da 0x164b986fa8003 0x5624b8bc10935) (w 0x167c0588ab51191 0x17e47b889f0b76 0x240458f85410c31 0x15dc43185bf116e)) (q (w 0x1402f89071a36 0x18ec31e85f90b16 0x1a2449686871502 0x8ac035868b1346) (w 0x145c181800588ba 0x1a1c50a83c50066 0x7240f6805100d6 0x37202fc1e7102e)))) (q (q (q (w 0x1bbc1f280a30006 0x232433984a1098e 0x11a41a9846d0a2e 0x2274020846108ba) (w 0x28541e288f51082 0x1a2433c805f071e 0x724028806b0d0e 0x7b43fa87d7019e)) (q (w 0x79c40b81ef0f62 0x319c43e800d11ce 0x1d601780010456 0x116203bc3b1116d) (w 0x1684227863d0a22 0x1dc2a6407d8b7a 0x118403e89070aea 0x44c16088c9041e))) (q (q (w 0x17c18180750216 0x1ac3448aab0002 0xbc06781c900a2 0x79c40b81ed0fae) (w 0x1d6480800d11ce 0xddc38b89c511b1 0x170414088b7092a 0x1fa03bc22b120e)) (q (w 0x1f606e85a10a52 0x232408984690081 0x118403e82bd00ee 0x227403a82bb060e) (w 0xdbc11588f51082 0x402f8303071e 0x14403586890cf2 0x1f5c01780cf0392)))))) (q (q (q (q (q (w 0x7bc3d881ed0fea 0x3447381e7102e 0x125c38b89c480eb 0xddc63388d9098e) (w 0x241c43188b71a36 0xc0c03a85bb0b7e 0x33c017805f06de 0x411588e7001a)) (q (w 0x218c2de80e080bf 0xbc443e822f046a 0x1740198517000a 0x1a1c50a800100be) (w 0xf14017805100d6 0x205c0f681c9019e 0x6473800d03ce 0x160828423030d))) (q (q (w 0x1421080c70261 0x12c43f94005820a 0x18d42d8400d9216 0x33f451d403384d6) (w 0x40c28d405197a2 0x194454b405d9346 0x32a02fc01102e2 0x35b43e640758136)) (q (w 0x1de471880d117e 0x4a03ec4d90211 0xddc078407f8226 0x1fa404d807e8107) (w 0x1fe3ee87930f6e 0x24c04dc64908c1 0x24e51d802f03de 0x212a050c0d30129)))) (q (q (q (w 0x39403f40a38c86 0x2c6321891080ff 0x1fe009807f18f1 0x1d2024c9fd0091) (w 0x30c0624075827e 0x1bc388896b0cca 0xc65640bf98ea 0x1adc5cf863d01b2)) (q (w 0x316c2d38c230bb2 0xb3c15082e1056a 0x8c45b782850512 0x28445788b51a32) (w 0x1a1c4d88a470f46 0x201c072868b138e 0x21b40f687e70392 0x940f781e7126a))) (q (q (w 0x169c62d40c39156 0x131c16782e10c7a 0x39434389b10186 0x1f9c4038a47126a) (w 0x7240f781ed03ce 0x2842da88b50462 0x316a061c86d004a 0x30e05080c313fa)) (q (w 0x30c062c0a51175 0x22b402380068187 0x2842dc80250186 0x14c2638176800f) (w 0x98455d863d0d32 0x33f462d40c3847a 0x30a062c0c50142 0x319c500811b03ce))))) (q (q (q (q (w 0x2c245798087169e 0x2e7c45880470be2 0x16d42db80950b72 0x1c05080c5055e) (w 0x4542488002800f 0xbcc2d3863d0d32 0x11e1578b0915de 0x21e62b8c2f13fd)) (q (w 0x11245fb84310911 0x131c55a8bc28143 0x31629d80d08187 0x242060c1cb0181) (w 0x133c22440918b6e 0x32617880a2818f 0x29a065c02716b1 0x4fc01e40a783a2))) (q (q (w 0xb6089802c807b 0xe2002c1d70009 0x72c01640398a62 0x33e08f80e6805b) (w 0x203201bc151006d 0x76054874b003a 0x28626380a101d1 0x3da061c40b0185)) (q (w 0x30c06d842d0142 0x131c4e789d117ee 0x169c63740a1818e 0x28ec32580810c7a) (w 0x11a040c06d012a 0xbc46118c410dbe 0x16dc0368c6f008f 0x31e03280950c96)))) (q (q (q (w 0x1ea41e2809f00b1 0x20342ac81e300ae 0x268c3b180c10c32 0x1c1438089db12d6) (w 0x22fc5ed833b0036 0x17e42fb8ad107ee 0x3063e682f90d3a 0x7c4033816d038d)) (q (w 0x7403b40678112 0x11e45ed806703c6 0x30438b82bd00b6 0x133c26989e90fda) (w 0x1240e488e3000e 0xa6c43980251122 0x26f417c869d0b4e 0x2042db86df00a2))) (q (q (w 0x23842dc80c70b6a 0x1b404a864b18de 0x2a403b405b80ca 0x2efa033cbdb1442) (w 0x77c27280b3074a 0x26f402d800300ce 0x31bc028829b0b4e 0x1240e48081000e)) (q (w 0x16e42da86df004a 0x16dc03680950c96 0x4fc581404980ca 0x144450d801d01ca) (w 0x14627e81c903ce 0x14741b383010bad 0x1c170803300a2 0x2540178049004a))))))) (q (q (q (q (q (q (w 0xc2414d80a28067 0xa9c058405b805e 0x13c0048b01186a 0x14842f88910809f) (w 0x13c044858b1796 0x9426284c90582 0x220447d88a51216 0x13e10782a1098e)) (q (w 0x13a032c32f1199 0xb4413d80a30c1a 0xa0c4d88a81138e 0x1d409f86870d16) (w 0x1ed417382e301ca 0x14440288a1b003a 0x16c0e481e703de 0x1c440872f0066))) (q (q (w 0x13243fc802509fa 0x16dc36f8905023a 0x131426188fd0662 0x131c0178643114e) (w 0x1f6a00ec049012a 0x2e22019c64300ca 0xcc05a820902e6 0x7240f381ef0a22)) (q (w 0x23f4198805b0146 0x190c45384c50986 0x13e02484c7012a 0x17c02782ed1095) (w 0xbc32185b7003a 0x16e40248095098e 0x12404a84c7005e 0x79c0f78032803b)))) (q (q (q (w 0x16d400e40338392 0x12404a84c7005e 0x13e20580ca803b 0x1461418983052d) (w 0x16e04a85b7005d 0x1464193804f0065 0x190c45388fd1786 0x2f2c29080b0809f)) (q (w 0x2efc1d1858b12c2 0xcc28a8ab508ee 0x13c48288a711fa 0x220400e802f00b6) (w 0x17e02480950c86 0x120428d808b1199 0x268c53b805100be 0x170c00e8007138e))) (q (q (w 0x241445388fd005e 0x254321888100b6 0x29c3ed40518092 0x120428d88cd078a) (w 0x1ed202fc8a711fa 0x17e28d805f07e2 0x144032c5b90049 0x1fe409f806b0d16)) (q (w 0x2740e4888103da 0x241402f81ef0f6a 0x190c00e802f00b6 0x1460248095000e) (w 0x144033c5b51215 0x14604a802f0c86 0x120456e8117009d 0x199c32188fd114e))))) (q (q (q (q (w 0xbc0f3805b003a 0x206c2da8049012a 0x254321802f00a2 0xa60b7802880a3) (w 0x11dc29c80230145 0x17c0198515156a 0x13c02880291436 0x23f4453805b120a)) (q (w 0x254003802f0c86 0x319a011c01d0092 0x2f406186e9010e 0x16dc02385a501f2) (w 0x2d9454389cf13a2 0x12401f8171003a 0x1c5c5fb40298046 0x314620807d18ce))) (q (q (w 0x2a1c02480950136 0xa4011801d16ca 0xfe32480008053 0x18f42d085ab0715) (w 0x444a38303002e 0x46011801d13a2 0x5e0d186491491 0x32fa027c6490f61)) (q (w 0x942df80350676 0x24160820f0232 0x271438b860b0822 0xa401180950606) (w 0x1240f7800709d6 0x271c04e8709002a 0x12740ba87870d16 0xfc02780ff06de)))) (q (q (q (w 0x5c00381c909fa 0x7bc014801d012a 0x68c008804903da 0xc0c20883ba8013) (w 0xd419d86491192 0x13c38480090b76 0xfc0088015002e 0x7404a84fd000e)) (q (w 0x7b40e481a30046 0x2602481ef0052 0x545fb84170891 0x242da80a08023) (w 0x1f4a00ac0490046 0x27dc083801b0676 0x2a403f868913aa 0x117423d836700ae))) (q (q (w 0x16e45e18ad5004a 0xfdc00a80190822 0x16dc2da86df0022 0x7b40f780290012) (w 0x273c4e880070392 0x68c00e80490046 0xfa42168ba68013 0x7d44e789d10a02)) (q (w 0x2544e185190136 0x5600e80490046 0x11ec1b380571519 0x642088bc315aa) (w 0x16d436f80a10022 0x2401480430b6e 0x273c00a81e703da 0x25400e802313a2)))))) (q (q (q (q (q (w 0xc0c31e40098092 0x204455a85a50023 0x5602481e7100a 0x106400580fd0121) (w 0x244c5842d002a 0x1240f380951436 0x10c42e786368017 0x20440058bc30a2e)) (q (w 0x79c04a8a1b100a 0x177460d400b8092 0x285454082d1010a 0x25c37686e50cca) (w 0x561bb809f0462 0x275422e8ab50981 0x306c1e2873b0a2e 0x112440c8a2f002a))) (q (q (w 0x15b450d88051022 0x151460d40158462 0x268c53b827b015e 0xa8416886c3138e) (w 0x27c11880150bee 0x1240a485b9004a 0x202c1bb8813012a 0x15b436f80070012)) (q (w 0x11c54640158b6e 0x25450d80151002 0x16d440a40158b6e 0x13f4603800b002a) (w 0x1240f381ed0fba 0x14c1508cac8017 0x308c40080bf0006 0x9454682f9008e)))) (q (q (q (w 0x7bc0f681c90b72 0xddc2db86df0942 0x2440585b5102a 0x2c04a8a1b000e) (w 0x252005c04903ce 0x1240f3800b0086 0x5605180948017 0x25401785b70065)) (q (w 0x16a45df40178092 0x5c1058ab508ee 0x50404e801f0a2a 0x23743fc87b51216) (w 0x240038643114e 0x1240f781ed0392 0x254017829b0016 0x6632188dc802f))) (q (q (w 0x25401785b5002d 0x12bc25586ba802f 0x5e00b80148037 0x21e200ec6430f69) (w 0x2a044d888ff006e 0x8e34589c70d0e 0xddc3ea810f001d 0x231a007c15b0676)) (q (w 0x8c007886f16de 0x17dc57780250542 0x1c5cf85b90b6e 0x268c34389b10282) (w 0x112007c9cd0d16 0x1f6423481130b6e 0x27541fb800f1196 0x1eba007c9cd0d12))))) (q (q (q (q (w 0xddc46387d50e3a 0x1a1c50a800f010a 0x3e0038141139a 0x11a44a585b719e1) (w 0x8e00387e90f6e 0x11a44a585b70099 0x8c00788bd0f96 0x94442e400f800e)) (q (w 0x1d0c292857d0aee 0xf2c00286bb0e52 0xdcc020400581fe 0x20bc324800506f6) (w 0x11a408988d11116 0x26a41c88870800b 0x2a0433c80050272 0xcec34386890cfe))) (q (q (w 0x1c744a58013066a 0x235c46d84690226 0x22f43e587eb0f4e 0x7b40e48009000e) (w 0x187c005804903de 0x240074005802e 0x1240f781ed0392 0x2b4483400f8016)) (q (w 0x1f5c3fa88c90002 0x13f40038005001e 0x2c02481ed0392 0x44c07a40058c92) (w 0x1f5c47a884108d2 0x1c2da8649009e 0x2c02481ef0392 0x13f42da803e801f)))) (q (q (q (w 0x3e00780138092 0x36b400785b511b1 0x163248009000a 0x169431e82f91a71) (w 0x2e7c02a8bc3156a 0x223446c88db0006 0x12400b800911a6 0x2400180108047)) (q (w 0x7a008c005002e 0x1fdc45180cd0282 0x72400380111212 0x12400b800b03da) (w 0x4632480050046 0x50400fcab5003d 0xa648487f71146 0xc28b820d1569))) (q (q (w 0x442d285a70052 0x7b40e48009000e 0x8c02480170016 0x18da008c649000a) (w 0x14f429d88f90006 0x10342db80ca8067 0xfa40138bc30052 0x441f685150a26)) (q (w 0x12400581ed0392 0x1401986490046 0x460038009002e 0x335c0008083120d) (w 0x13f400380110003 0x1240f681c90012 0x192400280230016 0x81c116803c8023)))))))) (q (q (q (q (q (q (w 0x3b42a482a30422 0x277439481010a4e 0xfdc03884ab0036 0xdc45b484530072) (w 0x277200dca1506f2 0xb340c284ab01be 0x18f403982e10316 0x145455a859f075e)) (q (w 0x26c433c8aab0036 0xcdc19f887d0cfe 0x1a1c344836f0666 0x3c4384804b0006) (w 0x23d4420890d0f0e 0x1f5c44f87f5113a 0xd4012804f19ae 0x4c2dd85bd0b6a))) (q (q (w 0x8c01980110ada 0x7240048007000a 0x2c02481ef03da 0x21f2002c649002e) (w 0x3b415082a700d2 0x12ac4ee810d0202 0x33c19b83fb09e6 0x268c2de80350132)) (q (w 0x1a1c34585bb142a 0x1e1c07887091192 0x1fd447a8841001e 0x38c0278cd70fae) (w 0x79c0e48009000e 0x2c02481ef03da 0x4c0028649002e 0xb4629400f8b6a)))) (q (q (q (w 0x464fb8d39039e 0x8345378c75003d 0x240038d3918aa 0x2c0f681e70392) (w 0x27ec02480f319fa 0x1a2009c0170606 0xc0c4fd8013017a 0x79c00485b9019e)) (q (w 0x5c67e804903da 0x2467e80110b6e 0x5c005804903da 0x1600780050bb2) (w 0x3c002800101c5 0x2427e80070c92 0x2c02481ed0392 0x16e40274001812a))) (q (q (w 0x2a404e879b012a 0x1c0f7800b0002 0x27f41c140018092 0x16000801d009e) (w 0x9400285b90125 0x1600380a9013a 0x3274326806302f9 0x28c0648a8d05f6)) (q (w 0xa7448c80d504d2 0x24024809307e2 0x27c63f400b8002 0x1400580070706) (w 0x27c032400f811e 0x1c00789fd003a 0x23c002800b0002 0x944f3809a801f))))) (q (q (q (q (w 0x3c027802f013e 0x400380050016 0x3152002c095011e 0x137453785b500f6) (w 0x146c06480a30942 0x1241f88007012a 0x2469c891905c2 0x232007c0010706)) (q (w 0x2c0ca83ad0156 0x68c65e80950056 0x246402483f1001e 0x35a005c001053a) (w 0x2464005826904d6 0x402483f1053a 0x19a45958bbe8017 0xa6c184826b13fa))) (q (q (w 0x463218880801f 0xea009c0ef00dd 0x16d400640178c86 0x1bb433282cf0462) (w 0x1400380970026 0xf1414d830905c2 0x940248019001e 0x288c00880170b72)) (q (w 0x433489fd012a 0x294033400d8012 0x25400c800d06ee 0x2400089fd000e) (w 0x172007c015001b 0xb3c05d86c30942 0x20ec34f40118292 0x260c1e286ad142a)))) (q (q (q (w 0xc241418017816e 0xddc118801105c2 0x29bc2da814918aa 0x3c69c81cf1aaa) (w 0xe0c00280090092 0x3e0038001001a 0x25400b882d0145 0x34e41c18005000e)) (q (w 0x40048049001e 0x1840ce4011801a 0xc405180b905f6 0x55464e88c3012a) (w 0x4409c8151151a 0x2c53785b518aa 0x3c69c838304e2 0x3400080090092))) (q (q (w 0x2c6aa80148017 0x26c04a400b801a 0x2aec010400d8016 0x46c184897304ce) (w 0x4005820b05da 0x19243fa400d801a 0x13744e1809a801f 0x2c04a802f0092)) (q (w 0x42c02040118002 0x1bb4565867d0b0a 0x11a405380590086 0x23d442087d71192) (w 0xd40078093009e 0xc341bc83710c92 0x18f425080030026 0x2dc07085bb01ba)))))) (q (w 0xc2401281630506 0x52404d82f913ce 0xfc0088079001e 0x25404980e3005e) (w 0x4002800b001a 0x1c02484fd0012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h59 h60 h61 h91 h92 h96 h103 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1305694 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3965,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z866 65) 82),Z2080,(R u60 Z2977 60)⟩,⟨⟨Z282,Z4064,Z282,Z282⟩,(R Z1176 u95 95),Z2276,Z3456⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,(R u96 (R u92 Z1643 92) 96),Z2450,Z3721⟩,⟨Z678,Z1887,(R u119 Z2729 119),Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u34 Z2119 34),Z3194⟩,⟨⟨Z314,Z4097,Z314,Z314⟩,Z1235,Z2329,Z3506⟩,⟨(R u91 Z555 91),(R u98 Z1731 98),Z2499,Z3762⟩,⟨Z723,(R u98 Z1936 98),Z2788,Z3905⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1059,Z2179,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2354,Z3593⟩,⟨Z622,Z1768,Z2597,Z3813⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1983 u55 55),(R u119 (R Z2855 u103 103) 119),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4029,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1109 82),Z2228,Z3335⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1500,Z2375,Z3670⟩,⟨Z652,(R u98 Z1836 98),(R u60 Z2656 60),Z3854⟩,⟨Z807,Z2030,(R (R Z2934 u59 59) u61 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),Z2089,(R (R Z3013 u90 90) u124 124)⟩,⟨⟨(R Z295 u66 66),Z4082,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1188,(R Z2297 u61 61),Z3463⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z4159,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2459,Z3735⟩,⟨Z694,(R Z1900 u103 103),(R Z2751 u125 125),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3994 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z995 u28 28),(R u34 Z2135 34),(R Z3199 u61 61)⟩,⟨⟨Z320,(R Z4103 u103 103),Z320,Z320⟩,(R Z1256 u27 27),Z2333,Z3524⟩,⟨(R Z560 u76 76),(R u98 Z1737 98),Z2537,Z3773⟩,⟨(R Z745 u31 31),(R u98 Z1944 98),Z2795,Z3909⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4015,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,Z1072,(R Z2196 u59 59),(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z372,Z4120,Z372,Z372⟩,Z1464,Z2359,Z3613⟩,⟨Z628,Z1781,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z777,Z2014,(R Z2881 u55 55),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),(R u60 Z2233 60),Z3352⟩,⟨⟨(R u1 Z424 1),Z4138,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1510,(R u63 Z2385 63),Z3684⟩,⟨Z657,(R u98 Z1840 98),(R (R Z2697 u84 84) u124 124),Z3861⟩,⟨(R u96 Z817 96),Z2051,Z2947,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,Z924,Z2102,(R u60 Z3088 60)⟩,⟨⟨Z302,Z4086,Z302,Z302⟩,Z1201,Z2309,Z3488⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,(R u34 (R u1 Z1669 1) 34),Z2474,Z3741⟩,⟨Z701,(R u34 Z1910 34),Z2762,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u98 Z2151 98),Z3221⟩,⟨⟨Z334,(R Z4107 u103 103),Z334,Z334⟩,(R u91 Z1277 91),Z2339,Z3540⟩,⟨Z587,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R Z749 u31 31),Z1959,Z2804,Z3914⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4021,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),Z2211,Z3318⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R (R Z1473 u31 31) u61 61),Z2364,Z3635⟩,⟨Z634,(R u34 Z1802 34),(R u119 Z2633 119),Z3830⟩,⟨Z782,Z2019,(R u119 Z2889 119),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z244,Z4055,Z244,Z244⟩,Z1129,(R u60 Z2242 60),Z3399⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1530 96),(R u63 Z2394 63),Z3691⟩,⟨Z663,Z1854,Z2707,Z3866⟩,⟨(R Z825 u76 76),Z2057,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z960 91),Z2112,(R u60 (R (R Z3095 u28 28) u59 59) 60)⟩,⟨⟨Z307,Z4093,Z307,Z307⟩,(R u96 Z1222 96),(R Z2324 u111 111),Z3498⟩,⟨Z530,(R u98 (R u65 Z1695 65) 98),(R (R Z2484 u111 111) u128 128),Z3758⟩,⟨Z719,(R u34 Z1918 34),Z2779,Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1048,(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z349 u103 103),(R Z4111 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1311 u28 28),Z2344,Z3560⟩,⟨Z618,Z1754,(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨Z755,Z1973,(R u127 (R u119 Z2841 119) 127),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4025,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R (R Z1495 u95 95) u125 125),Z2369,Z3644⟩,⟨Z647,(R u98 Z1826 98),Z2647,Z3835⟩,⟨Z790,Z2026,Z2912,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z262,Z4059,Z262,Z262⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2272 u76 76) u124 124),Z3434⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1541 96),(R u63 Z2401 63),Z3706⟩,⟨Z667,Z1867,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z2065,Z2965,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3967,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),Z2083,(R u60 Z2978 60)⟩,⟨⟨Z287,(R Z4079 u103 103),Z287,Z287⟩,Z1182,Z2281,Z3458⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,(R u96 (R u92 Z1644 92) 96),Z2456,Z3722⟩,⟨Z681,Z1888,(R u119 Z2730 119),Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z973 18),(R u34 Z2122 34),Z3195⟩,⟨⟨Z315,Z4098,Z315,Z315⟩,Z1241,Z2330,Z3510⟩,⟨Z556,(R u98 Z1732 98),Z2511,Z3763⟩,⟨Z724,(R u98 Z1937 98),Z2789,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4010,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1064,(R Z2191 u59 59),(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z356,Z4117,Z356,Z356⟩,Z1447,Z2356,Z3594⟩,⟨Z624,Z1769,Z2604,Z3816⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1984 u55 55),Z2859,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),(R u60 Z2229 60),Z3337⟩,⟨⟨(R u1 Z420 1),Z4135,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1506,Z2376,Z3680⟩,⟨Z653,(R u98 Z1837 98),(R u60 Z2664 60),Z3858⟩,⟨(R u96 Z811 96),Z2031,(R (R Z2935 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),Z2091,(R (R Z3015 u90 90) u124 124)⟩,⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1189,(R Z2299 u61 61),Z3464⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u34 (R u1 Z1663 1) 34),Z2460,Z3737⟩,⟨Z695,(R Z1901 u103 103),Z2753,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,(R u34 Z2137 34),(R Z3200 u61 61)⟩,⟨⟨Z328,(R Z4104 u103 103),Z328,Z328⟩,(R Z1259 u27 27),Z2336,Z3536⟩,⟨Z569,(R u98 Z1739 98),Z2538,Z3774⟩,⟨Z746,(R u98 Z1948 98),Z2799,Z3911⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4016,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z1075,Z2198,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z378,Z4121,Z378,Z378⟩,(R (R Z1469 u31 31) u61 61),Z2361,Z3620⟩,⟨Z630,Z1792,(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨Z778,Z2015,(R Z2883 u55 55),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4052,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R u60 Z2235 60),Z3353⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1519,(R u63 Z2388 63),Z3686⟩,⟨Z658,(R u98 Z1841 98),(R (R Z2699 u84 84) u124 124),Z3862⟩,⟨Z818,Z2052,Z2948,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,Z936,Z2103,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨Z303,Z4090,Z303,Z303⟩,(R u96 Z1210 96),Z2311,Z3489⟩,⟨Z519,(R u98 (R u65 Z1689 65) 98),Z2476,Z3745⟩,⟨Z707,(R u34 Z1911 34),Z2767,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R u98 Z2154 98),Z3222⟩,⟨⟨Z340,(R Z4108 u103 103),Z340,Z340⟩,(R Z1286 u90 90),Z2341,Z3542⟩,⟨(R Z588 u28 28),Z1746,(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R Z750 u31 31),Z1962,Z2805,Z3915⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4022 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1087 18),(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨⟨Z402,Z4126,Z402,Z402⟩,Z1479,Z2365,Z3637⟩,⟨Z637,(R u34 Z1810 34),Z2636,Z3831⟩,⟨Z784,Z2020,(R u119 Z2895 119),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,Z1135,(R u60 Z2243 60),Z3403⟩,⟨⟨(R u65 Z443 65),Z4144,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1535,(R u63 Z2396 63),Z3697⟩,⟨Z664,Z1855,Z2710,Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2058 u103 103),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3980,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u91 Z961 91),Z2114,(R u60 (R (R Z3096 u28 28) u59 59) 60)⟩,⟨⟨Z308,Z4094,Z308,Z308⟩,(R u96 Z1223 96),(R (R Z2325 u111 111) u125 125),Z3500⟩,⟨(R u91 Z550 91),(R u34 Z1720 34),(R (R Z2485 u111 111) u128 128),Z3759⟩,⟨Z720,(R u34 Z1922 34),Z2781,Z3900⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,Z1051,(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z350 u103 103),(R Z4113 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u92 (R u91 Z1369 91) 92),Z2345,Z3564⟩,⟨Z619,Z1763,(R u98 (R u82 Z2586 82) 98),Z3805⟩,⟨Z761,Z1976,(R u127 (R u119 Z2843 119) 127),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1496 u95 95) u125 125),Z2370,Z3649⟩,⟨Z648,(R u98 Z1827 98),(R u60 Z2652 60),Z3837⟩,⟨Z792,Z2027,Z2920,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4060,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2273 u76 76) u124 124),Z3437⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1542 96),(R u63 Z2402 63),Z3716⟩,⟨Z668,Z1868,(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,(R u60 Z2966 60),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3968,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z891 18),Z2086,Z2997⟩,⟨⟨Z288,(R Z4080 u103 103),Z288,Z288⟩,Z1185,Z2283,Z3460⟩,⟨⟨Z472,Z4157,Z472,Z472⟩,(R u96 Z1646 96),Z2457,Z3724⟩,⟨Z692,Z1898,(R u119 Z2738 119),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3992,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R u34 Z2125 34),Z3196⟩,⟨⟨Z317,Z4101,Z317,Z317⟩,Z1242,Z2331,Z3519⟩,⟨(R u91 Z557 91),(R u98 Z1735 98),Z2512,Z3764⟩,⟨Z729,(R u98 Z1942 98),Z2793,Z3907⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4011,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1069,(R Z2193 u59 59),(R u63 Z3266 63)⟩,⟨⟨Z363,Z4118,Z363,Z363⟩,Z1453,Z2357,Z3595⟩,⟨Z625,Z1770,Z2610,Z3817⟩,⟨(R (R Z775 u95 95) u111 111),Z2011,Z2872,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1114 82),Z2230,Z3339⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1507,Z2377,Z3682⟩,⟨Z654,(R u98 Z1838 98),(R u60 Z2665 60),Z3859⟩,⟨Z812,Z2032,(R (R Z2938 u59 59) u61 61),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2093,(R (R Z3017 u90 90) u124 124)⟩,⟨⟨(R Z298 u66 66),Z4084,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R Z2300 u61 61),Z3465⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,(R u34 (R u1 Z1666 1) 34),Z2461,Z3738⟩,⟨Z699,Z1905,Z2755,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,(R u98 Z2145 98),(R Z3201 u61 61)⟩,⟨⟨Z331,(R Z4105 u103 103),Z331,Z331⟩,(R u91 Z1273 91),Z2337,Z3538⟩,⟨Z572,(R u98 Z1740 98),Z2539,Z3784⟩,⟨(R Z747 u31 31),(R u98 Z1949 98),Z2800,Z3912⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4018,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z1076,Z2200,(R u63 Z3272 63)⟩,⟨⟨Z388,Z4123,Z388,Z388⟩,(R (R Z1470 u31 31) u61 61),Z2362,Z3632⟩,⟨Z631,(R Z1795 u103 103),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨Z779,Z2016,(R Z2884 u55 55),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4053 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R u60 Z2239 60),Z3363⟩,⟨⟨Z429,Z4141,Z429,Z429⟩,(R u96 Z1528 96),(R u63 Z2390 63),Z3688⟩,⟨Z659,Z1850,Z2700,Z3863⟩,⟨(R u96 Z819 96),Z2054,Z2958,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3976,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z938 u27 27),Z2106,(R u60 (R (R Z3093 u28 28) u59 59) 60)⟩,⟨⟨Z304,Z4091,Z304,Z304⟩,(R u96 Z1216 96),Z2320,Z3495⟩,⟨Z521,(R u98 (R u65 Z1692 65) 98),Z2479,Z3749⟩,⟨Z717,(R u34 Z1916 34),Z2768,Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R u98 Z2157 98),Z3223⟩,⟨⟨Z343,(R Z4109 u103 103),Z343,Z343⟩,(R u18 Z1293 18),Z2342,Z3543⟩,⟨(R Z590 u28 28),Z1751,(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨Z751,Z1965,(R u127 (R u119 Z2834 119) 127),Z3917⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R (R Z2219 u111 111) u123 123),Z3321⟩,⟨⟨Z403,Z4127,Z403,Z403⟩,Z1490,Z2367,Z3639⟩,⟨Z645,(R u34 Z1812 34),(R u119 Z2639 119),Z3832⟩,⟨Z786,Z2021,Z2901,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z249,Z4057,Z249,Z249⟩,(R (R Z1151 u31 31) u55 55),Z2250,Z3415⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1536,(R u63 Z2398 63),Z3703⟩,⟨Z665,Z1860,Z2719,Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2060 u103 103),(R Z2962 u123 123),Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z3981,Z88,Z88⟩,(R u91 Z963 91),Z2115,(R u60 (R Z3097 u28 28) 60)⟩,⟨⟨Z309,Z4095,Z309,Z309⟩,(R u96 Z1228 96),(R (R Z2326 u111 111) u125 125),Z3503⟩,⟨Z551,(R u34 (R Z1729 u2 2) 34),(R (R Z2486 u111 111) u128 128),Z3760⟩,⟨Z721,(R u34 Z1924 34),Z2782,Z3902⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1057,Z2170,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z351 u103 103),Z4114,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u92 (R u91 Z1370 91) 92),Z2348,Z3589⟩,⟨Z620,Z1764,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R Z771 u95 95),(R Z1979 u55 55),(R u127 (R u119 Z2847 119) 127),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),Z2223,Z3331⟩,⟨⟨(R u1 Z411 1),Z4132,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1497 u95 95) u125 125),Z2371,Z3651⟩,⟨Z650,(R u98 Z1828 98),Z2653,Z3839⟩,⟨Z795,Z2028,Z2932,Z3940⟩⟩,⟨⟨⟨Z276,Z4061,Z276,Z276⟩,(R u119 Z1168 119),(R (R Z2274 u76 76) u124 124),Z3439⟩,⟨⟨(R u65 Z452 65),Z4152,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1546,Z2435,Z3718⟩,⟨Z669,Z1874,(R (R Z2726 u55 55) u61 61),Z3877⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,(R u60 Z2968 60),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3969 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z2088,(R Z3012 u124 124)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,Z1186,Z2285,Z3462⟩,⟨⟨(R Z484 u2 2),Z4158,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u96 (R u92 Z1649 92) 96),Z2458,Z3733⟩,⟨Z693,(R Z1899 u103 103),(R u119 Z2739 119),Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3993 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),(R u34 Z2134 34),(R Z3198 u61 61)⟩,⟨⟨Z318,Z4102,Z318,Z318⟩,Z1254,Z2332,Z3521⟩,⟨(R u91 Z558 91),(R u98 Z1736 98),Z2513,Z3765⟩,⟨Z735,(R u98 Z1943 98),Z2794,Z3908⟩⟩,⟨⟨⟨Z174,Z4012,Z174,Z174⟩,Z1070,(R Z2195 u59 59),(R u63 Z3267 63)⟩,⟨⟨Z366,Z4119,Z366,Z366⟩,Z1455,Z2358,Z3596⟩,⟨Z627,Z1780,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R (R Z776 u95 95) u111 111),Z2013,(R Z2880 u55 55),(R (R Z3928 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),(R u60 Z2231 60),Z3341⟩,⟨⟨(R u1 Z423 1),Z4137,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1508,Z2380,Z3683⟩,⟨Z656,(R u98 Z1839 98),(R (R Z2695 u84 84) u124 124),Z3860⟩,⟨(R u96 Z813 96),Z2034,Z2946,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3973,(R u65 Z27 65),(R u65 Z27 65)⟩,Z917,Z2096,(R u60 Z3082 60)⟩,⟨⟨Z300,Z4085,Z300,Z300⟩,Z1198,(R Z2302 u61 61),Z3467⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,(R u34 (R u1 Z1668 1) 34),Z2472,Z3739⟩,⟨Z700,(R u34 Z1906 34),Z2761,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u98 Z2148 98),Z3220⟩,⟨⟨Z332,(R Z4106 u103 103),Z332,Z332⟩,(R u91 Z1274 91),Z2338,Z3539⟩,⟨Z574,(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨(R Z748 u31 31),Z1955,Z2802,Z3913⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,(R u18 Z1077 18),Z2205,Z3317⟩,⟨⟨Z389,Z4124,Z389,Z389⟩,(R (R Z1471 u31 31) u61 61),Z2363,Z3633⟩,⟨Z632,Z1799,(R u119 Z2632 119),Z3829⟩,⟨Z781,Z2018,(R u119 Z2888 119),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,(R u60 Z2240 60),Z3375⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1529 96),(R u63 Z2392 63),Z3690⟩,⟨Z660,Z1852,Z2706,Z3864⟩,⟨(R u96 Z823 96),Z2055,(R (R Z2959 u123 123) u125 125),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z941 u27 27),Z2109,(R u60 (R (R Z3094 u28 28) u59 59) 60)⟩,⟨⟨Z306,Z4092,Z306,Z306⟩,(R u96 Z1217 96),(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨Z525,(R u98 (R u65 Z1694 65) 98),(R (R Z2482 u111 111) u128 128),Z3756⟩,⟨Z718,(R u34 Z1917 34),Z2778,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z348 u103 103),(R Z4110 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1297 18),Z2343,Z3553⟩,⟨(R Z591 u28 28),Z1752,(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨Z752,Z1969,(R u127 (R u119 Z2837 119) 127),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R Z2220 u123 123),Z3325⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,(R Z1494 u95 95),Z2368,Z3641⟩,⟨Z646,Z1824,(R Z2644 u123 123),Z3833⟩,⟨Z788,Z2025,(R Z2911 u128 128),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,(R (R Z1153 u31 31) u55 55),Z2254,Z3432⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1540 96),(R u63 Z2399 63),Z3704⟩,⟨Z666,Z1866,(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3982,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z966 u84 84),Z2117,Z3177⟩,⟨⟨Z310,Z4096,Z310,Z310⟩,(R Z1231 u84 84),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨(R u91 Z554 91),(R u98 Z1730 98),Z2488,Z3761⟩,⟨Z722,(R u98 Z1932 98),Z2787,Z3904⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,Z1058,Z2174,(R u63 Z3235 63)⟩,⟨⟨(R Z352 u103 103),Z4115,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u92 (R u91 Z1375 91) 92),Z2349,Z3591⟩,⟨Z621,Z1765,Z2594,Z3810⟩,⟨(R Z772 u111 111),(R Z1982 u55 55),(R u127 (R u119 Z2850 119) 127),(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z218,Z4028,Z218,Z218⟩,(R u82 Z1108 82),(R u60 Z2226 60),Z3333⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1499 u95 95) u125 125),Z2374,Z3654⟩,⟨Z651,(R u98 Z1829 98),(R u60 Z2655 60),Z3840⟩,⟨(R u96 Z806 96),Z2029,(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z281,Z4062,Z281,Z281⟩,(R u119 Z1174 119),(R (R Z2275 u76 76) u124 124),Z3452⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,(R Z1551 u90 90),Z2446,Z3719⟩,⟨Z670,Z1886,(R u119 Z2727 119),Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),Z2077,(R u60 Z2969 60),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
