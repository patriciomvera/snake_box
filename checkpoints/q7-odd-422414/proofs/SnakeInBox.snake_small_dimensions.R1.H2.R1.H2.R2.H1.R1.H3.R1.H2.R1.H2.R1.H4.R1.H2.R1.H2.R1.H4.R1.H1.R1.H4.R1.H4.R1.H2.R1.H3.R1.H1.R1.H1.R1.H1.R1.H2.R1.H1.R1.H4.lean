import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1968181 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 50033282596890) (lf 10200834072)) (node (lf 43432789794823) (lf 35737953542169) (lf 136905372803273) (lf 16241279011)) (node (lf 7969822190145161576584) (lf 15503777927) (lf 66528306159669) (lf 15435874371)) (node (lf 352291) (lf 132505178579089) (lf 3309867) (lf 352291))) (node (node (lf 13355786375) (lf 132503030849681) (lf 138553297830044) (lf 138548666662936)) (node (lf 7674638247921714299016) (lf 3959832618) (lf 1062978719843958954) (lf 136351119769646)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 66528306077785) (lf 16107044942)) (node (lf 15503515783) (lf 7852433491) (lf 3293511) (lf 15503515783))) (node (node (lf 1138699) (lf 133603213631667) (lf 133056343859394) (lf 133051376877596)) (node (lf 14161436819) (lf 4362534960) (lf 131957302051020) (lf 105565599039546)) (node (lf 18144022454287) (lf 7315628109) (lf 2072701) (lf 16241279072)) (node (lf 32438747504683) (lf 1777863) (lf 3309929) (lf 32438747504683))) (node (node (lf 86321394720907) (lf 30790016876566) (lf 127558852821190) (lf 16107044894)) (node (lf 100615582834823) (lf 827469) (lf 1990771) (lf 12885639232)) (node (lf 53330676293663) (lf 43985767284750) (lf 3260675) (lf 138554169589866)) (node (lf 3288703019) (lf 12691900403601361141784) (lf 100065222246416) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 68725987057755) (lf 105563317338136)) (node (lf 96216999387275) (lf 106115288719513) (lf 1925227) (lf 102266258800686)) (node (lf 32437673631771) (lf 5973286983) (lf 68727597867061) (lf 16107044931)) (node (lf 827437) (lf 131955422757008) (lf 3309873) (lf 827437))) (node (node (lf 11208417415) (lf 132504104607889) (lf 53332287299617) (lf 100066027552796)) (node (lf 1204243) (lf 12550824107) (lf 62129722712141) (lf 12214362166)) (node (lf 102265051635850) (lf 58829979639883) (lf 66528238960728) (lf 786522)) (node (lf 1450151) (lf 14564368595) (lf 3342667) (lf 1450151))) (node (node (lf 2885902347) (lf 133053122240658) (lf 893029) (lf 11677319198)) (node (lf 116558702747794) (lf 12953460897) (lf 62129722695729) (lf 12482986042)) (node (lf 17594266599438) (lf 13758980237) (lf 8389558364) (lf 15704342629)) (node (lf 58827026554891) (lf 1728663) (lf 3285391) (lf 58827026554891))) (node (node (lf 1171471) (lf 100617327796375) (lf 1908841) (lf 11677319203)) (node (lf 12282159239) (lf 1745091) (lf 63228495937586) (lf 128655746220096)) (node (lf 53330676293661) (lf 62127843434573) (lf 3326217) (lf 136355683172466)) (node (lf 1433647) (lf 14564270233) (lf 9664315408) (lf 1433647)))) (node (node (node (lf 4764803079) (lf 62126769446929) (lf 68725987057741) (lf 10201284632)) (node (lf 95667176464518) (lf 136901614297241) (lf 59380809154602) (lf 11677581358)) (node (lf 50029859659795) (lf 14027399367) (lf 139104933028083) (lf 16643981379)) (node (lf 30239724199943) (lf 63228026183699) (lf 3350935) (lf 30239724199943))) (node (node (lf 1188989885655097350) (lf 32439284424723) (lf 53332220182560) (lf 13087506460)) (node (lf 5570224147) (lf 16980074653) (lf 68727060930605) (lf 12214599734)) (node (lf 10537361557) (lf 99740291233316286277107722) (lf 136905641238745) (lf 16107044954)) (node (lf 1515697) (lf 14832836821) (lf 3277139) (lf 1515697))) (node (node (lf 13624254603) (lf 3825639445) (lf 57731273482279) (lf 548894)) (node (lf 17044108140551) (lf 680003) (lf 62129386946608) (lf 128655343566906)) (node (lf 18144022470673) (lf 14832738445) (lf 16980549853) (lf 16912449637)) (node (lf 90068884532266470469812234) (lf 1777753) (lf 3252619) (lf 90068884532266470469812234))) (node (node (lf 43431850270727) (lf 100617260679318) (lf 66528037642313) (lf 1597475)) (node (lf 3246879176145877778440) (lf 116561924391106) (lf 133605898215603) (lf 138551351017536)) (node (lf 88521223381137) (lf 53331750412305) (lf 3244315) (lf 88521223381137)) (node (lf 26391433527334) (lf 1117012018828214424) (lf 126453501706256) (lf 26391433527334)))) (node (node (node (lf 2617434119) (lf 11879702673) (lf 139103053652125) (lf 128653061865496)) (node (lf 88520417992841) (lf 16711622809) (lf 129207851638955) (lf 126455514972206)) (node (lf 50031738707987) (lf 14564335817) (lf 136355885498580) (lf 786510)) (node (lf 11745419399) (lf 1089987672217763986) (lf 3260741) (lf 11745419399))) (node (node (lf 10268844169) (lf 92484965266054652776169490) (lf 106993846205060452603936802) (lf 10469810204)) (node (lf 12013707411) (lf 16912957596) (lf 139104396091627) (lf 131953610063926)) (node (lf 14832378013) (lf 5436448843) (lf 136905574121656) (lf 827488)) (node (lf 1908921) (lf 16443416725) (lf 3162467) (lf 1908921))) (node (node (lf 11476885643) (lf 31339772796951) (lf 57181517430822) (lf 786462)) (node (lf 10256524826167014998022) (lf 1728707) (lf 132506990739632) (lf 138550948364346)) (node (lf 35736342749209) (lf 44535523139599) (lf 3187075) (lf 138553901154406)) (node (lf 129205167022219) (lf 66526963769417) (lf 85771570872336) (lf 129205167022219))) (node (node (lf 25840603750411) (lf 66524279136309) (lf 132506789404873) (lf 827427)) (node (lf 6789122479188201341064) (lf 12027628456416746422278) (lf 1099011914909499570) (lf 1597530)) (node (lf 88521156264080) (lf 62128917192777) (lf 3326245) (lf 88521156264080)) (node (lf 792729753094504590) (lf 50033349713947) (lf 136349106503696) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 1810525) (lf 95667712540696)) (node (lf 43433863536647) (lf 66524816023605) (lf 16712081641) (lf 16643981347)) (node (lf 7969822190145161560200) (lf 1035937878814244998) (lf 68727329415253) (lf 15436636262)) (node (lf 417827) (lf 132505178546321) (lf 3326251) (lf 417827))) (node (node (lf 10134610055) (lf 12953460881) (lf 53332555800657) (lf 10469228572)) (node (lf 7674638256168252850316) (lf 3959832602) (lf 129207784521898) (lf 138550143057966)) (node (lf 102814874558603) (lf 1663051) (lf 66528306077753) (lf 16241279054)) (node (lf 100617059360903) (lf 6241853525) (lf 3342663) (lf 100617059360903))) (node (node (lf 1812062219) (lf 133602945163411) (lf 133056612294850) (lf 136349911810076)) (node (lf 7748434236364146507923) (lf 4362534944) (lf 138554371817676) (lf 12482797626)) (node (lf 17044242358287) (lf 14027432139) (lf 68727329366109) (lf 16643981408)) (node (lf 58827831877675) (lf 1777815) (lf 3178861) (lf 58827831877675))) (node (node (lf 112710479126669) (lf 30239925518358) (lf 127558852821158) (lf 16241279006)) (node (lf 10268893319) (lf 11953940565911115726914) (lf 64329148555347) (lf 12885688384)) (node (lf 35736342732825) (lf 43435675926542) (lf 3293443) (lf 133057014022256)) (node (lf 7315234859) (lf 16711885013) (lf 102264245534736) (lf 7315234859)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 53332555816989) (lf 10201096216)) (node (lf 96216999387271) (lf 136902151184567) (lf 59930564976683) (lf 105564793733166)) (node (lf 50029859676187) (lf 5973352521) (lf 112434528969722038816768052) (lf 16107724912)) (node (lf 827445) (lf 131955422724240) (lf 3326257) (lf 827445))) (node (node (lf 13356032135) (lf 1466419) (lf 53332488683600) (lf 102265050841116)) (node (lf 1543675923) (lf 102816283967642) (lf 62129722712109) (lf 13087719478)) (node (lf 1286173) (lf 50033081278475) (lf 66528238960696) (lf 827482)) (node (lf 1515687) (lf 14832804051) (lf 3211601) (lf 1515687))) (node (node (lf 5033385995) (lf 133053390676114) (lf 958565) (lf 12214255646)) (node (lf 116558702772373) (lf 106115221553312) (lf 62129655578704) (lf 12483035194)) (node (lf 17044175241230) (lf 14832771277) (lf 8389492828) (lf 16107044965)) (node (lf 58827831861259) (lf 14161600663) (lf 3277173) (lf 58827831861259))) (node (node (lf 17043571204107) (lf 101167352135846) (lf 66528037642343) (lf 12214255651)) (node (lf 819738705199775878) (lf 1679561) (lf 134706483716307) (lf 131954281152576)) (node (lf 53328528744465) (lf 53331750412361) (lf 3244303) (lf 138554706460786)) (node (lf 26941189349415) (lf 16711884953) (lf 9664413712) (lf 26941189349415)))) (node (node (node (lf 1543626759) (lf 11215908654132681342992) (lf 53332555702301) (lf 10201333784)) (node (lf 44532435656719) (lf 12953526425) (lf 58830449360938) (lf 11677679662)) (node (lf 32437673615371) (lf 14564270279) (lf 136905641320661) (lf 16644595832)) (node (lf 56628540203047) (lf 12470512450370236071954) (lf 3178821) (lf 56628540203047))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 436899747296051232) (lf 10469621788)) (node (lf 3422773267) (lf 16980123805) (lf 110016382146554406048989228) (lf 12214640694)) (node (lf 10537361549) (lf 129206375243915) (lf 136905641238713) (lf 16241279066)) (node (lf 1450121) (lf 16443449557) (lf 3178841) (lf 1450121))) (node (node (lf 10403045515) (lf 7852204085) (lf 57731273252903) (lf 1597470)) (node (lf 30238650343447) (lf 811075) (lf 132507057856689) (lf 131953878499386)) (node (lf 35736342749213) (lf 15906480269) (lf 16980484317) (lf 128658296356966)) (node (lf 102816082649227) (lf 66526963769429) (lf 3187075) (lf 102816082649227))) (node (node (lf 25840603766799) (lf 1515577) (lf 13282160193960349040712) (lf 639011)) (node (lf 101715094462613) (lf 1630279) (lf 134156727894226) (lf 639043)) (node (lf 106113677893785) (lf 62127843434513) (lf 3178789) (lf 106113677893785)) (node (lf 26391433527310) (lf 51133398278219) (lf 128652524994576) (lf 26391433527310)))) (node (node (node (lf 4764917767) (lf 16174686383) (lf 138553297895628) (lf 131951596797976)) (node (lf 114909770817679) (lf 1116998273120780440) (lf 129758144512202) (lf 128654538260526)) (node (lf 50031738707979) (lf 15638077641) (lf 138554908754132) (lf 827470)) (node (lf 15503581351) (lf 1744981) (lf 3293509) (lf 15503581351))) (node (node (lf 110511187435657) (lf 92487031301390908245950482) (lf 106994141370980030466244642) (lf 126454307012636)) (node (lf 10403111059) (lf 16913006748) (lf 132507057873101) (lf 133053121708086)) (node (lf 14832345237) (lf 6241755211) (lf 136905573990584) (lf 15435874400)) (node (lf 1908873) (lf 9003002018649834406036) (lf 3309923) (lf 1908873))) (node (node (lf 13624369291) (lf 31339772698647) (lf 56631426072614) (lf 827422)) (node (lf 10256632912558071889926) (lf 1859779) (lf 132506990543024) (lf 12885450816)) (node (lf 53328528793625) (lf 44535523106831) (lf 3195139) (lf 131957099724906)) (node (lf 102266259726474) (lf 53332287234073) (lf 9663922192) (lf 102266259726474))) (node (node (lf 43432789794827) (lf 35737953558553) (lf 16175145191) (lf 15435874339)) (node (lf 7969714099905612644488) (lf 12027736542807803314182) (lf 133605831098546) (lf 786499)) (node (lf 105563922071704) (lf 53331750363153) (lf 3211559) (lf 105563922071704)) (node (lf 96768768688294) (lf 50583642456138) (lf 138548129792016) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 35737416622125) (lf 53332555817045) (lf 100065759117336)) (node (lf 43433863667727) (lf 66524816023577) (lf 16175145161) (lf 16912449571)) (node (lf 1269787) (lf 1646665) (lf 68727329415221) (lf 15704342595)) (node (lf 811043) (lf 131955422757064) (lf 3178801) (lf 811043))) (node (node (lf 11208351879) (lf 16174817457) (lf 53332555800609) (lf 10469269532)) (node (lf 7674638256168252850312) (lf 3959767066) (lf 1941613) (lf 102266795671606)) (node (lf 85772310036618) (lf 50033081294923) (lf 66528305946681) (lf 16643981390)) (node (lf 127005875364007) (lf 7852466261) (lf 3162443) (lf 127005875364007))) (node (node (lf 2885804043) (lf 133603213598867) (lf 827491) (lf 138548935098396)) (node (lf 86321931657363) (lf 4362469408) (lf 138554573168844) (lf 13087752250)) (node (lf 17594266632214) (lf 14832738507) (lf 68727262249052) (lf 16912449632)) (node (lf 32438747488267) (lf 14564253847) (lf 3244397) (lf 32438747488267))) (node (node (lf 85771571798154) (lf 101717107957911) (lf 127558852591782) (lf 16643981342)) (node (lf 12282175639) (lf 1646787) (lf 63779392733266) (lf 12885729344)) (node (lf 53328528777241) (lf 1712209) (lf 3326211) (lf 136355548954736)) (node (lf 3288702989) (lf 14564368537) (lf 105562780467216) (lf 3288702989)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 68725718605853) (lf 13087473688)) (node (lf 79174434898054) (lf 12416639129) (lf 59380809351242) (lf 11677491246)) (node (lf 50031738724379) (lf 7047159881) (lf 112434676543674628493180980) (lf 16241279043)) (node (lf 1315106070263595042) (lf 1728595) (lf 3277107) (lf 1315106070263595042))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 53332488683552) (lf 105563585773596)) (node (lf 1812127763) (lf 12953542813) (lf 68726792478797) (lf 12214452278)) (node (lf 414348759850500116) (lf 58829174300683) (lf 66528238829624) (lf 15435874394)) (node (lf 1368201) (lf 16443416787) (lf 3244369) (lf 1368201))) (node (node (lf 10403029131) (lf 3825639475) (lf 1892455) (lf 12482723870)) (node (lf 1237015) (lf 581699) (lf 62129655578672) (lf 12483076154)) (node (lf 1318945) (lf 15906513101) (lf 139104664527069) (lf 16241279077)) (node (lf 90067113590792198824411146) (lf 1630359) (lf 3309941) (lf 90067113590792198824411146))) (node (node (lf 43431850270731) (lf 101167352135830) (lf 62129454243913) (lf 12482723875)) (node (lf 1253401) (lf 1745097) (lf 134706483716275) (lf 133053792796736)) (node (lf 53330676293657) (lf 62127843434569) (lf 3162391) (lf 138555109113976)) (node (lf 26941189349391) (lf 136903762026649) (lf 9664462864) (lf 26941189349391)))) (node (node (node (lf 2617368583) (lf 11216124826914795126800) (lf 68725987057693) (lf 10201374744)) (node (lf 2951695242168969052168) (lf 16711688377) (lf 130307900334283) (lf 11677728814)) (node (lf 50029859659787) (lf 15638012103) (lf 139104664576213) (lf 16912449603)) (node (lf 10846928735012479320070) (lf 16309199059) (lf 3195205) (lf 10846928735012479320070))) (node (node (lf 10268778631) (lf 63225610002451) (lf 1859683) (lf 10469720092)) (node (lf 5570256915) (lf 12886425756) (lf 110016824868412175078228012) (lf 126456051843126)) (node (lf 14832345243) (lf 112163810721930) (lf 136905641107641) (lf 16643981402)) (node (lf 1908913) (lf 14564368533) (lf 3211609) (lf 1908913))) (node (node (lf 11476787339) (lf 1499191) (lf 57181517660230) (lf 639006)) (node (lf 30238650327059) (lf 1630403) (lf 132507057660081) (lf 133053390143546)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 139104597410012) (lf 131956831289446)) (node (lf 129205167055019) (lf 53332287332377) (lf 3219847) (lf 129205167055019))) (node (node (lf 43432789811215) (lf 35737953558581) (lf 13282196226605860028488) (lf 737315)) (node (lf 101715631349911) (lf 56630151028807) (lf 134156727894194) (lf 1597518)) (node (lf 106113677893777) (lf 62128917192781) (lf 3227941) (lf 106113677893777)) (node (lf 26391433494542) (lf 51133398278171) (lf 131951059927056) (lf 26391433494542)))) (node (node (node (lf 4765048839) (lf 106114751783057) (lf 121510263619740) (lf 133051108442136)) (node (lf 6493974569610265067656) (lf 1531963) (lf 129758144512170) (lf 131953073193006)) (node (lf 85231410240267290920763402) (lf 15638143177) (lf 138555110105300) (lf 15435874382)) (node (lf 12282290311) (lf 5973385299) (lf 3342661) (lf 12282290311))) (node (node (lf 13490069641) (lf 92487031319405306755432466) (lf 133606435250403) (lf 128653330300956)) (node (lf 12013723795) (lf 1581121) (lf 139104127639757) (lf 136351656640566)) (node (lf 14832345229) (lf 7315529805) (lf 136904768684216) (lf 15704342624)) (node (lf 1044936280432230536) (lf 1777875) (lf 3342691) (lf 1044936280432230536))) (node (node (lf 13624500363) (lf 30790016974886) (lf 128108608643271) (lf 15435874334)) (node (lf 100615582834835) (lf 630857) (lf 132506722107568) (lf 13087801408)) (node (lf 35736342749201) (lf 43985767317574) (lf 3219847) (lf 133056611369066)) (node (lf 128654538793098) (lf 66526963769369) (lf 9663963152) (lf 128654538793098))) (node (node (lf 43433863536651) (lf 66524816023607) (lf 136904835915977) (lf 15704342563)) (node (lf 7969822190145161576596) (lf 15503794375) (lf 2007157) (lf 1597536)) (node (lf 105563922071696) (lf 62128917192721) (lf 3162411) (lf 105563922071696)) (node (lf 96768768688270) (lf 50583642456090) (lf 85772107743256) (lf 96768768688270))))) (node (node (node (node (lf 1597575) (lf 35737416622097) (lf 53332555817037) (lf 102264782405656)) (node (lf 81605370723237347941498886) (lf 12953526455) (lf 16712016073) (lf 100067235512366)) (node (lf 17044376608787) (lf 5436416071) (lf 68727597867093) (lf 15705071722)) (node (lf 434221) (lf 114912656949392) (lf 3211569) (lf 434221))) (node (node (lf 13355835527) (lf 16174686353) (lf 53332555735073) (lf 95667980976156)) (node (lf 7674638256168252833928) (lf 32438948806682) (lf 68727060930667) (lf 105565330604086)) (node (lf 102265051635858) (lf 58829174317131) (lf 66527500640313) (lf 16912449614)) (node (lf 127005338427527) (lf 5973385237) (lf 3293515) (lf 127005338427527))) (node (node (lf 5033287691) (lf 102266796662930) (lf 860261) (lf 286750)) (node (lf 117108525703317) (lf 35737886392352) (lf 1974385) (lf 12482887738)) (node (lf 17594266632206) (lf 15906480331) (lf 8389558380) (lf 15435874405)) (node (lf 58827831894059) (lf 1728711) (lf 3309933) (lf 58827831894059))) (node (node (lf 112160656171146) (lf 101717107859607) (lf 127008761233574) (lf 16912449566)) (node (lf 12282159251) (lf 1679555) (lf 63779392733234) (lf 126456722931776)) (node (lf 53328528777233) (lf 53331750412365) (lf 3350935) (lf 138554572243056)) (node (lf 7315267629) (lf 16711885001) (lf 9664225296) (lf 7315267629)))) (node (node (node (lf 106662426919046) (lf 62126769446957) (lf 68725987057749) (lf 10201186328)) (node (lf 95667176464522) (lf 16711622839) (lf 59380809351210) (lf 13087653934)) (node (lf 32437673615379) (lf 5973286921) (lf 112434676557187076642734132) (lf 16241942642)) (node (lf 1368103) (lf 63228026200147) (lf 3309875) (lf 1368103))) (node (node (lf 1122313) (lf 63225878454323) (lf 53332488618016) (lf 10469531676)) (node (lf 3422740499) (lf 16980123835) (lf 68727060930637) (lf 12214550582)) (node (lf 414348759850500108) (lf 99740291179273090748661770) (lf 66527433523256) (lf 15704342618)) (node (lf 1908903) (lf 14295916693) (lf 3162451) (lf 1908903))) (node (node (lf 11476770955) (lf 7852171315) (lf 57731273482311) (lf 12885426206)) (node (lf 17044108140563) (lf 614467) (lf 62129655382064) (lf 126456320278586)) (node (lf 18144022470681) (lf 15906611405) (lf 16980549869) (lf 16643981413)) (node (lf 90068884478223274941366282) (lf 118761350283414) (lf 3342709) (lf 90068884478223274941366282))) (node (node (lf 17043571204103) (lf 101167352037526) (lf 66527500755017) (lf 12885426211)) (node (lf 48932092846103) (lf 1745101) (lf 134706483585203) (lf 136352327729216)) (node (lf 53330676293649) (lf 62128917192783) (lf 3211543) (lf 53330676293649)) (node (lf 26941189316623) (lf 136903761928345) (lf 9664503824) (lf 26941189316623)))) (node (node (node (lf 4764852231) (lf 12953460911) (lf 139103053717661) (lf 126454038577176)) (node (lf 79724190736521) (lf 136902151184537) (lf 130307900334251) (lf 11677769774)) (node (lf 50031738740763) (lf 13490512009) (lf 139104933028053) (lf 737358)) (node (lf 12282355879) (lf 16309182611) (lf 3227973) (lf 12282355879))) (node (node (lf 13490004103) (lf 63225878437907) (lf 63229100089443) (lf 10469769244)) (node (lf 10134659219) (lf 16913006778) (lf 110016824881924623227781164) (lf 128655075131446)) (node (lf 10805813397) (lf 1679437) (lf 136905574121688) (lf 16912449626)) (node (lf 1515657) (lf 16443482325) (lf 3318163) (lf 1515657))) (node (node (lf 13624270987) (lf 31339772796967) (lf 57181517660198) (lf 737310)) (node (lf 30238650327047) (lf 1663171) (lf 132506990739664) (lf 136351925076026)) (node (lf 18144022437905) (lf 44535523139655) (lf 3162371) (lf 136354877866086)) (node (lf 129204361715851) (lf 66526426865689) (lf 83572547584016) (lf 129204361715851))) (node (node (lf 43433863553039) (lf 31339772813337) (lf 136905372803303) (lf 786467)) (node (lf 119307280507017) (lf 56630151012359) (lf 134156727763122) (lf 737347)) (node (lf 106113677861009) (lf 53331750395921) (lf 3309861) (lf 106113677861009)) (node (lf 25841342136334) (lf 51133398212635) (lf 133050571571216) (lf 25841342136334)))) (node (node (node (lf 9597689991) (lf 132504104607919) (lf 138553297895580) (lf 136349643374616)) (node (lf 7674566190327676371080) (lf 32439015923739) (lf 129758144315562) (lf 133052584837166)) (node (lf 85232590957988797898440714) (lf 14564270217) (lf 2039929) (lf 15704342606)) (node (lf 15503646887) (lf 6241820755) (lf 3211591) (lf 15503646887))) (node (node (lf 900803498022609030) (lf 102816619585683) (lf 128658297348290) (lf 131951865233436)) (node (lf 14161207443) (lf 35737953509409) (lf 139104396091597) (lf 138550679928886)) (node (lf 8117288054694580748428) (lf 5436448781) (lf 1121530463204868280) (lf 16107044960)) (node (lf 1400875) (lf 14564352151) (lf 3211625) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 30790016974870) (lf 127008828350631) (lf 15704342558)) (node (lf 10268893331) (lf 827465) (lf 1085497268139327664) (lf 12885540928)) (node (lf 53328528793617) (lf 43985767317518) (lf 3227907) (lf 136355146301546)) (node (lf 128655344099466) (lf 66526426767385) (lf 95667175669776) (lf 128655344099466))) (node (node (lf 25840603750407) (lf 66524279136281) (lf 16712016103) (lf 16107044899)) (node (lf 7969822186296669536392) (lf 13490512007) (lf 68727597867123) (lf 1597541)) (node (lf 319523) (lf 101553901283135817486237712) (lf 3244331) (lf 319523)) (node (lf 96768768655502) (lf 50583642390554) (lf 10200793112) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2a3b7c4490969 0x17923b8c20b0422 0x1dc63b885df0412 0x11523b9c36f06b9) (w 0xbc23bac2cd05a6 0x11ac3a147778632 0xf7430b47798e76 0x186a3bec46b0ef7)) (q (w 0x1dfe3b2873f07ba 0x5843c0c1170289 0x1e0e39a86650dae 0x1dee3ab877b0e75) (w 0x11823c2c31907e1 0xfa41784787887a 0x1e2e0b084308f13 0x15da3c6c46b0a51))) (q (q (w 0x1e3e0c6859b0b6e 0x6ac136479185c6 0x126a3cac2710f27 0x1dda3cbc2d705b6) (w 0x17442e247998686 0x12d617184b50b2e 0x9ba3cdc1d50401 0x126a3cec0e10346)) (q (w 0x824163479f89d6 0x1cc4205863e8f43 0x1e96066826c8f47 0x1e9e22d818f04e1) (w 0x5843d4c117028d 0x1eb60e381f28f57 0x1ebe0b0815d0bd9 0x10c43d8c52709a1)))) (q (q (q (w 0x91400747b3858e 0x1ede13e825c8f6b 0x127a3dcc3110605 0x5223ddc1fd00ae) (w 0x1efe0ad87bd81a6 0x135a3e0c1610585 0x69423147c38972 0x1f1e1f5853c8f8b)) (q (w 0x1b623e4c51109ed 0x1b023e5c6f1055a 0x1f2e3e582b30562 0xf823e6c4810a6d) (w 0x199a2aec55d0b6a 0xb2a2dac64f0566 0xac43a247cf844a 0x1be400747d18d96))) (q (q (w 0x1f5636e800e8fa7 0x3a3ebc6fd001d 0xf943c447d98d8a 0x4a400481268f13) (w 0x4a611582a2824f 0x14ea3edc6ab001d 0x6d429c47dd87d6 0x1b8c13e87428fbf)) (q (w 0x164c17147e18d62 0x6342b385788fc7 0xb8c128878e8acf 0x15e6288853a84a3) (w 0x1f5a3c7c1af0a79 0x7ea3f2c69503a6 0x75424f47e783aa 0x1fae21e849c8fd3))))) (q (q (q (q (w 0x136a3f6c5110a6d 0x11ec23247ef897e 0x6d429e47f18336 0xb8c2ae85948fe7) (w 0x1fd60e982008abb 0x1fde377846b0dd5 0x1fe616a82db08cd 0x3a3fdc68f001d)) (q (w 0x10dc32f47fd8dea 0x10dc39e47ff8cc6 0x18dc08587289003 0x20160e981fc9007) (w 0x13723dcc7b909b9 0x85c0ff4807835e 0x8fc1364809832e 0xc7426e480b81ba))) (q (q (w 0x1034394480d8632 0x1312407c6370e8a 0x81c1634811869a 0x13c02a809c9027) (w 0x205e25284d8902b 0x137426c834d0985 0x1d8a40dc1b91033 0x174c2ab481d89b6)) (q (w 0x6340008573103f 0x208e1ee852c9043 0x322412c1c703ed 0x155c00043b5876a) (w 0xf7421945578ab2 0x9ec13e861e8867 0x1a1c13e868a8ab3 0x20a613f85fe904f)))) (q (q (q (w 0x152a415c19303ed 0x9fc411482d894a 0x16402d84a29047 0x15402b84a280b3) (w 0x20be13e82c680b7 0x139a418c4b90939 0x6fc100483389fa 0x20de0ea81fc906b)) (q (w 0x193a41cc4b90aa9 0x9f4389483b84fa 0x8cc274483d8dba 0x21060d481fc907f) (w 0x1242421c2330545 0x8640ff4845838e 0x212618f81bc908f 0x135a425c19304b9))) (q (q (w 0x174c2d7484d894a 0x174c2d245af8b26 0x213e27f87268b4b 0x214618b83150379) (w 0x214e34e82070be9 0x214a42ac1e90412 0x129c2a548538ee2 0x216613f86ee90af)) (q (w 0xbc242dc4a7099d 0x6d426d485d8762 0xc7c178485f89ae 0xeac17848618766) (w 0x219628d853690c7 0x219e29b81b90a75 0x164a434c60d001d 0x164e1718001103e)))))) (q (q (q (q (q (w 0x207e11682311041 0x13d2435c5510a39 0x904138486d886a 0x21c612082aa90df) (w 0x1552439c20309bd 0xf417848758766 0x107c1778420807b 0x10861208794883f)) (q (w 0x14da43bc3b709e5 0x3a243c48707ce 0x13ea43cc0e701d2 0x13fc296487b8482) (w 0x21fe20483fa90fb 0x2206192832b0b25 0x130a441c43d09e5 0xa7c2744885869e))) (q (q (w 0x89426c429f8926 0x22261b7835e910f 0x1372445c4a70919 0x45c1ff488d88ee) (w 0x80c23484dc911f 0x224614282c70a5e 0x224e194810b07fd 0x124a44ac88509ad)) (q (w 0x1d40a348978652 0x226e08481449133 0x227623583dd0a5d 0x80244fc40907fd) (w 0x2140a348419082 0x15942c885a89143 0x13d2197c001065e 0xde426545a98482)))) (q (q (q (w 0xdbc265437988da 0x22960d784669147 0x22a621e88a788c2 0x1512455c14d0585) (w 0x145435188ad8812 0x1a5417888af89fa 0x22a41e382fd09e6 0x127419984a50d26)) (q (w 0x22a621e868f0946 0x22a427d81d9048d 0x180a454c009087a 0x33406983cf07ca) (w 0xf7413f80f09163 0x1a1c32488b10c06 0x22ce11584f681e3 0x177a45ac22b04bd))) (q (q (w 0x3c40a480750072 0x1924458802f0d22 0x1a1c34788a90606 0x177c01c8602805f) (w 0x1924017815f02b6 0x22d427b402f8d2a 0x34c1e783b301e3 0x22ce27e88b2916b)) (q (w 0x2432480eb1169 0x22d6343860304fe 0x189c45bc10b0289 0x189a45dc0c71173) (w 0x5340aa8103018e 0x40c0b888b8917b 0xe1245dc8bd1176 0x27e04e809f09aa))))) (q (q (q (q (w 0x18409f83b701e1 0xa4c34581611172 0x22ec13980f301ea 0x522078c6950d0e) (w 0x3c42ef807502be 0x1a541e788b1005e 0x22d434383e50c92 0x1a3c45483030d26)) (q (w 0x8a4345402f8d22 0x144c1f1886681e3 0x3cc01786a081e7 0x180c01c809e805f) (w 0x5340af815b0bbe 0x192434a88b1028a 0x102c216409f85de 0xe160ad864881eb))) (q (q (w 0x134082809f0d0d 0x1a3c181802f00a6 0x18402f402f9152 0x102c2ef80690c4e) (w 0x125c2168899028e 0xecc34484f3022e 0x1a4c32483cf0842 0x21c2026c6910d2a)) (q (w 0xf44026405f83b2 0x45c0a280cd079e 0x1a4c02f86490d12 0x3941f283ce809b) (w 0x1340ad809f8c06 0x1924017868f0606 0x11ec231404d8d2a 0x1454262819f09ab)))) (q (q (q (w 0x22a6177843d09e6 0xb8c45ac36b0861 0x10b42c884070b3a 0x34406780010aca) (w 0xf3c1e883e50c06 0x1a5c334868d019a 0x1a4c34886490736 0xf7421648b98d2a)) (q (w 0x192445c81449177 0xe1404f48b9820a 0x1a54181804d1172 0xbc45480410d1e) (w 0x10c41b7869c805f 0x10b420486a30972 0x14542a386a2809b 0xbc24a84f309fa))) (q (q (w 0x125c155402f894a 0xf3a04fc7b509f6 0x27a454c3e501be 0x1e040a28689020a) (w 0x22c4454860302b6 0x192418186930d2a 0x27e347802f001e 0x13ec25187b503b5)) (q (w 0x21e418183ce9153 0x1a1c12184f70766 0x3c454843d013e 0xbc19a868f005e) (w 0x189a017c2ef0d1e 0x102c351809f8562 0xa3413748a98812 0x10b245cc19d1163))))))) (q (q (q (q (q (q (w 0x22e430148bf8812 0x1a54324815b1183 0x230e347800310f2 0x2302462c04d0d25) (w 0x21e446188c507ba 0x1a4401780030d1e 0xa4c45e48798d2a 0x177c34583e50066)) (q (w 0x56c0af81610c06 0x19a45ec6950c92 0x89c05080a502e2 0xdbc1b8869d0bbe) (w 0x91c454842f06ca 0x8401388af09ee 0xf7430180e3079e 0x21e445e804d07a2))) (q (q (w 0xbbc25286930d2a 0x1a4401780050006 0x1362ce82e2805f 0x1a82033c0fd0c05) (w 0x1152017c0f3005e 0x22be34e887988d6 0xb0a45ec0e50c05 0xd9421748c182da)) (q (w 0x23160ec87b49187 0x231e123800903b5 0x1a2a464c2930595 0x5b421648cb9122) (w 0x233e0dc82ca919b 0x133a468c28f0a79 0x13f42a248d386de 0x235e35184f311ab)))) (q (q (q (w 0x236643383d10855 0x236e350846b0995 0x13b4348836f11b2 0x102434c869d11ae) (w 0x12f425d84a50d46 0x235e347802f05e2 0x102446b88d509ed 0xbc425e86a3094a)) (q (w 0x1a4c34a868f005e 0x67c46288c691ab 0x11fc23084630056 0x13cc27d84a30a3a) (w 0xd1c25e88d5087a 0xbe347802f05e2 0x235625d839505e1 0x151427e886711b5))) (q (q (w 0xdbc25e86a30812 0xef4348869305e2 0xbc252868f072a 0x173246bc69d0d32) (w 0xb8c286859b0b6e 0x14a4297837504a6 0x236e23583790996 0x1a5246ec1b104dd)) (q (w 0x8a446448d791ae 0x56c34585df0c06 0x237e0a6816102be 0xbc34788d511ad) (w 0x2fe05f826c91af 0x118c470c1ab0a79 0x11a445148e388fe 0x23961e384610d22))))) (q (q (q (q (w 0x239e23f819f08c5 0x23922cbc59705c5 0x1a7446b843d094a 0x14da46bc695005e) (w 0x235446b48e588ee 0x1552017c02f0d1e 0xa4413748d58a22 0x23a617983ce91af)) (q (w 0xa5c3f9c7f30595 0x56c0b086030d16 0x10ac21783d1029a 0xf0c3c748eb8812) (w 0x23be0aa842c91db 0x219c201862707a2 0x1a8c28888d50832 0x1a44349836f11d6))) (q (q (w 0xbc401786950c92 0x177a478c69d0d1e 0x13f42a448f382de 0x23de2cd82e291eb) (w 0x14ba47cc36f0855 0x10d427948fb84fe 0x23fe28e84f291fb 0x1e3420184fd0aa9)) (q (w 0x12c410949018856 0x132c268816102be 0x16dc2c48903885e 0xf641e982e30b36) (w 0x1a5c346840911f2 0xdbc32486a108d6 0x166e0f384b48b13 0x132c26883d907a6)))) (q (q (q (w 0x11ac34b868d1202 0x1a741b789018d46 0x16242448699066e 0xcdc34a86910d26) (w 0x23c434c869d0d42 0x162634782f1005e 0x135a23ac47508a9 0x1d41af48f18906)) (q (w 0x10ba483c371120b 0x27c34449098812 0x51c04fc1170216 0x57c03a89090d46) (w 0x1a4434a85df0c92 0xbc42f83650702 0x16262c4868f05e2 0x1a4a2d7c5af05c5))) (q (q (w 0x8a42ef45898b12 0x242e0b0815f0d16 0x1a72486c0f30b11 0x22bc34c490f8f1a) (w 0x243e4878698915f 0xeea488c4af0995 0x17419a43bb818e 0x22f2489c49d0936)) (q (w 0x22f63458827050a 0x102448ac5550d45 0x12bc17149178806 0x162c2c884cb0b3a) (w 0x22bc47c89030612 0x11ac34b868d0812 0x162e34e836f0d32 0xbcc2cec0cd079d)))))) (q (q (q (q (q (w 0x24660aa842e9207 0x155420b84030c4e 0x1a741b7858b0d46 0x100c217491b8736) (w 0x237c48486a30aaa 0x1a8448d885f06ca 0x162c324491b8c92 0x237c1b289088b17)) (q (w 0x1454351858b10be 0x1a4c48984351236 0x1a8434a86490d22 0x1624177839b121a) (w 0xa822c4c02f0d1e 0x4341fe458b8456 0x246e15481da921b 0x126c3f584fb00ba))) (q (q (w 0x16262c4802f087a 0x52248ec47709ad 0x9ec163491f80ea 0x248e145853a9243) (w 0x322220c2db0881 0xb641cc49258172 0xcd616b83348733 0x1e62181c2d50605)) (q (w 0xaf4429479985ae 0x21ae1db886a90a7 0x11ca0e7c181039d 0x112c2864473888e) (w 0xbee16682fa8a1b 0x742198c2cf0661 0x112c28741d18302 0x142e225850a8a1f)))) (q (q (q (w 0x8ea11ec1830479 0x60c11c423b8306 0x6560bf81948473 0x12ca25bc449096d) (w 0xb441c944b38892 0x7360c081cc8727 0x10e217cc2cd05f1 0x61421d4439830a)) (q (w 0x38607088b88877 0x2202197c2cf065d 0xb543dc4881859e 0x158e2b180008f73) (w 0x22b2c5650001 0x157c000455b8ab6 0x62b080008abf 0x6322b0c5730319))) (q (q (w 0x15dc0c645738aea 0x15d62ca82e2831b 0x16e2171c59905c5 0x174c2b645778ba6) (w 0x15f62e9857c8adb 0x15d22adc5d50ab5 0x17442af45758baa 0x15ce2e885728abf)) (q (w 0x22cac5d10b2d 0x172417140018b92 0x165e2db85a085c7 0x158a2ccc5b70b4d) (w 0x16dc47b45638b6e 0x15a62c885688b43 0x15922c1c5910b05 0xb4c21c45658b22))))) (q (q (q (q (w 0x10ee169843a8873 0x10ea21cc4450871 0xb6c21f443b888a 0x169e16d800e8b23) (w 0x3a2dbc671001d 0x194c00745b98dfe 0x1746381800e8b93 0x3a2e9c70f001d)) (q (w 0x18c400745d58e16 0x19c6389800e8c63 0x217a37fc707001d 0xca41fd44c38986) (w 0x22e61a784da8e07 0x9b247bc1dd0555 0x158c2c74927877e 0x21de1d588768b1f))) (q (q (w 0x24a627a83ad09f5 0x24ae34d888b0d39 0x2392496c2f3114d 0x1034449492f8a26) (w 0x23f61c688fc881b 0x772498c4350919 0x80c16341dd80aa 0x24d61c684f69267)) (q (w 0x24de03a837306bd 0x2252436c22b10d9 0x80c162489588ee 0x24ee23b84dd1273) (w 0x9aa49ec3010ff5 0xbdc1b0493f8352 0xe44440407180e2 0x250e1fe83ff1283)))) (q (q (q (w 0x126a4a2c4a50a89 0xa140334947894a 0x19e3458273117a 0x1e924a4c025001d) (w 0x42c0a347a58456 0x12cc2d085c69297 0x12c425787908b8f 0x253e10184d0929b)) (q (w 0x14ea4a8c4a70995 0x254e2a4827309fa 0x24524aac28b0a79 0x155248ac4fd09fe) (w 0xbc26045198a32 0x1a3c1788515122e 0xdbc34f842b0983 0x167c17d49578d3a))) (q (q (w 0xd7c23880170aea 0x25661b785290ee6 0x1a743468697080a 0x1a84487844d066e) (w 0xdbc21586930652 0x256e34989570d3a 0x126c45383331279 0xbc2c4843d072e)) (q (w 0x1a84487895b0d36 0x1a4434989570d3e 0x28c034835e927b 0x1a2c10188530652) (w 0xd3415984cf0d36 0x189c2528353097a 0xdbc215840b122e 0x24f427e88538d3a)))))))) (q (q (q (q (q (q (q (w 0x24f6349869112ae 0x80c1c088f30589 0x1272479c4d909ae 0x245c27588a903b6) (w 0x12340f184b692af 0x1a2a4adc493096f 0x189c25f82b311e6 0x1294498495d8816)) (q (w 0x14541ca891709e6 0x1a3c4ae895f85e2 0x10d428a84f292c3 0x129425f848d05e2) (w 0x10ac1c6836509ae 0x14a4234896107f6 0x23ca4b0c3290d1e 0x12fc159868b08f6))) (q (q (w 0x257c479c40b0c4e 0x11ec26b495f8d1e 0x12fc2aa834b12c7 0x10ac1b2896292cb) (w 0x16be2d7839292cf 0x1a7a4b4c4a50919 0xccc24d496192c2 0x255e48b895709d6)) (q (w 0x13ac42f834b1071 0x126c1a1885e92d7 0x16241ca82f112d6 0x1a3c4b0869b005e) (w 0x13ca4b0c69f0d42 0xca41ca895f087e 0x20e425f869b05e2 0x25ae3478403122e)))) (q (q (q (w 0x12fc2aa834b10bd 0xca44b4896692db 0x13cc34d8435087e 0x25b417883950b12) (w 0x24f44b084fd12d6 0x1a8c34986910d1e 0x5c17d493d8d3e 0xdbc1af877312c3)) (q (w 0x1a240f082a492cf 0x1a5c28088a9031a 0xfcc27249698cd2 0xca41fb843912d2) (w 0x16842cf85bb12ce 0x133c23584710aea 0x101c34686970996 0x19a4b4c36f080a))) (q (q (w 0x24541dc852d0566 0x129448ac9170a32 0x100c35084e112d2 0x164a4b5c40b0c4e) (w 0xd8c1b580450102 0x11a423082f306ba 0x10041c884e30a52 0x10dc34c8649013e)) (q (w 0x1a5c252848d0922 0x110c19486690d1a 0x25b634784e10912 0x100c35084e11229) (w 0x1a6a48ac40b0c4e 0x24544b6c4b912da 0x1a7420284070d42 0x2456348869512d6))))) (q (q (q (q (w 0x10dc27184730a51 0x16542df85c512b6 0xca4381838f0aea 0x16fe485864888e7) (w 0x11cc34d84b909b6 0x10ac1b2836b06ce 0x1a8c3468697085a 0x245435088f90d3a)) (q (w 0x242e35186910d2a 0x1a6c19484370919 0x24f248ac4a50972 0x242e34986951216) (w 0x19c49ec2c30d15 0x245c28c83b90566 0x102c31384030d42 0xd7421b896080cf))) (q (q (w 0x1a6c194848d06be 0x12944b4869d0972 0x167c35084e100ce 0x101c21284230aea) (w 0xf4c1ec868d0d2e 0x15942d1496b8d42 0xe44024896f802e 0xffc3b9835f12ce)) (q (w 0xdbc19487030922 0xe44021896e92e3 0xffc3b9835f12ce 0x52a4b7c36f07f6) (w 0x192404083610036 0x13941c883f91102 0xc942d085bb0872 0x1484235897112de)))) (q (q (q (w 0x19a434686970996 0xfe61b783d307b2 0x25be20b841905e1 0x189c4b8c2b30d15) (w 0x25d60aa816112e7 0x25e621789778c92 0x27c324497b86de 0x25f634d832907fe)) (q (w 0xb14345497f8972 0x136c2ef82030452 0x2606217836506e2 0x25ec34e897f12ee) (w 0x1a4c348896b0d22 0x25fe0a0864892d7 0xca41ff835f085e 0xdbc017869b1307))) (q (q (w 0x126c19183fa930b 0x261e2c4843d071a 0xe54498c93109e5 0x1a6c17883290a2a) (w 0x1a3c252802f097e 0x25e421489809313 0x25ec34e86911312 0x25ac34f86930d22)) (q (w 0x113c26544298d46 0x259e24689670ee6 0x1294017869b0652 0x255c2c4497987b2) (w 0x262634f84c112af 0x12ac16182830319 0x262434d832912ce 0x1a744bc82b30d16)))))) (q (q (q (q (q (w 0x108c212869f0cd2 0x15d42cf840b0c4e 0x1a3434b84070b42 0xeea255c3d907a6) (w 0x255a1ddc515072a 0x6ec0804957897e 0x9cc4ae88bd12cf 0x189c159868b0586)) (q (w 0x12ac1dd82f10816 0x100c212840b0c4e 0x180c4b5869f0852 0x1a54347890b07ba) (w 0x1a8c34986910d42 0x1a541e888f88853 0x25a434a44ab8d3a 0x242e348869d0d42))) (q (q (w 0x129448b83b30a31 0x100c34a84e11216 0x236c27e89589217 0x1a8c346869710a6) (w 0xbc34d83290d3a 0x236e34f86a1094a 0x1a6c15281bf0fd5 0x1a5c4ac832907ee)) (q (w 0x113420284070d1a 0x25760cf88b092b3 0x1a2427e8959121d 0x130446d88a9122e) (w 0x101c202890b0d3e 0x1a8434a869d0956 0x12ae1e886a30d22 0xdc42ef822709b5)))) (q (q (q (w 0x21d2260c42b06ca 0xca449848758762 0x1a6c17885150752 0x1a3c252802f097e) (w 0xf444bb842c91b7 0x242e21486a30d2a 0x13844b688750a31 0x1a42487c3d10d42)) (q (w 0x1a8c34f869311b6 0x9b40e1858a91b7 0x14a423785a1031a 0x9cc4138283117a) (w 0x1a2c34c869b0a5a 0xbc415988f312ae 0x245c43a868909fa 0x243c34f88db1152))) (q (q (w 0x101c202840b0c4e 0xf44255890b0806 0x1a3434b868f0852 0x1a4435086950cd2) (w 0x1002214c6a30d26 0x167c4b0429f853e 0x108c2ba835f06ba 0xd9c239446f87b2)) (q (w 0x1512239c42b06d6 0xbc34f84ab89fe 0x13fc2a448db894a 0x2cc13c825e9217) (w 0x654440818d015a 0x22bc22b84b105ee 0x16ec235843b0996 0x15d42d086990af6))))) (q (q (q (q (w 0xf4c192898707fa 0xdbc47c887f07b2 0x1a7c2c4838d11b6 0x19a4204869d1216) (w 0x236e34d86970d1a 0x1a82487c3c7114d 0x129c2a248db91b6 0x255e204890a9263)) (q (w 0x1eca4acc6a10852 0x5cc0b8868b0ee2 0x102c1ee86270c06 0x1ece0a6842f0862) (w 0x1074324816112e1 0x1a8c270896b8a32 0x255c25282ed05d6 0xdbc21787b312b2))) (q (q (w 0xfe635088f907f2 0x138428c84a512d1 0xdbc3d9895905da 0x255c35183f90806) (w 0xbb44b543f98d42 0x1a8c21484b905d6 0x256635084e11216 0x1a8a4b4c4b91301)) (q (w 0x1a744ac89691216 0x250a4acc69b0d42 0x42c0a281470026 0x177c0b886270c92) (w 0x1a5c0a6842f06e2 0x171425949438cd2 0xbf423c84608967 0x1a6421b895a92d3)))) (q (q (q (w 0x110c34e842912d2 0x256e34784e10912 0x256a4b5c0810ac9 0x171435083291216) (w 0x25644c183670b2a 0xf4c1ee86031286 0xfe4346869707b2 0x12e426045c58d42)) (q (w 0x11a442644c18d46 0x13fc2948545109b 0x130621583650982 0x130434d890b08e5) (w 0x1a8434686970b8a 0x1922239c3f90d3a 0xacc31344c191be 0x5b40b289728b8b))) (q (q (w 0x1a6c194846e9287 0x1a3434b84b9122a 0x10243518405080e 0x1a2c03a87aa88df) (w 0x5cc34485df0c92 0x1a8c03388a902e2 0xf4420586270812 0x1a841ee8603084a)) (q (w 0x11cc35084e108de 0x180a033c3f90d3a 0x177c0b881751196 0x534218836506e2) (w 0x110c34c89690852 0x138434784b9122a 0x1462237c6a10d46 0x534465c42905da))))))) (q (q (q (q (q (q (w 0x5c446549158d46 0x245421883710bbe 0x224407848cb8d46 0xd941b885df09b6) (w 0x232c30189430862 0x1a8435184e108de 0x102420586270806 0x19c1fc869d08e6)) (q (w 0x10f417e846080cf 0x11a4235869907f3 0xdbc4c1869b0996 0x11ce252898508df) (w 0x2404192809f07fd 0x1a8c21e86990c92 0x1a741b789830d36 0x1a6c21482eb1226))) (q (q (w 0xdbc34789830f66 0x19c34f869d08e6 0x9e4295409f8d42 0x115c0ca818d0a12) (w 0x1a64457846b05ee 0x65634e86690d2e 0x10ec0ca843d1225 0x15d42d0857b0b76)) (q (w 0x11bc25284b1095e 0x260c34d88db05d6 0xf6434686970d1e 0x1a84033869f07a6) (w 0x27e04f869d06de 0xe4a0cac3290d35 0xb8c32481110b62 0x1c0c4c1836707fe)))) (q (q (q (w 0x11be34686970652 0xe4a239c43d12d1 0xd5c43f889f016a 0x16c42dd843b08aa) (w 0x10bc1b382e30b42 0x1a5c2a285210982 0x12e435184a50d1a 0x1a6c01784730d32)) (q (w 0x1a7c1ec83d308de 0xc5418884d68727 0x177c0af8648895f 0x217c1ca82f10702) (w 0x1362260c68f0b12 0x16fc18dc4db0636 0x1a6c34f89810982 0xe4c1ec83d308de))) (q (q (w 0x27e3508067013e 0xd721c9c473005d 0x23e2237c35f12c2 0x8a426e4473813e) (w 0x12e42a586a28983 0x12fc351457b894a 0xe6c1d082f10a8a 0xd8a2c4c4a50d1e)) (q (w 0x25a434c844f12fe 0x16bc1d085890a52 0x2d421a836b06ce 0x10b41ff848d0856) (w 0x15ec34d83290e06 0x15ee3468697094a 0x10ac2c4c36510bd 0x19c350809f0af6))))) (q (q (q (q (w 0x126a04fc4730d3a 0x46411d4473887a 0x6340f082a50542 0xb0c162828304fa) (w 0x22a415986890d16 0x1a8c20586270cd2 0x168403384250812 0x1a841ec82e30b1a)) (q (w 0x1014203868d0d2e 0xfe4017423b813e 0x167c23783290d36 0x132c23484710aea) (w 0x1a643468697094a 0xc8c4968772805f 0x11bc0ca843d0936 0xdbc3508699005e))) (q (q (w 0x1a5c2ba859f0d3a 0x94c286402f8d1a 0x11ac3c681958a5e 0xc1417185cb005e) (w 0x1a741b787b30852 0x101c350868d0d2e 0x1a7c04f8409080a 0x13ca017c23b00ce)) (q (w 0x11be1d983f9872a 0x123421a896912bd 0x12941c9869b0652 0x11921c9c4090d46) (w 0x11ec41382fd033e 0x13f428a852d05e2 0x1a3c1c989170566 0x1a8c479840b0c4e)))) (q (q (q (w 0x19c34f86a10812 0xe4e04f802f0476 0x14a21fcc51507f1 0xacc49e4195832a) (w 0xec080450d8d46 0xa1430183e902e2 0xfa6139868b117a 0x109c2ef850d0566)) (q (w 0x654227835d06e2 0xbc418282e30b96 0x10fc194848d07f2 0x129425c84bf0d36) (w 0x1a7c34686970d1e 0x102c3138405080e 0x65634c84090d46 0x5bc21483e90bbd))) (q (q (w 0xb8e34586a1029a 0x10c4162836510e5 0x14b4294846905c6 0x245c15984fd0d16) (w 0x1a840178393032a 0x1024351840b0c4e 0xbe11d8067013e 0xb2a033c38d09e5)) (q (w 0x11c198409f8452 0x166a0cac36106ba 0x8ee26584d10682 0xbc34942e388d6) (w 0xe4e49280fe805f 0xfa6233831508c5 0x109e25c879f1071 0x10f423983451225)))))) (q (q (q (q (q (w 0x92612482aa8853 0x113e18c831d0f85 0x2532286c5250a91 0x15242bdc5090a0e) (w 0x131424d459b8a96 0xda61b489108b63 0x9aa017c02f0d29 0x2dc06445bb8482)) (q (w 0x131205bc1010206 0x24ea2dfc49b069e 0x15fc0e745cb9186 0xdbc217457f8ae6) (w 0x9cc1e8853a8d43 0xb1a3cfc2c3085a 0x6c426c47b384e6 0xf9c1f182f0904f))) (q (q (w 0xfbc1f682f087c7 0xfbe14b82ca87db 0x1dde1d8834b0eed 0x1206176848110c9) (w 0x219626c81b10a79 0x1712439c4bd05e1 0x1e2c218868b02aa 0x10c22e2c3d106de)) (q (w 0x11dc26b897506ca 0x14f2457c3d10972 0x8bc2734297852e 0x160c2b381cd0a0a) (w 0x1512117c6690d2e 0x13420785058a06 0x123c26781e1045e 0x129c196832706f2)))) (q (q (q (w 0x1a5c34e892b06de 0x8be34d84370d1a 0x14f427e8945104d 0xcb6351847711ca) (w 0x23aa1bcc323128d 0xcb22c1c69d06de 0x1a4c34a86a30812 0xe341e7432d805e)) (q (w 0x19241968582917b 0xbc34986950d46 0xbbc4168912865b 0x254c16345838d1e) (w 0x136c10182290d16 0x1a3c2c182f10976 0xdbc34e83650812 0xbc47583710bbe))) (q (q (w 0x1a7424088df0d26 0xcb422088eb06de 0x1a4c351802f0c92 0x2304301432d8d2a) (w 0xa5414c84818d16 0x1a5423f853d04e6 0x11fc4684583805e 0x219624188649197)) (q (w 0x73c15248db8972 0x170c19583f70afa 0x132c17a876f0ee6 0x83c29e84690476) (w 0x1a5c16182c504e6 0xdbc20284070d1a 0x8ee01c8100839f 0x1a2c0e781610c91))))) (q (q (q (q (w 0x1a7445486890566 0x1224205862711b6 0xcb401785410d2a 0x73e2c186990d26) (w 0x73c46d897b0d39 0x73e0178695065a 0x1a74196c36f12a1 0x12b42c945838d36)) (q (w 0x123417b82f50092 0x1a6421b84550926 0xe4444f858308ee 0x1a3434b8703071e) (w 0xca434f802f0cd2 0x11a434984090d36 0x129c413869c8b07 0x14f427e8545094a))) (q (q (w 0x102434d802f0a6e 0x1a5435185830d26 0x11fc017476f839e 0x72c1c88564904f) (w 0x22a40268689053e 0x1a3434b8407080a 0x7320e5c4930cd2 0x158c2c08649022e)) (q (w 0x1c0c1ff83910092 0xbdc17a81e30396 0x10dc22a8493091a 0x19a434688270d32) (w 0x73c34d83290d3e 0xa7e23486950d26 0x1a1c148828b0901 0x13f413984e70466)))) (q (q (q (w 0x22a434485370a7a 0x1a7c4718699086e 0x73c34d868f0886 0xa7c01786950d26) (w 0x1a4c0e7897c853f 0x25020e7c76f053e 0xe04260429f871e 0x5b40b5868b0bbe)) (q (w 0xf8c1f58603117e 0x1a3c47c869d08ee 0x10240e783d1005e 0x17140e7438f8d26) (w 0x1204457869c8903 0xe3c35181cf005e 0xdbc3e1869c871f 0xe3c324448186ca))) (q (q (w 0x13061e08460871f 0x1a3c413838f0886 0x3c21c7c695039e 0x12ec30184db02da) (w 0xdc41f183eb0bbe 0x23e4215869d06ca 0xbc3478409117e 0x1a4c34a81cf07a2)) (q (w 0x17164a1842c81e3 0xfac25e8603122e 0x1a541e8868f07c6 0x3c435185310d26) (w 0x1712334c02f039e 0x115417b82f50396 0x160c19484370d46 0x1a5423486690d36))))))))) (q (q (q (q (q (q (q (q (w 0xe3c34c83eb0c06 0xbc34f869307a2 0x250c2184583839e 0x1a5407886a30902) (w 0xbc1e883eb0c06 0x137a078c583039e 0xd9434585df0452 0x22fc215816d02d6)) (q (w 0x180c34a8409045e 0x73c01783d107d6 0x10dc24684a50b06 0xca41c786990d3e) (w 0x8be34980f10d36 0xfac30185c50d29 0x8bc35181cf07a2 0xbd40e541cf805e))) (q (q (w 0x8be21b832905ee 0x116c1b580150395 0x73c117835d06c6 0x3c434d8329086e) (w 0x1a4c34a838f0d32 0xd9426d40158d3e 0x72e1de84f281e3 0x22fa0e7c0d30289)) (q (w 0xbc1f58603070a 0x1a8c34983d10d2a 0xe160b2842c845f 0x235420184190c4e) (w 0xf8c1f584bd0c06 0xbc1e886950d1e 0x1a721c7c015045e 0xf4434a88f912ca)))) (q (q (q (w 0x54117802f0a22 0x214c455868a8903 0x9cc24088f3052a 0xf4434a88270a72) (w 0x54117802f0a22 0x120421f81ca8903 0xbc288868f07c6 0x1a4c1c78015045e)) (q (w 0x19e0338702845f 0x23d41178867005d 0x1a4c35186950812 0x10fe2888866871f) (w 0xbc00a822f071e 0xbe25d82f0802b 0x1394274824f0a1d 0x93e0bc82ca845f))) (q (q (w 0x10721c7c5750b3d 0x83c2b3448185da 0x160e17984548a1f 0x142e2d085cd0a15) (w 0x13ca2cfc34510b9 0x21ba2e2c3950a26 0x21d417845cd8f26 0x221a2efc4b9089e)) (q (w 0x914155460388f6 0x19a61a288628c4f 0x14da11cc58d0471 0xea41cc447d88fa) (w 0xbbc25f85188b1b 0x11fc14c853c8a33 0x1a3e06f80fa8d0f 0x1a4234ac22b04d5))))) (q (q (q (q (w 0x12fc1f14015802a 0x1a5e069825e8d23 0x135a34cc2950a79 0x1a6e25f85550a62) (w 0x14e434ec3b30a35 0x1dbe3f0852a8d47 0x102c35f82b10c51 0xe9c12847938812)) (q (w 0x4bc09681e5067e 0x9460df81f283cb 0xaaa413c2850d79 0xf7445f485383aa) (w 0x218e10e81fe90bb 0xb0a43ac3dd0d79 0xa0c16148a9850a 0xb0c12985489157))) (q (q (w 0x237e1028560915f 0x239608881150ac5 0x1fba475c2810585 0x8140c647ef8702) (w 0x240604581fe91e7 0x11ba489c22103f9 0x5f407c4915887a 0x24ae0ef8200922f)) (q (w 0x3c249dc19b08c5 0xd1c19a40f1894a 0x232249ec4a3093a 0x6ec05349418446) (w 0x251626284729287 0x7ea47ec8fd1115 0xd3c42f49478336 0x1f841f58612929b)))) (q (q (q (w 0x59c311495984f6 0x257e0c781f492b7 0xe1a4b0c88b0e89 0x2f400749658686) (w 0x25c612384fa92db 0xb124b9c1d30491 0x69413749758422 0x25e60b6861092ef)) (q (w 0x1ac24bdc1c70e79 0xbf4453495992b2 0x25fe0ed84a292fb 0x178a4c0c2fd05e1) (w 0xe3c17c49838416 0x8cc12e438f859a 0x261e1048920930b 0x13720f5c1eb0541))) (q (q (w 0x63c34a49898372 0x262e0f882a10d2b 0x118a4c6c1930e75 0x2034017498f88ee) (w 0x264621b84e6805f 0xd1425082a9048d 0xf8a250c4bd0aaa 0x13cc06084a105b2)) (q (w 0x1444433851109ea 0x12741a384a28943 0x1dc04285da9327 0x195403985e8932b) (w 0xdcc2684997932a 0x266e04281489333 0x1b824cec19303e9 0x2634358499f917e)))))) (q (q (q (q (q (w 0x26861b78430931b 0x1b8c327815f0bc9 0x195408486329347 0x14e24d3c6c7134b) (w 0x1ebc4d149a98362 0x219a4d5c14d014e 0x82436f41cb8396 0x26b626584cd06de)) (q (w 0x26be03480a1132d 0x26c64c984c50939 0x26ce36f80850c9d 0x7360e685630b01) (w 0x26d62fb821d0dd9 0x25224dbc3291111 0x25260fe81fb00a6 0x26e627a89290a39))) (q (q (w 0x118a4ddc3290dc1 0x6ac0fd49bd887a 0xdf439049bf8362 0x102c32249c186e2) (w 0xf742fe49c38812 0xf7430849c58c86 0x102c31549c78e6a 0x12e426c49c98d96)) (q (w 0x2736194835c9397 0xd8a4e7c32906bd 0x68c13849d185e6 0x18d420a873693a7) (w 0x213c39149d59386 0x4041da80f8909f 0x275e0d581fe876b 0x128a4ecc1d51279)))) (q (q (q (w 0x13f449a49db83aa 0x212618e8848926b 0xb2a407c9d5101d 0xe5c27b49d5852a) (w 0x277e253865e93bb 0x3c4f0c1991201 0x3a4f1c65303a6 0x7f404589e58112)) (q (w 0x7fa4f1c65313c6 0x25b44f3c0230052 0x27ae137826b13d3 0x1e3a4f6c1af0a71) (w 0x146e4f6851b0766 0xe261c482eb0715 0xe621c5c9090cb1 0xe2c33383cf0a22))) (q (q (w 0x14011865705da 0x6ac0ff8055011a 0x81c3248203137e 0xe1c18885350bb6) (w 0xd9429984d9069a 0xc6a1a6c2030712 0xbb428e82030a9e 0xbbc1c345358a3e)) (q (w 0x195c1c5866693df 0x13624f8c3650717 0xe1c25f89f38372 0xb1c10185350712) (w 0x195a29ac9f10712 0xb1a4f8c6670812 0xd3629a8665069a 0x14d60ff805503bd))))) (q (q (q (q (w 0x27d60d881ab137e 0x1336104846b0999 0xc24fbc4ed0881 0x10c41b0830f0022) (w 0x1362008c371012a 0x1a40fe403188ee 0xc3e205842e812b 0x6c426f49f982d2)) (q (w 0x27f6329869093f7 0x5a4162820309b1 0x120c4fe82b10c46 0x28061e1826e93ff) (w 0x19644ff82af0c9d 0xbc41c1834c93ff 0x5b426c84dd097e 0x6c432785ff0cb2))) (q (q (w 0x145c13982950532 0x120c4ff88670a7a 0x1ffc273434d8ca6 0x118c325865d0466) (w 0x14f422181ab051e 0x13f4241865311b6 0xd3432685110cc6 0x27f426b434d90ce)) (q (w 0x120c1a686530eee 0x194c34d83e28a2f 0x19640b784308d37 0x89c11285db0c9e) (w 0x1a6e34d836507a2 0x194c34d869109b1 0xd3628b8483069a 0x198a28bc3290cad)))) (q (q (q (w 0xca41ff44f989f2 0x1ffe201842c8d37 0x1e1a4fec38305e1 0x19624ffc31d0626) (w 0x11cc1918a038ee6 0x10f448a88ff097a 0x91c004897e922b 0x23144bfc19f0336)) (q (w 0x281621e865309f6 0x118a503c47f08c5 0x2514462847b12fe 0x251621e86530946) (w 0x245407f88290a55 0x13f432a82f3066a 0x1984332843d09e6 0x11a423d81b90376))) (q (q (w 0x10f40ed819b08c6 0x2e405e864b00ba 0x1722414c0c10486 0x20a602e88290602) (w 0x194c41483010f69 0xe5c2e4482980ba 0x20a427d89158602 0x151a414c43d00ba)) (q (w 0xfe4279866709fa 0x129417e82f1072a 0x194c414849d1326 0xfe44a24829887a) (w 0x251621e82ef1252 0x67c23181b904dd 0xf2c28e84f5048e 0x251417884bd11fe))))))) (q (q (q (q (q (q (w 0x194c001800903b2 0x10f441484a308e6 0x251443988fe8797 0x10f43298301122a) (w 0xf2e1e5882908e6 0xd841b984dd0cc1 0x20a605085db132a 0x28121e5c2fd0795)) (q (w 0x10f423f84630056 0xbcc50149458796 0xd1c48e86610caa 0x264c4a283230686) (w 0xf2c289865305e2 0xd1e48a82fd087a 0x10f41a3891509e5 0x10f447384a0868f))) (q (q (w 0x10f447383ca922b 0xbc418988e291cf 0x144c12388c51326 0x24001843d0ca6) (w 0x72c47383cb068e 0x20a2289c3cb087a 0x204432481a9035a 0x13e32a81d7009e)) (q (w 0x24a432989931301 0x13a414c43d0a26 0x174239805b05e6 0xd1c414847f08c6) (w 0x13e21e83cb122a 0x12ec178880d11c5 0x11fc23181a9009e 0x24a4414805d08e6)))) (q (q (q (w 0x194c1e583470a26 0xe5c27d404f887a 0x13c4528786868f 0x534165404f887a) (w 0x144e0b689208797 0x17fa414c10d07fd 0xa1c16548a587ba 0x2456194876091cf)) (q (w 0x92a4a2c05503f5 0x92e137826b017a 0xebc4bfc303079d 0x6a4072826e875f) (w 0xd407181009303 0x1eee0eb87ba932b 0x198a4a2c94503fd 0xba501c65d009e))) (q (q (w 0x14f440c85390766 0x6d40d781fe805f 0x281624188188767 0x1642504c14f039d) (w 0x5bc32c4a0b8336 0x15920b7c7af0bb6 0xb123d7c04d00f2 0xb6c2214a0d82d2)) (q (w 0x268e0b789a28887 0x19a22cfc2d70b3d 0x3a44e9466985b2 0xeee1f283ba93a7) (w 0x16ba1f2c2bd12b1 0x112c28545af85a2 0x7360c081cc8a17 0x2422bdc4490af5))))) (q (q (q (q (w 0xcd2047c08f0006 0x24624d849d00ba 0x25ca1ddc4170775 0x5b445449598012) (w 0x157c2b5808692e7 0x15ae157851c810f 0x1a2632688a10d11 0x17ea507c43708ad)) (q (w 0x18ca508c72706e2 0x7ea509c5d906e2 0x63c0ff4a158a6a 0xd0c19a4a1780d2) (w 0xefe1df84f29433 0x3a50dc9ed04dd 0x1740ed4a1d81ce 0x1c6202ec49d0936))) (q (q (w 0x100250fc5ed06e6 0x2ec0924a218652 0x288e0d788188177 0x1362512c0e504d9) (w 0x9044dc4a27892e 0x26e40cf85909453 0x16ea515c2410b76 0x11ac2954a2d8352)) (q (w 0xb5c17385b0945f 0x3442b245b185b6 0x28ce1be842e9463 0x176c51ac2230595) (w 0x5a4327814d02ce 0x28e6073826c946f 0x9042dd802904d9 0x164418084648053)))) (q (q (q (w 0x28f619486549477 0xffa51cc23f1471 0x129442f4a3d947a 0x29060cf826e947f) (w 0x1522521c3cd08cd 0x255249ac3fd126a 0xa4c2ff46a38d46 0xab43118165146e)) (q (w 0x199c20a88c2946f 0x28dc1568623055e 0x20b426d4a458cb2 0x199c20a8a45148f) (w 0x8941568623055e 0x1a8432a4a458cb2 0x199c32c8415146e 0x19841568623055e))) (q (q (w 0x13c32f4a37948a 0x14e434e853c948b 0x292e14a85389493 0x1192526c23304bd) (w 0x65c1374a4f8356 0x1ea2529c28d14a3 0x6640fd4a5580ea 0x64c3564a57844a)) (q (w 0x42431a4a598e3a 0x29760a387a914b7 0x221a52fc1c70541 0x298624185390a9e) (w 0x1cb2531c5110a71 0xca43944a65886e 0x45c52d4a678e32 0x29a6194888e94b7)))))) (q (q (q (q (q (w 0x7ea535c29514c1 0x181a536c18f037e 0x1872537c6cb1176 0x1f4a538c7411176) (w 0x29ce31887d70816 0x29d60b381650bad 0xc01281df03f9 0x43408b8622804b)) (q (w 0x29e6085862a94ef 0x29ee0c980d30c2d 0x29f635b89cf0d59 0x55e0ab815b0bd9) (w 0x29fe0e3807303e5 0x21b2540c1a90401 0x14ac3db845709fa 0x2a0e0df81f090db))) (q (q (w 0xb0a542c2090589 0x2a2613d8a8782b2 0x3a545c3530989 0x1a62546c0df01c6) (w 0x21438c4a8f88fe 0x1ac43f0825e9523 0x2a563f082c09527 0x1b2a54bc0730291)) (q (w 0x1dc43754a998f52 0x64c3a9477190aa 0x21560fa87ad0d6e 0xb6c16c82e911fd) (w 0x2a7612084f69537 0x51a1b9c37310b5 0x244242dc11700e6 0x22c3da491186ea)))) (q (q (q (w 0x13254fc94503fe 0x22d2550c411081e 0x2d42d748b587b2 0x2a961f482f09547) (w 0x7f2553c3410969 0x2244024aa983ae 0x2aae286842c900b 0xb0c45a85671542)) (q (w 0x2aac1614aad9156 0x2abe08985569557 0x12ca503c19b140d 0x11a440b44b38ae6) (w 0x5122b9c52b0a8e 0x266240bc2a304b2 0xdc42174ab18422 0x2ad603481fe9567))) (q (q (w 0x242229ac535128d 0x35c2ab437d86fa 0x2ae61858592956f 0x272a55dc5af07f9) (w 0x102c4864abd88f6 0x2b0625288a2957f 0x2b0e0dc89cb13e9 0x155c03f80d70291)) (q (w 0x205c46f810f0226 0x205e0b087c1058a 0x205e40b82750f81 0x7dc22d81c70875) (w 0x15b406c80130036 0x8b411888df0aee 0x64c12e8261130a 0x20341a782f081b3))))) (q (q (q (q (w 0x96c0a4443b89b6 0x43e0878aae8adb 0x207a2bbc0d5156d 0x2abe0e081c50322) (w 0x152255bc3d90855 0x12fc1784ac58812 0x2b2621e84a0958f 0x2b2e03f80790ac5)) (q (w 0x136a566c0c1048d 0x14545524acf8972 0xec421d4aa5887a 0x7042bb85608877) (w 0x102408b893495a3 0x2b561028aac95a7 0x2b4e08b812915a5 0x27a24fec38113f9))) (q (q (w 0x6944bb826b128a 0x27a610d8ac292ef 0x2a924f5c94513d5 0xe0c26e4aa5897a) (w 0x640874ac388f2 0x2140fb81470292 0x2b5e04287a88033 0x211256cc48505e1)) (q (w 0x65c12548458652 0xbe01784d895b7 0x8f24cfc99f0de1 0x102439a423d8b1e) (w 0x81c417458f8eda 0x2b7e472818c95bb 0x2b8600381a313d5 0x47e2af8571023d)))) (q (q (q (w 0xb0a571c56311e5 0x2b9e3718ae58fc2 0x52574c4830d71 0x1a40c781ef03fe) (w 0x2cc11e4aeb8406 0x120c26e40b38306 0x2bb613a88f2847b 0x1582577c483005d)) (q (w 0x23d43cf456184ea 0x1c8423b871c8f3f 0xfb61f6853a95e3 0x10ba20ac4150c45) (w 0x26cc0a44af3901e 0xb1257ac64f002a 0xf442164af7840e 0x2bbe1128aee95f3))) (q (q (w 0x27042f4836f0be9 0x2bee23b88189383 0x221a57ec1af04dd 0x11fc2324887905a) (w 0x10241b8871695ff 0x1812580c42d0862 0x1822413c559104e 0x7fa2acc55910b2)) (q (w 0x7fa42cc219032e 0x3fa581c19711ba 0x1f8a582c0390532 0xce403c8b078aee) (w 0xff41ff894b073a 0x514217842d0616 0x1eba584c10b0816 0xe441ce833900fe)))))))) (q (q (q (q (q (q (q (w 0xc2c1fe83ff1296 0x42c205842f085a 0x36c2ad856e8f5f 0x20bc57581489617) (w 0x2c3e146826c961b 0x7ca588caf70bd9 0x1782589c20700ee 0x137258ac5f904fa)) (q (w 0x8244694b17890a 0x1c5c484872691a7 0x1bc448486e09633 0x1c5c56287269637) (w 0xdf44ce8af0963b 0x1ab436f85e9040e 0xdf64cb87170e4e 0x2bc62fd84090bd5))) (q (q (w 0x252a58fc4090dc1 0x198431f8b21810a 0x2c963508b238e62 0x18b2593c3b91249) (w 0x193c37089b31296 0x1c6459086369653 0x10ba595c6590e52 0x1e7c3334b2d9382)) (q (w 0x18b458486a6965f 0x19bc36d864f0dc2 0x24243984b318dca 0x120c4e087671667) (w 0x2acc2ed4b358d42 0x5459a837c966f 0x2bc40a68af6966b 0x540a687c7166a)))) (q (q (q (w 0x2ce62048ab2966b 0x1bc43708b3b8bca 0x1f1c1be8b35167b 0xdf614c8015029a) (w 0x81c409856d03e9 0x196437186b10bda 0x5344cb837d0adb 0x13f458e437d802a)) (q (w 0x204e1f582990a76 0xa643e384831649 0x2282409c80f1026 0x204c5954b1d9006) (w 0x540a6837d02e2 0x1c9456e85e886fb 0x1f02409c6ad0dbe 0xdc42fc8b2584fa))) (q (q (w 0x2ce43574b35885e 0x17ea59acb350bc2 0x2cd43b686bf15ba 0x199456e85da966b) (w 0x1aba56ecb350c96 0x81c2048735105e 0x1db441786be966b 0x2b745788207166a)) (q (w 0x265c2b68813167a 0x9f4161456d829a 0x1ab436f87251027 0x2cd6409873495bb) (w 0x1d3c3418b090c85 0x2cf659a8aab0e22 0x2cf659e8aab0d79 0x2cf439b894b0c89))))) (q (q (q (q (w 0x2aac3324b3d810a 0x2cc459e8b3f8cce 0x5c4573880f15ba 0x540a6837d0ada) (w 0x15b655985e486fb 0xdf61be82b102f9 0x1b82573c3f706bd 0x1d2c5844b3d9296)) (q (w 0x1c2433087310cfe 0x2cc25a0c63f0d72 0x1f1c2418b41150a 0x2d060b8814d0532) (w 0x19625a1c803028d 0x2d045954b1d963a 0x2c22595c171029a 0x195438c8717029a))) (q (q (w 0x18cc38d86730de6 0x18a25a0c6ad02e2 0xf3a5a2c6af1296 0x252c39a4b4793a2) (w 0x1bdc38187049693 0x2d243214b4b85a2 0x2d125a6c0851693 0x2d160428b4d164a)) (q (w 0x2d3e32588130cc9 0x2cc600a8b31168a 0x5c45958b41163a 0xdf60a6801506fa) (w 0x1f1c58ec0e515f9 0x2d061be8b2b8522 0x17e25a2c95f04dd 0x2aac2fd4b5195ee)))) (q (q (q (w 0x2d4e00a82c5040e 0x545a98af715e1 0x54588801516a2 0x5f45a0814d0562) (w 0x1b840a689089623 0x1b7c2f283710f96 0xa740be8b110dc6 0x1c9455587269623)) (q (w 0xb0a5a9c80f0e32 0x9045128b5584e6 0x2d66555873696af 0x1a1432287af0ed5) (w 0x2d6455587150ea2 0x1d04485874496b3 0x2145a48b5716b2 0x2cfc32c4b49901e))) (q (q (w 0x2cfe4078b531692 0x1c8c5a4c241161d 0x1c5c32a86330f5e 0x1c6437986730e36) (w 0x5c40728015029a 0x2d365a6801496a7 0x13725abc0e51691 0x9bc0d78b599186)) (q (w 0x80c1048731051a 0x2d6431f4b5b858a 0x9bc0d781a91296 0x2145ad8a85051a) (w 0x3fc1d782f096b3 0x2c26e87890706 0x9bc5208a73035e 0x8fc01c828d01c2)))))) (q (q (q (q (q (w 0x8243988519161e 0x2d6420182c50406 0xd8a1d7c0e516ae 0xfdc02685650036) (w 0x51c45a80ad022a 0x18bc31c86250292 0xebc2058407080a 0xebe04280e516b2)) (q (w 0x540428b4d1686 0x89c403826e8a33 0xdbc330862f851a 0x188c205842f06ca) (w 0x2d4c28c86590cae 0x2d0400a814d167e 0x2c440b8837d01ca 0x5458881711652))) (q (q (w 0x2844217437d829a 0x29ce1a68660900f 0x71440f4b0f8412 0x5240668b44838b) (w 0x2ca620287909623 0xb1415281ed0f51 0x111c29441ed822e 0x22642f64b3f8896)) (q (w 0x2d360d484d89683 0x127c567831b12c9 0x2bdc2f14b538972 0x2b5c2f54b57829a) (w 0x265c3d5871696b3 0x2d6c57b8b5896b7 0xdf400a814d16ae 0x1ac455782a296af)))) (q (q (q (w 0x2abe37d86770e72 0x63c55780e511ad 0x1c6456b872891af 0x2d5c5acc6cb155f) (w 0x2d5e1be8015029a 0x1b1c3648b210c55 0x2ac19f8ab896b7 0x1e04217842d074e)) (q (w 0x18cc205812d025e 0x19cc38d8717134a 0x1fc04280790de6 0x540a68b5b14ba) (w 0x2d645ab817106fa 0x2ae1be8015029a 0x5342ed8af70029 0x1a84539412d8156))) (q (q (w 0x195c311840b165e 0x4a4512412f8caa 0x2d3c161833f84e6 0x4b40b88a77025e) (w 0x2ac32c864d0cae 0x1b82055c37d029a 0x1b0432789b30f52 0x5341be80150156)) (q (w 0x4b623b853c8157 0x4be0b08b0d04c1 0x101c217833907fd 0xe9e472814686fb) (w 0x92a4d2c1b509ad 0x92e29e8579035e 0x266c392827d025d 0x584162412f82c2))))) (q (q (q (q (w 0x1e7e204879e9573 0xac43934b0d82c2 0x2c243198b0d165f 0x1bcc0b080150d5a) (w 0x2c3638b871b0ce6 0x2c325abc1af0f8d 0x120c3e34b0d9656 0xc1c17d4b598532)) (q (w 0x2b9e573842e96b7 0x1f0413989670f8d 0xfac0b08149019a 0x2ac5868015010a) (w 0x4bc06b83a692cf 0xb0c13a88f302c2 0x1a0c3a7871102c2 0x1372097c725010a))) (q (q (w 0xac459843a788f6 0x1cd40978ab8961b 0x4be4b386bd002a 0x51c57383650c5d) (w 0x1d94072873502c2 0x2145a88ab90412 0x5409781610e4a 0xa3411d412f92ce)) (q (w 0x18cc2048b2e8477 0x51405887af07fa 0x90447285630e46 0x9cc1418a2511e6) (w 0x1bcc38b81610f82 0x1fc03c871b0ce6 0x12241588a2292cf 0x51c0fb811503a2)))) (q (q (q (w 0x1c8c3d7863312ce 0x237c120818f0afa 0x9cc1418a2504de 0x82410287210f82) (w 0x1ab40728ab90406 0x1bcc339871b164a 0x1ebe14e81610e2e 0x4bc4b3cb250d5d)) (q (w 0x74441582fa9447 0x23942b285810b46 0x16061668111022a 0x2aaa5a8c56f01b5) (w 0x2c3435f4aab8812 0x2c940b0851f1556 0x5409787af1446 0x1cdc15885189447))) (q (q (w 0x2bdc10285eb155a 0x1cac28f81611572 0x288c00a86f70cea 0x146609780150f5e) (w 0x3943b3862f0bf5 0xac41d785d8955b 0x51c5738365155a 0x21428f8af71296)) (q (w 0x58455587af150a 0x146409780151446 0x1b2440b8014825f 0x1abc37b86750e56) (w 0xb0a1d7c7351656 0x35456582c515da 0x1ab43d581610f02 0x1b1c37986730e36))))))) (q (q (q (q (q (q (w 0x15dc46f4519802a 0x1b34352811504ea 0x2b5c0a3866d0d86 0x5844cd82c50f82) (w 0xebc28c87af810a 0x1c9228cc015025e 0x146459586d715ae 0x4bc0b08015075e)) (q (w 0x1ebc59286ac875f 0xcc228cc01512ce 0x6c1b183610672 0x640878113038e) (w 0xa0c46f81470b4a 0x5843e0899b058a 0x1cac33a86f7010a 0x2c4200cc6c90e2e))) (q (q (w 0x742089c0850f66 0x6c0fb83630652 0x237c2ab818f0afa 0xa0c08a811104de) (w 0x1f044cd868904e6 0x1b34361866d02c2 0xb1400a8205010a 0x6407281610d8e)) (q (w 0x1f0200dc0150a32 0x6400d8117067e 0x4bc1d78519002a 0x6e104882e8033) (w 0x4be15187a50295 0x71c52f869503ed 0xd7c5ad836283a3 0xcc60a585770656)))) (q (q (q (w 0x23942a384b10319 0x11dc0a584fd0e7e 0x9d412d87c70a76 0xb0413987e107ca) (w 0x19dc39c81f50322 0x1cec3a287290df6 0x1c643588085133a 0xb0a19fc019002a)) (q (w 0x51c472818d04ea 0xebe042899b01ae 0x6fc15581311609 0x9740fb80cd0456) (w 0x1a1c39d819304c2 0x1e2223bc01507d6 0x3ec4d585198702 0xaac09981310072))) (q (q (w 0x7dc11580cd037e 0x21437e87b704c2 0x4c60a986370e32 0x237c2cb88e50661) (w 0x15ca099c08511e6 0x6440c981330a12 0x18dc23b87430262 0x17b41d78153057e)) (q (w 0x82410282070e7e 0x2ac3a2833f0406 0x1ca437d86770e72 0x1ac400a8719010a) (w 0x1f4431b41318032 0x4ca0c8c1530267 0x150404287291296 0x1c6409885410322))))) (q (q (q (q (w 0x4c600c86cb002a 0x44e00a81130e31 0x10d422884630e75 0x13fc29584e708d2) (w 0x8ac13982910e86 0x21bc138826f0e82 0x2143a281f5031e 0x39400a80190e32)) (q (w 0x15040c881128267 0x6409886cb0266 0x8ec28c862e8227 0x1cfc2f6813381ca) (w 0x4c40898209040e 0x6437e80150156 0x6e40d584628227 0x44c14e82b68263))) (q (q (w 0xa8c06b81c48323 0x4cc35841c5854a 0x2b243d6873c857f 0xa9c46b81f48663) (w 0x2a5419887410466 0x1c64042899d0e76 0xcc63588729022e 0x4ba19fc0850f59)) (q (w 0x1c640428331051a 0x1ca40898117002a 0x52a097c1910032 0x81408b8085038a) (w 0xafc37d86770e72 0x1cfc39487190dfa 0x5410385ed0412 0x2ac00c8113025e)))) (q (q (q (w 0x157c2b8811c8033 0x2ada08ec0b50227 0xa7c1fe412f86d6 0x20b426c419187fe) (w 0x158a0e2c4090406 0x129c390429f808a 0x9f439242bf8e3e 0x31c08143318d5a)) (q (w 0x40e1f58866818f 0x195c3338ac509fa 0xbc43c480c6875f 0xc6c19b80390372) (w 0x80c2d0866109b2 0xb04479859b0c46 0x141c097816902de 0x19945a7827d0a12))) (q (q (w 0x2b142a584a5075e 0x191c329866713e2 0x195c325865b0ca2 0x2c3c16240c78caa) (w 0x5a4598862302d2 0x195406382b10c46 0x193405580190c92 0x2d2433140c78032)) (q (w 0x199c4f886651216 0x4021d7c0e51656 0xa3413781ad15f2 0xac431181690816) (w 0x3943268657075e 0x31e06380ab0032 0x18ca1d7c1c7112d 0x101c594445182d2)))))) (q (q (q (w 0x1e42238c8f908e2 0x11de39586750dee 0x19fc3a587090f21 0x152c1b384b28a33) (w 0x11c426844b38856 0x1024397447186de 0x95c0f8455f8ec2 0x172212bc1c714be)) (q (w 0x1a406e809d00c2 0x38401c81d104da 0x37652f822b051a 0x3862a784bd07d9) (w 0x74611981eb1309 0x7ae2798acd09e9 0x192c1dd82330cc5 0x29dc18d80dd05e2))) (q (q (w 0x297c42282a5094a 0x195432b8653038e 0x74450140dd8fde 0x196c323827d01b2) (w 0x364099864a81b3 0x199406e865f01b3 0x81c58786610bb6 0x194c07682030412)) (w 0x95c4c5864a81bb 0x1720e8c273038e 0x15e407086870882 0xe187d6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(8,653661660108608193926243950606),(10,1425454),(12,864786796234940447),(13,4464621008333423632416),(18,8633913992795529732231),(20,1094477526137757831),(23,76171514199765411928932528),(24,1121528814205984944),(30,954875284208885897),(38,15052993570294320398402),(39,133606435250206),(44,129207784136843),(45,129207784038539),(46,1062978719843827886),(47,8966176068551893532811),(51,73753441131984548331741263),(56,463914747386011655),(67,1582191371073917348503010435743750),(71,11678122127),(72,129758144512204),(74,96768768688143),(79,1085473625417711761),(85,105564794527897),(89,282270278373146871828672757766),(91,65289816507427531120648328),(93,85772310077578),(95,950360688727310483),(99,7084333434758779904058),(108,22016489013943256947793787747225541629386349068312),(110,626446022556183457235728719902),(112,626472924181516945003212292249),(120,132502963200081),(121,16712098005),(122,436899197539844125),(129,16712106137),(135,117570471193471488694116358),(137,1338782645162543749576811622776838),(142,1683603422718953213516427619811334),(143,1825580289944514897476308764278790),(147,12483526811),(148,12012970010),(150,1121528813870317752),(151,544988887400439881),(152,15503999161),(153,8892204442471766368401),(171,79167052046361),(183,9664208929),(198,1819509228529090594),(200,2332724720236450689190755142156294),(202,99740291233318485568880710),(226,8892375547367540875313),(229,136905574211810),(230,163425616307353245215308726278),(231,247715573772009497),(232,3947868975491161907230),(238,128654538793103),(242,1115162498626862568999740343115066684305809434),(245,1099011914909302966),(246,3357600187829664874527),(279,112434676557185976996888658),(284,14757656497436332810258),(285,7969817686545534206097),(286,136905372598448),(292,8929066404872709161106),(293,9335174016363987927223),(295,7121271971550816567440),(296,94011465785358),(331,1121523865061171353),(335,122406174399872410482499590),(351,1080992561818869838),(369,168800160858396484364908356664655144878146),(380,1468216364308684806),(381,1468229558448218118),(385,126457260597382),(391,436899197002973213),(397,132506990485680),(406,4612194984016132972623),(407,262466865186225991416331452422),(408,1116992768381034553),(410,13691871370),(415,3947959048583220944927),(419,133605830836371),(422,139104932995102),(436,563012082808250445),(441,4612194984014454849553),(444,129207783759947),(446,436899196801646618),(450,436899747295633433),(452,16107839632),(453,138543834071070),(455,30226244894692669781499910),(457,534854176828931903333271257224),(460,133055135768722),(467,132506654998704),(471,3948044634570407501871),(473,15637799054),(474,55616491363022193669849224),(479,1099011914909556887),(485,106115221553185),(497,136903761952962),(498,977381181140508729),(500,127008761258150),(503,1121502421899804825),(508,139104530219221),(518,4612167953620597465117),(522,702630267856855070),(527,16913244316),(528,133603213631638),(531,76473524293741835720483018),(532,8966180598543021744322),(537,4464548965584470278169),(540,194620672491619),(541,8892326058356624605360),(543,139104933011672),(544,16242229475),(545,16242262243),(551,1139543212648243401),(552,702614873418768417),(567,133605831155925),(568,1349348908758268530623085457000057852746104866),(569,1094504467595583690),(570,891353100192596835057327996998),(571,3320792277422692532268),(574,1121530463137759433),(576,121509726724252),(579,16712106185),(592,9335174031210683580598),(597,563016481593196636),(599,132506990485703),(601,170159794802593255868687820932637943758882),(602,2515288693821595292415957181939756),(603,901257829432717505183217172523),(608,127558852821209),(609,1135039612953690316),(614,4464621031976145002543),(618,132506655146150),(636,9003029036946714148894),(642,563013182588420181),(645,297140974714950986839901093940),(646,563016480049537081),(647,123616834470152191827386402),(649,436884901674221593),(651,58829174300702),(652,72539681625894416395173932),(653,1135044011536875687),(666,8634116660276386717862),(683,14351864145614343323654),(684,1116998270905163831),(685,14499438098204019736582),(686,297135835857880420980431011864),(687,1135035756072149085),(688,117269494144199087408644130),(690,15089733908562725388294),(691,1842027226665943074),(692,3350793),(693,1117027411990945979),(694,58033752440695175428702240),(698,14499591248083033849922),(699,117570471175457090184601610),(700,1139547611231617208),(701,309521584144435491191459954722),(703,262473513392659557448776171530),(704,9683463129236884724661165120370812242668602638342),(705,109408387129442),(708,16175169617),(709,12012970026),(710,133055471313042),(711,1135043453593067613),(712,15705358563),(713,2028448957264014187361744988487686),(714,14647165200672710262850),(716,3318091),(717,309521583996802982460778889250),(718,118761350283287),(719,121510599155912),(720,14942313105852063088706),(723,124804368777350),(724,1099011914909311159),(727,34458075586179676921987090),(728,138554573152451),(730,86319984803870),(731,80273610948643),(732,80273610948709),(733,1094477526137757862),(735,9298240006267967611082),(738,136905506963669),(739,2271899778577775247328590166507564),(740,80273610948638),(741,75264524642039040540418080),(742,1094477526070608022),(744,1035908187906162790),(745,1089951383434608754),(746,1080944184179867760),(751,9335137998014409965762),(769,132506990731457),(787,1094477525197996179),(791,8892267492866079768721),(792,702641815480746012),(820,121510196502728),(824,1116972981198831736),(835,136904701575321),(839,7969714099905478418568),(840,9335174030111306096834),(843,252231819058208793),(844,136904768684225),(845,481935743771074586),(846,138554908754137),(848,508960090381475872),(849,76171514204269011489194167),(895,1053922586415644778),(897,481935743771099215),(951,74960485185552973719994464),(952,8855301942176215605295),(953,508960089509019718),(954,6980165699),(955,121510599205058),(956,1117019159009239136),(957,1117019161626460249),(958,69518842983037269615321177),(959,1117024659184681049),(960,409860003831472150),(961,9150422796067836272662),(962,1117012018828288152),(963,1094503917638443206),(964,119310703411353),(965,436897547735801887),(966,544999334170386520),(967,136903694680231),(969,6899901992032109551670),(970,12282380438),(971,15839617219),(972,119311240405195),(973,1058448728514674830),(974,828762948495417479),(975,9187041551993199403040),(976,508942495779250208),(977,1080949679992873053),(979,6752310054181652938822),(980,409860003831472142),(981,3579078213603831308302),(982,481917598943272974),(984,4464621021529240969264),(986,8965991420966902775942),(987,544971292731129894),(988,8892375605098747134086),(989,1062978716488294539),(990,247715573772001294),(991,436879402505281550),(992,53330676482079),(993,1139543212648366288),(994,1044962122311065775),(995,136904768422041),(996,1139547611231568050),(997,86319984803898),(998,1121530463808848073),(999,132504104665248),(1001,80273610948698),(1002,864771402066083904),(1003,80273610948704),(1004,837749804301860922),(1005,819735405792378934),(1006,136905573728409),(1007,136905573728433),(1008,1116998272918749241),(1009,14315123807345938333762),(1010,6899852479376994861102),(1011,1058448728581857446),(1012,1062978718233223343),(1013,1094504467595583658),(1014,1139547611231748312),(1015,1139543210634641553),(1016,132506654916783),(1017,1121515067424571552),(1018,842269348726947979),(1019,9150666030030670061632),(1020,15503745190),(1021,783706608773414958),(1022,80273610948686),(1023,121502545149984),(1024,1053905541636317280),(1025,85768349671451),(1026,842269899086766219),(1027,9297807599672186601504),(1028,106115154436238),(1029,842274297670213779),(1030,132505715417264),(1031,16912711773),(1032,138554573168849),(1033,66524816007200),(1034,6494024117452704669832),(1036,1135039612953886896),(1037,1135039612953501872),(1038,8929287095548503801968),(1039,2028404386284037923462672724082694),(1040,247607957051759257103510880262),(1041,544999333096251417),(1042,481917598876090382),(1043,1116992773347090489),(1044,414381198463688733),(1045,463901001343385614),(1046,15905824860),(1047,544971292731113504),(1048,1139543212648317098),(1049,134697892724786),(1050,96218408665131),(1051,1058448728581857422),(1052,1139544862318485724),(1053,864757652734271518),(1054,1116999922856960055),(1055,517967838720778295),(1056,11745443982),(1057,63225878470682),(1059,96218408689806),(1060,977391632407462054),(1061,463901551636135983),(1062,132505110683753),(1063,1135040155125456974),(1064,905332938857906342),(1065,1058448728716075162),(1066,70730646769417284110114830),(1067,68727060914268),(1068,100617059180686),(1069,3357573159633824243729),(1070,4612231007314720849945),(1071,16175169744),(1072,1103501219409182857),(1073,869290946491195534),(1074,136905372827864),(1075,16712106200),(1076,684627416971264024),(1077,16645005533),(1078,601675432936124829964601581606),(1079,1094477526070509718),(1080,1094477526070542490),(1081,9335119983615564906690),(1082,9150404769024406110233),(1083,133605831188693),(1084,544997684231815238),(1085,1094498968359362743),(1086,563016481593032760),(1087,563003285842837578),(1088,2028466290842674116885172300431366),(1089,1099011915513651410),(1090,138554371817693),(1091,1085495066498146396),(1092,508960089509019662),(1093,563012083009732682),(1094,1121528813870252208),(1095,414381198463688735),(1096,72845455022300008735309849),(1097,3948017612972643049501),(1098,76171514199766513923891408),(1099,481939042305957930),(1100,355801964828901393),(1101,265729972281516054),(1102,4464621029226963206169),(1103,563003285842771994),(1104,355810211233259546),(1105,508966138500882511),(1106,684613670324084766),(1107,15503999174),(1108,66524815818777),(1109,66524815990816),(1110,563013732344275035),(1111,563000535318700064),(1112,100616455266454),(1113,133604756594739),(1114,544988886527975456),(1115,409845160357371926),(1116,1085489020191482032),(1117,544988887400054809),(1118,118760544583763),(1119,563003285842886688),(1120,53330676482073),(1121,114905475416096),(1122,73450914385104509913620614),(1123,837769598262952107),(1124,106114684551321),(1125,136904701575351),(1126,436899747295928345),(1127,128106058088608),(1128,136904768684215),(1129,4169450602749730758703),(1130,1139547611231781084),(1132,1121530454144155728),(1133,1139547611097555160),(1134,100617193570454),(1136,136904768684199),(1137,136904701657304),(1138,122407096840658888262115334),(1139,106115154444448),(1140,118761349890119),(1141,35737684934681),(1142,136901547057303),(1143,436899747295649821),(1144,136905372827856),(1145,122105197422654854925770786),(1146,16442695772),(1147,8633918497494601515146),(1148,508960090381549647),(1149,544992735422504985),(1150,73753440677124285508771914),(1151,9298276039463033012434),(1152,792729752825897095),(1153,118761349242903),(1154,360331405865246737),(1155,436892599530545169),(1156,563003285842821152),(1157,68727597850716),(1158,414381199000559645),(1159,15503999187),(1160,563012082808397901),(1161,1085463728873414798),(1162,9298212923638247186507),(1163,475424591429361582716973351048),(1164,436899746758778909),(1165,98417969029258),(1166,1121528814205984976),(1167,355801964828868625),(1168,292764215570333721),(1169,1121530462130938039),(1170,116560246309013),(1171,977397129965658290),(1172,133605831123122),(1173,8633913992245169733770),(1174,15503999047),(1175,9187573055923462799573),(1176,563013732679901276),(1177,97311141593120),(1178,8965919329282165530650),(1179,508950193568473105),(1180,11878801440),(1181,127558852821167),(1182,129207784259722),(1183,101167352135857),(1184,106113610752145),(1185,8597119583838905966732),(1186,96768768655499),(1187,127005405601962),(1188,7158129430352400441490),(1189,409845160357371918),(1190,132505983910093),(1191,97314363211856),(1192,563012083009781840),(1193,1121515062860415033),(1194,1121523865061171383),(1195,563016481593106523),(1196,8929066404873044705419),(1197,702614870398582801),(1198,127005875183766),(1199,91812442529806),(1200,9297667978737956421706),(1201,132506990731472),(1202,114912589840528),(1204,132506655146185),(1205,1012658830855501810954313785354),(1206,873796744135131270),(1207,1139532215182966941),(1208,8966135548799832473746),(1209,66526963572761),(1210,62126769307665),(1211,8523269561548874842287),(1212,684600475714592801),(1213,1053895093322637355),(1214,15503999177),(1215,8486475166888049688710),(1216,101167352127641),(1217,6862837375892594237487),(1218,517946396499173414),(1219,4169256924873861890073),(1220,132505111306416),(1221,6789226010295738425386),(1222,1035927976296177703),(1223,1121528813870399654),(1224,522480785875066930),(1225,129207784546474),(1226,972878685320454279),(1227,9664061455),(1228,508963937799503889),(1229,355810211233259542),(1230,463901001410535438),(1231,9298023757610289201184),(1232,508960090113040416),(1233,12886081569),(1234,132506990543025),(1235,102265051004955),(1236,136905574121649),(1238,7084058690442968703023),(1239,7674638245172531814415),(1240,1135039063265132714),(1241,105557411618831),(1242,8929021365024385925136),(1243,4169446099150908809230),(1244,1135043461848514738),(1245,864749957629435968),(1246,1094503917638443174),(1247,12416573610),(1248,131951059804241),(1249,1134992874514653275),(1250,9150287705671201398812),(1251,1116976276981891161),(1252,837755298839748666),(1253,1139543212648366256),(1254,481935193277063238),(1255,481935193277063182),(1256,109406709170190),(1257,100617260753031),(1258,136902151110816),(1259,101716638163086),(1260,1058470169796796554),(1261,1058470170803527855),(1262,134156727500947),(1263,1053911039865626654),(1264,96768768483463),(1265,6899875013318856024094),(1266,7158124910808176648326),(1267,96768768532615),(1268,1139543209359646895),(1269,7158165463547868733606),(1270,136905573728423),(1271,117112015749264),(1272,138544975421470),(1273,132506990354608),(1274,128655344214191),(1275,134705611301043),(1276,436899197003243549),(1277,1085497268139327673),(1278,1085484072456175761),(1279,1094503917571219657),(1280,119309361143974),(1282,1135044011470176432),(1283,136904701657263),(1284,247715023881977881),(1285,128658095595687),(1286,53330676416541),(1287,517972787999858726),(1288,1134986279256858705),(1289,702640713217220636),(1290,1053944579198673062),(1291,96768767614991),(1292,14027415690),(1293,1121530459983372438),(1294,873798943158386822),(1295,79172421288017),(1296,481935193411280922),(1298,101167352135833),(1299,8892389116999019921579),(1300,9298276039463032807607),(1301,76171477315285562806436023),(1302,1094477526137757873),(1303,544999334170386488),(1304,1012654900665982928595003260938),(1305,508960090381090833),(1306,106115221422225),(1307,12953542686),(1308,102816686727315),(1309,1053969871388590215),(1310,481935743770673178),(1311,16174940269),(1312,127005942538390),(1313,127008760971415),(1314,133606165790750),(1315,1085481871217762396),(1316,1135044011537268920),(1317,136905574121665),(1318,517946396499173398),(1319,127558852591801),(1320,101167352111254),(1321,100617059246230),(1322,3357663238223441420305),(1323,1085473624813813895),(1324,1035927975088218151),(1325,85765866643483),(1326,702593979610554382),(1327,58827831918639),(1328,1139547611097211064),(1329,1139547611231748280),(1330,1035891143395270746),(1331,7181434955),(1332,3948017612972643278879),(1333,139104932995265),(1334,96768767647783),(1335,6862873409089941487648),(1336,8928908745346887942176),(1337,139104931938334),(1338,684626314707345437),(1339,85768014356507),(1340,6862891406993494630427),(1341,69518842685763405895426071),(1342,8633895931661399801870),(1343,3947868970543292342289),(1344,97318524502158),(1345,94011465785382),(1346,62126769430560),(1347,35737886253081),(1348,35737819144217),(1349,138554573168781),(1350,106662896787594),(1351,136904701575361),(1352,52779712503823),(1353,9150449851750393724950),(1355,211686776753012753),(1356,6862621191014107570190),(1357,138555110088899),(1358,1099011913835569335),(1359,601697498894834647785387901073),(1360,123315045737123898500644930),(1361,34458075586179676921987099),(1362,626471715551038917278556504230),(1363,2515288693821595332952751874785324),(1364,1058442681200525451),(1367,432378002974965791),(1368,508963937799643153),(1369,436899746691678225),(1370,96768768655375),(1373,2312442310632799041287007601115154),(1374,1139543212648358064),(1375,436899197137412125),(1376,1067415241073893455),(1377,1085494517279621265),(1378,68727262158939),(1379,9335137999113586016450),(1383,1139543212648169648),(1384,136123914096138966678841088830667051163658),(1385,8965680623108684734495),(1386,170161290062386623195773580333299234258976),(1387,3357663238224448061471),(1388,1085495617529675970),(1389,1089973376754573487),(1390,1116998272918601760),(1391,2028466285401511664806881327800326),(1392,828762948562706567),(1393,16616688747293212372292601787174699014),(1394,9150449851750393847840),(1395,29319808793407575671660558),(1396,1121524412534620214),(1397,3288653839),(1399,9298280541961001115832),(1400,1134986277444886544),(1401,1134992874514546720),(1402,864786790261981206),(1403,35737282281489),(1405,9298280541963685781680),(1406,128105454166166),(1407,136904701427878),(1408,563003285641101329),(1409,100617059221646),(1410,9187451410349575798929),(1411,16617053857906804222961999335368351754),(1412,16617317566368039078645098534284812317),(1413,163424406938721689829441093638),(1417,355820107844632593),(1418,9150404794861318774800),(1419,132505111437488),(1420,1134960437780660256),(1421,9298023757609752330272),(1422,128105454166169),(1423,864759854442192960),(1424,3357663231626371653661),(1425,8855139778500407713824),(1426,544988885588303903),(1427,134702188167317),(1429,16711606425),(1430,1080943081916432416),(1431,102814874304590),(1433,8855000166913167458336),(1434,1116942189973659680),(1435,5313099192975042543646),(1436,4612122917624323768337),(1437,475412501027215069835877154848),(1438,7083837972274886189070),(1439,8121000024),(1440,5313094682225435467802),(1441,702614320575668238),(1442,6789226060323517489166),(1443,7969939278232948391950),(1445,128649035112515),(1446,132506990739623),(1447,1116992767508348958),(1448,14462490561363849658374),(1449,9335137998011658223760),(1450,12415672352),(1451,136901547057305),(1452,16712081561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968181,get4 s1968181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19840e083d108e1 0x394099898b0476 0x199413e82830c96 0x9cc0e8865f01c2) (w 0x37416282c102de 0x19443238653053a 0x37632a86570cb6 0x138c115843509f1)) (q (w 0x1c0c52f8493071a 0x38627e81c70652 0x71424180d90cc9 0x82410386610bb6) (w 0x38432f865301da 0x195c4f88667158a 0x7044c540d98caa 0x9f42cd84b30c96))) (q (q (w 0x1f74332812f0a4a 0x364160827304a6 0x27c456284fd01c2 0x195432b80dd0cce) (w 0x192432386510cb6 0x196406380ab0032 0x1f2c31640198032 0x3662a0840b018f)) (q (w 0x10dc37683f915b1 0x137425284bf091a 0x80c375836509b6 0xca44ce888906be) (w 0x1b7436f89b30dc2 0x1f8c1d08ac481bb 0x72405a83670aae 0x227c1af830705ee)))) (q (q (q (w 0xca41b181f710fe 0x1bc436f89b30dc2 0x1b6c33786e501ba 0x1644374868b0326) (w 0x222437540dd8dce 0x38625188310646 0x1fda0b7c3eb0fd9 0x115c234816f1396)) (q (w 0x1b9c07084350882 0xbdc2c0416f8dbe 0xd7c1b1888f06d6 0x127a0e0c409113e) (w 0x10240e08323105a 0x6fc0f0816f0de2 0x1b844ce81f70406 0x1b8c33786df1366))) (q (q (w 0x1a9c37381930c9e 0x1a2c37180dd0912 0xd8a06ec0190d4e 0x3744dd81c1925a) (w 0x6434589b30dbe 0xd942528962838b 0x22241af848d0dd6 0x26cc36f86e30652)) (q (w 0x3740e286e1086a 0x71600c868b0dd2 0x1a2c0e083791359 0xfac34341d18dbe) (w 0x2c7c2a5425381ba 0x74437584b90de2 0x7dc0c7846308d2 0x128c24d81bf094a))))) (q (q (q (q (w 0x1b7c34581c10646 0x74608b88428383 0x89c31689a31611 0x1b940e88abd0f96) (w 0x193c37186db0cde 0x95e37085410dda 0xa9c0a5850115a1 0xc1e119811709ce)) (q (w 0x193c57a8155018d 0xbec06c812e86f3 0x35406b85650b46 0x1b94195830706f2) (w 0x193c37186db0cde 0x150434589b30dbe 0xdbc44483610dc2 0x113437182570dd6))) (q (q (w 0x1bbc34589b30dbe 0x255c37040d98dda 0x10f437680d90de2 0x1a9c37181c1086a) (w 0x366377868b1366 0x3620e0c8c51325 0x71406e801904a6 0x1bac09985e481b3)) (q (w 0xca44e7888906e2 0x1a2c36e89b30dc2 0x36437486e30dbe 0x362055c0ab0032) (w 0x13fc45640dd9656 0x127437884a50267 0x63c45840e181c2 0x1b8407081bf03ee)))) (q (q (q (w 0x37437780e51366 0x36437186ed0882 0x6436f80ab0d16 0x716276853881c3) (w 0x16bc25285070a89 0xc8c19280b1093e 0x102444f812f07fa 0x6fc0a5816f0de2)) (q (w 0x7d40fb81170406 0x9bc120818f0d82 0x39427086e5144a 0x1a2c14686e10c9e) (w 0x37437789b30dbe 0x36434586e301c2 0x18b200cc0ab0032 0x102c31640ab82aa))) (q (q (w 0x394520801881bb 0x102c449401981b2 0x364146801881c3 0x366072895c8033) (w 0x29f442a899d0d9d 0x89411189c1132e 0x2140fb416f8406 0x95e08b82a284a7)) (q (w 0x188c326840b1051 0xc1e084814685f7 0xabc00c437982aa 0xeee55985ea8743) (w 0x24da1f6c0e10e65 0xa4c3e7444d8652 0x197c42d85f288e3 0x252c50944b38da2)))))) (q (q (q (q (q (w 0xca417d835f09f3 0x216c2f44563932e 0x12cc2b186c70caa 0xacc238814d02ee) (w 0x18f404283788967 0xde6368871f0cbe 0x18d4042815514b9 0x15c638b86c90cae)) (q (w 0x1d7a259c4b30566 0x15ce3a9875b145e 0x1b3c3698a2f0dad 0x384444863e8afb) (w 0xbee19482fb010a 0x195431981551611 0x1bcc339871b0d5a 0xacc1bc857105f6))) (q (q (w 0xbee00c80150966 0x158c3638a5d0ca9 0x5dc4cb857106f2 0x118a259c14d02e6) (w 0xa4c16581b50352 0x5540af85d88ac7 0x6415782fa8b03 0x19544a5863285f7)) (q (w 0x16963e780188b2f 0x15c2324c0190526 0x12cc32446899296 0x1c7a345c0150032) (w 0x1b2234ac6c70f5a 0xbcc232816f10aa 0x6d4101869506c2 0x270411189970352)))) (q (q (q (w 0x1d6a0b7c8c90446 0x1d4a3c8c6d3038e 0x122c234845308ca 0xbcc3c884cf09a2) (w 0x7cc0c7835f06c2 0x62229c1f50d2a 0x5be345801502de 0x122e36c87a90ccd)) (q (w 0x5400c84b302dd 0x12ce51f854a82df 0x203c21783651422 0x5dc0b9814d0d2b) (w 0x192617d80190c92 0x88c4e08581085d 0x2324156880f146e 0x6417d816f0c92))) (q (q (w 0x1d4e1e883ce82df 0x5dc3c8c9c115e5 0x19240b7814d02e6 0x1eb20b7c01905f6) (w 0x80c11485ed00ee 0xc1a17dc6cb1192 0x5dc31b8659132e 0x114a183c14d02e6)) (q (w 0x88c2f68a1f00ee 0x2324101873f0e32 0xc1c17d86cb060e 0x1c6400a80190d96) (w 0xc1e0b782fb8e7a 0x1d14156880f10ad 0x1cfc229c019055e 0x5bc39e801908e2))))) (q (q (q (q (w 0xabc1834471860e 0x103439443078032 0x18dc32c83070e8a 0x1c6439e847102e6) (w 0xb2a0b7c01902de 0xe4c51243079302 0x3945a2439381ca 0x27e0bb809e88e3)) (q (w 0x16062c0895b0bb5 0x1932324c1771281 0x623d2c6c7010a 0x5cc18347af8c92) (w 0x260c36943078512 0x394137818f104a 0xde44cb8471132e 0x5434587af060e))) (q (q (w 0xc1e00c816f0512 0x8941448b1d1031 0x640b78379855e 0xe841834471860e) (w 0x19242c087908743 0x11c41d082ad0d17 0x2262183c019060e 0x18dc32c83a18212)) (q (w 0x1eb2238c14d02e6 0x1dc23882cb0406 0x27e144809f0bda 0x5404f83790d95) (w 0x17b204fc73d0032 0xc1c17d437988e2 0x1cf404f873f08a6 0x27e0b783070e32)))) (q (q (q (w 0x199c2ed84151565 0x13e42b8416f8b02 0xbee2c08997085e 0x188a183c9410031) (w 0x265c2c0841594ba 0x2974187865688a7 0xacc2c089c108a6 0x252c3644453932e)) (q (w 0x1604229862b0c9a 0x169418389970566 0x51a183c019002a 0x1dc32c810902a2) (w 0x1b2c31b89410bda 0x5415983070e32 0x26743aa43078032 0x127c25284cf0d72))) (q (q (w 0xc8c17981bf08ca 0x265c1af836103e6 0x25040da81a91382 0x541658203013e) (w 0x1c8a229c5a50032 0x1c5c08b884315a6 0x1b1c35687270caa 0x158a183c30708a6)) (q (w 0x45c4218741087a 0x2144ce873b0e52 0x1c6435886cb0cb2 0x27c1658203060e) (w 0xa92183c019002a 0x11c62b8845394ee 0x11c4315894b0c99 0x2d4c0df8571132e))))))) (q (q (q (q (q (q (w 0x13e6128849e88e3 0x540a682c908e1 0xbec0b786548593 0x540bb8173101e) (w 0xc1c0b981770592 0x26620b7c019013e 0x10544e442c98416 0xbee21785710816)) (q (w 0x105652e86890c55 0x265c0b9814d05f5 0x5dc0b789c1002a 0xbea0b7c019060e) (w 0x1b2a17dc9c1132e 0x5dc0b7871906f2 0x641498019060e 0xc1e0a8889882df))) (q (q (w 0x196431b83a10bd9 0xbee17d87190d96 0xab40a686490d29 0x28dc5a182af0596) (w 0x19244cb82cb029a 0x5bc1128293055a 0x2c621bcc019002a 0xe8632a85e902be)) (q (w 0xab44e08581085d 0x200c18344718c92 0xc1e38c86370bda 0xab41bc880f08e2) (w 0x6451b82af0c92 0x54431b416f82de 0x1b2c52e865882a3 0xae44e582fa86f3)))) (q (q (q (w 0x6bc165814d02e6 0x27c072826f0352 0x5bc00a86490512 0xbb41c942fb8032) (w 0x137416b878912ca 0xaa44d884a31326 0x6bc0d68441055e 0x9bc4ae82410352)) (q (w 0xab432480e5144a 0x27c0b782fb0512 0x5b437540198032 0x56c304409f8c36) (w 0x5b42ff416f82c2 0x2b5c2ff428982c2 0xbee30786110c0e 0x17f21c9c4c111c5))) (q (q (w 0x188a238c15b02aa 0x59623885ff02ca 0x11c631980f50e2d 0x130630783dd0e49) (w 0x1304042894b138d 0x26845914563938a 0x11c404284148b4b 0x7a400c8563055e)) (q (w 0x1b1c4d382a2882b 0xf0c136822b0b4a 0x2984157824b07a2 0x195a20ac4150516) (w 0x17fc33283dd01ea 0x7a400c84150c46 0x19841e889a081eb 0x28dc07a8a610496))))) (q (q (q (q (w 0x59420a8655050e 0x1b5a07ac1e90032 0xbec56b841587ba 0x175a238c9c70982) (w 0x13041b885f907ba 0x3d22d2c42d085e 0x1ea43e540f58566 0x5bc4d985410dc2)) (q (w 0x7a400c80f50c9e 0x1a5659e862c8d13 0x644d9816f0d12 0x3d607a864f03d2) (w 0x29d42fe816b0bb1 0x1e4620487268d13 0x1eb631083dd0ed9 0x181a3d7c80f0859))) (q (q (w 0x10245084415882a 0x16923d9c431085a 0x1f463d987ad0812 0x205e0f487f78032) (w 0x209638b83710bd5 0x10c2414c9c10861 0x21743324825904a 0x216e112823c908b)) (q (w 0x22c6111817513a9 0x10c4414836510b5 0xb24398485b9162 0x11a424187170bd6) (w 0x22c442d83d112aa 0x1b6452a87268593 0x10bc20489f115e2 0xf444aa84831382)))) (q (q (q (w 0xab445882c90f66 0x1ece0ba82ca8593 0x271c412485b8446 0x216c16481e90032) (w 0x216c1648817050e 0x16ec35142c9850e 0x1a8e14381a9036a 0x1be457786a10e61)) (q (w 0xb241438717101e 0x2140858632902f 0x9bc0668149028a 0x10b41e88955035e) (w 0x270c15c8a37050e 0x1c9a40bc8170592 0x1eba412c6451642 0x7a400c85630592))) (q (q (w 0xb2440b82b9146e 0x13041b7877e8593 0x17fa2b1c42d085e 0x175a3d7c15f02d6) (w 0x1ebe3d785db02b6 0xb2440bc16510b6 0xb260f48019050e 0x152a3e7c2870f9d)) (q (w 0x1baa462c727057e 0x234424188d78d42 0x267c1e883dd0dde 0x5bc37086df0812) (w 0xb2430486f10c9e 0x3d60f4801901ea 0x2bc439b89c71601 0x1cda164c5a50fa2)))))) (q (q (q (q (q (w 0x45c39b448b8916 0xd2c20d48df8db2 0x39c07485a6925b 0x1c8c1b885f6926f) (w 0x7dc02481469283 0x45c38b41f780f2 0x5240a280850f4a 0x14441df857892ab)) (q (w 0x14be235852e877f 0x132a4adc9c90d91 0x11ac3c688f90a86 0x11ec40c454386de) (w 0x18d24b1c22512bb 0x25b24b2c89b0f02 0x3a4b3c26b01d2 0xaf407a498183b2))) (q (q (w 0x262e42b87309307 0x1dc24c9ca6f0dad 0x11fc1c9477183d2 0x171e22485c68727) (w 0x92a4ccc449154d 0x57454b424b851e 0x207e0c1881e933f 0x22da4d3ca6b15dd)) (q (w 0x5544a548b782aa 0x26b61b8835e9357 0x26024ddc2ed13dd 0x1dc4d649818b62) (w 0x239a4e1c5e30d8e 0x129c39e48e78446 0x280e16c84f293df 0x1d043a2880f1215)))) (q (q (q (w 0x4343964a118e86 0x65c3f34a138c76 0x28fe11f800e9447 0x1962000c0010471) (w 0x5462c085ed02a2 0x7622b801d071d 0x18da11cc14f0c6d 0x82c1b9438f938a)) (q (w 0xa1c10b897686e7 0x1ca452a87188b03 0x298636585ed138b 0xeca53ac87711fd) (w 0x11ac4514a7d80d2 0x2a5e10b82ca952b 0x195a553c40b0d41 0x2512555ca7714b6))) (q (q (w 0x2245544aad832e 0x2ade14287a09553 0x2ae60b782890c9d 0x2af6360816d0c0d) (w 0xaaa564ca9b001d 0x1e0438b425184a2 0x5c407c4acb8d8e 0x2ac32740f9818a)) (q (w 0x2b3607288688157 0x1b82568c39509ed 0x58431140dd81ba 0x1952055c0ab02d2) (w 0x197256cc6df02c2 0x1722576c6e702c2 0xa7a577c7d502c2 0x7840a3818d0026))))) (q (q (q (q (w 0x28343e082a50506 0x2c42d7429f828a 0x1b043c0864e941b 0x60c153866c95e7) (w 0x23cc163466d8302 0xce42a485a10a4a 0x1024455887f085e 0x2ab22d0c3d907a6)) (q (w 0x65c0fd48ab8436 0x2fa57cc21b155b 0xc5c07f40bf8182 0xf419043138626) (w 0x28f432f403d890a 0x28f632b89f1062f 0x106a584c437112d 0x6c40ff4b0d90ee))) (q (q (w 0x2b4628a8ad0961f 0xc0a588c243068d 0x19a42df4315862a 0xc822dfc87711fe) (w 0x25c2334c4dd0366 0x2c7616d82d9001a 0x1a9a58fc4b90121 0x1a6c39b45598ab2)) (q (w 0x1a6a590c7610e4e 0x262c3974b23821a 0x1b9c4ce86a69317 0x218c00a4b299366) (w 0x17aa431c069010a 0x2cae3c0814900ea 0x195c32a87030cbd 0x2cae5958aca9663)))) (q (q (q (w 0x1c0a59ec11707f9 0x21743714b43871a 0x24b242ec6ef0c12 0x223c32c4b459376) (w 0x16945a4c73d14ce 0x1844069891e8b4b 0x169432b86af0bd6 0x2d6e16286e08b4b)) (q (w 0x193c33289730bfd 0x29fc2f44b5d8cb2 0x196253fc6550e3e 0x1ebe3d7861302ae) (w 0x1c625afcb4f0c9d 0x5843744ad995b2 0x5843704b618e7a 0x2d965a4872896c7))) (q (q (w 0x197a5b1cb630cad 0x34c3c04b6796c2 0x25e64bc86e096d3 0x2dae0b088570cc1) (w 0x2d9c5b588f90dd5 0x29a43304b6b885a 0x1d43df4b6d8e62 0x1c4036811296df)) (q (w 0x24d2036c371135a 0x204c35740718252 0x45c2ed49358e6a 0x71c19483ff1626) (w 0x2dc43d4864e96e3 0x1ba457b85f296e3 0x2c4a57bc99716e2 0x1cbc37085eb038e)))))))) (q (q (q (q (q (q (q (w 0xbb420d4af795ee 0x81c53f4b1385d6 0x268c57b86df0bd2 0x2dc608b807095ef) (w 0x15b636f856d0dc5 0x2d7c2b68b711269 0x2cec37149359346 0x2d6c4d182c50dbe)) (q (w 0x106c1a784db0406 0x24d444a859110ee 0x24d65a284031346 0xa740d289391429) (w 0x24e426d4b3b9346 0x106c5b9c34f16b7 0x268c59d859110ee 0x100c57b8015168a))) (q (q (w 0x29542f24935926a 0x268c49a86df0c9e 0x1c5c1dd8728926b 0x24d620189a3126a) (w 0x225457bcb7116bd 0x24bc57b4b3b8806 0x100c59d834b0836 0x106c1a58b7295ef)) (q (w 0x2bdc59dc59110ee 0x199456a82c495ef 0x196c32886470caa 0x285256ac1ed0cb2) (w 0x2b5400a8221034a 0x3a5b9c29d112a 0x7fc4a283cf004e 0x8844bb81a504ca)))) (q (q (q (w 0x13dc56a8243002a 0x106c1d583b7125e 0x2bdc59d8b730696 0x14343e04ad5926a) (w 0xcfc00a450d885a 0xd3c26d82030442 0x164443b841b0696 0x1c5c28687350b96)) (q (w 0x2b5439486570e5e 0x1ba219fc9350806 0x1b8436f864f14d2 0x291a19fc403067e) (w 0x12b42d74ad58806 0x2cc408c848d025e 0x24bc21a866500e2 0xd2c20d839b10ee))) (q (q (w 0x1964270840315aa 0x2b5632f83290cb6 0x90e0458243001d 0x2ae400c822115a9) (w 0xcfc56c89350cb2 0x100c5348b6095ab 0x136c110801894d3 0x21dc20d834b069e)) (q (w 0x196456a8ab90b22 0xcfc56c893514d2 0x24d45b18728926b 0xd3c586433f867e) (w 0x20b249ac429087a 0x29a65a28b5b0806 0x5c411dc0e50475 0x142a56acb5d16be))))) (q (q (q (q (w 0xe941b3836b115e 0xe9656288bf085e 0xe9257bc3b710cd 0x194432a8ad50a3e) (w 0x107c27084030cb2 0x29a62018b7114d2 0xb0417b81e71041 0x1484292843508aa)) (q (w 0xd941a5842b0122 0x14242a584a510be 0x1c4562811b0232 0x194432d84030cca) (w 0x219a56ac65d0c8e 0x2cee5628b0d89fa 0x24d432c8ad50cb2 0x2dc45348ad9067e))) (q (q (w 0xd64447433f8806 0x2b5648487a914d3 0x45c5adc40300e1 0x1f0219fc33f0c9e) (w 0xd2c45c495392a6 0x14344a987349173 0x1ca432b86e116c6 0xb0219fc403067e)) (q (w 0xbdc0f384550a46 0x152c09788810b8e 0x2b1443f81190a0e 0x1954332865d00e2) (w 0x196432d86510c8e 0x10d453a4523967a 0x2254497892c8b8f 0x24be1c68b3c925b)))) (q (q (q (w 0x8a410f8a7f0029 0xd2c4a64a758406 0x2d7646784d894ff 0x2d7e20f81390f9d) (w 0x25fe00280bd12fd 0x164443b8a7f0835 0x137a5bac96316e7 0xd2c11481751286)) (q (w 0x10ba4a1c351069e 0x91a5bbc37102be 0x2dee27b8b7992fe 0x29fc20d83ab076e) (w 0x24d45898b7d96be 0xcfe14e833f16ea 0xa742178a690915 0x2342245c6670e6e))) (q (q (w 0x5842454a698906 0x1c9c3a284030de2 0x2c82245c33f0cce 0x24d45be4b218806) (w 0x199c08b8b131642 0xa74245833f0e6e 0x13dc4918b78867f 0x1ba2245c3ab076e)) (q (w 0x2cc2590c6eb10ae 0x215c5b64b75967a 0x1cf4569865e96fb 0xcfc20188c516fa) (w 0x24c4290895096fb 0x1ca4290c36f11f2 0x2dfe39887350e5e 0xcfc2018b7d0e2e)))))) (q (q (q (q (q (w 0x2e0621a887896fb 0x2e0e3a18ad30cc9 0x1cfc5c2cad30cc1 0x21e417b8564970f) (w 0xf4c4888435009a 0x150c097846b0b7e 0x197432a86510c8e 0x45c08c86590cb6)) (q (w 0x2e1c5ad84030236 0xcfc5be89351626 0xbd40ca45bf9706 0x10a40c6872d0b32) (w 0xdb425284b10a12 0x166c2a5854905ba 0x1cac37b84890806 0x1cd439887170cea))) (q (q (w 0x4bc2bd8548831b 0x1bdc20187291146 0x1cb423587170cea 0xcfc3988b7d126a) (w 0x219a0cac5bf0e6a 0x6560ca840311ea 0x1a8216ec2911449 0xafc2a2436d82b6)) (q (w 0x15ee4ef8660857f 0x2d022ccc2950fe5 0x5d40a6811715aa 0x166e0b0842e82eb) (w 0x1d1433385bf86de 0x1d9c20186f10fe7 0x23d60ca8727067e 0x56c2fd86490c41)))) (q (q (q (w 0x199c1b7842f02be 0x1c9c3b388f50e8a 0x656201833f032a 0x1cfa19fcb6b16c9) (w 0x2b4c32a48f593de 0x277e5b886589223 0x4bc32785af0a45 0x45c08c844b0a0e)) (q (w 0x13844ef8071158a 0x1224263849b086a 0x150c5c240719706 0x1c44ef88bf15da) (w 0x244438b40719706 0x56c21644c78e32 0x148e30786550a0f 0x1cc2488c3d10806))) (q (q (w 0x524efc71706de 0x1a404280a3043a 0x34c3c081570296 0x28e08b81750d62) (w 0x23e430d815b0cc1 0x1fc419f414b885a 0xf041e88403098e 0x164458983f10032)) (q (w 0x6541d883bd11fe 0xcfe1498a9682eb 0x1c40c649ef82e6 0x131c0ba893514fe) (w 0x100c1f8801913de 0x2c4c2cf841f07a2 0xec420d834f066e 0x14c42794071832a))))) (q (q (q (q (w 0x5d644a84d70b22 0x1d6a0c6c9110e31 0xca4445433796da 0x6340a58b649117) (w 0xec420d834f02ea 0x100c1e883bd0eee 0x5d60ca807107d6 0x13da0c6cab90859)) (q (w 0x1ddc26b85310b16 0x286a2c5c49f037e 0x9cc488c26d13ee 0x56454486b10586) (w 0x52c37186130cb2 0xf4420184c70b16 0x24d403883eb0786 0xef42cf81750936))) (q (q (w 0xec420d834f1626 0x2b5c32c44c7832a 0x265c0f9458b8e52 0x10ec101821f002a) (w 0xa2c488443b9286 0x184c05186589223 0x148a051c7290e32 0x10ec48880a30296)) (q (w 0x126c24f81bf098e 0x1c41f58175126a 0x1ddc2cf834f06a2 0xf0c20f8b130836) (w 0x6541d883d10806 0x28e5a188fe80e3 0x1d9a0bac7610b22 0xf4420188f910be)))) (q (q (q (w 0xd3c3a287770e4e 0x1c40ca83b10836 0x1ca44e3842c80e3 0x10ee466860e832b) (w 0x1ca430889c71199 0x54c32c44c78dc2 0x2ae05586e30c6e 0x148e4b880bd09f5)) (q (w 0x19542d780b11135 0x197a2cfc71b0c66 0x167c34d835914ba 0x10b41be830b073a) (w 0x2d245ba83ff085e 0x1384201889b94ee 0x2a5e11081fe93ef 0x6456ac0e514a5))) (q (q (w 0xf4c5068b749687 0xc14565842d06fa 0x1c9432a896f022e 0x138420187190e36) (w 0x28364fb829d00e2 0x25bc17e84790cd1 0x10bc1b2836f066e 0x2d2450689f700e2)) (q (w 0x269418d44798806 0xe34279896f0a9a 0xd941b78b75066e 0x2d2423c8591085e) (w 0x27dc0388403141a 0x22410c809c88f3 0x37c0718aef00c2 0xbf45ba838d079e))))))) (q (q (q (q (q (q (w 0xec00c80ab029a 0x26964d18b491572 0x25c2347c0c50d1d 0x2dd41c6868f0476) (w 0x25bc01d89a50b22 0x1c42018b491572 0x2ac4d1814d053a 0x2bc151423b88f2)) (q (w 0x296c14f8145015f 0x1cac37b8635053f 0x195c39487350cea 0x9403087d288f3) (w 0x5c43478a15014e 0x17ac00c803b0442 0xdbc1b889c70e62 0xa74217842d06ca))) (q (q (w 0x2d8c23c896f0e52 0x8ec38b86e10e52 0xc6a012c0710806 0xfe420e423b8972) (w 0xc6e214843d069e 0x10a42a6892f1105 0x2c2a441c0710806 0xcac040827d050a)) (q (w 0x223c3d482c30162 0x196408b8145167a 0x19dc38c87430dc6 0x24be39484030df6) (w 0x195a240c2eb0901 0x1cd43708635053e 0xa7e37b872b0cea 0x269632a836f0cc1)))) (q (q (q (w 0x100c25c88c310bd 0xdbc52e86609187 0xffc1ce859f06b2 0x10bc1be830b07fa) (w 0x100c53b88c3085a 0xa7c1fec07109c2 0x167e162864e853f 0x1e0406688bd1679)) (q (w 0x12bc101859f117b 0xcba2cfc4b90476 0x11c00980b106b2 0x2cf4447866d06fa) (w 0x269408b87810f52 0x122414e859f085e 0x106420b82f10806 0x1c4012892f053e))) (q (q (w 0xd66110823a865f 0xdc41b785eb0e62 0x1c5c263842f0032 0x106420b82f1065e) (w 0x1c4201892f053e 0x243431b432f804a 0x79c19284b48b3f 0xf4c45184d1111e)) (q (w 0x1bac1b788f908d6 0x1b9436d864f0dde 0x22c0c7802c864b 0x3c22b8a8d05fe) (w 0x24424f843503ae 0xd5c5c044b58076 0x12942a684cb09e6 0xd6439f8779096a))))) (q (q (q (q (w 0x2cf4447838d0646 0x184c00c803b0d1e 0x196444181590e76 0x100c39487430dc6) (w 0xbc44d18ad9029a 0x2ac20c8417004a 0x7aa1abc071065e 0x10a421e8b430a9a)) (q (w 0x12d455483348853 0x228c26884a50406 0x199433089a508d6 0x10a4576832502c2) (w 0x6401d868f06b2 0xc141ab8b631572 0x2ac20c841705e2 0xcbc0a68ad91346))) (q (q (w 0xa7420180250912 0x1c421f80710a82 0xee14e8570804b 0x2f41e7845f1429) (w 0x107443b8ad1048e 0x226a182c21f1172 0xec192cb4902ca 0xc1400a801916ca)) (q (w 0xee14e84e10806 0x16444b8897f09f5 0xee240829d0076 0x87c0a880190b49) (w 0x107445c822914ea 0x94201803b0756 0x2de4568403b80e2 0x29fc182c41d0756)))) (q (q (q (w 0x1c414e803b0636 0x19240a8403b8902 0xc96192889b065f 0x1cc432b836f1231) (w 0xd5e38b87290c6a 0x5941fe4359864a 0x19645048612882f 0x29dc20b86370d62)) (q (w 0xcbe19783fc8853 0x5445a043fd8cb2 0xcbc38c845f8c92 0xd6453b842907fa) (w 0x100c1ab840309c2 0xee012803b065f 0xea1acc2b300e1 0xee01280710566))) (q (q (w 0x107443b85810b21 0x2d921fec21f1172 0x100c1fe80151306 0x1994219865887fb) (w 0x5414e896505f6 0x53413789eb019a 0x1f3c3248287035e 0xd944dd82291396)) (q (w 0x29fc25c885f083a 0xbee038840307fa 0xc9620184e10649 0xc9439481650ac5) (w 0x2d92192c40315aa 0x100c192801501ea 0xac4314325857a 0x226418185ed1296)))))) (q (q (q (q (q (w 0x1964309814f117a 0x53e53b87190c6e 0x12042018ad5082e 0xec17d83250636) (w 0x53a1fec071004a 0xff400a801901ea 0xc6c24082bd0806 0x9401d82fb064a)) (q (w 0x100c17d835700e2 0x94159803b004a 0x96038843f00e2 0x1b7a01dc4510dbd) (w 0x5a431f414f8876 0x10b401d88f90dd6 0x1e3445982a285f7 0x167c39d810d071a))) (q (q (w 0xc963a186370e7e 0xc921abc52f0e75 0x27dc18d8a7f053e 0x10741e880710806) (w 0xa7e01280ab0762 0x2ac14f84790dc1 0x27fc1ab873e853f 0x184c1428b49089e)) (q (w 0xc961e887430dc6 0x2bca1abc827058d 0xf440c643fd81a6 0x25bc20c8789064a) (w 0x100c0388025053e 0xa7c20c8789098e 0xa7e01280710806 0xcba192ca7f0bbd)))) (q (q (q (w 0xfc453f801915aa 0x941d88481083a 0xa7e14f8359053e 0x100c31a88ef0cad) (w 0xcbe012872907a2 0x1c6439e8b230c6d 0xec1b7809e86b3 0x164448e842d0856)) (q (w 0xfac1e883bd09e6 0xd6420e834f0696 0x9414f85110762 0x292a01dc40300e2) (w 0xef4279859108fe 0xa7c03885110076 0xe1431a403b804a 0x1844394840307a2))) (q (q (w 0xf443ff435987d6 0xa7c01d8358870b 0xf9c038896f004a 0xa9201dc025053e) (w 0x18dc086849f037e 0x4340b2842c821b 0xd1419783eb07a2 0xec1d8841d069e)) (q (w 0x25bc012829f0806 0x1c4012829f07ce 0xb9c174841a804b 0x126c34d87068077) (w 0x194c08b803b0a9a 0xb5c37c86f509e6 0x100c01282db05b2 0x18b4449864e804b))))) (q (q (q (q (w 0x1bc2038c6df0dd2 0x13f447e410d9642 0xa7e19489310e06 0xcbe32f86610caa) (w 0x19143b088930ccd 0x42c50443598e4e 0x190c33286bd07cf 0x21441544178c3e)) (q (w 0x1de03b882a8853 0x26cc373882b0d4d 0x10ce3de86b88857 0x1b2a21dc61b0cc2) (w 0x113e36385e31566 0x2c4c1d8889507e1 0x1c64260814e88a3 0x11e62178658829f))) (q (q (w 0x107a25ac0d31335 0x44434d44c78272 0xf4c1ec83670b5e 0x153645f842f0e06) (w 0x1b5c49688b907c5 0x241c2f182210a9a 0x1b3427084030c9a 0x1b4419486cb0db2)) (q (w 0x167e0b0864c8ae3 0x1b1c36086cb0ae2 0x3345a34571804a 0x1d4381891f071a) (w 0x1cf432c85ed0652 0x143432a45a58e32 0x17bc2a6466d8e4a 0x2cdc59c85f30bf2)))) (q (q (q (w 0x2b7c34d454d8cda 0x14b410680d70a12 0x1694417891f07a2 0x19642f686b10fc2) (w 0x1bec33b87190e7a 0x15b42a687430e72 0x14262708403041b 0x39c56481d3137d)) (q (w 0x6944e982710b76 0x201c3a240e78482 0x15c420180e70a12 0x2a8a284cb45112a) (w 0x196c5988a3d07a6 0x14341d2454d8cca 0x15b60d38900874b 0x251415489dd001d))) (q (q (w 0x21ac2d2c19b128e 0x15b444280310cdb 0x15c428480318442 0x142401889a28a13) (w 0x100c1dd40318ae2 0x19b21ddc7170e52 0xeec110856d0b96 0x1b2439486e116c6)) (q (w 0xc601284030062 0x22621ddc403089d 0x81c1208251020a 0x1b8c2f68659041a) (w 0x265c27087450e32 0x14261068806889f 0x225400a87f7089d 0x9420183bb168a))))))))) (q (q (q (q (q (q (q (q (w 0x644c943bb8062 0x113e01280310806 0x15c644a87771259 0x22bc571444f889e) (w 0x51c05a80d7022a 0x21441787031336 0x1b8c3a186590d62 0x1bec33b87190e7a)) (q (w 0x640a7466d8e72 0xdac2a6842c8f9f 0x23a223cc47906ce 0xca43818363071a) (w 0x1fde1e985ae8a9b 0x19f43a4875f0b42 0x3340a381110a9a 0x2d2c1e8830b06ce))) (q (q (w 0x1384216842f1336 0x1f3c23c854d810a 0xc400a866d09c2 0x6442e45a18806) (w 0x16ba2d0c0310b42 0xe7405883d906ce 0x1c0c216842f1336 0x1d8433387450eda)) (q (w 0x100c2d087510e4e 0x1686018801509c2 0x272336c0e910dd 0x7745158227036e) (w 0x90409a813d0556 0xc4263841f0b42 0x114209ec44f0776 0xec41f5841b0696)))) (q (q (q (w 0x4f609e81dd925a 0x15c439a850d0cad 0x4f439b86e10e52 0x64309413d8806) (w 0x1b8c32c81590777 0x114600c8ab8889f 0xc6018813d089e 0x2dca09ec7030e79)) (q (w 0x35c08f40318062 0x7dc4cd814701aa 0x64c32b8b63010a 0x47e33a86f70256) (w 0x106c43b89630b21 0x12320fbc21f1172 0x21dc2d78435095a 0x8a445c841b0736))) (q (q (w 0x1a6c09789c3016a 0x138420186cb10fe 0xc40fb80150d9a 0x1b6436386d10652) (w 0xab401286d7004a 0x270a114c41f0062 0xca4365841b1286 0x113e36386d1002a)) (q (w 0x195435687bd0c1d 0x21dc156844e895b 0x7dc11481dd0b22 0x776018841f004a) (w 0xc40ee82ad0d91 0x222a018c41f004a 0x1b4c381838d0b8e 0x100c36386d10db2))))) (q (q (q (q (w 0x7de41382c083bb 0x1d12090c1210b4d 0x8364d1820d0a12 0x69c51d81b50ad9) (w 0x21ac10c85a48453 0x774073820d0452 0x23fa073c40309c2 0x39c43b81dd921e)) (q (w 0x1cf414f873e81cf 0xa7c375420d8e8a 0x1d9a114c6f10dd2 0x2ae423c86a10a9a) (w 0x13843e7820d0452 0x21ba106c0150032 0x8a654e819f0792 0xc407384030419))) (q (q (w 0x215c36940e7804a 0x1cfa106c6d10db2 0x113e3a2873d1116 0x11e618081a715fd) (w 0xf340e980c30b4d 0x14f423284ed137e 0x4ec0cd847f10ce 0x219a09dc479026a)) (q (w 0x2bfa09dc13b09d6 0x4ec1e084798336 0x119a09dc403041a 0x281a0d3c301034e) (w 0x39c01880250276 0x222c369413b883e 0x131e36386d10db2 0x1ab4307816d130d)))) (q (q (q (w 0x1c6436f87210a13 0x48609181208a9b 0x1d122b8c57b11a5 0x63422745a191ea) (w 0x265c128418d8a9a 0xa3c0cf826a84a3 0x1dc412845a58482 0x6dc47b82ab102a)) (q (w 0x219c29e84ed0362 0x10d4263801508fe 0xfac0c64251804a 0x4e409a825107a2) (w 0x10d426385a5002a 0x100c0128031083e 0x184a09ac13b01ce 0x1ac432c8139896a))) (q (q (w 0x198425a861a8277 0x56409d418d8d72 0x4ee37186590c26 0x39e07381350725) (w 0x100c073898b0e6d 0x100c10640e78062 0x2dfc39b4135855a 0x4d4073420d8e2e)) (q (w 0x39e018841f004a 0x100c36387030da1 0x9460b083a4826b 0x23140ba8b4b027a) (w 0x13842018b31021a 0x21dc01888ff071a 0x4d415680e70b22 0x23fc1c6841f004a)))))) (q (q (q (q (q (w 0x834073859110ee 0xa7a073c0310806 0x1b4c36386d10806 0x74c007410d8db2) (w 0x1cfc04f842c826b 0x52c39e409f853e 0x2d841b78908827b 0x1cfc4a986ea8297)) (q (w 0x197a0bac29f065e 0x5d439e875b0296 0x1bc43f987668297 0xfac04f813c82eb) (w 0x23140ba814b07a2 0x27e201803101ce 0x27a073c0850f7d 0x107c012810d055a))) (q (q (w 0x100c42b409f8062 0xc4398872f0e6e 0x5842864031813e 0x100c36086cb0c9a) (w 0x27e01286d90dae 0xedc1d88b5f16f5 0x106c58989350756 0xc404f821f1172)) (q (w 0xdbc2cd864c813f 0x100c36086cb021b 0x94363809f0da6 0x12c42c38212827b) (w 0x10542a1414b8aea 0x24d436586cf13de 0x107c04f86d3027a 0x1b6436b86c70062)))) (q (q (q (w 0x2af4537409f804a 0x1b5c00c813d8d96 0x5d604f8403004a 0x64106c7bf0c0d) (w 0x1b2c00a864d0f4a 0x5d436589830d4a 0x27e012809f002a 0x5d61a783450fd1)) (q (w 0x6bc0448b4509b9 0x7ec0fe8199001e 0x2c9433042138436 0x1d94375873f0d72) (w 0xcbe481825e853f 0x1cec35887e110f2 0x1ab456c8812874b 0x11ac4a789e28963))) (q (q (w 0x1a8457681611346 0x1342258c4b106de 0x57c1b488a30296 0x4bc1b786a108d6) (w 0x1b7c36d86e70c9e 0xe9425886f10dca 0x16fc332414b83d2 0x52c39286ef0e86)) (q (w 0x91410982ad053e 0x2a7427b84350456 0xeac1db88770762 0x24d40ba841b0736) (w 0xc420f840303aa 0x9f4436414b813e 0x64c53d865c8427 0x233214fc25f04ba))))) (q (q (q (q (w 0xa7c358860510ea 0x1564425429f904e 0x8ac14f86e70d4e 0x106c1d583b709ee) (w 0x100c00a801914fe 0xab401889350296 0x1cfa14fc09f083e 0xb0416182091572)) (q (w 0xdb4304439b904e 0xe6c37586e30c9e 0x100c00a8019029e 0x107c156829f0296) (w 0xedc54e414b813e 0xf243ca414f8756 0x9040a7851d153a 0x27e04f814b053f))) (q (q (w 0x22e424f82031505 0x7c21b6c345069e 0x7c63908a590412 0x1d5435c84290cc1) (w 0x1b2c128864c8737 0x1b1c36186d90d82 0x106c1f18af684a3 0x19521dbc175074b)) (q (w 0x1c6439386df12a6 0x131e0ac87bc8963 0x80c0c985130c2d 0x192a1b6c8b906da) (w 0x80c0f9836d010a 0xd1424f81bf1172 0x127c0df842b069e 0x2bdc20d834f068a)))) (q (q (q (w 0xdb620184b10276 0x14361f187771299 0xedc00c801506da 0xc404f893504a2) (w 0xdb620184e1004a 0xe6c09d82890d41 0xe6a1dbc4b10856 0x7c41e8813b11f2)) (q (w 0x540df842b076e 0xd140ba849f0032 0x9441b683a5069e 0x27c01284e10806) (w 0x122a09dc031126a 0x2c4c04f841b07c6 0x7c609d8031126a 0x87c2f180770029))) (q (q (w 0x166203bc8b91286 0x23e435083d1029a 0x127c0df80770da6 0x1b2c0f8834f068a) (w 0x100c36386cf0d4a 0x24d404f841f004a 0x4ec156813b0062 0x14345344077883e)) (q (w 0x1b4a09dc077013e 0x1b04365813b021a 0x43601284030d8e 0x4ee45c828f1459) (w 0xa3c0148a391301 0xd3c1a2813b093e 0x27c086814f0836 0x24da014c0770062))))))) (q (q (q (q (q (q (w 0x126c24f891103ae 0x541d2834f068a 0xa415686cb1306 0x9404f893500ee) (w 0x1a4a014c031083e 0xe943648175023e 0x107c49a87290e5a 0x1abc01287170062)) (q (w 0x107c156814b0052 0x1de01280290d92 0x25e4350813b0e61 0x904201829f05ba) (w 0x53c20d87170e52 0xa401286c900ee 0x106c0ba86931306 0x1b2403b814f0e52))) (q (q (w 0xa601280310052 0x10bc21683670fed 0x1a6c05a864d02c2 0x100c36b8703025e) (w 0x1b1c36886cb0d9a 0x164403340318d82 0x38432640678da2 0x18ac0b4838480ef)) (q (w 0x144436088670d96 0x25bc1f1847c813f 0x1444033809f0832 0xa427084030062) (w 0xc601286c70d92 0x1b4436480770c55 0x19e01286cb0d8e 0xc601480310566)))) (q (q (q (w 0x29fc03bc6a10da5 0x18ac0b486c70806 0x2de2086c0250d96 0x10741d58ad10762) (w 0xa4240831b021a 0x43601286c10062 0x1dc08fc9330475 0x4344b7864d02c2)) (q (w 0xa420186c104fa 0x1b5c35280310d8e 0xc12086c0250d96 0xc6c2408a7f064a) (w 0x55403b80310052 0x1b1c201862b0c9a 0x43415980250d96 0x121c4b740318052))) (q (q (w 0x27e288809f021b 0xdbc288840311b1 0x27c3658a6b0da6 0xa401286c70062) (w 0x1d7c44986648063 0x35455d409f8c86 0x5141be830b07a6 0x22da097c42f085a)) (q (w 0x52e307813b81a6 0x18cc32a810b025d 0x1c6438d87170e4a 0x4be055840309c2) (w 0x1ec04080d50ac9 0x204c04f4169809a 0x2ac20180710806 0x25143da4071825e))))) (q (q (q (q (w 0x1cd440986e0813f 0x192a038c0ab00e2 0x1abc358862901c2 0x7c635086b8825f) (w 0x1c4356812f0d6d 0x4be235821280e3 0x26ec19a82211551 0x84e25c885f0fd2)) (q (w 0x8ee3cd80690b2d 0x8ac11d818f0f6d 0x640ba841d15a2 0x18cc35686550296) (w 0x52e38c87170e4a 0xcd402880570139 0x272c24f817b0376 0x84c11382a90032))) (q (q (w 0x217c20e89bb15a2 0x14601484b914fe 0x1a42fc821903f9 0x1d0c08589ab1132) (w 0x204c39a86430cca 0x4ec30d417583aa 0x1cc431f873f0cc2 0x6c35087428277)) (q (w 0x5d400a80190276 0x7c4358401b8806 0x100c0a580510036 0x2ac03880310052) (w 0x100c02888d68037 0x6c05586e30dbe 0x199200dc0710062 0x192a028c74302c2)))) (q (q (q (w 0x6a038c6b102c2 0x6e01480310562 0x6a09dc5170cbd 0x6e0148031055e) (w 0x10741a2834f0935 0x113432c414b87f2 0x5d639e873f0bda 0xec457b41f18e52)) (q (w 0x8ee3448b2c8427 0x94624189fb14c5 0x1534053823b03e1 0x11fc53181b1036e) (w 0x164423c817b002a 0x219c1de83c109e6 0x154c1a5835104a2 0x14442018213083a))) (q (q (w 0xa400d85110206 0x219c1de87c88207 0x154c1a2849f0552 0x219a0bdc511083a) (w 0xc4081817b0762 0xabc014801b0a22 0xc415880290062 0x394317401b8052)) (q (w 0x241c2f18383027a 0x1dc36586d70c9a 0xca4360864d02c2 0x19c4b786cb0da2) (w 0x9420186c90d8e 0x8a2018c01b0052 0x21ac2d440678aa2 0xc401480670b22)))))) (q (q (q (q (q (w 0x13c41e740318036 0xa1430380e5144a 0xc94257809104e6 0x6c01484b9023e) (w 0x1b2c32681610dae 0x10644b78077004a 0x1b2c3268161056a 0x9420186c70d82)) (q (w 0x1082033c0310052 0xd1424f81d9126e 0x53c0a5841d069e 0x19c15880290036) (w 0x141a018c0290062 0x5456a8607082a 0x1b2c32682bd01ea 0x100c012801b0062))) (q (q (w 0x1de1f883ce80cf 0xa401882af00cd 0xad4288810c8063 0x15e2033c0290062) (w 0x90454e828f124e 0x1eec2c841038a22 0x160410b83bf126e 0xd3c4c180151436)) (q (w 0xa2c49183e30d96 0xc4288810300ce 0x6e01280290036 0x97c29680cd0ea5) (w 0x1f6c16a883d0053 0x1c005800d10f6 0x13cc27e84fb0456 0xc638982db05b2)))) (q (q (q (w 0x144401882b30839 0xb9c362803b09e6 0x6c16d82d905d2 0x213c392401b804a) (w 0x9c44e98a1c804b 0x65c4df826e8063 0x19e0da89448077 0x802081c19711a2)) (q (w 0x8fc134800f0046 0x4360fe80148047 0x280a08fc4830d31 0x12fc178813d85b6) (w 0x1f340a5c8d50a22 0x252c315414f8a22 0x6bc0fd417b8d92 0x5143c08a7883e3))) (q (q (w 0x8a6030813e8427 0x13211dc497137d 0x2662128c3d507b6 0x25dc00a429f880a) (w 0x2a1416182730406 0xe742d742dd858a 0x10bc1a084ce860b 0x101c217431b86ea)) (q (w 0x33c2b2432586ce 0x2a840258564868b 0xba1a5c42f06be 0xa3c53484d90d22) (w 0xf8c29e434f8906 0xdb60ea884086a3 0x9b21c2c1d30061 0x3d437143a5851e))))) (q (q (q (q (w 0x29a40d48a008757 0x26a426e43b1851e 0x42c06343b78906 0xd3433240c7822e) (w 0x100e41785f8877f 0x209c2ac44198bca 0x81e10385f88837 0x1fb447188db0885)) (q (w 0x2674352441d8906 0x1b2220fc8550d9e 0x184a109c9650426 0x113637186b11512) (w 0xd0e24d83430121 0x11a4139832f08a9 0x13f41c685370a76 0x1c7411984e709d2))) (q (q (w 0xcbe20e8a690d5a 0xa6416181630c1d 0x18cc241853f04e6 0x153c43241638562) (w 0x1c8c19786c702c6 0x10fc39184370dbe 0x1c7a0b1c41d0e3a 0x27aa0b1c16311b6)) (q (w 0x10fe147832f832e 0xb1a198c3310dbd 0x2514046447d8f62 0x124a240c809032e) (w 0x292245c181030a 0x195a052c08b0066 0x196433084af954e 0x118a258c6230caa)))) (q (q (q (w 0x6c40d4853909da 0x143625385468a0f 0x124228bc46b12a1 0x27f426e45378652) (w 0x13644068ac68a7f 0x1fb427b81b10752 0xea6288848314c6 0x164a2a1c1490cad)) (q (w 0x223c058839d008e 0x51c009837d121a 0x10b41858109028a 0x70c410439d885e) (w 0x51c15280450026 0x10f449e4013828a 0x18fc15686ea808b 0x70e39f815502c2))) (q (q (w 0x27aa2a6c1d30075 0x1c2c0cb8217050e 0x19840ae82c28aa3 0x1754587808b0bea) (w 0x1544375854d047e 0x9c40cb8a5104e6 0x2a1c330454d832e 0xe140fc45518dd6)) (q (w 0x19840ac814900d2 0x99413380cd0e16 0xa1c37581b10a9a 0x9ac0fcc28d0c36) (w 0x5741624267832e 0x85c2fa86eb0cc2 0x7ec01180890406 0x1c2c13382690402)))))))) (q (q (q (q (q (q (w 0x28e42ea40238a9a 0x1bac142855084cf 0x1c2c0e98966870b 0x1536011854d03f2) (w 0x74c2a681a304cd 0x522011c02303f2 0x9f436041a380d2 0x45c36941f98dae)) (q (w 0x5bc37142678e62 0x153611982a682df 0x154614586a30595 0x1c122a9c21b128d) (w 0x156616782d3091a 0x35c03d881f0545 0xa8a2bcc145028e 0x43c2b045818286))) (q (q (w 0x207c2c0814504be 0x15e40c380128ac3 0x19020c3c14501aa 0x6d43e141098212) (w 0x11044ec4579959e 0x75410c8089128e 0x26407e458186da 0x15c50c409981fe)) (q (w 0x161e042836280af 0x164e3a288890e4d 0x28da094c12904d9 0xf1423245998292) (w 0x15440a68598878b 0x154603480cd055e 0x40c34e87df087d 0x40e00582650482)))) (q (q (q (w 0x17240a481591599 0x154403487d5019a 0x266c3fe4551847e 0x1f5c00c886902b6) (w 0x8fc2e480cd0ff6 0x6d441985388b37 0x276c0ff86ff086e 0x8ac3fc85d10b36)) (q (w 0x174c2d3826904ca 0x8fc00782d70482 0x20441a1423f8aa2 0x1cec0ad86168aa3) (w 0x5640b7459b8cba 0x5be309865902b3 0x1ebc51a85a59572 0x200439d45bf829a))) (q (q (w 0x199c2bd84ca8b8f 0x3a411f44cb8cc2 0x15ee2418a48847f 0x17d61a6824104ca) (w 0x17c2314ca6b1345 0x1cc2f985f71322 0x1ce11386290292 0xfc25f838109bd)) (q (w 0x6f418f80f710c2 0x86c0398014807f 0x29a429c84fd007e 0x334120822b0906) (w 0x8fc005800304d2 0x110c4c785f504ca 0x4b201fc2690482 0x127c22083330bbe))))) (q (q (q (q (w 0xfc0ec88310972 0x99411f800b0482 0xfe13282410af6 0x1ce39989910e5d) (w 0x42c32089910c79 0x42c396407380e6 0x1ce0a280730c76 0x8fc0e982690401)) (q (w 0x1964257862281ef 0x40c15881490caa 0x8fc06680f700d2 0x9942df803f0046) (w 0x3de1d683988047 0x8e07280230029 0x132a081c6a10cb1 0x1bc211fc659134a))) (q (q (w 0x14ea134c7670412 0x198207bc58d01ee 0x7a40398af5150a 0x153c4658441093a) (w 0x1662039c4fd055e 0x8fc15d89831522 0x16fc039853d08d2 0xaa40f4853b0032)) (q (w 0x90406682650046 0xeaa11fc03f0456 0x232c220431f858a 0x16fc039823f1362) (w 0x334115853b0032 0xfc01181e90552 0x1952039c24104ca 0x1ca081c6610206)))) (q (q (q (w 0x27c408140738786 0x1b7a11fc6590207 0x1c821c0c6a1150a 0x10241c043999336) (w 0x266c39387170e32 0x16fa1c0c23f0732 0xab415883810032 0x8c0f480cd00e6)) (q (w 0x1962011c265007e 0x48c114403f93e2 0x1ce0a680ab1346 0x48e4e08a1f0e7d) (w 0x196432785710ccd 0x268a114c6610caa 0x26c204ec14d013a 0x146c137438183b2))) (q (q (w 0xe660118241051e 0x28421d6c0cd0291 0x85c556449f9306 0x12bc24f8014895f) (w 0xabc12082a9055a 0x1c621ccc2af0732 0x28dc4c180cd1336 0x6a4165814d002a)) (q (w 0xe64136826b032e 0x1e5c0ef426d850e 0xa1c4a281fb13d6 0x9b41ccc217032e) (w 0x2b6c09e89ea893f 0x153c10b8197050e 0x127e136849f095f 0x10544e387a90bfd)))))) (q (q (q (q (q (w 0x27aa265c43107ba 0x65c1438adb1536 0x2692143c49f042e 0x196224fc36509b6) (w 0x1b2c2f6814d138a 0x2b84458848089bf 0x85c1cc84af0572 0xa1e13682870516)) (q (w 0x1962145cad70e31 0x95e365872904ae 0x1eba1ccc9830cb1 0x4a2240c14d11ce) (w 0x12045574129819a 0xe6400c89830d96 0x9b61368287002a 0x512143c1971429))) (q (q (w 0x8c13741298252 0xe660ce866c8047 0x3c2d382d910f5 0x67c1e28a408903) (w 0xf1614788cb08fe 0x1a82011c02304d5 0x8a171c36f05c6 0x13ca0cec19d051e)) (q (w 0x29ac0b144af8a22 0x566076815882c7 0x15fa29dc295134d 0x3044bf45718302) (w 0xf6176803c8183 0xf2283c47b0a0d 0x102442b403d8706 0x15ee03488468707)))) (q (q (q (w 0x2ad22bfc83b0c95 0x293c531458d8406 0x257c135459988fe 0x177e53389048b7f) (w 0x17d63628a5f0e0d 0x18422efc5df0bd9 0x29740bd46298812 0x59411c861282f7)) (q (w 0x1992317c17b0473 0x1a8453986591176 0x188c20586550cb2 0x1962336c6570cb2) (w 0x1982344c657117e 0x1a241e886a114d2 0x199c422840b0caa 0x196431181650cda))) (q (q (w 0xb0a344c5ff0cae 0x1a4e325869184f6 0x193c350811f0cc1 0x195420586890d26) (w 0x5943368667108a 0x17fc32b86590c46 0x19b433388bf07a2 0x17fc32b865902ca)) (q (w 0x276402d836c823f 0x19b623d893a80b7 0xbc211dc23b09b1 0x251425f87b515a2) (w 0x257417e8301142a 0x86c3f8819b09b2 0xe044ec468988f6 0x1a6626280908d27))))) (q (q (q (q (w 0x1a7625d834310bd 0x1c5c38c88ad0e4d 0x1a8c04283608d47 0x6a417983a706ca) (w 0x5423d89bd0f0e 0x13cc27e83f90cda 0xbbc04884a5072a 0x2441fc84c5009e)) (q (w 0x25cc332404f85de 0xf3a262c5ff0cb2 0x90415b466d804e 0x1a8e49483f904da) (w 0x195c32c88450ccd 0x34c35746cf8bfe 0x34c35f470b8c22 0x3ac1e747138c42))) (q (q (w 0xaa449e80030606 0x1a8c4b8805b0032 0x11bc176804f0182 0x1afa027c3951252) (w 0x1d143b686211046 0x1cd441186ae8d47 0x1a5a3a9c4090c22 0x1dc6309874304fe)) (q (w 0x1dde01f87530d62 0x3fa3c3c6a30a8a 0x84013802b161e 0x97a010c0e3079e) (w 0x1db435f87cb04fa 0x98c575882e8f2f 0x1cd435785430dc2 0x1cc5498797158a)))) (q (q (w 0x1cda039c29d055a 0x1cc407854906b2 0xc0c00783cf019a 0x30411580190042) (w 0x1d4c156844c80e7 0x1a8c2a4803f101e 0x1a8e3bb86a286b3 0x130a3a9c7710cb1)) (q (w 0x130e217856306ca 0xd623b8c7530d61 0xba400d897100e6 0x13cc1dc84fd0b8a) (w 0x3041fc804f072a 0x1ce23782ed1252 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(8,653661660108608193926243950606),(9,17780452848009533727254849870780121106),(10,1425454),(12,1425561),(13,1990877),(14,2109625644654627942976574546575431),(16,7969939291981810401415),(17,1121499123901980838),(18,1135043461780512846),(20,63475910985420550999302194),(23,76171514199765411928932528),(24,7158160957199395111050),(29,100617059385494),(30,72845750544066088493662353),(31,16912195614),(34,1094503917570834570),(38,15052993570294320398402),(39,133606435209429),(40,136347495440417),(43,14027415695),(44,129207784136843),(45,129207784399023),(46,1062978719843827886),(47,8966176068551893532811),(51,128104850047115),(54,1148620420410319936025243613493869766250741777),(56,100059920646177),(57,1094501168456573110),(59,74961223181460147881050262),(67,1582191371073917348503010435743750),(71,11678122127),(72,129758144512204),(74,96768768688143),(76,65288783350142316842197135),(78,7084342435913606955041),(79,601697498894834647785387901062),(81,5111781311830288920183047419813967),(82,62870636662092568835793031),(85,12886179873),(87,32437338038291),(89,282270278373146871828672757766),(91,65289816507427531120648328),(93,85772310077578),(95,116010826260627),(96,1035946674974253203),(99,7084108220690336047131),(108,15503646873),(110,864776896872423488),(112,3948040130970779901981),(115,3579024164909939417113),(120,132502963200081),(121,16712098005),(122,100611824025647),(123,1121529362283692178),(124,55616380669045303061651592),(129,1135039054002520094),(132,8928926755893415239707),(134,96768432914478),(135,117570471193471488694116358),(137,1338782645162543749576811622776838),(142,1683603422718953213516427619811334),(143,10470227998),(144,1022419930287661190),(145,16107307089),(147,12483526811),(148,6789226010294664552474),(150,1121528813870317752),(151,73446708162617947179114534),(152,15503999161),(153,4612231017211466883163),(154,7158178969948368552070),(156,45942723276032671159156767),(157,128648162664478),(158,16376553667),(165,76473745663681218024734920),(167,76473745663681218024767700),(168,10470162465),(171,79167052046361),(172,105555331112985),(177,1139547611097399374),(178,85772108308513),(180,136126905264829674339568645238185835814927),(183,105563317600289),(186,8855491076864669868111),(189,837755294745616398),(195,17780452880198090627208056342900367386),(198,72542264476329302072614944),(200,2332724720236450689190755142156294),(202,1116976276646346784),(206,136901748514951),(209,78617229123606),(211,127008761045127),(224,601709891823448838970495361158),(225,1080966722422579231),(226,9187573050975391776947),(229,136905574211810),(230,163425616307353245215308726278),(231,247715573772009497),(232,517963988886544415),(238,9298276039463368671444),(242,1115162498626862568999740343115066684305809434),(245,1099011914909302966),(246,3357600187829664874527),(248,128104917229738),(251,1116992773347090480),(252,9150449853946866901047),(259,9150233644881339097135),(262,56220658859159717710913550),(265,837755294745616406),(276,9298240005715928670238),(279,112434676557185976996888658),(284,85772107784223),(285,72846451646455971801596079),(286,136905372598448),(287,138554571489310),(289,601697498747260694643942219914),(292,8929066404872709161106),(293,1139547609419432119),(295,7121271971550816567440),(296,123314123386405014953541657),(297,355810211904405535),(299,12483035186),(307,1080966172666748955),(308,9298239982621621100591),(310,1581239),(323,1053944579668443311),(324,83569393803297),(325,3542184722157072023583),(331,1121523865061171353),(335,2515288693821484652492157908172844),(351,8855491066420651589710),(356,9298275989429750079520),(366,8523269560994420498464),(369,1382810917751983999917329405370806986762371104),(380,1468216364308684806),(381,8855301932277457191000),(385,126457260597382),(386,34458075608697675058839570),(387,85771571429407),(391,436899197002973213),(393,7416487435122425118868),(394,128108541304966),(395,1053892896446726170),(397,508960089374588960),(399,864791736990687264),(402,436899196936232992),(406,4612194984016132972623),(407,873799495061995695),(408,1116998272918601785),(410,13691871370),(411,8855491059272215289915),(415,106114617442457),(417,129758144512209),(418,1012654900665982928595003195398),(419,133605830836371),(421,11419096710950457827393979526697583883110790053894),(422,139104932995102),(423,1121528811387019440),(424,1121523864255873208),(427,9150404799259365212192),(436,563012082808250445),(438,129205167054990),(441,4612194984014454841361),(444,837755299040591886),(446,436899196801646618),(448,9298240006267967332491),(449,563012083009724507),(450,1080969471806275609),(452,16107839632),(453,138543834071070),(455,1116978479696125980),(457,16711999714),(460,133603213631623),(461,72544035498868367010684970),(462,16617317568851475349470863333563555869),(464,1134986277444780110),(466,136901480038550),(467,132506654998704),(468,9335174031211085971634),(469,105565397712943),(470,83015275634702),(471,3948044634570407501871),(472,136905372393649),(473,15637799054),(474,55616491363022193669849224),(475,136905574195408),(477,11677728792),(479,139104395132958),(482,16711999671),(485,106115221553185),(497,136903761952962),(498,977381181140508729),(499,409857804741091353),(500,127008761258150),(502,73144218426272362591936541),(503,1121502421899804825),(508,139104530219221),(510,475425193493793787847895146521),(513,74958713771164452752982032),(518,4612167953620597465117),(522,9150422813660022513722),(523,9150404801464227528795),(524,74960485014379899432206352),(525,1116998272919207993),(526,1139547611097522392),(527,70730646787499302584705038),(528,133603213631638),(531,76473524293741835720483018),(532,3800385093794454126623),(533,8486367065094702358570),(537,72542264296141333291278350),(540,194620672491619),(541,8855256894083166371854),(543,1121502972125511855),(544,16242229475),(545,16242262243),(550,864791194214596639),(551,76171182126773213908918351),(552,105564794003489),(553,85768014356522),(559,58336426869660379907350554),(567,133605831155925),(568,614074480144407793109569896479),(569,1094504467595583690),(570,891353100192596835057327996998),(571,3320792277422692532268),(572,136904701427887),(574,36574175408367542557081632),(576,8965959893568273334406),(579,16712106185),(581,7181254691),(591,1062946275592904734),(592,9335174031210683580598),(597,563016481593196636),(598,819738700299894798),(599,1139547611231699154),(600,131951864578078),(601,132505110814812),(602,2914833287466285522969),(603,901257829432717505183217172523),(608,1116976276981882958),(609,623996741834642809947438153760),(610,136349642924062),(611,292764214429425678),(613,614074480144515883900887891982),(614,4464621031976145002543),(618,132506655146150),(623,102265387090016),(636,8707921659757236445198),(642,563013182588420181),(643,9187573055923462496433),(644,55011733111624124594659375),(645,297140974714950986839901093940),(646,68727262290027),(647,123616834470152191827386402),(649,436884901674221593),(651,4612231016111888195664),(652,72539681625894416395173932),(653,1135044011536875687),(656,37783396483988587696324687),(657,8966135548799832473751),(663,544997684231733304),(666,8634116660276386717862),(667,486447589735653418),(669,136905372483777),(671,8892375595202806939793),(673,49480170913806),(678,517946396431958042),(680,1135039063265132753),(681,132506654728362),(683,14351864145614343323654),(684,15704358979),(685,14499438098204019736582),(686,297135835857880420980431011864),(687,1135035756072149085),(688,1115127105272572548936900920357545718298263558),(689,9150666008039900545056),(690,15089733908562725388294),(691,1842027226665943074),(692,3350793),(693,1117027411990945979),(694,1040428282691068039),(696,32040223802814887383883786),(697,74962256307231153843945528),(698,14499591248083033849922),(699,117570471175457090184601610),(700,139104396075216),(701,96218408689679),(702,74962256289192566078259256),(703,864791192133902366),(704,1090000314990715025),(705,109408387129442),(707,355825057190502431),(708,16175169617),(709,432388998896672800),(710,96218407903247),(711,1135043453593067613),(712,15705358563),(713,1134975283402194958),(714,14647165200672710262850),(715,702611574883614734),(716,1139547611231740102),(717,126454038577185),(718,118761350283287),(719,837722861367410721),(720,1135039063197065312),(722,12886147105),(723,124804368777350),(724,1099011914909311159),(727,34458075586179676921987090),(728,138554573152451),(730,86319984803870),(731,80273610948643),(732,80273610948709),(733,1094477526137757862),(735,6789226075716680278030),(738,136905506963669),(739,1053968764360220768),(740,80273610948638),(741,75264524642039040540418080),(742,1094477526070608022),(744,1035908187906162790),(745,1089951383434608754),(746,1080944184179867760),(751,5313144231170406998047),(762,1053949527671062575),(769,132506990731457),(787,1094477525197996179),(788,684615869347373080),(791,837755302798680078),(792,702641815480746012),(804,12953264273),(820,8892375597402769924294),(822,972892978300444807),(824,1116972981198831736),(835,136904701575321),(836,8966203115991402561711),(837,9298239983173525250145),(839,7969714102104837218440),(840,35737819152409),(841,9298240006267967332527),(842,7084252321032857444366),(843,252231819058208793),(844,1135039063265132748),(845,481935743771074586),(846,132506923581645),(848,508960090381475872),(849,76171477040520900794622002),(871,1135043455740018718),(895,1053922586415644778),(897,481935743771099215),(901,819738701105192983),(905,9297978751853000908823),(937,1116976276914495538),(951,74960485185552973719994464),(952,1116992773347344434),(953,508960089509019718),(954,6980165699),(956,1117019159009239136),(957,1117019161626460249),(958,69518842983037269615321177),(959,1117024659184681049),(960,409860003831472150),(961,9150422796067836272662),(962,1117012018828288152),(963,76171477040520900794744882),(964,119310703411353),(965,436897547735801887),(966,544999334170386520),(967,136903694680231),(968,1134960438653182030),(969,6899901992032109551670),(970,12282380438),(972,119311240405195),(974,828762948495417479),(975,9187041551993199403040),(976,508942495779250208),(977,1080949679992873053),(978,102258474082319),(979,6752310054181652938822),(980,409860003831472142),(981,3579078213603831308302),(982,9298275989428407902297),(983,10201727009),(985,869295894964707473),(986,8965991420966902775942),(988,8892375605098747134086),(989,1062978716488294539),(990,247715573772001294),(991,436879402505281550),(992,53330676482079),(994,1044962122311065775),(995,136904768422041),(997,86319984803898),(1000,76171476905408512651911200),(1001,80273610948698),(1002,864771402066083904),(1003,80273610948704),(1004,837749804301860922),(1005,819735405792378934),(1006,136905573728409),(1008,1116998272918749241),(1009,14315123807345938333762),(1010,6899852479376994861102),(1011,1058448728581857446),(1012,1062978718233223343),(1013,1094504467595583658),(1014,1139547611231748312),(1015,1139543210634641553),(1018,842269348726947979),(1020,15503745190),(1022,80273610948686),(1023,121502545149984),(1025,85768349671451),(1026,842269899086766219),(1029,842274297670213779),(1030,132505715417264),(1031,16912711773),(1033,66524816007200),(1035,869295893353603105),(1036,1135039612953886896),(1037,1135039612953501872),(1038,8929287095548503801968),(1041,544999333096251417),(1042,76168082578369020113977375),(1044,1080943081916399648),(1045,463901001343385614),(1046,15905824860),(1047,544971292731113504),(1048,1139543212648317098),(1050,96218408665131),(1051,1058448728581857422),(1052,1139544862318485724),(1054,1116999922856960055),(1055,517967838720778295),(1057,63225878470682),(1060,977391632407462054),(1062,132505110683753),(1064,905332938857906342),(1065,1058448728716075162),(1068,100617059180686),(1069,106115221397649),(1071,16175169744),(1075,16712106200),(1076,684627416971264024),(1079,1094477526070509718),(1080,1094477526070542490),(1081,9335119983615564906690),(1084,544997684231815238),(1085,1094498968359362743),(1086,563016481593032760),(1087,563003285842837578),(1088,2028466290842674116885172300431366),(1091,1085495066498146396),(1092,508960089509019662),(1093,4612194984015730270287),(1094,1121528813870252208),(1095,414381198463688735),(1096,72845455022300008735309849),(1099,481939042305957930),(1100,355801964828901393),(1102,4464621029226963206169),(1103,563003285842771994),(1104,355810211233259546),(1105,508966138500882511),(1106,684613670324084766),(1107,15503999174),(1108,66524815818777),(1109,132503433502859),(1112,136902150955153),(1114,544988886527975456),(1115,436899193714614294),(1119,563003285842886688),(1120,53330676482073),(1122,1135039063196926030),(1123,837769598262952107),(1124,106114684551321),(1127,128106058088608),(1128,136904768684215),(1130,1139547611231781084),(1134,100617193570454),(1135,1135009369000501275),(1136,136904768684199),(1138,122407096840658888262115334),(1141,35737684934681),(1142,136901547057303),(1144,136905372827856),(1145,122105197422654854925770786),(1148,508960090381549647),(1149,544992735422504985),(1151,9298276039463033012434),(1154,360331405865246737),(1155,436892599530545169),(1156,563003285842821152),(1157,68727597850716),(1159,15503999187),(1161,1085463728873414798),(1162,9298212923638247186507),(1163,475424591429361582716973351048),(1165,98417969029258),(1166,1121528814205984976),(1167,355801964828868625),(1168,292764215570333721),(1170,116560246309013),(1172,133605831123122),(1173,8633913992245169733770),(1179,124806851911818),(1180,11878801440),(1181,127558852821167),(1182,129207784259722),(1183,101167352135857),(1184,1089950282312065105),(1186,96768768655499),(1187,127005405601962),(1188,7158129430352400441490),(1189,409845160357371918),(1194,837695371361902614),(1195,563016481593106523),(1196,8929066404873044705419),(1197,102265051127866),(1198,1135039612953878704),(1200,9297667978737956421706),(1201,1135039612953878721),(1204,132506655146185),(1205,1012658830855501810954313785354),(1206,873796744135131270),(1208,8966135548799832473746),(1209,66526963572761),(1210,62126769307665),(1213,1053895093322637355),(1214,15503999177),(1218,517946396499173414),(1220,132505111306416),(1222,1035927976296177703),(1226,972878685320454279),(1227,9664061455),(1228,307042076882487431396084695084),(1229,355810211233259542),(1230,463901001410535438),(1231,292759816382890001),(1232,508960090113040416),(1233,12886081569),(1234,131947905556510),(1237,436899193714614286),(1238,436892599530430478),(1239,7674638245172531814415),(1240,1135039063265132714),(1241,105557411618831),(1242,8929021365024385925136),(1243,4169446099150908809230),(1244,1135043461848514738),(1245,14295900304),(1247,12416573610),(1248,131951059804241),(1251,1116976276981891161),(1252,837755298839748666),(1253,1139543212648366256),(1254,481935193277063238),(1255,481935193277063182),(1256,109406709170190),(1257,100617260753031),(1258,136902151110816),(1259,101716638163086),(1260,1058470169796796554),(1263,131947905630289),(1264,96768768483463),(1265,6899875013318856024094),(1266,7158124910808176648326),(1267,96768768532615),(1268,1139543209359646895),(1269,7158165463547868733606),(1270,136905573728423),(1271,106114617417881),(1272,138544975421470),(1273,132506990354608),(1274,128655344214191),(1276,436899197003243549),(1278,1085484072456175761),(1280,119309361143974),(1282,1135044011470176432),(1285,128658095595687),(1287,517972787999858726),(1289,1035913683047768091),(1290,1053944579198673062),(1291,96768767614991),(1296,481935193411280922),(1297,1058448729051627695),(1299,8892389116999019921579),(1300,9298276039463032807607),(1302,1094477526137757873),(1303,544999334170386488),(1304,1012654900665982928595003260938),(1305,508960090381090833),(1306,106115221422225),(1307,12953542686),(1309,1053969871388590215),(1311,7158178974346951868550),(1313,127008760971415),(1314,133606165790750),(1315,1085481871217762396),(1318,517946396499173398),(1321,100617059246230),(1322,3357663238223441420305),(1323,1085473624813813895),(1325,85765866643483),(1327,58827831918639),(1328,837748701970825247),(1329,1139547611231748280),(1330,1035891143395270746),(1331,7181434955),(1333,139104932995265),(1334,96768767647783),(1336,8928908745346887942176),(1339,85768014356507),(1342,15637798927),(1344,97318524502158),(1346,62126769430560),(1349,138554573168781),(1350,106662896787594),(1351,136904701575361),(1352,52779712503823),(1354,4464621031976145264719),(1355,1085463728604979342),(1356,6862621191014107570190),(1357,138555110088899),(1359,601697498894834647785387901073),(1362,626471715551038917278556504230),(1364,1058442681200550027),(1365,10469466139),(1368,508963937799643153),(1369,436899746691678225),(1371,4464621008332886638617),(1372,105563317608481),(1375,436899197137412125),(1376,1067415241073893455),(1377,1085494517279621265),(1378,68727262158939),(1383,1139543212648169648),(1384,139104530112690),(1385,8965680623108684734495),(1387,3357663238224448061471),(1388,12885540897),(1390,1116998272918601760),(1392,828762948562706567),(1394,9150449851750393847840),(1395,29319808793407575671660558),(1396,1121524412534620214),(1397,3288653839),(1398,1035933474257379361),(1399,7084207325725359611937),(1400,1134986277444886544),(1404,132503433502890),(1405,9298280541963685781680),(1406,128105454166166),(1408,563003285641101329),(1409,100617059221646),(1410,9187451410349575798929),(1411,16617053857906804222961999335368351754),(1412,4243233078744281899050),(1414,16711876725),(1415,101716570980494),(1416,133605830877331),(1418,9150404794861318774800),(1419,132505111437488),(1420,1134960437780660256),(1421,9298023757609752330272),(1422,133603750527158),(1423,1139543212648317132),(1426,544988885588303903),(1427,134702188167317),(1428,8486367065094702366767),(1429,6862837346204035309590),(1431,102814874304590),(1432,128649035137054),(1433,8855000166913167458336),(1434,1116942189973659680),(1435,5313099192975042543646),(1436,4612122917624323768337),(1437,1121515062860456027),(1438,414381199000559647),(1439,8121000024),(1441,1499289),(1446,132506990739623),(1447,1116992767508348958),(1448,14462490561363849658374),(1449,9335137998011658223760),(1450,12415672352),(1451,136901547057305),(1452,16712081561),(1454,1085497265521819808),(1456,1053947873034772511),(1457,105559626563617),(1459,128655746220065),(1460,3357573164031870754841),(1463,3579024164908865626129),(1467,436899746691670033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b841acc2850a59 0x1bc23bbc611138e 0x102431087ad06b2 0x2ae4261858f0eee) (w 0xac001892a86b3 0x3941e78303004e 0x90412b83590032 0xbbc176807304da)) (q (w 0x24a411585c508de 0x13c1ca84f309fa 0x1ce06c802b87f2 0x24ac04681b90131) (w 0x2405e819b08c6 0x640d3807312e2 0x13cc1dc892908de 0x1ce015804f072a))) (q (q (w 0x89c3c380f1085d 0x1f4411586a31572 0x8ac35181950ac6 0x13cc27e85c51252) (w 0x1cc55c83f9072a 0xfe42e282c881b3 0xeca078c0731572 0x69c00787c50112)) (q (w 0xbb62a48726832b 0x199c39b8ad70db1 0xa1436b42ef8e4e 0x11c421643598c0e) (w 0x3c40ca80150d9e 0xac1fc85c505d2 0x36458880731572 0x184414287c081e3)))) (q (q (q (w 0x2ae41d582ef0812 0x19c0074195807e 0x540d387c5034a 0x2c44078858f032a) (w 0xfe4174807301b2 0x47a033c02b0b8a 0x205c2b140738c5e 0x8ac35189630262)) (q (w 0x13c27984fd0b8a 0x19c13683f90056 0x251a06cc3951252 0x36400c821703be) (w 0x19c13689710012 0x95c015804f072a 0x1cfa033c9290456 0x6434480d98a1a))) (q (q (w 0x1d1439e86b10ea6 0x13f42e2822b05d2 0xac027839509e6 0xfe449480670482) (w 0x191459287ca81e3 0x1d843b686bf01c2 0xa7456287270cce 0x1a2439840e18482)) (q (w 0x38439787370a1a 0x13cc27e85c505d2 0x19c015804f072a 0x38607883f91252) (w 0x65655c82ad02c9 0x158c26a81a912b9 0x38400c86a3032a 0xac033824101e2))))) (q (q (q (q (w 0x13cc11584fd009e 0xe541fc89290b8a 0x27a027c1dd0057 0x66c49d81b50ff2) (w 0x11ec5a6846280cf 0xbc42b1809f897e 0xac45382d505fa 0xbc2070c04f032a)) (q (w 0x3c601581c112fa 0x1ae20d3c27f0a59 0xf740d386ad1342 0x199425a8724834f) (w 0x1dca0e0c1a70d7a 0x1864307861b0652 0xac432141dd8c22 0x7740d387350816))) (q (q (w 0xbcc1e384f309fa 0xbc20d3c241114e 0x3c40d38969013e 0x38402781950056) (w 0xb6416a8076809f 0x3ac015804f05ca 0x13e1c982450482 0x13c033c0670031)) (q (w 0x24ec0da8946809f 0x1d0c13f825e80ef 0x19c30980d30726 0x8ac02786590d62) (w 0x684233404f8482 0x13ea027c04f0602 0x13e0278067921e 0x1b1a04fc2c50dbd)))) (q (q (q (w 0x38632a8717022e 0x11da078c1171441 0x228c13c83d30952 0x1abc398852b0a52) (w 0x228a0d0c0f10e6a 0x1cbc3ad8b3d053e 0x1b4a0d3c1a10e0a 0x119a13cc73115ae)) (q (w 0xe5c1e38247033e 0x9ba14fc067009e 0xb96098819f1486 0x7040a682cb1571) (w 0x1dc00a877103ba 0x10544d0407783be 0xa8436586c70da6 0x6fc04680a7029a))) (q (q (w 0x11cc3f583b30692 0x6ec0da805d0686 0x3fc03b8aa508f6 0x8ac23d81b50376) (w 0x118c2888b1d09fa 0xfa4178846705e6 0x119c1e081b9163a 0x24002802b08c6)) (q (w 0xb944b880bd0172 0xa7c2798067009e 0x12fc23d8b4c814f 0x1da05cc96905e2) (w 0x640ed82f3008a 0x6bc0d4819b08c2 0x144405380b90262 0x13cc27e822b0056)))))) (q (q (q (q (q (w 0xb944b88009163a 0x116033804f053e 0xa7c022839311fd 0x152432240458056) (w 0x42c3508716809f 0x10ec02781471006 0xf1c007802d00d2 0xaa427d83c9072e)) (q (w 0x8e415c83810b62 0x1e3c00c880f023e 0x14cc0dd89b10a62 0x275455c404f8396) (w 0x27540b74067829a 0x1ac2033c14d00ce 0x196438c873b0852 0x10ec35084ac80ef))) (q (q (w 0x242053c07700ce 0x265c05080631516 0x82c0f9406380d2 0x102413440b995e2) (w 0x22c40a481f30e16 0x2b0424d40b98172 0x2e401f40bd8646 0x1dc031843b014e)) (q (w 0x6ec0da804f00ce 0x544d88551037e 0xd7a027c0450032 0x186a031c36f017a) (w 0x1ae439886d316d2 0x2e65b486ca814f 0x2f639486b10c26 0x18e01f80a700c6)))) (q (q (q (w 0x198205ec0bd0cb1 0x2f4350816f814e 0x19a031c4ad00c6 0x1a4c03187af0432) (w 0x2c9c1a380c880c7 0x7ce53086588383 0x1b62105c17109bd 0x1b8214fc40914aa)) (q (w 0x1a84578829f12ea 0x1b4c3d586ea853f 0xa7c58c42e58e62 0x82c08189c105ca) (w 0x5340e0817102e6 0x18c54680ff0202 0x1a4c58e81cb0056 0x6ec1d9894500d2))) (q (q (w 0x14cc02781b5035e 0x13e0e584690a62 0x18e1a983490935 0x2840e5c8290179) (w 0x72a050c06900ce 0x18c05082190f5e 0x1f1c1e883e30aa2 0x275a050c6930a7a)) (q (w 0x6cc0ff41cb8362 0x1a40e580a1035a 0x2f41e888288143 0x6c44d1853d0f8e) (w 0x72e34982170432 0x29e4d2836f014d 0x19c25680bd0862 0x1a4c29e87c707a2))))) (q (q (q (q (w 0x82c14a82b68417 0x1a4c58e80a10396 0x10ac3d0839a8143 0xa5403389af095a) (w 0x154413981b70362 0x1a6403189b1037e 0x13ec15488c680c7 0x26c4031853d077a)) (q (w 0x28400a8019008a 0x28644484ac80c7 0x158a027c04f00c5 0x246c49e4063901e) (w 0x14740f583810d26 0x13e015804f1372 0x3c0cec19d0a39 0x72e1c085b10b52))) (q (q (w 0x72c105c26d056d 0x13e015804f1622 0x1a4c0e5c20b03d5 0x72a14fc04f09fa) (w 0x13d44d8891b0702 0x13e02784fd053e 0x2c442d4819d0901 0xf2448d84fa833b)) (q (w 0xf40d5808f005a 0xf8c01b82ff0a7a 0xac49e800705e2 0xde027869d0906) (w 0x1ff42e480e710d1 0x13ea047c7db0fae 0xb220e5c397048a 0xef403b803d032a)))) (q (q (q (w 0xdc17888ff05fe 0x6740e5808f000e 0xac49e81db037e 0x5400c869d008a) (w 0x14ec15b4037809e 0x2c03bc1eb0a3a 0xdc0ec802b009e 0x6761f188d0811f)) (q (w 0xdc0ec820b011d 0x9b402f82b6811f 0x12b202fc03700b2 0xd943d7899706be) (w 0xef41e3803d0cd2 0xbc42428019002a 0x13c34e802b0016 0x17c04784a30646))) (q (q (w 0x6c43dc408f806e 0x23fc1f1853d079e 0x121402f80eb011e 0xc005800905e2) (w 0x1140158019006e 0x1da001c04f0d3a 0xc02d802b163a 0xb2412b4037809e)) (q (w 0xa34045822b0f5e 0xd3c4f5800f0062 0x7fc02d88ab1622 0xc10d8037032e) (w 0x1eac36e405f809e 0x1b1437c86530dfa 0x65c0ff806900be 0x86c02d803704da))))))) (q (q (q (q (q (q (w 0x2812001c04f0006 0x6a446e40378762 0x17e0dc8afc809f 0x23fc1e4804f1032) (w 0x25541144037806e 0xf2400a88ff00ce 0x9bc14380cd01ca 0xc01b826d0b76)) (q (w 0x1e8417240778056 0x1e940f68716811f 0x2ae4114808f010a 0x8ac00a82570756) (w 0xa3c51489b9050e 0x23e1368273051a 0x21456c8a850e41 0x766172873e81d7))) (q (q (w 0x3ac0ec820903e9 0x9b400a83ab0452 0x21ec1e4842081d7 0xdc0c7819701d6) (w 0x1da075c02b0006 0x23fc132853d036a 0xac1e183c909f6 0x23c137407781d6)) (q (w 0xdc0758077009e 0x1cc201bc0030056 0x1de204872d0a2e 0x17243ea87ab0fb1) (w 0x1a404487d70fa6 0xc24222855c811f 0x3ae3ba845908ae 0x196438c85df0e79)))) (q (q (q (w 0x7b612d82c283b7 0x1600280090119 0x1cda0fac03f085d 0x73c309420b922a) (w 0x73c30742298d62 0x195c01f8316848b 0x40409b892484af 0xf240d881b301fe)) (q (w 0xac4dc88ff077a 0x6d40d887c684cb 0x4dc0e0426584ca 0xa64433899501fe) (w 0xa7e071802b07d6 0x1c6439e85a10a6d 0x82c2c942e58e52 0x1482174c7270ece))) (q (q (w 0xca439a873100ee 0x57c48442ef86be 0xbf632a87170bd2 0xbfe2af8b770be5) (w 0xba417e82ef0cbe 0x7c14f82e51382 0x251403481bf011a 0x11413281ff03f6)) (q (w 0x1c7a00fc0190006 0xd2a132c65f05fe 0x1bdc395872d05ee 0xd8405683090cea) (w 0x226448f8b011212 0xd7a056c15f00ea 0x10bc34d83290282 0x2b60568af10bd6))))) (q (q (q (q (w 0x1c0c05a816700d9 0x7d412b85db0652 0x191c32b865d007e 0x1b613280ad0ca2) (w 0x199c10589070bf5 0x86c11e80a2815b 0xd941b88af10bd6 0x28e13280ad00da)) (q (w 0x5241e98115160d 0x28140348725028e 0xdec1bb88bf03fe 0x17a40af821b05fa) (w 0x1c6c33986ad0e4e 0x28c32a86f30e2e 0x281415489b88147 0xc00f821b03f6))) (q (q (w 0x22c3f2401f8032 0x7a410c81ff03f6 0x5241f5859c815b 0x2bbc16c82d51536) (w 0x278c034808b001e 0x86432481ff128a 0x6400f80ad0032 0x1efc3ed401f8396)) (q (w 0x278c034808b10d2 0x50610c81ff128a 0xe3430d8a0511fd 0x1864194887f1112) (w 0x44a0b3c60f0c22 0x4ac05a836305ee 0x95c19481c91662 0x195c32f803f023e)))) (q (q (q (w 0x59c3df86510caa 0x267441582030302 0x2cc4095811c8227 0x47c12b808300fa) (w 0x19443238655007e 0x98412680b280fb 0x34c0a2808384c6 0x1fc379860f02b6)) (q (w 0x44c03e808500f2 0x188203ec19309c2 0x2ce393866701ce 0x1c7430b859b0969) (w 0x1f6059807d0cba 0x1ae447f82271409 0x56c43f80a1071a 0x1afc30280850652))) (q (q (w 0x1ab432586af0d6e 0xac0a0801500fa 0xdc00f81cb053a 0x1782050c0450006) (w 0x1ab435786bf1672 0x1b45b7862081cf 0x2bc41d087af01ce 0x28c4e0842f03ea)) (q (w 0x1ebc073807d002a 0xc022802b0142 0x1f600f829d006e 0x266c2f680ad0029) (w 0xab411c40a1923e 0x184c06980a102b2 0x1f432c87190d62 0x7e0e58037003e)))))) (q (q (q (q (q (w 0x640cc89e503f9 0xb2c0ac89a30c26 0x6a432c86fd029a 0xf943c7407d8356) (w 0xab437182c30fc2 0x10340df863700fa 0x6a40d5881905ca 0x1c643a2873d035e)) (q (w 0x1dfa03ec6590e52 0x231435086490f1e 0x10bc21689c107a2 0x6ac0d481af1032) (w 0x1572050c2ad101e 0xb0c03b80a384f6 0x26841b7832d08da 0x1c5c39686af0dc2))) (q (q (w 0x103c20885590e56 0x28a03bc4a70812 0x101416182f504fa 0x26841b78325139a) (w 0x1c543a886bf0de2 0x1dc39387590e6e 0x1a8446240778abe 0x2d4182407780ee)) (q (w 0x242443f83ff0616 0xca41928409117e 0x1d6c3b3874b0e62 0x206405080770e42) (w 0x1de27081af0352 0x2860d781a91031 0x1142051c1c30cc1 0x6ac03689e3146a)))) (q (q (q (w 0x195433389a50352 0x1b6050814d053a 0x1f1c20485210ddd 0x2b645b08b630de2) (w 0x6a40d582cb1572 0x1b40b0814d035e 0x1f403b80a10146 0xc02281cb003e)) (q (w 0x1f1c033401f806e 0x1b60d781a90356 0x7fc3478995011d 0x6401c829907d6) (w 0x275403389a30156 0x216c0b24067829a 0x6c43e387af1572 0x19e0368067036a))) (q (q (w 0x157a03bc6a1057d 0x61a03bc0770a1a 0x1b6435f876111be 0x199c38a86850ea2) (w 0x227a03bc0770e4e 0x1d9c39881170652 0x1b4c33087210eb6 0x1cf2033c06700ee)) (q (w 0x19e033874501b2 0x89c00a8997083d 0x19c50282030436 0x7c0f584fd0a3a) (w 0x1140158003006e 0xd7c00b85568007 0xc3421187e3139a 0xacc2bf852b0a5a))))) (q (q (q (q (w 0x46c328865b077e 0x101408b8a770232 0x7e194848b080e 0x256c1598b250d81) (w 0x7c32686a50dae 0x7e19487030802 0x7f40f8853f0009 0x208c36b40378436)) (q (w 0x5452f86070d4a 0x240ef80370032 0xe3427d89710456 0x4a00fcb1d003e) (w 0x2afc31982b315b2 0x8b411884fb071a 0x38436382a30456 0x1bcc38d86730d5a))) (q (q (w 0x2c1a009c01f0caa 0xacc5b08781116a 0x1014203832b0c7a 0x1c1459e8401157e) (w 0x7e08b867d0e92 0x2600481df006d 0x6400f838d12e2 0x1b443af88230c32)) (q (w 0x4c32f871f0d6e 0xc9c3f14013963a 0x7e45a83a30aee 0x10bc2188b2b0922) (w 0xd944fe84a5029a 0x6b426e84d90202 0x77c0208945035e 0xde10d89f5037e)))) (q (q (q (w 0x10bc218801f06bd 0x2241b2814d1656 0x1a426e81010082 0x7c40d68199001e) (w 0xf2401b81fb03fa 0x86c0048971077a 0x208c308801913ea 0x195c35786c90e6a)) (q (w 0x1bdc395872f0e2e 0x4e58e80130cea 0x244b8838d0801 0x71c1294009963a) (w 0xca40048015131a 0x1c6439e86cb022e 0xac00986590e52 0x11400181eb0a22))) (q (q (w 0x265c26587828013 0x17d44fe87af03b6 0x9b400a83ab0032 0x9ac066822b06ca) (w 0x13640d781b904de 0x132c103401389b6 0x265c1b281db058a 0x121401e84dd0f5e)) (q (w 0x13cc17883bd078e 0xeac00c854f027a 0x4c25f826d002a 0x4e001802b050e) (w 0x7e17889fd162d 0xc7a01bc0130011 0x89c07280150f5e 0x80c136804f0436)))))))) (q (q (q (q (q (q (q (w 0x52a004c009006e 0x6c0048511090e 0x4a004c0030056 0xef41e4814f009e) (w 0x2427e84f303d6 0x26001802b0036 0x14416082850c25 0x4e54282091572)) (q (w 0x1cfc3b289730c35 0x4e13683ab0026 0x193c36087810dc1 0x13c3d780cd058a) (w 0x5414382190406 0x2d0c004826d0026 0xde1de824a8027 0x4e0018013095e))) (q (q (w 0x148a01ec9b70da5 0x1df429540418792 0x2da430f40678a5a 0x19c35e86650e6a) (w 0x19e2be80bd02de 0x19c55c844d0cb1 0x144402284fd0836 0x4c004800303d6)) (q (w 0x1d0c3bc876e80ef 0x144377407d8e7e 0x28bc212833680a3 0x223a047c57d0a5a) (w 0x1b04194878d084a 0x15fc0b08b610dd6 0x2bb45b18051011e 0x25c2047c07d15b2)))) (q (q (q (w 0xe34050c5af0152 0x79c1a089990342 0xdbc45184d10892 0x69a051c4e10d42) (w 0x228c0f380a305a2 0x3aa056c36f09a2 0x22d41b0875715d6 0x13441a080ad0612)) (q (w 0x26841d1836f1146 0xc942ae40ad8d42 0xc3405ac7110e6a 0x199206cc4470a4e) (w 0x7e435240eb8afe 0x2b41d180d88227 0x1d9206cc6a11342 0x46635c86eb04fa))) (q (q (w 0xcc4075811301b2 0x1c2413381868237 0x1c8435c874b0cfe 0x61a08ec57d0cc2) (w 0x19ec35a812b822e 0x111c517872d0e02 0x2b4223830d016a 0x26841d1857d0ae6)) (q (w 0x28bc33240b58d42 0x28bc392413d8cba 0x4f405a81418e3a 0x23c08d8573023a) (w 0x150403b80ed00fa 0x7ac288804509fa 0x1de00480030026 0xc943d481690f01))))) (q (q (q (q (w 0x1cb4380867b0d6a 0x1cec5178742811f 0x45c212869a816b 0xf4c223872d011e) (w 0x14b42958a2f07b2 0xbd420380a08237 0x273434d838d073e 0x1d3c39a811701e2)) (q (w 0x2d41b7811b0eae 0x286270813d0282 0x1c8419b82b30f45 0x15f4050873f016b) (w 0x2d436940a18ae6 0x36425840b58e7e 0x64159833f029a 0x28405a854101da))) (q (q (w 0x3660f584fd0a22 0x149c10183cb0861 0xdbc13988a3099e 0x12c4056895a8237) (w 0x14a40a683dd0d42 0x2b610184c90596 0x10c432e81550c75 0x2b4268852708d6)) (q (w 0x15041b782b30236 0xc4c06040ad84e6 0x25c41e782b3164e 0xe341e8861309f6) (w 0x1b2c078878d04fe 0x1ca439d873d0d62 0x2d402080ad0cb2 0x13f428880a104e6)))) (q (q (q (w 0x36415984168143 0x2843a186d70e6a 0x7ac288804500ee 0x2600180090026) (w 0x18cc20581550739 0x19cc38c86c70566 0x195437987170e36 0x2600180770012)) (q (w 0x18cc0a6840b0739 0x50419882b3067e 0x1c943c684c10032 0x1c6438e86c70e42) (w 0x1bcc38b871b0ce6 0x24142f540138caa 0x6fc19184530cae 0x27042a7849d0936))) (q (q (w 0x1c2c0a240778c92 0xc3c1c784308143 0x47c0538a5b0142 0x13f4009807702ca) (w 0x114001800903d6 0x10540bb80fc80ef 0x55421885e307a2 0x2724315836f16ee)) (q (w 0x1dc32686c90da6 0x4c020802b0382 0x11400181eb09fa 0x19a03bc0030566) (w 0x9cc14982b302ca 0xc0f584fd00ee 0x3ac09e4067808a 0x28bc39a40778cc2)))))) (q (q (q (q (q (w 0x1d1c04740a18e5a 0x1582047ca2f116a 0x1bbc16380a7841e 0x1af434187110e9e) (w 0x1ea4040807b011e 0x268421783a30142 0x1dc009836f0afa 0xf4c1be8168811f)) (q (w 0x1ea43c0852d07b2 0x1cc4384876504ce 0x1b4c35c874b0cfe 0x23e03b8013011e) (w 0x11ac1ec83d30145 0x28636d86e71342 0x26841ec83d305c5 0x9f435a86a90d66))) (q (q (w 0x28608c81130142 0x20403d80a70589 0x1d3c39a86ef0f52 0x28435e86830e22) (w 0x150404781130232 0x13f403b80130912 0x9cc080408f83d6 0x1e3401c8a2f07a2)) (q (w 0x14457681610dd6 0x23c0a689a31572 0x24001806700ee 0x7ac27e80450082) (w 0x184c159845e8083 0x45c517807d04fe 0x1ac4365873f0e86 0x10432c87290e76)))) (q (q (q (w 0x13f402280030026 0x1a7458f401383d6 0x1a40668b028083 0x1ea43c0801500cf) (w 0x184c0ac807d8516 0x9b432c87290d96 0x2142668720811f 0x33458180150756)) (q (w 0x9b43d4878100d2 0x1c5c54a87308143 0xd6420a852e8147 0x28c05086d30d82) (w 0x1dec4d040a184da 0x2272051c71d0eaa 0x193c2ff80a7850a 0x2ae405180a10cc2))) (q (q (w 0x1ea2050c26d011e 0x2b5c00a878300ce 0x1c9436b87350dde 0x23c55c80a10cca) (w 0x10404884a51686 0x19b4581406784da 0x274c07483f109de 0x174199800f1686)) (q (w 0xb9c25e85550936 0x4c588806705d6 0x104022802b0036 0x1282009c0030012) (w 0x2400984af006e 0xef443340098006 0x4e0018511095e 0xde35386970c11))))) (q (q (q (q (w 0x6420d811f0586 0x16a427a822b00b6 0xabc15880ab0026 0xda02ec0030012) (w 0x37438140378f82 0x1f0437486e10dbe 0x19e20d811f089a 0x3fc07e803902f9)) (q (w 0x1740338019137e 0xabc15882a90192 0xc01584f50b52 0xe3400980090396) (w 0x2a044a4405d8792 0x14e155812500a6 0xb407d808b02f9 0x74c0078199006a))) (q (q (w 0x72c01581c100a6 0xf1c1e482d90012 0xac400c805d09de 0xc15780090006) (w 0x208c304402d8012 0xb0c22686a70dde 0x10aa033c0ab0836 0x19c08f40918f82)) (q (w 0x13f40048003055e 0x227437540678026 0x1b8c37386ef0c12 0x28e1ee89a08143) (w 0x19a056c27f1139 0x24001802d0562 0x17427785cd00ba 0xe1a016c0090792)))) (q (q (q (w 0x137425f89fd0622 0x6202ec2d509b2 0xabc154829b137e 0x13ec009800300cf) (w 0x2d6004802d10f6 0x8640d9817d016d 0x644a282b1055e 0xa42b5883c8183)) (q (w 0xac3da86710fb6 0x2443d80130396 0x13cc27e84fb0456 0x2dc044817c8053) (w 0x6b415882af03fa 0xa40e980c10352 0xc015801901c6 0xf3405a8009005a))) (q (q (w 0xde01b844c816f 0x106c11582b1023e 0x30627d8003055e 0xb443d80b70026) (w 0x21ec06040b78012 0x3060098009005a 0x70418980210605 0xf3c06080190562)) (q (w 0xb427980b5016e 0x2400180450056 0x6b404489168043 0x245a016c1fb03fa) (w 0xa205ac1b30432 0x2d40fd802d0332 0x70415783c10786 0x19c154802b0562))))))) (q (q (q (q (q (q (w 0xef427d887b09e6 0xc00480130042 0xb63e080a08053 0x106c226831d09ae) (w 0x19e1f88785023e 0x153c03380290031 0x11401582b1055e 0x21ec27980130006)) (q (w 0xe01083bd0012 0x2639481750e31 0x4e2188909138d 0x195432b88971489) (w 0x1ab407082448043 0x1c642c586ca8053 0x183c06989548057 0x150a022c6550d5a))) (q (q (w 0x1a92033c70b010a 0x195205ac7a9041a 0x8e408f40298052 0x3065928734816f) (w 0x1ca206cc1d90cc1 0x9ec46040e39532 0x1964325864f0bfe 0x1b8c263861281e3)) (q (w 0x12d400a40fb8d62 0x44c05a86108227 0x1a9205ac015010a 0x21405a86af0f52) (w 0xb0c3274113802a 0x47620d85a50237 0x195c32683af1489 0x199209ec655024b)))) (q (q (q (w 0xe0c4b986610b96 0xfc32785ff148a 0x169432b86590cce 0x24dc12182708283) (w 0xc16d819710b2 0x56610c89e0829f 0xfc20b3c8510605 0xa6c0b383cf1092)) (q (w 0x51c296805082cf 0x27a41e8810500ee 0x3e434780c304e6 0x59c01c8171018a) (w 0x8640ff806902b2 0x47203bc55509fa 0x33406f85a50292 0xad4276851500ee))) (q (q (w 0x125c03488d50aaa 0x6c0fd81ff03aa 0x3c1cb814f087a 0x2aa400182db02b2) (w 0x37c07c40778432 0x2f420d802c82cf 0x59c15a402d8b4a 0x4bc330402d805a)) (q (w 0x192c327865d0cca 0xb6c0ac800f005a 0x298c4e581ad031e 0x10f403b81af0356) (w 0x864554814f0006 0x19644d08660805b 0xf3c1e881470caa 0x1fa419a82eb0606))))) (q (q (q (q (w 0x2ac08280bb0a9e 0x1a4158862709ee 0xb441b81d50f6a 0x10f403b81af1396) (w 0xb6c0ac800f072e 0xb610c8aa90006 0xadc0ea81210c4d 0xb6c0ac800f0576)) (q (w 0xb410c8aa90006 0x1de0b8868e805b 0x136c26e849703e1 0x193c07582c68177) (w 0x3cc243887281d7 0x3ac097c51111aa 0x269433082110716 0x6c32c864f0bb6))) (q (q (w 0x3ae4d1800305b6 0xc16d801b025d 0x84458a82c2825f 0x4643e0414f858a) (w 0x226208cc14f0e7e 0x1b8436f85e5018e 0x1b02063c5410232 0x1b8436f85e514aa)) (q (w 0x268c09780c68233 0x1b8a063c02d01d6 0x25d439f40eb9636 0x25d42fd414f8bda) (w 0x268c0a789090ece 0x25d42f5414f805a 0x31c075814f0e62 0x16ea063c02d1346)))) (q (q (q (w 0x53e0cb8a230362 0x10c20b4c9a303e5 0x6d40e2416f8982 0xb6c147843f04d6) (w 0x29c39a4175832e 0x175a0c3c72d0c22 0x25d42fc85f1014e 0x6864d18003087a)) (q (w 0x10c20d3c1190c9d 0x48c4d181a10efe 0x53c0b48175034e 0xc09180c71686) (w 0x27ca063c02d1346 0x65c57c89eb092e 0x163a0a7c21b05b6 0xf3c21380e71026))) (q (q (w 0x6c218842f07a2 0x38c32c41699346 0x69c4f3802702d2 0x75424c808d00d2) (w 0x268c0fd894503fe 0xf3c066826281c7 0x5a20bac22b09e2 0x39c0ba84f70792)) (q (w 0x12ec1c3831915ca 0x1ee4075851d092a 0x6bc0cc89cb09b2 0x26ec4d180e3031e) (w 0x31c10d814f0176 0xb60168003087a 0x120c097823b005d 0xbe10d800305b6)))))) (q (q (q (q (q (w 0x2ec01783650059 0xb600180c70436 0x4e21880130f59 0x1ac2017c0190b4a) (w 0xbc063c7190272 0x642d280150716 0x31c20d8090805f 0x16945a981bf0236)) (q (w 0x27f42bc40918836 0xbc41c85150122 0xc21e82db0036 0xbe01680150032) (w 0x9ac15b84ed1071 0x2460d781b90b76 0x125c43883990241 0x272c26c82bb056e))) (q (q (w 0x246001801b0122 0x20e4009402f805e 0x28b449f808f09da 0x38e0d880190b4a) (w 0x80c07181f71651 0xc21e801b005e 0xbe01680150032 0x12ec26b879909f1)) (q (w 0x89c29e899707c6 0xc16d82030362 0xf3a071c0f30906 0x219c18884eb075a) (w 0x12ec4cb83e305e2 0x38c26e84d913fa 0x5400182db0716 0x120c01680190b4a)))) (q (q (q (w 0xbe017812f01e6 0x120c47884bb0339 0x3340a484c481c7 0x64113804f132e) (w 0xeac00c85a50122 0xd94071802d002a 0x24600182db005e 0x1c5c39384c1117d)) (q (w 0x169436780c71336 0x1dec2c183ce81c7 0x1c2c38988bf07a2 0x31c1ca80e3019a) (w 0x120c24286cf05e2 0x10f421a82db08d2 0xb400c85a5002a 0x24425d80030af2))) (q (q (w 0x38e017836510be 0x169436782c9018d 0x13740d8822706a2 0x217c25d809101c6) (w 0xb6c01783650af2 0xb400c80150006 0x824599873e805f 0x3ac16280eb04d2)) (q (w 0x10cc30d40918b4a 0x1962063c9a506de 0x12b404880c701f6 0x2a4432c40918b4a) (w 0x1ab4348860e818f 0x21404889b30b4a 0x169404880c70206 0x183c55b87248123))))) (q (q (q (q (w 0xe143b240e38e42 0x106c05087a10c36 0xc21e8091025e 0xb400c85a5002a) (w 0x22a43b24091805e 0x2b5c1ac40a18c36 0x1e8413985bf0482 0x2140508209030e)) (q (w 0x2861d585a501c6 0x1cfc3a18ab70c25 0x1694001843d0142 0x2441d5802f0032) (w 0x286097802d002a 0x19842ff80a70cc9 0x4bc05086590cba 0xbc00c8003087a))) (q (q (w 0xb400a80910756 0x219c4f68a008143 0xe94476826a814f 0xc14780a709da) (w 0x16944cd80e2814f 0x28411f80cd0756 0xb400a80190b4a 0x1e540178091014e)) (q (w 0xdbc00940eb8122 0x23c071808501b2 0x8fc05380eb0482 0xbc04883ab0142) (w 0xb400c80150b4a 0x9cc16183aa805b 0x21bc1378287002a 0xb42c8819f009e)))) (q (q (q (w 0xbe5a185a50006 0x2a1433082790e41 0x25142dd80150756 0x119423d81b50372) (w 0x169401783cd126e 0xb42c88b43033e 0x2b5c352402f8006 0x13e356864b0d5e)) (q (w 0xac0f4802f0225 0x71c249408f8b4a 0x10d404781248123 0x11401680030b22) (w 0x1822022c02f0b4a 0x193c35386e107fa 0xf0429e408f8b4a 0x1f02050c47f08f2))) (q (q (w 0x4ac30c40a784f6 0x185430886010c16 0x2e439440d98c0e 0x1ae2053c0d9014e) (w 0x1af435886050146 0x3c42d2808f014e 0x544fa80a10052 0xb42c885a5008a)) (q (w 0x1ea2022c02f0006 0xcc436382c70b1a 0x23e32a87170dbe 0x80c10c84030bc1) (w 0x28e034807503fe 0x1ea439480c10d5d 0x1b2401e86d0814f 0x23c05180a70d96))))))))) (q (q (q (q (q (q (q (q (w 0x15ec08c403d969e 0x193c37086c10f52 0x59c007403d807a 0x8642b68039128a) (w 0xf44d180ab011f 0x644fa819b0142 0xb42c882db008a 0x169201ec02f0006)) (q (w 0x66c4d180ab011e 0x23e34a864e808b 0x2b9417d89a10f45 0x14b439240a3811e) (w 0x13f41e880a30662 0x59c22e84f7079e 0x2a7c00781bd072e 0xf4017856d0072))) (q (q (w 0xb6c4a28a8d008a 0x16440cd81ff00d2 0xed2051c003005a 0x10c438c40a782fa) (w 0x1cfc55885ec8173 0x48c05c84310dc6 0x265409b80fe8173 0x11a405380b907a2)) (q (w 0x2340028a3b006a 0x25140ff8a8d0146 0xb42c880450336 0x5f201ac00305b6) (w 0xf0408080ff026e 0x6cc10c8465079a 0x16440cd8035036a 0x1b8a01ac003005a)))) (q (q (q (w 0x28e20d82c70026 0x106c2b182c701b9 0x80c05182b10012 0x1644022803d005e) (w 0xd400182db005a 0x26ac4e340098246 0x28e08f838f089a 0x28c158801305c9)) (q (w 0x23451d84690172 0x251c0ff81bf00d2 0xbc0918009128a 0x1644022819b007a) (w 0xd400182db005a 0x1a9c06986088013 0xb943e080a38292 0x29e20d82b10d9e))) (q (q (w 0x2e639e8a670925 0x29c08f86950f82 0x251c0ff81bf00d2 0x66c01e84350432) (w 0xb6c0168591008a 0xbc01a841b0006 0x1f0434a40098012 0x1dc01080b90156)) (q (w 0x1a41e085a7011a 0x25142328a3b037e 0x6dc14d89bf161e 0x2413981b10372) (w 0x16440cd802f086a 0xaea004c003005a 0x11e41e0847f0fda 0xc004802d0b22))))) (q (q (q (q (w 0x1bac1c187ca8043 0x8416186e10dd2 0xa642d28273053a 0x1644004803d0142) (w 0x6fc05c8003005a 0x10d400480a1137e 0x26001802d0b22 0x17fa010c0a30c9d)) (q (w 0x8201ac64b1242 0x16940c685a5150a 0xbc0048019002a 0x1b7c263860e8043) (w 0xbc01086550d5a 0xd2010c0090032 0x16941048509010a 0x1c8201ac0c71366))) (q (q (w 0x8401a8661010a 0xbc0048019002a 0x47c158895c8013 0x644cb8085044e) (w 0xb6c0048689002a 0x8601680030b22 0x257401f8227166d 0x169432c811f0562)) (q (w 0xb6c00486890032 0xd601680030b22 0xf0409682c901f5 0x6c40d4822708ca) (w 0xf62d2847b12ba 0x80c0d88a6306ad 0x6401e85a508f6 0xb6c0048689005e)))) (q (q (q (w 0x11601680030b22 0x166420d87c10899 0x11426e89bb00ba 0xbc00c803d08f6) (w 0x164416d80090d12 0xda022c003005a 0x3cc568841b0456 0x89c56187ef05e2)) (q (w 0xf4158808f008a 0x16940178021006a 0xb6c00486890032 0x8601680030b22) (w 0xd62d280b50239 0x10740a585071019 0x6c01a80f30752 0x1694010804f0056))) (q (q (w 0x2434480150032 0xc2c8802f05b6 0x21401e4021805a 0x6401780210282) (w 0xb6c0048689002a 0x8601680030b22 0xd944fe80f302dd 0x267c2f4822709ba)) (q (w 0x1ab436f860f01a6 0x169401086550e32 0x11ec3448019002a 0xb42c8802f0012) (w 0x10c2004c00305b6 0x1c6430784c102b6 0xacc0b240218caa 0x8613680210226)))))) (q (q (q (q (q (w 0x8439e8a670919 0xd94157813d094a 0x1a241d38019002a 0x10d42c8895d0c06) (w 0xc16d853b044a 0x6e444340218012 0x199c01f814d0596 0x89408f82b30d9e)) (q (w 0x2400182db0a76 0x1d1405986be805b 0x1dc40ad8628805f 0x152c27e84f70456) (w 0xe5400a802f0a8e 0x1ebc165801f137e 0x14ec0168225029a 0x1294004826d05b6))) (q (q (w 0x8425d8003092e 0x216c1b28988803f 0x89405e82c90026 0x7c5ae402f84da) (w 0x894156802f029a 0xc16d80090a76 0xbe4018228803f 0x10b41b284b30f59)) (q (w 0x2dc407802f0026 0x2429d826d003e 0x4e00182db005a 0x14540dc89fd049d) (w 0x15e441c89cb0566 0xc16d801b0026 0x4e0108009044a 0xf3c1e8843106f1)))) (q (q (q (w 0x2a340468069004e 0x272c3dd84eb0766 0x6c15784b91072 0x27bc324815105b6) (w 0x8400c80bb06ca 0x2411280130006 0x5d407386b0803f 0x63c3dc84bb0f12)) (q (w 0x7ec52b87e900a6 0x75402b800503e2 0x54400f82b906da 0x6432489ef0176) (w 0x894010843d0026 0x24136800305b6 0x244f7868b0027 0x28dc32483070032))) (q (q (w 0x2400c89ef0572 0x16445058534803f 0x116c50982a48043 0x1cea013c42f12b6) (w 0x21440c7802708b6 0x1e241e782f105e6 0x15541aa84eb0a2a 0x125c24c8a8d00ca)) (q (w 0xb6c00d81bf03ae 0xe244f78151086a 0x10f400986490246 0xa4c00f82af0042) (w 0x240018019042e 0xc841e48312804f 0xbc4064878909ee 0x1eec56884bd0a9e))))) (q (q (q (q (w 0x664002808d048e 0x7ec0fe81af035a 0x7c1578021004e 0xa4c10b89ef0712) (w 0xc16d80190c92 0x16009800904da 0x84c06580cd0185 0x125c2aa84ed0a2a)) (q (w 0xe5c0bd806903fa 0x49c5548159001e 0xacc0a68179023e 0x85c002801b0596) (w 0x2400182db055e 0x1a415980728037 0xabc00d81ab03fe 0x6e0048005042e))) (q (q (w 0x47c014808502f5 0x241368005016e 0x6c00480150566 0x2200dc009055e) (w 0x85c010401f855e 0xac05a80288043 0x47c0278027802a 0x8400a82b3016e)) (q (w 0x9b4001801b003e 0x9a00dc0050012 0xdcc2ed401f84da 0x198436786671162) (w 0x7c32a84b1148a 0x9b40028013009e 0xc01080150b22 0x199a00fc01b0012)))) (q (q (q (w 0x196452286610706 0x56c0ee40278cae 0x1b2c4bd80b88053 0x119417980270052) (w 0x2dc42d81ab0372 0x8400a801f0f5e 0x240028013086a 0x7e00d80030b22)) (q (w 0x10d4394844f0e31 0x152441287368043 0x5403682ad101e 0xf0405084fd08ca) (w 0x11fc54782950a72 0x2400d801f0b22 0xab403140278006 0x4c0108027032a))) (q (q (w 0x6c0018009000a 0x222c333401f803e 0x195432b8a450cc2 0x4c21a8591003e) (w 0x199200fc0030036 0x1ebc45888f907ba 0x47c2ff838b007e 0x195432c89a50cc2)) (q (w 0x6c00480050026 0x65456986068043 0x9e010800502b6 0x158c45f83d11675) (w 0x140098409004e 0x85c3c781fe804f 0x52400a83d100d2 0x9b438580671342))))))) (q (q (q (q (q (q (w 0xa614a861102b6 0x184401480ad0e69 0x1c5c357872d0e62 0x1f2c322402984da) (w 0x34c0ad8b69116e 0xa401386bf0c42 0x9b40028013057a 0x7c21e801b0012)) (q (w 0x17b2013c0210006 0x1002014c157123e 0x45c11888810b5e 0x1b2c1ef83d705ee) (w 0xab447d887906d2 0x22c43a187710ef2 0x34c1f386370052 0x1cec39f86130e8a))) (q (q (w 0x19dc39487190d62 0x10f401080270e72 0x4c002801b003e 0xc21a800904da) (w 0x1e4438b400389c2 0x53419f89a2800b 0x1240f085708013 0x1992009c2a30542)) (q (w 0x79200dc5ff050a 0x86c197401f8616 0x2600487ae8043 0x9e03480850219) (w 0x1b82014c225074d 0x52015c61104f6 0x5244cd80690766 0x17cc29b85ea805b)))) (q (q (q (w 0x7600e8454805f 0x75416d82d70945 0xce419e848c806b 0xdc40b58430806f) (w 0x1cf42e38960807b 0xd94426403f8e7e 0x61444b867c808b 0x2acc31b40498302)) (q (w 0x29f42cb894b0bb2 0x5340b9880f146e 0x13e2a088c91032 0x13e02782ad02f1) (w 0x203c1d9809b148d 0x2064467804f055a 0x42c399404f8a82 0x1ef435d40538c82))) (q (q (w 0x64331861d04da 0x18740ad874080af 0x15e00c80570cc6 0x15c33180850e45) (w 0xdac02640578d3e 0x9442168431080a 0x814162405d864a 0x18e02b86ed0d3e)) (q (w 0x1a042b382811181 0x18c386874d00ba 0x18740b687230e66 0x15e3a080570dda) (w 0x4440a280b10801 0x15e00c805680c7 0x13a032c2c50dd9 0x247c331404f843e))))) (q (q (q (q (w 0x15c40285f70e46 0x80c10f806480cf 0x6bc50a406580ae 0x1ce1b7872280db) (w 0xdbc217840b0e65 0x1b5203bc74102a6 0xac43b5408d854a 0x1a6c3208409011f)) (q (w 0x1d74391873307da 0x15c0df808d03aa 0x23c320408d8e82 0x1d8c1b780771212) (w 0x9c2fb8913136a 0x1ccc0a3889900d2 0x2343a080570e46 0x23e16289b480ef))) (q (q (w 0x1ea444c80270406 0x23402b87230e66 0x232203bc0770daa 0x57c30e86ed136a) (w 0x15c0a6815b02c2 0xf443ff813e811b 0x33407c8099012e 0x1d040468077020a)) (q (w 0x2242e980c502e2 0x1a40a480570116 0x1d04046805703fa 0x1d0404681a2812f) (w 0x1b5408b87328133 0x1d0404680770137 0x284158851a8143 0x63c130827d0ed2)))) (q (q (q (w 0x1bb404c805703fe 0x1aea050c1711192 0x15c04c80a110b2 0xdbc252881c8133) (w 0x1d744e7853706ca 0x1ccc3d486d503aa 0x6fc04c81430e46 0x23403b8057012e)) (q (w 0x23416140978e82 0x5c446486ed0e82 0x14c2fb809704e6 0x25e3a0808d00ee) (w 0x1bc0ff818f0105 0x1c340a480690086 0xfdc5bb404380ae 0x50c3918733135a))) (q (q (w 0x1d0404680770086 0x3c06680668087 0xa344058a5315c2 0x1c3c14e80430d76) (w 0x1d0404b808d00ae 0x1d0404680770136 0x9cc16386ec8087 0x42033c53d052e)) (q (w 0x11f44da872300ea 0x1342b480670ed2 0xc6c2688469061a 0x3b402b874d0e1a) (w 0x10c41d183d10406 0x463a0808d085e 0x23400880650ec5 0x1d02008c7410086)))))) (q (q (q (q (q (w 0x1cc3b140659282 0x10c02b80650442 0x1c8a008c0110e82 0x1bb413686bb16de) (w 0x23416287410c3a 0x23c10180110e82 0x1d0404680570406 0x19620487328087)) (q (w 0xc2c1ea833d0a15 0x10b453885490a96 0x1d0430e870d085e 0x1963a0808d00ca) (w 0x1872033c1090da9 0x1a4435d406f9152 0x23402b870f087e 0x10c008861d0e82))) (q (q (w 0x10c03787688087 0x15e0088741011a 0x1bb415782b300cd 0x1d04046807700ae) (w 0x8b413b825e80af 0x15c3b586d500ca 0x15e008861d01a6 0x1dc02b82ad00a5)) (q (w 0x9b435d8741011a 0x10c454876880a7 0x4430e80530dda 0x463318741011a) (w 0x7c2021c34504a1 0x13fc286405389a6 0x261453682a080af 0x101420387e280cb)))) (q (q (q (w 0xe001801080cf 0x1bc437480570dd5 0x59445887ae80af 0x1ce10e83ee80df) (w 0x4e11982750025 0x1de32980850de9 0x110a041c8a50cc9 0x1384220408d89c2)) (q (w 0x25e2708958811f 0x4204cc4e10a35 0x1384012401192e2 0x26e2708580804b) (w 0x922050c4e101ed 0x6fc2a640a389c2 0x2b629b86ac814f 0x2c629b8a65091d))) (q (q (w 0x192a056c0ad0d6d 0x2ce30286b102b6 0x1a9a05ac14d067d 0x2cc00c80b500e2) (w 0x2c57786fc80e3 0x55431840b3800e 0x2c00686530fae 0x8cc0324007800e)) (q (w 0x251c0ea808c8017 0x402032c1b10262 0x9cc09440b98066 0x195c0ad86108177) (w 0x30612d82c6817b 0xb4416984ff09c9 0xabc38a40c38006 0x29ac4b140c38186))))) (q (q (q (q (w 0x30e24480c30e22 0xb4c16780910029 0xd8c37940918d86 0x124c0df81fd00d2) (w 0x87c16982cf059a 0xd8a048c0c30122 0xb3424981bf012a 0x1c4204ac2d3059e)) (q (w 0x24c252882f123a 0xd8c1ae855906ca 0x1b6c24482cf059a 0x80c11085e70122) (w 0x161c3284091812a 0x24400a82cf059a 0x289c49d40918de6 0x154a049c47b128e))) (q (q (w 0x744361409583aa 0x2443828003012a 0x161c34640918dee 0xb3c16686f30122) (w 0xb44169883e8123 0xb3c1668586812b 0x24604886508187 0x1b0a063c15d058d)) (q (w 0xc047809500b6 0x64c22d40958122 0xb4c16680950d1a 0xd8a04ac0910e02) (w 0xb3c166845b142e 0x11424640c985a6 0xb3c166845506ba 0x1c14048870105a6)))) (q (q (q (w 0x1bca022c6f3012a 0x25632880918186 0xb3437987730df5 0x1160228709059e) (w 0xc16882d309d1 0x1d411085e68187 0x19440b081490192 0x1c0437986fb0db6)) (q (w 0x32602286a904da 0x1bcc06487730e11 0x32637d82cf059a 0x334061822b0f4d) (w 0x1aa416982cd0192 0x1a32061c701008a 0x24632880c30122 0x30e163858d0291))) (q (q (w 0x1a43848a970bcd 0xd741b1877306e2 0x69437d82cf059a 0x25434680450d52) (w 0x51a022c6f30122 0x28c2048c07b022a 0x25aa04ac045019e 0x2540a281490222)) (q (w 0x18242d2805d0122 0x193c371866f0dca 0x73c32c40c9808a 0x84406340cb8c26) (w 0x36647081fe818f 0x223205dc0bb0585 0x5dc03940dd844e 0x2442bb806680e7)))))))) (q (q (q (q (q (w 0x114218842d06d6 0x276402c809681c7 0x19c18489cc80b3 0x8a073c0450846) (w 0xa3c46880eb835e 0x3ce10e86ea81e3 0x3de19484b7112d 0x16b4048806b06fd)) (q (w 0x101403385950aee 0x1142b240fb808a 0x40e02287e281ff 0x15d2026c0450099) (w 0x1142ab4109808a 0x44e022855a821b 0x73208cc04511c9 0x1142bb411b808a))) (q (q (w 0x43e022810e823b 0x157208fc04504a1 0x1140434121808a 0x7e022801e810f) (w 0x202ec04500b9 0x1140334001808a 0x10e022804280cf 0x47a022c26d0755)) (q (w 0x4963c5842f080e 0x17ec31086490de1 0x199c0af815b02c2 0x78c08d41278e8a) (w 0x46e1948897091a 0x40406280330ba9 0x22fa019c17101fa 0x1ec1bf40fd823e)))) (q (q (q (w 0x42408685ab00d6 0x1ae202840700ce 0x1b02079c22101e5 0xb5445341018b3e) (w 0x52084c00f0b4e 0x1f6c00a882b00ee 0x3c08485d1037e 0x17408a809480ef)) (q (w 0x21a43e9899b1142 0x16dc3eb80190166 0x9b42e480150b72 0x1de00780770ffa) (w 0x15bc37e805d01b5 0xa9c11b811301fe 0x1f6408b87810a9a 0x6fc584870703aa))) (q (q (w 0x1dc00785b90b6e 0x1f4c08485d10ffa 0x1ff4040807b0006 0x183206dc00f0ca6) (w 0x1c059815b13de 0x3c03b85c90fae 0x10dc001400781b6 0x174419481bf0926)) (q (w 0xd437f87fd0212 0xd63e98077001e 0x9b43ea87ab0ca5 0x1f4c01a87d9000e) (w 0xb642d38011001e 0x1aaa008c00f006a 0x45c577854d04da 0x1f6400885c90f52))))) (q (q (q (w 0x1f4c00381bf006a 0x1e00786fd001e 0x3601889d3001a 0xdc44d282270bb5) (w 0x3e32c8655085e 0x102c31182c50b69 0x195c101800f0812 0xf44218400f8cb2)) (q (w 0x3ac12540118cb2 0xa3c4d280110a7a 0xb0a008c659069a 0x465a180110036) (w 0x10bc20585b50c45 0xc62a0801b934a 0x20c31189ef0031 0x196421784310816))) (q (w 0x10dc014865c806b 0x129432f813b091a 0xd41b2849f159e 0xc32c86550cae) (w 0x193c0188029869a 0x3c32c8657058a 0x63 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,114),(2,138544975421518),(3,94018043199622),(4,11745230881),(5,6494042107106430484535),(6,6752310067930112245898),(7,11878531102),(8,1139511315401015326),(9,2332739577933814432211241909231662),(10,1425454),(12,1425561),(13,72540124406307226380402718),(14,257522661701004387570382635080),(15,16617216149372794208770996051929964570),(16,1085474175173714095),(17,1121499123901980838),(18,1135043453391888462),(19,792726998207422479),(20,9335137974921912909854),(21,864774697379110967),(22,1049382146034360342),(23,8633724804221341351952),(24,139091442401310),(25,4868313150589752855071399657685104),(27,58830449418317),(29,100617059385494),(30,436897547668365329),(31,76171182126845782951460938),(32,139104396075234),(33,16617317561419300461217300369379508230),(34,12281446447),(36,128648968003619),(38,1837523629186318408),(39,72846414577305448010981467),(40,136352327729185),(41,1085497817961980074),(43,76171182126824892633342016),(44,8670987630975827435635),(45,129207784399023),(46,123314123386406114666217497),(47,15637864598),(49,409868250168680467),(50,1040434330676355187),(51,14315123814493904920648),(53,1248977860183259209626200691690060969461014534),(54,1053970418393022639),(55,1121502420288675873),(56,12214255649),(57,1121502421832638609),(62,6751940726573662208031),(65,1116976276981882910),(67,193132550029904561722414415878),(70,15705333875),(71,15436898419),(72,409870998947749899),(73,1085496718316142767),(74,15089589791725851959306),(75,6899902034917157068915),(76,1135044007644422259),(77,1058448728514502771),(78,7084342435913606955041),(79,105558351151136),(80,1121512318041210995),(81,6899902032168378056819),(82,62870636662092568835793031),(83,770178762158825498),(85,12886179873),(86,8633895941007986835498),(87,32437338038291),(88,8486020247244350545962),(90,106114617384993),(91,10470228001),(92,65288783381669163635449991),(93,6751801097391215730714),(94,83569394008097),(95,116010826260627),(96,2398324453952643661847),(97,52896629219937262216929302),(99,508942495779119121),(100,864774697446400064),(101,684599923609698330),(108,9187523502579975053454),(110,1121528813870252177),(112,12482887707),(113,16617317566374689056132723329823137815),(115,960673812940915499691307376719),(120,136903694704823),(121,797233351043711040),(122,100611824025647),(123,901257829432717505184223846476),(124,55616380669045303061651592),(125,83817485358049357375552202970340226836431033640083471),(126,1010196854678518975418039795737),(127,1841990940500246534),(128,864793389546553377),(129,1747451636638908488),(134,1751918947952836614),(135,14351832620417824284678),(137,1769933346462318598),(140,14942272545964605792262),(141,2170460491344405912926764312641542),(142,14351814606019314769930),(143,15052993577442018426905),(144,36271464338120168576712728),(145,16107307089),(146,8275470735617547402425337439838233),(147,16912449569),(152,15503999161),(153,4612231017211466883163),(154,7158178969948368552070),(172,11745239175),(177,1139547611097399374),(179,6789108968389117878408),(200,2332724720236450689190755142156294),(232,517963988886544415),(246,292764214966353943),(248,128104917229738),(265,837755294745616406),(279,112434676557185976996888658),(286,136905372598448),(293,1139547609419432119),(307,1080966172666748955),(310,1581239),(324,83569393803297),(366,8523269560994420498464),(374,138546250481742),(380,1468216364308684806),(394,128108541304966),(402,436899196936232992),(408,1116998272918601785),(415,106114617442457),(422,139104932995102),(446,436899196801646618),(467,132506654998704),(473,15637799054),(475,136905574195408),(477,11677728792),(482,16711999671),(499,409857804741091353),(524,74960485014379899432206352),(540,194620672491619),(543,1121502972125511855),(570,891353100192596835057327996998),(574,36574175408367542557081632),(591,1062946275592904734),(597,563016481593196636),(602,2914833287466285522969),(642,563013182588420181),(647,123616834470152191827386402),(649,436884901674221593),(652,72539681625894416395173932),(678,517946396431958042),(681,132506654728362),(700,139104396075216),(708,16175169617),(715,702611574883614734),(722,12886147105),(730,86319984803870),(739,1053968764360220768),(746,1080944184179867760),(804,12953264273),(835,136904701575321),(901,819738701105192983),(960,409860003831472150),(969,6899901992032109551670),(974,828762948495417479),(975,9187041551993199403040),(977,1080949679992873053),(980,409860003831472142),(983,10201727009),(985,869295894964707473),(991,436879402505281550),(992,53330676482079),(995,136904768422041),(1003,80273610948704),(1006,136905573728409),(1011,1058448728581857446),(1018,842269348726947979),(1025,85768349671451),(1026,842269899086766219),(1033,66524816007200),(1037,1135039612953501872),(1046,15905824860),(1048,1139543212648317098),(1050,96218408665131),(1051,1058448728581857422),(1057,63225878470682),(1065,1058448728716075162),(1068,100617059180686),(1069,106115221397649),(1086,563016481593032760),(1094,1121528813870252208),(1096,72845455022300008735309849),(1100,355801964828901393),(1104,355810211233259546),(1105,508966138500882511),(1108,66524815818777),(1114,544988886527975456),(1119,563003285842886688),(1124,106114684551321),(1141,35737684934681),(1145,122105197422654854925770786),(1156,563003285842821152),(1157,68727597850716),(1167,355801964828868625),(1180,11878801440),(1186,96768768655499),(1189,409845160357371918),(1195,563016481593106523),(1206,873796744135131270),(1229,355810211233259542),(1232,508960090113040416),(1233,12886081569),(1234,131947905556510),(1256,109406709170190),(1263,131947905630289),(1268,1139543209359646895),(1269,7158165463547868733606),(1271,106114617417881),(1272,138544975421470),(1276,436899197003243549),(1287,517972787999858726),(1297,1058448729051627695),(1303,544999334170386488),(1305,508960090381090833),(1311,7158178974346951868550),(1318,517946396499173398),(1350,106662896787594),(1365,10469466139),(1378,68727262158939),(1383,1139543212648169648),(1387,3357663238224448061471),(1390,1116998272918601760),(1395,29319808793407575671660558),(1396,1121524412534620214),(1397,3288653839),(1399,7084207325725359611937),(1400,1134986277444886544),(1405,9298280541963685781680),(1409,100617059221646),(1410,9187451410349575798929),(1412,4243233078744281899050),(1414,16711876725),(1431,102814874304590),(1434,1116942189973659680),(1439,8121000024),(1441,1499289),(1447,1116992767508348958),(1448,14462490561363849658374),(1450,12415672352),(1451,136901547057305),(1452,16712081561),(1457,105559626563617),(1459,128655746220065),(1460,3357573164031870754841),(1463,3579024164908865626129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x195c32780290035 0x1b200dc5410cb2 0x2d3c009853d0912 0x193413980110c96) (w 0xf4431182b10586 0x82400a89a113f2 0x195c0018661134a 0x6c32d86590caa)) (q (w 0x6a009c00f0062 0x6a014c34d169e 0x3c00980290022 0x2424416849e8023) (w 0x199c32c89f10cae 0x16a007c00f0022 0x18ca008c093011e 0x1c5c002840b0562))) (q (q (w 0x7c16240138e32 0x42c216842f0f82 0xabc15886df0c66 0x19cc38d8717001e) (w 0x2bea00dc0130e32 0x140c00e401f8436 0x137425284690a8a 0xc2c01b893909b6)) (q (w 0x10dc484842d06ca 0x1c6c001801f0e3a 0x1b7c009871f0e32 0x1c5c00d8727009e) (w 0x744858724803b 0xc009801b0e4e 0x13f41db80248027 0x1c9c4848365158a)))) (q (q (q (w 0x20c42a9808e8037 0x4c00d801d83aa 0x4e38c87170006 0x2c0c0fe80a70d59) (w 0x1e0403480cd0436 0x1c5c00780030f52 0x4e00980e10d8e 0x51403487f501c1)) (q (w 0x334074896d0292 0x3c0cb826f04d6 0x1ea4363401b8dea 0x1a4045800d147e) (w 0x1bd40ff81fb128a 0x1c8406385e90e2e 0x9cc1638203001e 0x9b436f80130036))) (q (q (w 0xab436f400d832e 0x18cc00fc27b0037 0x9606983e704c2 0x1c5c0128b570c1d) (w 0x340d5818f0d5a 0x3844214025801e 0x11c04340298d8e 0x102c018ca3307fe)) (q (w 0x51c56e82ad0c66 0x9439081e90ce6 0x4c00187190052 0x3c06a80d70e2e) (w 0x15a01ac00d0d5a 0x18cc15882ad1026 0xde082810b10a6 0x1c9401b80350289))))) (q (q (q (q (w 0x343568029004a 0xc00787170026 0x102c0858030804b 0xc633986330b2e) (w 0xc41568b570661 0x35c06a80d30c1e 0x94115826304ba 0xc0c781ab0052)) (q (w 0x7a438c8717001e 0x3435680130e42 0x283c343871c804b 0x139c21a80590e3e) (w 0x1f741f5846909fa 0x9cc12c83310f8e 0xab436f81ed0586 0xc06b80d50062))) (q (q (w 0x7a438c8717001e 0x3435680130e42 0x80c156809e8027 0x1a408581ff0c66) (w 0x3c0098149028a 0x6a009c0250e2e 0x7fc101801b8a26 0x1efc1f380690c66)) (q (w 0x1c5c00780130c1e 0x9400686ad0e32 0x153403488348027 0x4c36380e10f52) (w 0xc00686ad004a 0x3d2006c717001e 0x3845b486ad0176 0x1c6438b800f0d8e)))) (q (q (q (w 0x3400c860f002a 0xa3c0cf80228027 0xdf402140238026 0x1fc03c842d028a) (w 0x18cc2cb840b0216 0x2cba012c6730e36 0x5141be809501fa 0x12014c6730e36)) (q (w 0x138c17640058562 0x1c8423a83fb02c6 0x47c17c83750672 0x1421683d107b6) (w 0x3fc2e085a3024a 0x1e401481110232 0x147c339871b00fe 0x4941b2823c800b))) (q (q (w 0x82408a80ff0e42 0x51c06880cf0406 0x940028149058a 0x3c00180230e3a) (w 0x183c339871b0e2e 0x5407a80130032 0x1c92002c719001a 0x1c6407a80051152)) (q (w 0x3400c860f002a 0x9840f7801a800b 0x34c0128149003e 0x183c00980050d5a) (w 0x1c6400680150032 0x172002c00f0e2e 0x19ac359800d81fe 0x266c25a80d1019e)))))) (q (q (q (q (q (w 0x44407f40138122 0x2540a481450102 0x24433586b300ba 0x17bc2ee800c8037) (w 0x7c10e87b2803f 0x51404080c90222 0x34c5b787bf04f6 0x24400980150036)) (q (w 0x17aa011c27301da 0x1abc48f802b10b6 0x9cc07680230e16 0xabc04c81fe8047) (w 0x1a42f58735043a 0x84c13f802b002a 0x1abc4cd8149123e 0x9613980ed0e16))) (q (q (w 0x18e431281110019 0x1efc1f381450102 0x94048801b01a6 0x874064400d8046) (w 0x8d40ff80c3003e 0x97c0348081031e 0x34c5b787bf04c2 0x244009801b002a)) (q (w 0x874370401381da 0x17ac0c781ff0186 0x247c130801500d2 0x1c2c357899b0292) (w 0x36076800d0026 0x1a448f88590bd5 0x344cd80150292 0x4e001800f000a)))) (q (q (q (w 0xd9c1af833b085d 0x1b8407782c28037 0x8f439a401f84da 0xd942f58891044e) (w 0x2684218803d0e62 0x3413686e1003e 0x3c0098003000a 0x204088810c8027)) (q (w 0x24404a8149028a 0x1a0c58684e6803f 0x40c00f8183030a 0xf741e8832500ba) (w 0x2011c3db07aa 0x2440a487810102 0x2b5c44c8214804b 0x41638585022e))) (q (q (w 0x9406880ef021a 0x228c27384e50722 0x11240c4818b0cf2 0x8c2258447088a) (w 0x1152000c09104aa 0xfd43a3814706b6 0x17bc272874f01ba 0x111c2228b3f0e96)) (q (w 0x19fa011c3650896 0x7c02486850af2 0xdac011805d0206 0x10c401e840506ca) (w 0x445f842d1342 0x9b400983250192 0x140078003001a 0x2040c8400181da))))) (q (q (q (q (w 0x4e085894b001b 0x1822006c00d028d 0xd8a00fc26d0f3e 0x170c086808105ee) (w 0xca421b80f700c6 0x180430d80410c32 0x8e31086110122 0x26841e880f10495)) (q (w 0xc9400f86210046 0x7e04786110c2e 0xc541e780bf0141 0xa443ce87c707d6) (w 0xf1400f801901ca 0x4002800f0006 0x268445f8022803f 0x9630b808f0c22))) (q (q (w 0x12ac48484a50b11 0xc9430d80230812 0x185c04786110c3e 0x14041418a2e8053) (w 0xa41b7847d0a1e 0x185c01283d3009a 0x22d419286010c2a 0x27a2014c61f0c22)) (q (w 0x2424310802100ca 0x183401482dd0c36 0x7c308826d0c12 0x4001800f000a) (w 0x8841d340219686 0x841b283710bae 0xc01482dd0c36 0x9b43048005001e)))) (q (q (q (w 0x400f8b430c1a 0xd9402f84dc803f 0x824066861b15ce 0xb144cd88a10406) (w 0x182400f8015010a 0x3c1368b430c22 0x141200fc001000a 0x129401181210846)) (q (w 0x136c0478617004a 0x18441928615111a 0xdbc30d836b06ca 0x182440989390c3e) (w 0x42c30385fd055a 0x863088605022e 0x5140a380fb0019 0xdbc1b58021001b))) (q (q (w 0x181419286010c2a 0xecc06c40218c22 0x40c45a861f0432 0x47400a80690bae) (w 0x51445081471132 0x24419286010c2a 0x19a011c3d10746 0xd7c00b8309021a)) (q (w 0x5e08883f706ba 0x8421784310046 0x184430a86010122 0x24400b40218c0a) (w 0x63c13e8260802f 0x86415981ff0dc2 0x104420987370c6a 0xe8c2d9810307c2))))))) (q (q (q (q (q (q (w 0x5c454680b88047 0x18d404b813504e6 0x41c36480a304be 0x43408780a9046a) (w 0x2040a185eb0046 0x64034807500f6 0x14000801f0042 0x4141e88003001e)) (q (w 0x12c07f40238df2 0xd7c06b80d5009a 0xe8c01181490036 0x142178431002e) (w 0xecc3e3401b801e 0x9603482990047 0x22d4184873506c2 0x8400c80170036))) (q (q (w 0x3c0028001003e 0x6e218842f0006 0x62012c0250031 0x8459a8b550046) (w 0x3c0028001003e 0x192437040238006 0x400f80210046 0x17ac001800f000a)) (q (w 0x51c03480051132 0xabc2f24023801e 0x3cc2a68af10bc6 0x80426880c1037e) (w 0x11640c78aeb03fe 0xd741f9822f0872 0x39c45a8309061a 0x173c011890900ce)))) (q (q (q (w 0x1ec07f810d0b7a 0x226406b80d500d2 0x6400d8145028e 0x14000801f0042) (w 0x10bc1d18003001e 0x44c5a8401b8862 0x2043c986a5015e 0x24400b8145028e)) (q (w 0x400f801b0d5e 0x10bc218800f000a 0x13f43ee8682802f 0x97427382730a4a) (w 0x60c0bf81850cd6 0x743a4401b8006 0x14643a8848d0d9a 0x228c48483f30466))) (q (q (w 0x1acc39584e509ce 0xb840c4818b05be 0x112c22384450892 0x10c41d1801b002e) (w 0x7c0108019085e 0xc00780050002 0x1ae457484dc802f 0x2b40df80528037)) (q (w 0x1af409986bf159e 0x129426e86af0036 0x8400c822109b6 0x1784001800f0002) (w 0xdbc35c836506e2 0x6e00f8005002e 0x1baa00ec21b074d 0x1d9409186491026))))) (q (q (q (q (w 0x190c409862c8047 0x19240ac800701f2 0x86c26e81bb0372 0x442f1400786ca) (w 0x252c3d48007005e 0x1a402a80cd037e 0x13741d9802d03e2 0x8c1b883650436)) (q (w 0x1e1b784a50032 0x4a008c3d30859 0x19fc3a5863f0f46 0x38c1e981028027) (w 0x1c0104023823a 0x1400b8001003e 0x1e001801b001e 0x132011c0910045))) (q (q (w 0x44407f806b0022 0x8c0a481450102 0xdbc3b2874b0cfe 0x46048836706d6) (w 0x80c110821f0831 0x64003801109b6 0x3c000801f0042 0x1400b837106ca)) (q (w 0x2d64003c0030036 0x14000801f0042 0x2c12008c003001e 0x20142ea80df018a) (w 0x640b880a507d6 0xdac1b7800c8047 0x9cc019400d86ce 0x52410180cd058e)))) (q (q (q (w 0x99c04b80250046 0x1cc375800d020a 0x48c3a5867f0026 0x6400383eb0022) (w 0x3c000801f0042 0x5c1b5836f06ca 0x1e001801b000a 0x1640df80b10e5d)) (q (w 0x36252808f00a6 0x137400683650039 0xdc42f5822109b6 0x9a006c9df06ca) (w 0x460a3854d037e 0x1b844098b590e69 0x1b240088aab13de 0x277c2f58221001a))) (q (q (w 0x5c1b8801b000e 0x400f80210032 0x6002800f0006 0xb142f6821d0dc5) (w 0x1ea4101801900ea 0x1e08b80110196 0x1ca4003807d0d61 0x4001800f000a)) (q (w 0x3a003c0010d96 0x23ac479400d828e 0x184c0a480d10232 0x1ce433b81e90032) (w 0x1ca4007826d0dc6 0x10fc00a40118002 0x3400086fd0022 0x4c4584873a801b)))))) (q (q (q (q (q (w 0x27ac046873d037e 0x1bf40cb8a230076 0x6445486128023 0x1d0c0a480cd0022) (w 0x140078003001a 0x9b437180070e52 0xb14371400d8002 0x34000826d0023)) (q (w 0xca42e38492801b 0x7540ff873d034a 0x2140138015037e 0x3c001800d00d2) (w 0x1c0008729000a 0x124c0cd85c6801b 0x20dc0df873d0652 0x1ca4034802703fe))) (q (q (w 0x119c19489d08027 0x66c3f3808d0e7a 0x1cf42e3811a802f 0x35400b808f00b2) (w 0x54009814901ae 0x1ca43588091053a 0x7a425a83ba8037 0xc00686b10036)) (q (w 0x1c0008005001e 0x1ac41628044801b 0x5400c8613096a 0x80c0008005001e) (w 0x8642f64015801a 0x34002800f1132 0x42002c001002a 0x3c0028803055a)))) (q (q (q (w 0x40068203000e 0x1b2c1398a4c8003 0x34c11182ad0596 0x184c3d7826d00e2) (w 0x19640a685a5016e 0x1e0a688c8800b 0xc39481d10cb1 0x5c40d803e801b)) (q (w 0x1f5c19480df01f2 0xe40ac801316ce 0x1b2c40282b10136 0x1c05589a3001a) (w 0x1400c87190cb2 0x1e00180010e52 0x1ac40018b430009 0x22003c001000e))) (q (q (w 0x1400c80070432 0x2bba002c0010006 0x1e00c89a302b2 0x18404480390139) (w 0x268c10c80ab1346 0x53419f80190002 0x62004c0190002 0x86400c400d816a)) (q (w 0x3e000800d1346 0x24003803902cd 0x1400689a30156 0x2d0c03840078002) (w 0x6415881010016 0xc002800d0156 0x1c139800f0002 0x244ab81268013))))) (q (q (w 0x14001800d16c6 0xa6402840098002 0x400680070012 0x187c0ad8664800f) (w 0xab40e886068013 0x9b403880bd016e 0x40ad85a50006 0x16d2005c007000a)) (q (w 0x17fc041827f10fa 0x9b403880090016 0x169405b806f0512 0xc0008005000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h31 h55 h59 h61 h64 h84 h94 h95 h107 h111 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1968181 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3920⟩,⟨Z318,Z1406,Z2690,Z4011⟩,⟨Z616,(R u107 Z1792 107),Z2969,Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,Z3524,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1218,(R (R Z2379 u109 109) u112 112),Z3939⟩,⟨Z402,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z2751 u125 125),Z4032⟩,⟨Z650,Z1850,Z3085,(R Z4110 u103 103)⟩,⟨(R u84 Z953 84),(R u34 Z2125 34),Z3649,(R u84 Z953 84)⟩⟩,⟨⟨Z194,Z1274,(R (R Z2538 u81 81) u114 114),Z3958⟩,⟨(R u65 Z452 65),(R (R (R (R Z1628 u30 30) u31 31) u64 64) u160 160),(R (R Z2802 u86 86) u114 114),Z4050⟩,⟨Z726,(R u34 Z1922 34),Z3177,(R Z4138 u112 112)⟩,⟨Z1025,(R u111 (R u107 Z2201 107) 111),Z3799,Z1025⟩⟩,⟨⟨Z275,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2641 u119 119) u123 123),(R Z3977 u79 79)⟩,⟨Z546,(R u34 Z1724 34),Z2912,(R Z4069 u109 109)⟩,⟨Z787,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3323,Z4161⟩,⟨(R u18 Z1077 18),(R Z2247 u43 43),Z3901,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,Z2332,Z3925⟩,⟨Z329,Z1426,Z2700,Z4018⟩,⟨Z621,(R u34 Z1801 34),Z2978,Z4095⟩,⟨(R u18 Z896 18),(R (R Z2061 u103 103) u112 112),Z3550,(R u18 Z896 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1228,Z2453,Z3944⟩,⟨Z406,(R u94 Z1478 94),Z2756,Z4036⟩,⟨(R (R Z668 u79 79) u109 109),Z1866,(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2145 98),Z3670,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),(R Z3963 u79 79)⟩,⟨(R (R Z510 u66 66) u90 90),(R u94 Z1646 94),Z2872,(R Z4055 u109 109)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z1938 98),(R (R (R (R Z3200 u30 30) u61 61) u64 64) u190 190),Z4143⟩,⟨Z1039,(R u111 (R u107 Z2209 107) 111),Z3823,Z1039⟩⟩,⟨⟨Z300,Z1381,Z2647,Z3981⟩,⟨(R u107 Z558 107),(R u98 Z1732 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4074⟩,⟨Z793,Z2014,Z3359,Z4165⟩,⟨Z1129,(R u107 Z2258 107),(R Z3906 u103 103),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1202,Z2343,(R Z3930 u109 109)⟩,⟨(R (R Z351 u79 79) u103 103),Z1430,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4022 u103 103)⟩,⟨Z631,(R u98 Z1826 98),Z2992,Z4099⟩,⟨Z934,Z2083,Z3613,Z934⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1247,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3948⟩,⟨(R u1 Z421 1),(R u94 Z1536 94),Z2768,(R Z4041 u112 112)⟩,⟨(R u94 Z703 94),Z1877,Z3111,(R Z4129 u109 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2154 98),Z3703,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1302 18),Z2598,(R Z3967 u79 79)⟩,⟨Z517,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4060⟩,⟨Z779,(R u98 Z1949 98),(R u94 Z3222 94),Z4151⟩,⟨Z1048,Z2223,Z3854,Z1048⟩⟩,⟨⟨Z307,(R (R Z1393 u95 95) u123 123),Z2664,Z3990⟩,⟨(R Z590 u140 140),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2958,Z4078⟩,⟨Z814,Z2020,Z3445,Z814⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2275 u112 112),Z3912,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1214 84),Z2375,Z3935⟩,⟨Z384,(R u84 Z1440 84),Z2745,Z4028⟩,⟨Z637,(R u98 Z1836 98),(R (R Z3015 u90 90) u114 114),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u84 Z949 84),(R Z2115 u109 109),Z3637,(R u84 Z949 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1256,Z2511,Z3953⟩,⟨(R u65 Z440 65),(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2781,Z4046⟩,⟨(R u94 Z713 94),(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u98 Z2163 98),Z3765,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1344,(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z3972 u79 79) u112 112)⟩,⟨(R Z534 u43 43),(R u98 (R u65 Z1694 65) 98),(R (R Z2907 u119 119) u128 128),Z4064⟩,⟨Z783,Z1962,Z3318,Z4157⟩,⟨Z1069,Z2240,Z3896,Z1069⟩⟩,⟨⟨Z314,Z1398,Z2679,Z4001⟩,⟨Z612,(R Z1768 u43 43),(R Z2963 u125 125),(R Z4084 u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),Z2028,Z3496,(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1176 u95 95),Z2294,Z3916,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2329,Z3922⟩,⟨Z319,Z1407,(R u84 Z2691 84),Z4013⟩,⟨Z617,(R Z1795 u103 103),Z2971,Z4092⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,Z3525,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z1225 84),Z2446,(R Z3940 u79 79)⟩,⟨Z403,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R Z2752 u119 119) u125 125),Z4033⟩,⟨Z652,Z1852,Z3086,(R Z4111 u103 103)⟩,⟨Z960,(R u34 Z2128 34),Z3651,Z960⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R (R Z2539 u81 81) u114 114),Z3959⟩,⟨Z455,(R (R (R (R Z1629 u30 30) u31 31) u64 64) u160 160),(R (R Z2804 u86 86) u114 114),Z4051⟩,⟨Z735,(R u98 Z1932 98),Z3194,(R Z4139 u112 112)⟩,⟨Z1032,(R u111 (R u107 Z2203 107) 111),Z3810,Z1032⟩⟩,⟨⟨Z288,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),(R Z3978 u79 79)⟩,⟨(R u107 Z547 107),(R u34 (R Z1729 u2 2) 34),Z2920,(R Z4070 u112 112)⟩,⟨Z789,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3325,Z4162⟩,⟨(R u18 Z1083 18),(R u107 Z2252 107),Z3902,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,Z2333,Z3926⟩,⟨Z332,Z1427,Z2710,Z4019⟩,⟨Z622,(R u34 Z1810 34),Z2989,Z4096⟩,⟨(R u18 Z898 18),(R (R Z2062 u103 103) u112 112),Z3551,(R u18 Z898 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3945⟩,⟨(R u1 Z408 1),(R (R Z1499 u95 95) u125 125),Z2757,Z4037⟩,⟨Z671,Z1867,(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4125 u109 109)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2148 98),Z3690,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2561 18) 34),(R Z3964 u79 79)⟩,⟨(R (R Z511 u66 66) u90 90),(R (R Z1657 u95 95) u128 128),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4056 u112 112)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1942 98),(R (R (R (R Z3201 u30 30) u61 61) u64 64) u190 190),Z4145⟩,⟨Z1043,(R u107 Z2211 107),Z3847,Z1043⟩⟩,⟨⟨Z302,(R (R Z1389 u95 95) u123 123),Z2652,Z3983⟩,⟨(R Z559 u79 79),(R u98 Z1735 98),Z2946,Z4075⟩,⟨Z795,Z2016,Z3385,Z4166⟩,⟨Z1130,(R u107 Z2259 107),(R Z3908 u109 109),Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1203 u20 20),Z2344,(R Z3931 u112 112)⟩,⟨Z362,(R u84 Z1437 84),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4024 u109 109)⟩,⟨Z632,(R u98 Z1827 98),Z2994,Z4100⟩,⟨Z935,(R Z2088 u43 43),Z3632,Z935⟩⟩,⟨⟨Z172,Z1248,(R (R Z2461 u64 64) u176 176),(R Z3949 u103 103)⟩,⟨(R u1 Z423 1),(R u94 Z1542 94),Z2776,Z4042⟩,⟨(R u94 Z705 94),Z1888,Z3112,(R Z4130 u109 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z2157 98),Z3725,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),Z2604,(R Z3968 u79 79)⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),Z2898,Z4061⟩,⟨Z780,(R u98 Z1950 98),(R u94 Z3223 94),Z4153⟩,⟨Z1063,Z2235,Z3866,Z1063⟩⟩,⟨⟨Z308,Z1394,(R Z2670 u20 20),(R Z3993 u103 103)⟩,⟨Z594,Z1746,(R (R Z2959 u123 123) u125 125),(R Z4079 u103 103)⟩,⟨Z815,Z2021,Z3488,Z815⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2281,Z3913,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 Z1215 84),(R (R Z2376 u109 109) u112 112),Z3936⟩,⟨Z388,(R Z1443 u90 90),(R (R Z2747 u119 119) u125 125),Z4029⟩,⟨Z638,(R u98 Z1837 98),(R (R Z3016 u90 90) u114 114),(R Z4106 u103 103)⟩,⟨(R u84 Z950 84),Z2117,Z3639,(R u84 Z950 84)⟩⟩,⟨⟨Z185,Z1259,Z2513,Z3955⟩,⟨(R u65 Z443 65),(R u94 (R (R Z1552 u86 86) u90 90) 94),Z2782,Z4047⟩,⟨(R u94 Z716 94),(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),(R Z4135 u112 112)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2166,Z3773,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1349,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3973 u79 79)⟩,⟨(R Z536 u43 43),(R u98 (R u65 Z1695 65) 98),(R (R Z2909 u119 119) u128 128),Z4065⟩,⟨Z784,Z1965,Z3319,Z4158⟩,⟨(R (R Z1070 u81 81) u86 86),Z2241,(R Z3897 u79 79),(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z315,Z1400,(R u84 Z2680 84),Z4005⟩,⟨Z613,(R Z1770 u43 43),(R (R Z2964 u123 123) u125 125),(R Z4085 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),Z2029,Z3500,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3917,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1184,Z2330,Z3923⟩,⟨Z320,Z1413,(R u84 Z2692 84),Z4015⟩,⟨Z618,Z1799,Z2972,Z4093⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2058 u103 103) u112 112),Z3545,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1226 84),Z2448,Z3941⟩,⟨Z404,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z2753,Z4034⟩,⟨(R (R Z666 u79 79) u109 109),Z1854,Z3087,(R Z4112 u103 103)⟩,⟨Z961,(R u34 Z2131 34),Z3661,Z961⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨Z486,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z2805 u86 86) u114 114),Z4052⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1936 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4140 u112 112)⟩,⟨Z1037,(R u107 Z2205 107),Z3813,Z1037⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1370,(R (R Z2645 u119 119) u123 123),(R Z3979 u79 79)⟩,⟨(R u107 Z548 107),(R u98 Z1730 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4071⟩,⟨Z790,Z2011,Z3327,Z4163⟩,⟨(R u18 Z1088 18),(R u107 Z2253 107),Z3903,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,Z2339,Z3927⟩,⟨(R (R Z348 u79 79) u103 103),(R u84 Z1428 84),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4020⟩,⟨Z628,(R u34 Z1813 34),Z2990,Z4097⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2064,Z3559,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨Z139,Z1236,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3946⟩,⟨(R u1 Z417 1),(R u94 Z1529 94),Z2761,(R Z4038 u103 103)⟩,⟨(R (R Z694 u30 30) u142 142),Z1868,(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4127 u109 109)⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2151 98),Z3691,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),Z2594,(R Z3965 u79 79)⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4057⟩,⟨Z777,(R u98 Z1943 98),Z3220,Z4147⟩,⟨Z1044,(R u111 (R u107 Z2214 107) 111),Z3848,Z1044⟩⟩,⟨⟨Z304,(R (R Z1390 u95 95) u123 123),Z2653,Z3985⟩,⟨Z565,(R u98 Z1736 98),Z2947,Z4076⟩,⟨Z796,Z2017,Z3422,Z4167⟩,⟨Z1132,Z2265,(R Z3909 u112 112),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1205 u20 20),Z2345,Z3932⟩,⟨(R Z378 u136 136),(R u84 Z1438 84),Z2732,(R Z4025 u112 112)⟩,⟨Z633,(R u98 Z1828 98),Z2997,Z4101⟩,⟨(R Z938 u20 20),(R u107 Z2093 107),Z3633,(R Z938 u20 20)⟩⟩,⟨⟨(R u84 Z175 84),Z1251,Z2488,(R Z3951 u109 109)⟩,⟨(R u1 Z424 1),(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2778,Z4044⟩,⟨(R u94 Z707 94),(R (R Z1900 u103 103) u109 109),Z3113,(R Z4131 u109 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z2158 98),Z3726,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3969 u79 79) u103 103)⟩,⟨Z524,(R u98 (R u65 Z1689 65) 98),Z2901,Z4062⟩,⟨Z781,Z1955,(R (R Z3224 u125 125) u128 128),Z4154⟩,⟨Z1064,Z2236,Z3868,Z1064⟩⟩,⟨⟨Z309,Z1395,(R Z2673 u20 20),(R Z3997 u109 109)⟩,⟨Z597,Z1752,(R (R Z2960 u123 123) u125 125),(R Z4080 u103 103)⟩,⟨Z817,Z2025,Z3491,Z817⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2283,Z3914,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1216,(R (R Z2377 u109 109) u112 112),Z3937⟩,⟨Z400,Z1447,(R (R Z2748 u119 119) u125 125),Z4030⟩,⟨Z639,(R u98 Z1839 98),(R (R Z3017 u90 90) u114 114),(R Z4108 u103 103)⟩,⟨(R u84 Z951 84),(R u34 Z2119 34),Z3641,(R u84 Z951 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1260,Z2525,Z3956⟩,⟨(R u65 Z446 65),Z1606,Z2787,Z4048⟩,⟨(R u94 Z717 94),(R u34 Z1917 34),(R (R Z3122 u123 123) u128 128),(R Z4136 u112 112)⟩,⟨(R u84 Z1021 84),(R u111 (R u107 Z2197 107) 111),Z3774,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2623,(R Z3975 u79 79)⟩,⟨Z541,(R u34 Z1719 34),(R (R Z2910 u119 119) u128 128),Z4066⟩,⟨Z785,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3320,Z4159⟩,⟨(R (R Z1072 u81 81) u86 86),Z2242,Z3898,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z316,Z1401,Z2681,Z4007⟩,⟨Z614,(R u107 Z1780 107),Z2965,(R Z4086 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),Z2031,Z3517,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3918,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1190,Z2331,Z3924⟩,⟨Z323,(R u84 Z1425 84),(R u84 Z2693 84),Z4017⟩,⟨Z619,(R u34 Z1800 34),Z2977,Z4094⟩,⟨(R u18 Z894 18),(R (R Z2059 u103 103) u112 112),Z3546,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1227 84),Z2450,Z3943⟩,⟨Z405,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2755,Z4035⟩,⟨(R (R Z667 u79 79) u109 109),Z1855,Z3091,(R Z4113 u103 103)⟩,⟨Z962,(R u34 Z2132 34),Z3668,Z962⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1282 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),(R Z3961 u79 79)⟩,⟨Z498,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2859,(R Z4053 u103 103)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z1937 98),(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190),Z4141⟩,⟨Z1038,(R u111 (R u107 Z2207 107) 111),Z3816,Z1038⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1375,(R (R Z2646 u119 119) u123 123),(R Z3980 u79 79)⟩,⟨(R u107 Z554 107),(R u98 Z1731 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4073⟩,⟨Z792,Z2013,Z3328,Z4164⟩,⟨(R u18 Z1089 18),(R u107 Z2257 107),Z3904,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1197,Z2341,(R Z3928 u103 103)⟩,⟨(R (R Z350 u79 79) u103 103),(R u84 Z1429 84),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4021⟩,⟨Z630,(R u34 Z1814 34),Z2991,Z4098⟩,⟨Z917,Z2070,Z3560,Z917⟩⟩,⟨⟨Z141,Z1242,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3947⟩,⟨(R u1 Z420 1),(R u94 Z1530 94),Z2767,(R Z4040 u109 109)⟩,⟨(R (R Z695 u30 30) u142 142),Z1875,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4128 u109 109)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2152 98),Z3697,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2597,(R Z3966 u79 79)⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4059⟩,⟨Z778,(R u98 Z1948 98),(R u94 Z3221 94),Z4149⟩,⟨Z1046,(R (R u107 Z2220 107) u123 123),Z3849,Z1046⟩⟩,⟨⟨Z305,(R (R Z1392 u95 95) u123 123),Z2655,Z3987⟩,⟨Z575,(R u98 Z1739 98),Z2948,Z4077⟩,⟨Z797,Z2019,Z3424,Z797⟩,⟨Z1135,Z2269,Z3910,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 Z1213 84),Z2374,Z3934⟩,⟨Z380,Z1439,Z2733,Z4026⟩,⟨Z634,(R u98 Z1829 98),Z3003,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u84 Z948 84),(R u107 Z2106 107),Z3635,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z177 84),Z1254,Z2499,(R Z3952 u112 112)⟩,⟨(R u65 Z434 65),(R u94 (R (R Z1548 u86 86) u90 90) 94),Z2779,Z4045⟩,⟨(R u94 Z709 94),Z1905,(R (R Z3118 u123 123) u128 128),(R Z4132 u109 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u98 Z2160 98),Z3756,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1343,(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z3971 u79 79) u109 109)⟩,⟨Z529,(R u98 (R u65 Z1692 65) 98),(R (R Z2906 u119 119) u128 128),Z4063⟩,⟨Z782,Z1959,Z3317,Z4156⟩,⟨Z1065,Z2239,Z3895,Z1065⟩⟩,⟨⟨Z310,Z1397,Z2678,(R Z3999 u112 112)⟩,⟨Z600,Z1765,(R (R Z2961 u123 123) u125 125),(R Z4083 u109 109)⟩,⟨Z820,Z2026,Z3495,Z820⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2285,Z3915,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1217,(R (R Z2378 u109 109) u112 112),Z3938⟩,⟨Z401,Z1464,(R (R Z2750 u119 119) u125 125),Z4031⟩,⟨Z643,(R u98 Z1840 98),Z3071,(R Z4109 u103 103)⟩,⟨(R u84 Z952 84),(R u34 Z2122 34),Z3644,(R u84 Z952 84)⟩⟩,⟨⟨(R Z189 u66 66),Z1273,(R (R Z2537 u81 81) u114 114),Z3957⟩,⟨(R u65 Z447 65),Z1623,Z2793,Z4049⟩,⟨Z719,(R u34 Z1918 34),(R Z3123 u128 128),(R Z4137 u112 112)⟩,⟨Z1023,(R u107 Z2200 107),Z3794,Z1023⟩⟩,⟨⟨Z244,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2636,(R Z3976 u79 79)⟩,⟨(R u107 Z542 107),(R u34 Z1721 34),(R Z2911 u128 128),(R Z4067 u103 103)⟩,⟨Z786,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3321,Z4160⟩,⟨(R (R Z1074 u81 81) u86 86),Z2243,Z3900,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z317,Z1404,(R u84 Z2682 84),Z4009⟩,⟨Z615,(R u107 Z1781 107),Z2966,Z4089⟩,⟨(R u18 (R u1 Z833 1) 18),Z2034,Z3521,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3919 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
