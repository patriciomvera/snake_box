import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2501163 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 128653061865496) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 25841409253391) (lf 936862535504150670) (lf 62129722695761)) (node (node (lf 3422773267) (lf 102266795671606) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (lf 4094124085) (lf 120960977617050) (lf 3522881)) (node (lf 127005338443943) (lf 117661570236615) (lf 1941733) (lf 3178861))) (node (node (node (lf 1663117) (lf 126454307012636) (lf 1663117) (lf 1663117)) (lf 3288719401) (lf 62128917192721) (lf 7852548179)) (node (node (lf 30238650327059) (lf 119859250413626) (lf 30238650327059) (lf 30238650327059)) (lf 101717107859607) (lf 972895731106496662) (lf 3490073)) (node (node (lf 86441664369572064459407374) (lf 131956831289446) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1135011022429847708) (lf 121510733455517) (lf 3342667)) (node (lf 12416524455) (lf 15638143177) (lf 66528037642343) (lf 3309941))) (node (node (node (lf 25840603766799) (lf 15435874334) (lf 25840603766799) (lf 25840603766799)) (lf 1080961229026328744) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 16107044931) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825541145) (lf 103971162662587912732344344) (lf 3211559)) (node (lf 6509830169) (lf 1441185969646010400) (lf 6510338079) (lf 3211609)) (node (lf 10994736874783114616866) (lf 15772278987) (lf 8855486620552901755048) (lf 83572547584016))) (node (node (node (lf 82209907429036952849072136) (lf 16643981347) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12215287987) (lf 1744981) (lf 139104664395965)) (node (node (lf 32437673631771) (lf 15369683030) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 9150593986187843240088) (lf 3359031)) (node (lf 1482925) (lf 125358554317000) (lf 15101305049) (lf 3514795)) (node (lf 4094042157) (lf 15906513101) (lf 129207784521898) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 10469228572) (lf 4764852231) (lf 4764852231)) (lf 11142112669538808283150) (lf 1712209) (lf 1657386792527921232)) (node (node (lf 46732801122323) (lf 119858981978166) (lf 46732801122323) (lf 46732801122323)) (lf 9002857885867424759956) (lf 48934106488855) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 16913268832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094074909) (lf 53332555817045) (lf 3227973)) (node (lf 126455515512999) (lf 5436416071) (lf 56631493189671) (lf 3375473))) (node (node (node (lf 1400987) (lf 16912711708) (lf 1400987) (lf 1400987)) (lf 62125695688721) (lf 114912858316945) (lf 203417436569650)) (node (node (lf 47830836371463) (lf 126456320278586) (lf 47830836371463) (lf 47830836371463)) (lf 828762948696850582) (lf 53332287348821) (lf 3408159)) (node (node (lf 53328528793629) (lf 136355146301546) (lf 53328528793629) (lf 53328528793629)) (lf 516143) (lf 139103322218709) (lf 3539279)) (node (lf 11879653513) (lf 58829174317131) (lf 66527500754985) (lf 3424633))) (node (node (node (lf 43432789794823) (lf 2064414) (lf 43432789794823) (lf 43432789794823)) (lf 1466419) (lf 5839167571) (lf 66527500640313)) (node (node (lf 119307817394327) (lf 119860592590926) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 119311441764505) (lf 3244331)) (node (lf 123705863905425) (lf 581699) (lf 6376054863) (lf 3440987)) (node (lf 129204361732267) (lf 6241755211) (lf 59930565173323) (lf 100065222246416))) (node (node (node (lf 114910844559497) (lf 11677491246) (lf 114910844559497) (lf 114910844559497)) (lf 4094074931) (lf 6241853525) (lf 2072825)) (node (node (lf 50029859659795) (lf 136353804124246) (lf 50029859659795) (lf 50029859659795)) (lf 11584834534455803985946) (lf 51133398278219) (lf 3522871)) (node (lf 1368103) (lf 56630687899719) (lf 1859683) (lf 3342691)) (node (lf 11879686315) (lf 8707854109071898132620) (lf 62129722466349) (lf 10200834072)))) (node (node (node (node (lf 92919001391241) (lf 102265050841116) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688294) (lf 62127843434569) (lf 16175177937)) (node (node (lf 116560313385109) (lf 126456051843126) (lf 116560313385109) (lf 116560313385109)) (lf 31339772698647) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 15705350250) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 53332555702301) (lf 3162439)) (node (lf 3288670247) (lf 7047094345) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 10537279629) (lf 12482723870) (lf 10537279629) (lf 10537279629)) (lf 7583703081) (lf 132506252353743) (lf 8121131093)) (node (node (lf 118209782161559) (lf 16912957498) (lf 118209782161559) (lf 118209782161559)) (lf 3825655861) (lf 53332287348761) (lf 3522847)) (node (node (lf 53328528793617) (lf 16913465464) (lf 53328528793617) (lf 53328528793617)) (lf 4228309039) (lf 139103053717661) (lf 3277139)) (node (lf 15637749897) (lf 12175328519691929477186) (lf 108807751456828358694338600) (lf 3416479))) (node (node (node (lf 9961593105863934074886) (lf 13825064995) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3959857203) (lf 50033618214931) (lf 1693419987324829752)) (node (node (lf 6789122479188201341064) (lf 126457662455886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 119311441666201) (lf 3440943)) (node (lf 352291) (lf 630857) (lf 53332555800657) (lf 3244381)) (node (lf 129205167055019) (lf 5436448781) (lf 1630362445917470762) (lf 117657408552976))) (node (node (node (lf 7674638247921714299016) (lf 123156980039726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852204085) (lf 14564368595) (lf 2040033)) (node (node (lf 14698127515) (lf 15369715802) (lf 14698127515) (lf 14698127515)) (lf 103916399583387) (lf 12765570287955625001034) (lf 3391803)) (node (lf 30239724199943) (lf 56630687883271) (lf 15705342179) (lf 3457383)) (node (lf 15906250925) (lf 43435743043599) (lf 132507057873101) (lf 10201096216)))) (node (node (node (node (lf 109962438312073) (lf 119857237147676) (lf 109962438312073) (lf 109962438312073)) (lf 96218677297294) (lf 62128917192781) (lf 16175145137)) (node (node (lf 17044108140551) (lf 16912924726) (lf 17044108140551) (lf 17044108140551)) (lf 11437260579666835849238) (lf 119311441649815) (lf 3293455)) (node (node (lf 17044242358287) (lf 16644874360) (lf 17044242358287) (lf 17044242358287)) (lf 139100905971869) (lf 123709890977997) (lf 3162443)) (node (lf 7046832169) (lf 15638012103) (lf 127558852821158) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 14630469662) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 132505178579089) (lf 1135043461982748884)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 53332287332377) (lf 3260709)) (node (lf 2214830097) (lf 4094107681) (lf 9298167940976408625308) (lf 3408215)) (node (lf 58827026571307) (lf 129207314784459) (lf 132506789404841) (lf 3441023))) (node (node (node (lf 13892968591) (lf 1876003) (lf 13892968591) (lf 13892968591)) (lf 3691405331) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 7969822190145161576584) (lf 16913121358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 123709622395033) (lf 3211569)) (node (lf 10773348927599370633250) (lf 1745097) (lf 12986944728738600517664) (lf 3375457)) (node (lf 1417261) (lf 14832738507) (lf 129758144512202) (lf 15369109520))) (node (node (node (lf 1812111379) (lf 128654538260526) (lf 1812111379) (lf 1812111379)) (lf 12416622771) (lf 14832836821) (lf 3187075)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 103366643826842) (lf 121510733439179) (lf 3375425)) (node (lf 88858040197222780681601030) (lf 118211393167559) (lf 893029) (lf 3342697)) (node (lf 1433647) (lf 12322848423038629232654) (lf 9298240007368016167116) (lf 123155503644696))))) (node (node (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (lf 11142112670088899674150) (lf 114363102478478) (lf 62129722695729)) (node (node (lf 5570256915) (lf 12214362166) (lf 5570256915) (lf 5570256915)) (lf 12416622741) (lf 1761367) (lf 3326211)) (node (node (lf 121508719730837) (lf 128657893703776) (lf 121508719730837) (lf 121508719730837)) (lf 4094124077) (lf 120960977551514) (lf 3547567)) (node (lf 127005875314855) (lf 126457663258823) (lf 2007269) (lf 3244397))) (node (node (node (lf 1269903) (lf 128653330300956) (lf 1269903) (lf 1269903)) (lf 62125695688745) (lf 101553310987325458780586000) (lf 7852548147)) (node (node (lf 47830836371475) (lf 123157785346106) (lf 47830836371475) (lf 47830836371475)) (lf 100617327796375) (lf 118761685827734) (lf 3244315)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 139103053766861) (lf 3359055)) (node (lf 11342766217) (lf 14564270217) (lf 62129454243913) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 15704342558) (lf 43432789811215) (lf 43432789811215)) (lf 1080961229026328720) (lf 8855446076609772716176) (lf 66528306077785)) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (lf 8120639529) (lf 103972048106303450790821912) (lf 3309863)) (node (lf 6509830161) (lf 1441185969645944864) (lf 6376087639) (lf 3342681)) (node (lf 10994736881380184383522) (lf 15772377291) (lf 9150634525732254580904) (lf 85771570872336))) (node (node (node (lf 82209907429036952849055752) (lf 2064419) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12483723443) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 94902964506261946789871642) (lf 9150593986187843141784) (lf 3408183)) (node (lf 1876141) (lf 1630279) (lf 15101305041) (lf 3539297)) (node (lf 3288702989) (lf 14027432077) (lf 1941613) (lf 16912613392)))) (node (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 53331750412365) (lf 1657386792527921200)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 47834326425623) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 15435874405) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094009373) (lf 53332555817037) (lf 3260741)) (node (lf 126456052383911) (lf 5973286983) (lf 1612345848116297798) (lf 3457393))) (node (node (node (lf 1663131) (lf 286750) (lf 1663131) (lf 1663131)) (lf 3288702993) (lf 123709085573321) (lf 203417436438578)) (node (node (lf 47832447049751) (lf 128655343566906) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 66526426882133) (lf 3440927)) (node (node (lf 2214846489) (lf 16913350762) (lf 2214846489) (lf 2214846489)) (lf 516127) (lf 123709890928797) (lf 3244369)) (node (lf 15637815465) (lf 58829979639883) (lf 66528037642313) (lf 3449251))) (node (node (node (lf 43433863536647) (lf 11677319203) (lf 43433863536647) (lf 43433863536647)) (lf 32439284441139) (lf 6107603027) (lf 1693419988130267224)) (node (node (lf 101715094462601) (lf 123159127523406) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 123709622509769) (lf 3309867)) (node (lf 123156108116112) (lf 614467) (lf 6376054815) (lf 3490139)) (node (lf 12550774955) (lf 7315497035) (lf 59930565173291) (lf 102264245534736))) (node (node (node (lf 114910844690577) (lf 113261375242286) (lf 114910844690577) (lf 114910844690577)) (lf 7852171315) (lf 7852466261) (lf 2072817)) (node (node (lf 50031738740763) (lf 16913186902) (lf 50031738740763) (lf 50031738740763)) (lf 11584834533905444192282) (lf 51133398278171) (lf 3211577)) (node (lf 30239724216359) (lf 56630687948871) (lf 7181492323) (lf 3359079)) (node (lf 12684992683) (lf 1695823) (lf 13429720636300764741676) (lf 95667712540696)))) (node (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 62128917192783) (lf 16175177905)) (node (node (lf 116560313417877) (lf 128655075131446) (lf 116560313417877) (lf 116560313417877)) (lf 30239992635415) (lf 12617996332616565440534) (lf 3162383)) (node (node (lf 18144022454295) (lf 16107044965) (lf 18144022454295) (lf 18144022454295)) (lf 103916399599773) (lf 12839352759550854397980) (lf 3211591)) (node (lf 3825541159) (lf 7047159881) (lf 128108608413863) (lf 3359091))) (node (node (node (lf 13758505101) (lf 548894) (lf 13758505101) (lf 13758505101)) (lf 7583703057) (lf 123709085573265) (lf 8121131061)) (node (node (lf 12215058583) (lf 13825065027) (lf 12215058583) (lf 12215058583)) (lf 3825655849) (lf 66526426882121) (lf 3178789)) (node (lf 6509830175) (lf 4228309023) (lf 139103053652125) (lf 3293523)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 108807751488355205353373736) (lf 3359103))) (node (node (node (lf 11745239183) (lf 14362001443) (lf 11745239183) (lf 11745239183)) (lf 3557187603) (lf 5839151123) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 128656685744206) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 136903762043033) (lf 3457327)) (node (lf 417827) (lf 827477) (lf 53332555800609) (lf 3277149)) (node (lf 15772016811) (lf 7315628109) (lf 1630362445917274154) (lf 119856431841296))) (node (node (node (lf 7674638256168252850316) (lf 11677769774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074901) (lf 14832804051) (lf 1974497)) (node (node (lf 120409073885339) (lf 126458467762266) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 12765570287955625000986) (lf 3522875)) (node (lf 56628540203047) (lf 98530627489893313900199942) (lf 1876069) (lf 3539303)) (node (lf 15906349229) (lf 12322848423588720623686) (lf 132507057873069) (lf 113259898847256)))) (node (node (node (node (lf 1171597) (lf 123155772080156) (lf 1171597) (lf 1171597)) (lf 1450033) (lf 53331750395921) (lf 132506789224625)) (node (node (lf 30238650343447) (lf 12482797626) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579116744491030) (lf 118211661586583) (lf 3490065)) (node (node (lf 86441664369572614550798358) (lf 2064485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905906333) (lf 139103322218715) (lf 3195211)) (node (lf 7046897705) (lf 13490512009) (lf 127558852591782) (lf 3178869))) (node (node (node (lf 112710479126669) (lf 15033171998) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 123709085524113) (lf 1135043461982748852)) (node (node (lf 48932092846103) (lf 1876035) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136281) (lf 66526963769417) (lf 3309861)) (node (lf 53328528777233) (lf 4094042145) (lf 6510338139) (lf 3424599)) (node (lf 58827831877675) (lf 14698520779) (lf 136904835915977) (lf 3473791))) (node (node (node (lf 113261375783055) (lf 15435874339) (lf 113261375783055) (lf 113261375783055)) (lf 3959840787) (lf 14363033811) (lf 16980484317)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 136903761928345) (lf 3277107)) (node (lf 1417385) (lf 1745101) (lf 12986944728738600452128) (lf 3440993)) (node (lf 3288703019) (lf 15906480331) (lf 129758144512170) (lf 126453501706256))) (node (node (node (lf 1812127763) (lf 131953073193006) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 16443482325) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 16913219674) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103366643761306) (lf 121510733439131) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 127007486189767) (lf 958565) (lf 3359083)) (node (lf 26941189349415) (lf 114912858300615) (lf 8855504637150434525356) (lf 10201374744))))) (node (node (node (node (node (lf 1543626759) (lf 136349643374616) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899674126) (lf 114363102445710) (lf 62129722499121)) (node (node (lf 5570453523) (lf 113261912113206) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 48934106587207) (lf 3350935)) (node (node (lf 121508719730829) (lf 131956428636256) (lf 121508719730829) (lf 121508719730829)) (lf 4094124061) (lf 120410617757850) (lf 3178821)) (node (lf 127005875364007) (lf 126458200129735) (lf 1892455) (lf 3342701))) (node (node (node (lf 1400975) (lf 131951865233436) (lf 1400975) (lf 1400975)) (lf 3288719377) (lf 123709085573325) (lf 6644457523)) (node (node (lf 47832446984211) (lf 12483076154) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135846) (lf 118211594469526) (lf 3490077)) (node (node (lf 18144022470673) (lf 16913317990) (lf 18144022470673) (lf 18144022470673)) (lf 516155) (lf 121510733389981) (lf 3457359)) (node (lf 15637749927) (lf 1663051) (lf 62129454243881) (lf 3252619))) (node (node (node (lf 43433863553039) (lf 16107044894) (lf 43433863553039) (lf 43433863553039)) (lf 1080961229026295952) (lf 1728595) (lf 66528306077753)) (node (node (lf 119307280507029) (lf 2064451) (lf 119307280507029) (lf 119307280507029)) (lf 8120639513) (lf 123709622509781) (lf 3162411)) (node (lf 88521223381137) (lf 1441185969377509408) (lf 6376087631) (lf 3359067)) (node (lf 102816082665643) (lf 1679437) (lf 9150666052578913616040) (lf 9663922192))) (node (node (node (lf 88520417992841) (lf 100067235512366) (lf 88520417992841) (lf 88520417992841)) (lf 1482805) (lf 6241820755) (lf 778303)) (node (node (lf 50031738724379) (lf 128657222615126) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 9150593986187708924056) (lf 3424567)) (node (lf 1876149) (lf 47834058006599) (lf 15101206689) (lf 3162467)) (node (lf 7315267629) (lf 15906611405) (lf 62129722712141) (lf 85772107743256)))) (node (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 62127843434573) (lf 1657386792527724592)) (node (node (lf 117108525703317) (lf 12214640694) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796967) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 15436914790) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11658617006051033448476) (lf 53332555816989) (lf 3293509)) (node (lf 126456052433063) (lf 7047028807) (lf 1612345848116297766) (lf 3482023))) (node (node (node (lf 1663147) (lf 11677319198) (lf 1663147) (lf 1663147)) (lf 7583703085) (lf 132505178595529) (lf 203416228479026)) (node (node (lf 47832446984199) (lf 131953878499386) (lf 47832446984199) (lf 47832446984199)) (lf 100617260679318) (lf 53332287348809) (lf 3473695)) (node (node (lf 53328528793625) (lf 136355548954736) (lf 53328528793625) (lf 53328528793625)) (lf 4228341815) (lf 139103322218701) (lf 3342673)) (node (lf 12416524425) (lf 12175256455500821782594) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 43433863667727) (lf 12214255651) (lf 43433863667727) (lf 43433863667727)) (lf 3691421747) (lf 5704933395) (lf 1693419988130267192)) (node (node (lf 119307280507017) (lf 13825253454) (lf 119307280507017) (lf 119307280507017)) (lf 101717107875993) (lf 123709622509721) (lf 3359023)) (node (lf 123156108083344) (lf 680003) (lf 6375989279) (lf 3539291)) (node (lf 129205167038635) (lf 6241787981) (lf 58830516477995) (lf 9664225296))) (node (node (node (lf 6493974569610265067656) (lf 117659421818926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094107701) (lf 5973385237) (lf 2072801)) (node (node (lf 10404369013426366930962) (lf 123159932829786) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399648939) (lf 51133398212635) (lf 3326265)) (node (lf 56628003282983) (lf 47834057990151) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 15906218155) (lf 44535523139599) (lf 13429734148748914294828) (lf 100065759117336)))) (node (node (node (node (lf 109961364504713) (lf 113260167282716) (lf 109961364504713) (lf 109961364504713)) (lf 96768768688270) (lf 53331750412305) (lf 132507057660081)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 119311441748167) (lf 3211535)) (node (node (lf 18144022454287) (lf 16108003440) (lf 18144022454287) (lf 18144022454287)) (lf 139100906021037) (lf 12839366271999003951132) (lf 3293511)) (node (lf 3825606697) (lf 14027399367) (lf 127008828350631) (lf 3391859))) (node (node (node (lf 13758603405) (lf 13825064990) (lf 13758603405) (lf 13758603405)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 66528305913909)) (node (node (lf 14362542231) (lf 14362001475) (lf 14362542231) (lf 14362542231)) (lf 3825655833) (lf 66526426882073) (lf 3195173)) (node (lf 2214830105) (lf 4228243487) (lf 9298167940976811344076) (lf 3342675)) (node (lf 1400875) (lf 129206509478091) (lf 136905372803303) (lf 3383707))) (node (node (node (lf 13892722831) (lf 14630469667) (lf 13892722831) (lf 13892722831)) (lf 32439284424723) (lf 6107586579) (lf 16712016057)) (node (node (lf 7969822190145161576596) (lf 131955220676686) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116994424628740264) (lf 123709622493337) (lf 3506479)) (node (lf 811043) (lf 11953940565911115726914) (lf 53332287299617) (lf 3342685)) (node (lf 15772115115) (lf 6241755149) (lf 1630361895557480490) (lf 123154966773776))) (node (node (node (lf 7674638256168252850312) (lf 15369355310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852236853) (lf 16443416787) (lf 138555110064352)) (node (node (lf 14698373275) (lf 128657491050586) (lf 14698373275) (lf 14698373275)) (lf 846779546229620890) (lf 12765570287955624935450) (lf 3277117)) (node (lf 56628003266567) (lf 98531217785703672605851654) (lf 827491) (lf 3211625)) (node (lf 15906218125) (lf 12322848423588720623630) (lf 139104127639757) (lf 117657945423896)))) (node (node (node (node (lf 1269901) (lf 10469810204) (lf 1269901) (lf 1269901)) (lf 3288719405) (lf 62128917192777) (lf 16174948529)) (node (node (lf 47830836387863) (lf 113262180548666) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 118761685926086) (lf 3211543)) (node (node (lf 86441664369572614550798350) (lf 2064613) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1135011022429913260) (lf 123709890977949) (lf 3244363)) (node (lf 7046766601) (lf 14564335817) (lf 127008761233574) (lf 3228021))) (node (node (node (lf 1171471) (lf 827422) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 132506252353681) (lf 1117027413064843444)) (node (node (lf 48932092846089) (lf 15435874371) (lf 48932092846089) (lf 48932092846089)) (lf 3825639449) (lf 53332287234073) (lf 3326245)) (node (lf 6509830173) (lf 3825606689) (lf 6510338135) (lf 3490135)) (node (lf 58827831894059) (lf 129207314800843) (lf 136904835915945) (lf 3506559))) (node (node (node (lf 1187857) (lf 15704342563) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 14631469267) (lf 16980484285)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 9150593986187843240136) (lf 3309875)) (node (lf 1482921) (lf 1876173) (lf 12986944728738332016672) (lf 3473761)) (node (lf 4094009387) (lf 13758980237) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 3422740499) (lf 136351119769646) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 14832803989) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 15033213024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102816283967642) (lf 120960977617098) (lf 3473729)) (node (lf 88859811120682653817520134) (lf 127008023060679) (lf 1876195) (lf 3391851)) (node (lf 26941189349391) (lf 113813078204559) (lf 9298240007367613317292) (lf 15369175064))))) (node (node (node (node (node (lf 2617368583) (lf 16912678936) (lf 2617368583) (lf 2617368583)) (lf 11142112670088899641358) (lf 113813011087502) (lf 62129454063665)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 16443220149) (lf 48934106587159) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 136354475212896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064504349) (lf 1810525) (lf 3195205)) (node (lf 100067236446375) (lf 1646665) (lf 57731273482279) (lf 3285391))) (node (node (node (lf 1663119) (lf 136349911810076) (lf 1663119) (lf 1663119)) (lf 7583703087) (lf 132505178595533) (lf 203417436569682)) (node (node (lf 30238650327047) (lf 15369453626) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135830) (lf 1777753) (lf 3359007)) (node (node (lf 2214846493) (lf 131957099724906) (lf 2214846493) (lf 2214846493)) (lf 516151) (lf 139103053766813) (lf 3490127)) (node (lf 12416589993) (lf 50033081294923) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 25840603750407) (lf 16643981342) (lf 25840603750407) (lf 25840603750407)) (lf 1080961228892078224) (lf 50033618231379) (lf 66528305946681)) (node (node (lf 88520954929289) (lf 117661569302606) (lf 88520954929289) (lf 88520954929289)) (lf 94300641405253634983526424) (lf 136903762043093) (lf 3195179)) (node (lf 123705863938201) (lf 1441184869865881632) (lf 6376087583) (lf 3391835)) (node (lf 11745468587) (lf 5436448843) (lf 1925227) (lf 95667175669776))) (node (node (node (lf 114908697043081) (lf 102266258800686) (lf 114908697043081) (lf 114908697043081)) (lf 3825639475) (lf 7852433491) (lf 25636356158)) (node (node (lf 32437673615379) (lf 131955757547606) (lf 32437673615379) (lf 32437673615379)) (lf 11584834534455804051482) (lf 1794139) (lf 3506487)) (node (lf 125356406571176) (lf 56630151028807) (lf 1013430876934635680) (lf 3309923)) (node (lf 7315365933) (lf 15906480269) (lf 62129722712109) (lf 10200793112)))) (node (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 53331750412361) (lf 1657386792259289136)) (node (node (lf 117110136316053) (lf 15369420854) (lf 117110136316053) (lf 117110136316053)) (lf 31339772796951) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 15704342629) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 53332555767837) (lf 3342661)) (node (lf 1384489) (lf 5973352521) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 909820593553129612) (lf 12214255646) (lf 909820593553129612) (lf 909820593553129612)) (lf 3288670225) (lf 114912858284177) (lf 2007157)) (node (node (lf 84023517546404981246148614) (lf 136351925076026) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1515577) (lf 66526963769431) (lf 3490079)) (node (node (lf 2214846481) (lf 16913399920) (lf 2214846481) (lf 2214846481)) (lf 4228341791) (lf 123709890863261) (lf 3162451)) (node (lf 15637881001) (lf 12175328513094859710530) (lf 108807456308923179341512744) (lf 3219847))) (node (node (node (lf 9961593097067841052678) (lf 12482723875) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 32439150206995) (lf 6107619411) (lf 1693419988130136120)) (node (node (lf 119307280490633) (lf 15369617486) (lf 119307280490633) (lf 119307280490633)) (lf 136901614297257) (lf 136903762043081) (lf 3408175)) (node (lf 319523) (lf 811075) (lf 1843297) (lf 3178845)) (node (lf 12550791339) (lf 7315529805) (lf 1630362445917470794) (lf 113259361976336))) (node (node (node (lf 7674566190327676371080) (lf 119858445107246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825639445) (lf 7852499029) (lf 2040049)) (node (node (lf 12550643867) (lf 14630559834) (lf 12550643867) (lf 12550643867)) (lf 103916399648923) (lf 50033349713947) (lf 3359035)) (node (lf 56628540153895) (lf 56630151012359) (lf 15436906723) (lf 3424615)) (node (lf 12685025453) (lf 44535523106831) (lf 139104396091627) (lf 102264782405656)))) (node (node (node (node (lf 109962438246537) (lf 117658213859356) (lf 109962438246537) (lf 109962438246537)) (lf 96768768655502) (lf 62127843434513) (lf 16175145169)) (node (node (lf 17044108140563) (lf 136351656640566) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579666835947542) (lf 119311441748119) (lf 3244303)) (node (node (lf 18144022421519) (lf 16643981413) (lf 18144022421519) (lf 18144022421519)) (lf 139100906021021) (lf 123709890978005) (lf 3342663)) (node (lf 3288670217) (lf 14564270279) (lf 127558852821190) (lf 3424627))) (node (node (node (lf 13758734477) (lf 14362001438) (lf 13758734477) (lf 13758734477)) (lf 97318524526737) (lf 123709085556881) (lf 13724918087123332661300)) (node (node (lf 14362787991) (lf 14630469699) (lf 14362787991) (lf 14362787991)) (lf 8120639543) (lf 66526963769429) (lf 3227941)) (node (lf 53328528777241) (lf 4094107697) (lf 9298154428528259072156) (lf 3359063)) (node (lf 32438747504683) (lf 13893214411) (lf 132506789404873) (lf 3408255))) (node (node (node (lf 113811198713999) (lf 15033172003) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 136353267253326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424494424216) (lf 136903762026649) (lf 3522863)) (node (lf 368681) (lf 1679561) (lf 12986944728738600517712) (lf 3318163)) (node (lf 1053944579064430763) (lf 14027432139) (lf 129207851638955) (lf 9664503824))) (node (node (node (lf 7674638256168252833928) (lf 126455514972206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93091568025198314593337364) (lf 14295916693) (lf 3162371)) (node (node (lf 119859250954395) (lf 131956025983066) (lf 119859250954395) (lf 119859250954395)) (lf 103366643826858) (lf 12765570287405265141786) (lf 3350935)) (node (lf 56628540137479) (lf 98531217821732469624815622) (lf 860261) (lf 3309929)) (node (lf 8707709976289488486540) (lf 12322848423588720590862) (lf 132507057627309) (lf 119856968712216)))) (node (node (node (node (lf 1400973) (lf 15369207836) (lf 1400973) (lf 1400973)) (lf 62125695688749) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 118761685926038) (lf 3424537)) (node (node (lf 86441664369572614550765582) (lf 128658296356966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1135011022429913244) (lf 139103053766869) (lf 3293515)) (node (lf 11879653543) (lf 15638077641) (lf 1908841) (lf 3277173))) (node (node (node (lf 17043571204103) (lf 1875998) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849681) (lf 8855446076609906966728) (lf 1135041811574325428)) (node (node (lf 84628054252200188107210772) (lf 15704342595) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8120639541) (lf 66526963769369) (lf 3162407)) (node (lf 2214797329) (lf 1441185969646010416) (lf 6510338127) (lf 3539287)) (node (lf 10994520702001000833058) (lf 14698537163) (lf 136904835670185) (lf 3539327))) (node (node (node (lf 44533509398543) (lf 16107044899) (lf 44533509398543) (lf 44533509398543)) (lf 102816619602099) (lf 14631485651) (lf 16980353213)) (node (node (lf 17044376608787) (lf 14362124374) (lf 17044376608787) (lf 17044376608787)) (lf 33539064422427) (lf 8265118743802991411352) (lf 3391797)) (node (lf 1876137) (lf 1876181) (lf 12986944727638820388896) (lf 3490145)) (node (lf 7315234859) (lf 14832771277) (lf 129758144315562) (lf 131951059927056))) (node (node (node (lf 5570224147) (lf 16912859182) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 16443416725) (lf 3260675)) (node (node (lf 121506572230805) (lf 15369764960) (lf 121506572230805) (lf 121506572230805)) (lf 1548349) (lf 990912328639266970) (lf 3506497)) (node (lf 100617059377319) (lf 127008023109831) (lf 1908965) (lf 3457387)) (node (lf 26941189316623) (lf 114363102478534) (lf 1974385) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce3ea822910e1 0x1f1a49ac5790bd5 0xfca49bc233044e 0x162a49cc4130a7e) (w 0x163249dc349069e 0xd8249ec14f02aa 0xe54201493f873a 0x24dc3074941880e)) (q (w 0x251602082049287 0x1a9a4a3c7b50ed5 0x252637c86a78f6a 0x241a368c7ab0da1) (w 0x1ffa4a5c9010b42 0x253e2d0894d897e 0xd0a4a8c7b50df1 0x12fc40149539292))) (q (q (w 0x46a4aac92d120a 0x4cc4abc32b01d6 0x23e442388af0a76 0x256e214840292b3) (w 0x1a3c380495d80ae 0x24024afc3450e03 0x1bfa4a6c923129a 0x258635783450d1a)) (q (w 0x1bec3d4c7ab0f51 0x2596119834492c7 0xd824b3c0eb1145 0x1ed4366496989a2) (w 0xca419388648d9b 0x4cc2a0855c92d7 0x25be2d0864a92db 0x199a4b8c6a70eb1)))) (q (q (q (w 0x1d62348c6910f66 0x1ed43d949738f6a 0x25de333875912eb 0x1ed437749798aba) (w 0x211421087c48ddf 0x25f6345877092f7 0x25d43d3497f8b22 0x13f24c0c66712eb)) (q (w 0xabc1534983877a 0x261e0d285c4930b 0x10144c4c3d7127d 0x26363da87889317) (w 0x10bc1b0498f8f66 0xedc1b049918852 0x265634786b09327 0x1adc4cbc7a50f05))) (q (q (w 0x265c38449998bd6 0x1a6a2f5c3550bd6 0x74410c469b8ec2 0x266e0b98202932f) (w 0xd124cec2fb1145 0x1434412499f844e 0x1ef433349a191ee 0x199c34787be9347)) (q (w 0x1e3435646b18d62 0xd8c20349a58da6 0x26a61828824934f 0x26ae1a083051031) (w 0xab24d6c095054d 0x4724d7c59102d2 0x26ce09989b181d6 0x22524c5c98b080d))))) (q (q (q (q (w 0x140a4dac9210306 0xefc4dbc4070046 0x166c0d782a49373 0x16844a149bb8306) (w 0x14ec2a088389287 0x23b42a3883a937b 0x6f410249bd937a 0x27064168831137f)) (q (w 0x270e099812f0fa9 0xca44e2c32510cd 0x2726324860e938f 0x1d643c483450aba) (w 0x10cc20249cb8df2 0x273e15b8294939b 0x27461ca839d0945 0xd823b5c98d0ed5))) (q (q (w 0x274e1ca8383084e 0xccc096809b023d 0x275e37786f893ab 0x276634586d3040d) (w 0x26224edc11f0d5a 0x1e94384498988e2 0x277e0c2859893bb 0x201a4f0c66b1211)) (q (w 0x252408f49e38cda 0xbe24f2c32b0686 0xc941a149e7862e 0x27ae3b0875e93d3) (w 0x1e3439249ed8dfe 0x1c9e3b087268e4b 0x1a2437249ef8daa 0x27c64b8855a8d13)))) (q (q (q (w 0x1d163ac87b50e89 0x2282378c7b10de1 0x1c3a4f9c0ef01e2 0x27d635e83550d0a) (w 0xffa4fbc42b06c1 0x19b442449f986fe 0x27de28c89f693f7 0xd823dcc7b90ccd)) (q (w 0x140a294c52d0a52 0x25a2296c5230766 0x1a2c36949698992 0x27664ec86fc93fb) (w 0xd824ffc2af0531 0x152c4754a01884a 0x1ed43704a039092 0x281638089e88dc3))) (q (q (w 0x1aac39dc7ab0e75 0x1cde3da8736940f 0x1e42504c6890d55 0x1eea505c60f0d1e) (w 0x199c3698a0d8f1a 0x1b5a507c2070da7 0x71c10a4a118d1e 0x221c15b88e89427)) (q (w 0x285e0c282ac942b 0xa6a50cc52306c1 0x12bc44b4a1b84ae 0x1aba50ec88b110e) (w 0xadc483468d8d1a 0xcb450d46af9116 0x1bac3d786b4865b 0x19b444c46eb82b2)))))) (q (q (q (q (q (w 0x287e47081669437 0x59a510c70506a9 0x1a1435e4a23923a 0x9bc387868582b2) (w 0x16410c426f86aa 0x18aa512c1cf0d7b 0x862343c6870f2a 0xbdc14e8a278046)) (q (w 0x140a514c1c505f6 0xc9c4174a2b877e 0x28be3368930945b 0x14f62a5853d1075) (w 0x28c617c802905ed 0x1d62519c9770ab5 0xd0a51ac2070d9a 0x7442ef4a3793da))) (q (q (w 0x26664cc81589473 0xd0a51dc25705cd 0x1ed439149d993b2 0x1d1a51fc759147b) (w 0x1ce639c8a418f62 0x1ab2521c5b5125d 0x1642024a458e4a 0x1b4636886e4948f)) (q (w 0xa1423e81030125 0x101401383fe8207 0x29261df84fc8dcb 0x862525c1850b35) (w 0x293e0168a4d830a 0x1642028403070a 0x294e22788f294a3 0x1eca52ac3051051)))) (q (q (q (w 0x2546333834312a2 0x295e45483051041 0x20b2512ca251061 0x163a52cc32b0652) (w 0x21044228a5b8b42 0xcac4b0811e94bb 0x29743b5860e92c3 0x297642088450b42)) (q (w 0x245c375c6eb058d 0x23742a0883694bf 0x1504420453d8a7a 0x15ac4214a619202) (w 0x29962b5890294c7 0x24a533ca630a82 0x150447f4a6984fa 0x29744234a6b907e))) (q (q (w 0x206c07188ec94bb 0x1640e7821494db 0x276e19a89da94df 0x29c621385f70c3d) (w 0x47a3dec7610f79 0x1a2c3c546b18d62 0xac2ef857094e7 0x21b4257887c94eb)) (q (w 0x7ac0f985de94ef 0x16041f085fc94f3 0xd641ad844294f7 0x1dee3da877a94fb) (w 0x1e5a53fc2250689 0x9403647978f56 0x1ed43c94a81803e 0x22240b988f28f27))))) (q (q (q (q (w 0x1e543d886e28f6b 0x2a163d386509507 0x2a1e13c828105f1 0x19da368c6d10411) (w 0x43598a898f5a 0x2a360dc8a8b82b2 0x1e52547c6310c9d 0x6f410447958f62)) (q (w 0x2a4e15b89289523 0x19de33c86770001 0x101c20183950709 0x2a562b585d48cf3) (w 0x201254bc257052d 0x21f254cc2b5056e 0xd8254dc8af037a 0x1a3c3794a9d885a))) (q (q (w 0x1bce0b985908d1f 0x228a2b7c57d0add 0xac2f04a9f85fa 0x101a551c0291543) (w 0x9c2f04aa5877a 0xadc1a24aa7804a 0x1084114860e9553 0x2ab62f785da9557)) (q (w 0x1bf2391c98d0e45 0x150441a468b8d16 0x153441d498d8a7e 0xef44c6c98d1196) (w 0x1a2c3c54aaf937a 0x183a3c5c3450d17 0x15043fc4ab18842 0x15044174ab38fce)))) (q (q (q (w 0x95c3164ab59116 0x147e28f8a18956f 0x15044164a1989fa 0x15044214ab990e2) (w 0x1e343bf4abb9206 0x7ac0f782148eff 0x1e360cf821483d7 0x174a31ec27f0c79)) (q (w 0x1ec43be4abd837a 0x2afe34782e48efb 0x1c62397c7ad0e5d 0x145c4fb47198f5a) (w 0x2b061de850493ef 0x1f7a4b2c66512c9 0x89c561c87b044a 0x24dc5614ac583f2))) (q (q (w 0x127c1cb8382926f 0xde42514ac3894a 0x1eac3b74ac78996 0x6240d082a68edf) (w 0x2b2e1bf84069593 0xd82566c0230805 0x11e41b04acf8a32 0x2b4e1bc83fe95a3)) (q (w 0x91a56ac3d90a01 0x26242514ad782c2 0x131426583609313 0x2b6e12482ac95b3) (w 0x90a56ec517159d 0x1272121c24502b6 0x11cc22e424587f6 0x183c3b5858e87f7))))))) (q (q (q (q (q (q (w 0x2b863bf85d295bf 0x812500c42b1401 0x282c36b4ae393fa 0x282e56482ac8daf) (w 0xd540008a890e09 0x92c12a8a8a8e0b 0x2a264fa81588497 0xe02564c47108b5)) (q (w 0x28dc2ac4ae5872e 0x2b9e210855c946f 0x140a3c7c7610f1d 0xffa574c5230772) (w 0x1043e44aeb877a 0x85449b4aed90ca 0x25c42ac4aef8436 0x2b5428249718236))) (q (q (w 0x152c04e811a95ab 0x2bce2ca856e95e3 0x193a354c7b10d51 0x15624bac66712ea) (w 0x29043db497792ee 0x2bde1d3870495eb 0x2be61cf83950b35 0x2bee280802b09f9)) (q (w 0x2bf614b8a09023d 0x2bfe2ea82e10c59 0x1caa354c6a90e8d 0x1cae211835513ba) (w 0x111e22884470e09 0x135626c84d506c1 0x1d1e1d580e309e9 0x277619780e10235)))) (q (q (q (w 0xa4580c3df0a05 0xefc02c82150806 0x242433489069607 0x2c1e1bf84a4960b) (w 0xc8a3c6c78d0431 0xac5664b098cda 0x1ede3db8666959b 0x6b606a81ad002d)) (q (w 0xebc34186f70e41 0x17d42ec4b0b8002 0x1d7e3c7875e961b 0x100a3c7c3b312b5) (w 0x11ac4fa495b877e 0xbfc17d49f582b2 0x2c465048296961f 0x1662589c4130c11))) (q (q (w 0x157258ac1830b72 0x67c0c44b17881e 0x199c3de873c9633 0x2c6e3af86088f7b) (w 0x1dc2387c70f06a9 0x16842c58667141a 0x25cc2ab477190f6 0x1dac2c547b38f66)) (q (w 0x1cf63b0873c8ed7 0xbac4b9c68f0f7d 0x1c0c3744a0d8cce 0x199c14b87bf0dd3) (w 0x2c760a089768e07 0x2c7e304875f0aad 0x1272590c6e90535 0xe141ff4b238706))))) (q (q (q (q (w 0x2c96209860c870b 0x20b24c0c98112dd 0x2ac08d4b278266 0x263e4c786669653) (w 0xaaa595c5a10b15 0x1cec2474b2d834e 0x60c2cc475b8eb6 0x1c263848354965f)) (q (w 0x261e2cb89870b39 0x1702598c0eb05d5 0x3ac27a4b33834a 0x1c363868354966b) (w 0x199a59bc1e50bd5 0x1d843a547b38f66 0x2ce607a85048e97 0xa5a4b9c9730ccd))) (q (q (w 0x260443d4b3b8156 0x1dc63b88876967b 0x120259ecb3d10ed 0xb42ec4481811a) (w 0x25cc1734b3f8bb6 0x2d064b1834092e7 0x2bd63338af509e5 0x24e25a1c5171305)) (q (w 0x167c3254b4586d6 0x2d261bf849c968f 0xd125a5c0430239 0x160c31c4b4d856a) (w 0x18fe2c1863e8c73 0x17ea31dc5830c75 0x15fc2e045fb8b02 0x17162bf85c48b83)))) (q (q (q (w 0x17e22fec5810bf9 0x15fc2e145f98b02 0x18f62c1863c8b87 0x16ba0e0c1510381) (w 0xd241bb45af8aee 0xec61a583b086ef 0xeb21d7c34b075d 0x5440e143ad8696)) (q (w 0x16c62bb85b08387 0x18da2d9c5770b65 0x54c12e46378af6 0x5e60a7817884bb) (w 0x115a2f6c5790bd9 0x5440df4457869a 0x5f60a7817c837f 0xdd20bdc14f02f5))) (q (q (w 0xd241b943758692 0x15b60aa856c86e7 0x255a4eac54113a9 0xc9c4e749578a8e) (w 0x2ca61998b28939f 0x297a4d9c5411365 0xd2c5854a5f90c2 0x27064e389c09617)) (q (w 0x2bf2546c1511519 0xd2c57b4afd8666 0x111e1a6844695ef 0x2340c6810001) (w 0x19ec00046838d06 0x19f633e80008cf7 0x562000c67f0001 0x1ad40ac467f8d66)))))) (q (q (q (q (q (w 0x1ad635b81588d67 0x56235bc6b902b1 0x1b7c13b41598d76 0x1ae6383835484ef) (w 0x199a1aac70b06a9 0x1eec33346bb8f7e 0x9de3d882768ccf 0x1a8234fc7ab0d3d)) (q (w 0x1d8435246a18ec2 0x1b7e3d687648d4b 0x1a4a383c7ad0e21 0x1eb435f46938f5a) (w 0x1b163d686c48d7f 0x1c6a363c7af0d8d 0x1ebc33d470b8f5e 0x1ace3d786b28cf7))) (q (q (w 0x1e7235cc7af0d71 0x1e9433e47118f4a 0x1ad63d286b48cfb 0x2384c7a50e11) (w 0x1e1c35b40018f0e 0xd563c383548d6f 0x1c5234cc7570d31 0x1d5c38f47158eae)) (q (w 0x1c7e3ab87328e37 0x1c32340c7570d01 0x1bdc376470d8eae 0x1a0e37b86828ddb) (w 0x15b62ba834f0ad9 0x18f22b8c57d0ae1 0x152c594463d88ea 0x1cce19789b28def)))) (q (q (q (w 0xffa3abc02914e9 0x4641fc476186c6 0x1cec39284f70926 0x1edc3dc86671482) (w 0x1e1e18283408ecb 0x1e762d385a91511 0x18323d2c6910df1 0x5a4155468b8d16)) (q (w 0x1eb61d983848f57 0x1c123d7c11d1059 0xd123d8c36d06ca 0xa1404847bb8f4a) (w 0x1a2c1a14285821a 0x1efe0cc86848d17 0x258e1a289630ca1 0x14024c2c2491309))) (q (q (w 0x46a4d9c0dd088a 0xfca53ac9a30d1a 0x1c041a04b2986c6 0x2d462f18b3e969f) (w 0x21fa5a9c7a50681 0x46c4164b558cda 0x13a4594849c96af 0x7b42fe4b29888a)) (q (w 0x2d6e04a84a296b3 0x2bda4d6c2491359 0x2d7e1b68b5d86ca 0x16ba5b0c0a315ed) (w 0xa923bac6b30eea 0x116457d4b6384c6 0x2d9e015840696cb 0x2da6341871706e9))))) (q (q (q (q (w 0xe945b5c0dd0a05 0x2dbe222849e96db 0x17b25b8c36b0b15 0x59a5b9c5cf03be) (w 0x241bb4b7590ea 0x2de620987b296ef 0x14ce298853306c1 0x1e125bdc5690c59)) (q (w 0x1c4c5bb4b7d8d0a 0x154435c83f507e6 0x5041a04b7f8976 0x2e0e593855a9703) (w 0x25b44164b858826 0x18ac1348340970f 0x8c40ac8633057e 0x2ca438689cb045a))) (q (q (w 0x129c53b84bb0aa6 0x2e142858509170e 0x27ac39386910826 0x1e5c35d87011346) (w 0x21a4425887d0f72 0x111424e4b2990e6 0x2e1e0c88158970b 0x21fa5c4c45d0939)) (q (w 0x2e3643d8b8b8cd6 0x16de1be85b70b2d 0x61a594cb291719 0x112c2784b8d8162) (w 0x2e461be8596971f 0x2dde1fa8b7707e5 0x166a5c9c0b10945 0xf241f94b9586fa)))) (q (q (q (w 0x143414b97879a 0xb0c0ac4b9987ee 0x12442298b989737 0x1d543848365091a) (w 0x20b21b2c5130ea2 0xa3c12e4b9d822e 0xf4c19e860c973f 0x21a4439813d06ca)) (q (w 0xd925d0c4131096 0x212c4348873027a 0x11141e184fc86cb 0xf241fa8b9d091e) (w 0x1cec43783650a0e 0x27ac2ae87270f72 0x2e2c43d84131346 0x2e8e594886d14ee))) (q (q (w 0x173c5ce8621091d 0xd941e983c907ea 0x1ee439d8ba112ea 0x29cc39387b70efa) (w 0x268c4f5855d0cce 0x1d4428943658826 0xd9443c47518e12 0x29dc5c5887b1746)) (q (w 0xd96594887d10da 0x92414782a710c9 0x25d415780950c56 0xd94232846f091e) (w 0x29dc3dc873b0f2e 0x115a1b2c87d10da 0x2163148627010a 0x2e762f883b90bb1)))))))) (q (q (q (q (q (q (q (w 0x140a5d0cb270ab9 0xec41f94ba381e2 0x21ec2098ba0974b 0x2e864d189eb1716) (w 0x21ea5d3c3c31745 0x1c741d84ba98cd6 0x12ec3848b7f1757 0x2e8c4064bad896e)) (q (w 0x171c1e18bad0a22 0x21bc241886910e6 0x2545ab4bad8a0e 0x18b42e68a0c96af) (w 0x219c53a8b9904b6 0x128c1b180f5105a 0x140c22280dd16ae 0x1c3c5bf83a509fa))) (q (q (w 0x141c425886910e6 0x12dc25d84a70906 0x1aec4ca85510aa6 0x268c39387b90f2e) (w 0x56412881be90cf 0x1c540ed862b0d8e 0x111432185ad0e26 0x18243068b770ba6)) (q (w 0x219c1e983c915f6 0x19ac43d8bad10f2 0x12ec241884b10e6 0x1df43dc87970aa2) (w 0x29cc4d187270f6e 0x21f45d0887f0cce 0x2ca4437850706ca 0x183c1e98b368d8f)))) (q (q (q (w 0x2ea4433c5a10c12 0x21f443488730b8e 0xd8c2514b3790fe 0x173a5bfc58b16ef) (w 0x2e1a5ccc3d30792 0x21ec304860f0bce 0x18cc321858d0cd6 0x1c34510872f010a)) (q (w 0x2cdc43c856b1732 0x1e5c3be8a730d8e 0x1ee43db86670ede 0x212c434887310fe) (w 0x12ec59483650906 0x21f45d08551096e 0x1b1e342877886cb 0xd944d189eb1705))) (q (q (w 0xd965c5887b0826 0x3d4397c3c30a05 0x2e1e53480d69653 0x2e862ce83990b31) (w 0x9823adc75b0ab1 0x2ea617e82fb04f6 0xd124f8c9f10235 0x3bc17d4bad8df2)) (q (w 0x165a5d8c1d5175f 0xdac2464bb386c6 0xd641be8b88976b 0x2ee604a8b6e976f) (w 0x2eee12484450c55 0x2bea5dec3a50a05 0x2d544384bbf88b6 0x1a143d1436586ca))))) (q (q (q (q (w 0x149429083609783 0x17841f28b589787 0x1b240e04b598bb2 0x96c3154bc58d6a) (w 0x2f26334887e978f 0x1c8c306436586ca 0x2f2e24a84fe8e47 0xab4155827904c5)) (q (w 0x2f3e1578344979b 0x2f4622980a30925 0x2f4e26784c706c1 0x2e425eac5bb0b2d) (w 0xf7c49f4b918b76 0x116c27e493f88f2 0x2c361dc8b0c97af 0x1c825ecc26105ed))) (q (q (w 0xfdc5d280490d06 0x189a5d2c36b17a2 0x165a5edc7b90f2e 0xa1c31f4bdd8b3e) (w 0x2f7e00880d8850f 0x1ef45dac44f1769 0x2f863af855a8f7b 0x2daa5f1c3df06c1)) (q (w 0x44c4164be58a0e 0x1cf43a5848f09e6 0x2f9e1bf8596905b 0x2fa61ff83970709) (w 0x25da5f5c4711305 0x1eba416c9a3105a 0xecc5eb47af807a 0x20b6227882c97db)))) (q (q (q (w 0x1b625f7c56b0b15 0x101a11ac2350d66 0xf0420346d980aa 0x18da5f9c05517e3) (w 0x2fd6313862d04d6 0x2fb25fbc0550805 0x9643414bed86b6 0x2c438b862d10ca)) (q (w 0x12742518373088a 0x16341b1838b001e 0x21b442588690b16 0x2fe6013840490cb) (w 0x1eba5fdc37f13f2 0x2f0c2814bfd81ba 0x1234006837497ff 0x942014c01891e))) (q (q (w 0x2faa601c3c10bc2 0x2fec4354beb88f2 0x15453e4c0586ca 0x1eca603c37f1712) (w 0xd944358c07094e 0x30164388c050812 0x3014604c3c11595 0x21aa602c36510d6)) (q (w 0x302e2b783651806 0x27ac60584091705 0x2e2c4388c051346 0xef45fe85029707) (w 0x196c01285de97fb 0x156c3b1899517fa 0x27e42048acb164e 0x21fc1b2886b077a)))))) (q (q (q (q (q (w 0x2f825fecb8310e2 0x21ec2d08609164e 0x184420485e310ee 0x2ff42b785d91806) (w 0x21f44388b83077a 0x2e0e1b2886b1792 0xef45f0cacd0a05 0x2ff428f887e97fb)) (q (w 0x21bc1de83ff06f6 0xd944358875105a 0x1ebc4d34c0590da 0x140c22280dd091a) (w 0x1eca3d7c3bd1306 0x2c7a3d9cc050812 0x1024308887b0b42 0xef42ec85e31806))) (q (q (w 0x21dc2b7882d10de 0x2e0c4368a770f66 0x21f4438836510d6 0x2e343f547b39792) (w 0x20b625384bf0946 0x261a58fc3bf13f1 0x2f9c5fd8617073e 0x25da30bc87506fe)) (q (w 0x21ac30b8a77164e 0x15c45e4887106ca 0x1c4c1b946178f66 0x18c42c686b9001e) (w 0x2cf42d0841d0832 0x21a4439887b0ee2 0x1ee43b7887706ca 0x182c0ed85d09707)))) (q (q (q (w 0x1c340c981590bce 0x18c431986510b1a 0x2cf42d0841d0832 0x212c434887310f6) (w 0x1a443d387890ad6 0x1edc3be87b90ede 0x2e2c5c1484b90ee 0x2cf634887590aae)) (q (w 0x21925c1c6b90e25 0x21dc1b2887b0b42 0x129c3dc87970ede 0x2cf45c584bf0fd6) (w 0x2e2c42547eb8906 0x1d643f58a770aae 0x185c43b856b0d22 0x21f443887b310f2))) (q (q (w 0x8c434246179792 0x5bc2c647b3845a 0x2ac08f45a98b52 0x219624b86588fd7) (w 0x162a59ec3a50805 0xf645684b8b86c6 0x30161e08402971b 0xed41ff4c0b80aa)) (q (w 0x2a762138a9c981b 0x1d8a607c42d15a5 0xd6c26e495f92be 0x2ac4ab44dd86ae) (w 0x97636d825c9823 0x157236dc2490c59 0x16d45f34c138ebe 0x12941fe84fe982b))))) (q (q (q (q (w 0x16742dc882c982f 0x1eba2dcc37f17ce 0x1d8c3ac89950e6e 0x2ff420488710aba) (w 0xd9443586170a0e 0x30542dc887c8f5f 0x20b62228a488b73 0x2c1c60cc47108b9)) (q (w 0x15742048bfa9837 0x307e3348986983b 0x21c434887591839 0x3076436836510d6) (w 0x212c610c66910f9 0x302c43c4c2390e2 0x2b9c20487c71846 0x21ec34887590aba))) (q (q (w 0xd94435887110fe 0x307643f8c1d0cd6 0x2fec3358c0717e1 0x219a5f8c4a706fe) (w 0x1e2461085510976 0x21dc335887b0d22 0x21a443985c717e2 0x185c438886f0a12)) (q (w 0x307a5f8c36510d6 0x21d41bf8bb70b72 0x1dc461045b9894e 0x301e43b856b10fe) (w 0x16342d08b8517e9 0x1c1c3d08373001e 0xd8c1c58a210e1a 0x21a4439887b180e)))) (q (q (q (w 0x21c430b85090a16 0x15ac253836510da 0x1ee43b787b70f2a 0x15c42dc866b10ee) (w 0x21b460e8bf110f2 0x21bc43f836510d6 0xe844c345b990e2 0x1c1c6004b858b2e)) (q (w 0x1cf43cc4bf19442 0x301e02a84048f33 0x123420487c706c6 0x1d6439e855d15ce) (w 0x19ac43d86911346 0x21c443f836510d6 0x1f1e43785b9089e 0x1cf42ae841d17e1))) (q (q (w 0x21ec34889a30eb2 0x21ce1b2886910e6 0x120c3e38bc914ed 0x101a2dcc8710b72) (w 0xef44db47c78046 0x21ac1bf86170a0e 0x1f1c2964bc986ca 0xe7c5b283610766)) (q (w 0x2f242b88be7163e 0x185c283887506fe 0xd94435887f0b72 0x2fc63348a769793) (w 0x21fc2dc88710f5e 0x2f523d7cbc910da 0x141c4164bd586f6 0xd9443585b90c2e))))))) (q (q (q (q (q (q (w 0x30760cf8186905b 0x21cc2cb8631168d 0x157424683cd06c6 0x268c3ac87a70e7a) (w 0x19a4335887d0d22 0x21fc30b8871105a 0x15c45e4886d0b0a 0x21c45e48bf10f5e)) (q (w 0x178c58d47af90fe 0xef420485d90aba 0x212c4bc482d97fa 0x21ec2d0882d10f2) (w 0x21ac334866b10fa 0x185c283887106ca 0x21dc2b7887f0b72 0xf841b0482d8f5e))) (q (q (w 0x27444ca8b569097 0x140c1b0879101ba 0x2ff41de8b0d166e 0xd94435850710ea) (w 0x1dc41b189b890e7 0x2d9443988790ad6 0x19ac43e8a770976 0xd9443585070cd2)) (q (w 0x15bc43b887f0b72 0x11a443885510f5e 0x1a121b2c617105a 0xafc34245b983ba) (w 0x194430383448c2f 0x27ac3d486f90aba 0x1dc64d187b90d22 0x1084573875f0c1d)))) (q (q (q (w 0x1ebe227848e8ebf 0xd964388b2706c9 0x124a416c44f0919 0x21ae22784f10e72) (w 0x21c61ff83b50ae1 0xba21b2cb5506c9 0x39427948738d1e 0x21fe357864c90eb)) (q (w 0x29de33f86c50385 0x2262586c50712ed 0x2c9e44a8b1b8cd6 0x143444c8317101d) (w 0xf44236826e966f 0x3f407d819503c6 0x3f6334889881f7 0x27a20f1c4cd0945))) (q (q (w 0x2872137c3050f4a 0x225a1e8c6690cda 0x74417e446d858a 0x2d560738682968f) (w 0x2d5e10e82210cfd 0xd825b2c0e90d01 0xd025e4c52f0a56 0x5625f8c301057a)) (q (w 0xbf25fec21d0442 0x59a60fc2fb04f6 0x3cc17d4c21911e 0x30761058c1c9847) (w 0xbea612c23f0429 0x15bc2f04c2783a2 0x185630a82149853 0x101a615c66b1129))))) (q (q (q (q (w 0x62c10c4c2d80b2 0x11e45674c2f8f1a 0x30c611f8216959f 0x1ce627b87390919) (w 0x1386270835909c5 0x138e4d1873d0f5d 0x85a619c32b1345 0x16844b14c3580ae)) (q (w 0x6041084963844e 0x38c2a3811c986f 0x30ee1bd83609873 0x26f424d80230a09) (w 0x30f64c683fd0a7a 0xcfc37c87930c59 0x34c16b866f126e 0x52c191815b002e))) (q (q (w 0x29a413182fb05fe 0xab415782790492 0x178455a8a670556 0x2f0c222849502e6) (w 0x2ae42b784730a3e 0x8c02c85030a0a 0x29ac332802500aa 0xff41bc8169137a)) (q (w 0x14f44c6837f14c2 0x134c3fc42d7987a 0x21121fec2b50d5e 0xdfc3e34c3d8cd6) (w 0x211a3e3c98d0a7a 0x1dac4a14c3f8cd2 0x212433488470b42 0x140c011840706c6)))) (q (q (q (w 0x14f44e8844307be 0x17fc0fc89bd131a 0x1dae41d842100ba 0x140c620c51f1091) (w 0xffc20183790046 0x263429e8a6b0ed6 0x2c04221476b937a 0x14f44fc87c713a2)) (q (w 0x110a580c9bd131a 0x300c2ec89d107c2 0x29842b7876b14ce 0x263429e805d1602) (w 0x310427e476b8bfe 0x14f44de836108b2 0x26f44c683bf14d6 0x2c064c68429085e))) (q (q (w 0x2c065808bf71319 0x2c02620c51f0a01 0x2c064c689bd077e 0x1632621c169040d) (w 0x8c27f4c458ede 0xefc1ff8407127e 0x26f44c68a6b188f 0x1962624c53d093a)) (q (w 0x28446214c4b8c5e 0xd841f08c029887 0x176429e8a6b06f2 0xd82626caaf131a) (w 0x2bac1f08a7b181e 0x17642f081ed189a 0x14f453584590ade 0x313e55789bd131a)))))) (q (q (q (q (q (w 0x260c575893f0939 0x31441bc8a1898a3 0x3134012840698a7 0x314c22c856f0bc2) (w 0x263429e8a6b155e 0x9245184aaf937a 0xd0c3168c5385fe 0x1e443c487010f26)) (q (w 0x250c61f4c558cca 0x27d24a1c40918aa 0x17942f3826b033a 0x18b4030855f1556) (w 0x27ac3c485d10c4e 0x1b343be87950d36 0x27040de86cf0daa 0x4ec11489431062))) (q (q (w 0xe1c2168809108a 0x140c1b085070a4e 0x1640118ab90a5a 0xffc2038409007a) (w 0x20cc415898d14d6 0x2c043e2883b107a 0x299c22c84451576 0x2124557853d137a)) (q (w 0x1ad438e40618b0a 0x17942f383ad04d6 0x1754313862d02da 0x1dec3c982030ba2) (w 0x19943c887891422 0x6762f1860c8277 0x1f14335876b1089 0x184424849b1602)))) (q (q (q (w 0x5a452e455f8a7a 0x19a458182190436 0x2ae4566840913a6 0x140c01480230abe) (w 0xd8c1bc851f06c2 0x16144c68a6b00c2 0x26f429e84591092 0x1864de898d077e)) (q (w 0x157e4de8a491319 0x12940b4836315bd 0x2acc55a80b10556 0x259415782c5056e) (w 0x8cc30787910e02 0x211c21085a10286 0x14f43358669108a 0x212458087c51076))) (q (q (w 0x15c45f3406180c2 0x31442af851f0742 0x21041bf8a6b1692 0x26f429e898d00c2) (w 0x177c3c4819c8abf 0x81c2b8819d8d9a 0x1dae4228be70452 0x303c1cf8ab902d2)) (q (w 0xd84012805915f2 0x1f1c204803d0a5a 0x29ac33289f9080e 0x21041bf8b010f8a) (w 0x157c22c898d00c2 0x26f41df89bd0a7a 0xefc4de455f931a 0x2f0c29c477b931a))))) (q (q (q (q (w 0x177c281845907ca 0x2be42ce857118a2 0x1f1c4fc855f14d6 0x1dec2038025137a) (w 0x184420853d06fe 0x674103455f931a 0x303c1cf876a833b 0x102428183df06c2)) (q (w 0xdfc203803d13f2 0x2c043e28a6b0cca 0x2ae401289bd0f8e 0xdfc3bd840700b2) (w 0x263403088410a7a 0x2d222afc55f02d2 0xdfc2af8459188e 0x14f453580611082))) (q (q (w 0x2422030c9bd131a 0x26f453583bf1432 0x14f44c68c4906f2 0x81a2afc0610a82) (w 0x26dc4de46d78dae 0x28143b9476b931a 0x252c2c583050466 0x206c09289090cd2)) (q (w 0x140c07a80f11146 0x29842b78c4d14ce 0x1f543b5836306fe 0x26342138429120a) (w 0x14f42af845906c2 0x1842a08a6b137a 0x1dae4de898d17c2 0x26343b58379136d)))) (q (q (q (w 0x26341df89bd0a7a 0x2abc627476b937a 0x6f41248a9e8ef7 0x1e54104862d036a) (w 0x16343b9876d1422 0x1dac27d84450cca 0x15043bd8a671576 0x29844de855f00c2)) (q (w 0x1e4e02a898c8edb 0x86c499861f1209 0x1db4508859f040e 0x164455c83e50ee6) (w 0x1e4c16b805906c2 0x100c1b18379007a 0x29843bd8a6707fe 0x2634535866513f2))) (q (q (w 0x14f422c80610a82 0x26f42af876b09f2 0x24142d08b0485af 0xf7c1b0898d085a) (w 0xb5c53584590ed6 0x157c530853d137a 0x267230fc0610a82 0x4ec48481bd0cbe)) (q (w 0x1dec55d861f0c1e 0x23f427383eb14c2 0x102427d844510ae 0x10b448289331572) (w 0x13e44a0842f004a 0x1dac1ef8361131a 0x1842a08a6b08b2 0x14f44de855f05ae))))))))) (q (q (q (q (q (q (q (q (w 0x15c40b4819c8277 0xe7c204859715f2 0x1dec533813a833b 0x2504012819d14c2) (w 0x24cc1bc84f90cca 0x2ae4020842d120a 0xf7c1b0842f0faa 0x14f42af84590ed6)) (q (w 0x263416b8a6b137a 0xde461680610a82 0x13e416b83df06c2 0x26f42af84590ed6) (w 0x186535853d131a 0x7bc09dc27b0645 0xb5e0e782fa833b 0x2f8a216cc190945))) (q (q (w 0x14f6282850308e6 0xa4617455f872a 0x197e16882a68c3f 0x2a2a3b5c9890809) (w 0x73c5d4476d83ba 0x1dee0c282aa8ee7 0x100c1bf802d185d 0x6940c34793880a)) (q (w 0xa523e3c5970b3a 0x4e44f4494384ae 0xff44454965860a 0x262621a87d487fb) (w 0x17f24c6c5690ba9 0xdfc2ce499d87ca 0x101c2af8402936f 0x26f61be83608abf)))) (q (q (q (w 0x18b24e9c37f0f8d 0x98c15349f5888a 0x2f340c4815d0342 0x10b621684a4940b) (w 0x29260ba816d1515 0x177252ec2570c55 0x1b1433f4a618ade 0xd245c1837294cf)) (q (w 0x2a7e508820294d7 0x15f42bf8be71219 0x2ace1138b4c955f 0x2c1a55ac3c10ae1) (w 0x1dae1bf8acb0ed6 0x2ae623884951315 0x2aee1a785751515 0x2b7e1d083990945))) (q (q (w 0x1962143c661050d 0x7cc2fe45c18b82 0x2c062538b768cc3 0x2a22581c4e5093d) (w 0x149c2814b4d84d2 0x140c239845a96ef 0xefc5f1cb391707 0x3136204860c9893)) (q (w 0x1412627c3bf0abd 0x5cc4804b839706 0x16d62da859898a3 0x2b6a62ac66d00c1) (w 0x15ac47a4adb82d2 0x316613d826298af 0x18a262dc66d11f5 0xf6c2f04c5d8ad6))))) (q (q (q (q (w 0x1343e243db8bb6 0x1043e74045808a 0xfda022c045106a 0x105c3074c5f86d6) (w 0x318e02686b098c3 0x123a628cc511115 0x38440a4c658156 0x2092633c89d106a)) (q (w 0x31a6456884501c2 0x176a635c0e11035 0x104c1fa45f38be6 0x176c33082fa98db) (w 0x2afc35d466187b6 0x6fc34086ca957f 0x31be0118214837f 0xbea638c26105e9))) (q (q (w 0xcac5164c7398de 0x31d60f78a28945b 0x20c21fdc4fb07f5 0x59a27dc3251452) (w 0x2e841c04a29907e 0x31e614082f698ef 0x31ee0d381a10421 0xbea5ecc31517b1)) (q (w 0x31e263ec1c503d6 0x108446a4c7984f2 0x14344144c7f882a 0xe0c1ac845c9903) (w 0x1f92641cc190946 0x1fda642c827097e 0x22c2643c8f9097e 0x14344084c898cda)))) (q (q (q (w 0xeac1f94c8b9146 0x2dd61948b74991b 0xd5c1ad845d1605 0x323e22e849e9607) (w 0x2492640cc8111f5 0x15dc31988630f3a 0x324e1b588849923 0xbda64ac56b1121)) (q (w 0x167c2cc4c978622 0x326e1938c209933 0x178264ec327101d 0xd6429b4c9f83a2) (w 0x3204484453786ae 0x73c02982149943 0xd82652c23b1947 0x28a2653c4370876))) (q (q (w 0x156a654c23d0472 0x16843054cab8826 0x308a657c227195b 0x1f45cf4c23862e) (w 0x1c1c33f4b9f84ce 0x268c39383f49963 0x13d2659c5450756 0x3cc2804cb58756)) (q (w 0x6bc1d085c4996f 0x6f42e843a18cae 0x32e61de84028caf 0x32ee21980570805) (w 0xc7e18f81610641 0xc862b5897f0ccd 0x1fe24bfc39f0b89 0x241a25ac4af096a)))))) (q (q (q (q (q (w 0x12d625a88050962 0x32f646e84bf0fe9 0x110265fc4bf0fcd 0x23a2660c35906b6) (w 0x24aa65ec4b5197a 0x941084cc38756 0x331e23a845c998b 0x1e4a664c0b1106d)) (q (w 0x331410b479380b2 0x1ebc3cc862c998b 0x187410a4799889e 0x20ea30ecacd0052) (w 0x270e4e187c50286 0x2212665c08b01b5 0x132c5674ccd809a 0xa1e23d82868997))) (q (q (w 0x2cd2567c57f1665 0x152c6324b338a8e 0x1ebe2a187ae966b 0x1d1a3abc57d0ead) (w 0x15345a547478a8a 0x26c62a389b09697 0x2f425dac5451769 0xc945f84bd18a96)) (q (w 0x152e2a587ea97e3 0x2aea3f5c5411865 0x15143de4abb82aa 0x6fe0a881be8f7b) (w 0x1eb2559c3271565 0x150c39c47ad86ae 0x29260a78a488e73 0x32423cec5770f39)))) (q (q (q (w 0xca44b14c338c62 0x1d962a6876492c7 0x26c25d2c54d1749 0x150c416432f865e) (w 0x152e199854a905b 0x32aa4d8c53f18d9 0x14fc5bc4c658a7e 0x21ae2a1886a96f3)) (q (w 0x1420f6c1ed0bf5 0x20b22fdc67d0d2e 0x79c54447378e6e 0x32462b5858c98db) (w 0x2a22655c3bd0abd 0x3c0bc4ccf8bca 0x236420a87e299a3 0xa2618f828899a7))) (q (q (w 0x24920e4c1c90ae1 0x1ce218fc8d906d6 0x1ce62018363074a 0x171266ac02918dd) (w 0x24c22e2c5991742 0x2d8a66bc9250b42 0x1b040bc4cd98306 0x337636385b099b7)) (q (w 0x17f266fc08b0221 0x59a1edc5db07b6 0x31dc2ce4ce19232 0x338e1e0867898ef) (w 0x237239bc7370eb1 0x1752672c8ed0f5e 0x7446394ce78756 0x33ae05882a699d3))))) (q (q (q (q (w 0x189a664ccc90fcd 0x14bc56c4ced889e 0x33c62be816699df 0x18fa679c25f02cd) (w 0x1adc37a4cf588ea 0x33de01582fa8deb 0x20dc4208a6316e1 0x33e62d0864c96e3)) (q (w 0x1a0a67dc4ef0c59 0x26434140df81be 0x33fe079850299fb 0x5fc65182371451) (w 0x340615382ab04be 0xbf417d831319e5 0xc3c12f82f49a07 0xc940e788309a0b))) (q (q (w 0x1ecc3874d0794b2 0x342e33488489a13 0x864686c02305f5 0x34466548a589a1f) (w 0x127c252839715a1 0x20c401182fc95a3 0x20c452c81c5064a 0x7ac108829d064a)) (q (w 0xa0451481c503de 0xa7652c83251062 0x13ee14e84fb14b1 0xc9441881cf05ed) (w 0x8c5264d1394b2 0x13ec6798d129a2b 0xc94418883f053a 0x13ee18a8a28853b)))) (q (q (q (w 0x69c0d08d070421 0x686516829d14b2 0x84214ec25f0c7d 0x3bc682463f9952) (w 0x212418884fa9953 0x20c41528a5902fe 0x13ee51681a1064a 0x8cc10780530f89)) (q (w 0x2a9c4cb4d058436 0x345e05887e69a27 0x251c1a38b71058a 0x31843c887890e02) (w 0x86402987c50272 0x289441a8d051a26 0x5fc19288311012 0x21042d0856f145a))) (q (q (w 0x6841558d0b108e 0x1c8a1a3ca2d02fe 0x105c51c83f70bc6 0x1f14013857106c6) (w 0x8ec41a89df1496 0xf402c821b0356 0x19941a38a4d186e 0x211451683251062)) (q (w 0xc54679817f0c7e 0x97c17f883f062e 0xc9441884fb145a 0x13ee12f8322868f) (w 0x212231fc6731075 0x176a1a3ca59068e 0x1f12332c3db03e2 0x2a8417d47238452))))))) (q (q (q (q (q (q (w 0xd1c1928831144b 0x2dc63598cda9543 0x171266dcd151459 0x1e245584d058356) (w 0x163468089470f8a 0x20ec10c81690546 0x31bc10d866d0046 0x15bc2d08aa114c6)) (q (w 0x68452c8cdb1082 0x212417b82fb108e 0x20c451683471a16 0x31bc52c41a1864a) (w 0x97c0d088451a22 0x20c41a382f705f6 0x6866838a2d064a 0x100a1a3c1850549))) (q (q (w 0x33ca550c025005a 0x2ac615382ab0306 0x33c266dc36b1069 0xbe263ccc7918f6) (w 0x1c9c1fc4d018622 0x13e41ff4d079346 0x24440b344f9893a 0x23440b988849a23)) (q (w 0x27164e283649a33 0x23ca68dc0e11031 0xeac4764d1d8ad6 0x10e41b04d1f9196) (w 0x346e0758d1a8873 0x1fd2690c18b1989 0x224a3fac0ab0136 0x250a691c881037a)))) (q (q (q (w 0x3ac4044943864a 0x38c4084d2581ca 0x1fb404e88869a4f 0x23fc0b347f58fea) (w 0x34ae48681669a53 0x34b610289ef07e9 0x1aea697c3a50ba5 0x5cc4914a9f953e)) (q (w 0x1341fc4d31912e 0x2ac14c4d3386d6 0x34de3b682029a6b 0x30a24b9c32512e5) (w 0x1e2c6574d3983aa 0x89c1a1478b844e 0x176c30986649a77 0x95612a829a8c27))) (q (q (w 0x5621f3c3e70bf9 0x9c62bd819304e2 0xb4e16982cb0165 0x14d2332c04d1195) (w 0x34f608581070076 0x2582672c73d19c9 0x29724b0c2250082 0xcac0d04a5d889e)) (q (w 0x350619a81a09a7f 0xfd41b583ab123d 0x5cc48f4d4387ee 0x351610389bf1126) (w 0x1cc03781a90481 0x1ffc09588408353 0x1eee15b87ba9a8f 0x35260fa81f100e5))))) (q (q (q (q (w 0x4726a5c5070219 0x23926a6c0eb0082 0x15a42f185c90bb2 0x1ba44e74d4f874a) (w 0x354e33588ea9aa3 0xb145c04d5591ce 0x355e09988369703 0x1aec3808d598686)) (q (w 0x1c242848b8e9ab7 0x24d41de878311b6 0x353c0f388c70bb2 0x107420c84130bc6) (w 0x29cc3a5860f0c16 0x237c45a86671346 0x237403088e50ad2 0x31b25c7c8eb0cda))) (q (q (w 0x353e307860b0832 0x1a44030866d11d5 0x23726afc6f91abb 0xd0c475866d1aae) (w 0x35542d08b8f1abe 0x355c5a74d5f91d2 0x19b403088dd0d76 0x219c2ad4d6191d6)) (q (w 0x12dc25d870f0832 0x107420c870e9ac7 0x358c4b789790c62 0x1ee453989eb0f52) (w 0x18446e86671346 0xcf43d988eb0cda 0x237c45a8d61057e 0x35546af88e910a6)))) (q (q (q (w 0x358c13a86849ac3 0x27ac3d486510c9a 0x199c4d187b914e6 0x23ac336806111ba) (w 0x22d46b0833b066e 0x23a42d0885311be 0x35546af8231045a 0x176c32e8c729abf)) (q (w 0x12ec3864d6183a2 0x7cc6394d63896e 0x7442ed83db0c26 0x357e69f8d5e9acb) (w 0x85420181b51a5d 0x11bc4bb4d2f80ae 0xb0c6a784b712de 0x355c6ad834504da))) (q (q (w 0x1c0442988df116a 0x10743dc87a90d76 0x29cc47485a10c1e 0x17946b1496f8cce) (w 0x199c539860912f2 0x358e6ab83449ab7 0x357a6b3cd570681 0x19a44754d5f8ad6)) (q (w 0x34ba6afcd5f1ad3 0x1782697c8c70812 0x70c1014d6b8786 0x2c5e25d8b169adb) (w 0x28546b7c1851989 0x3194697855a9ae3 0x277c0c28d049a5f 0x1c0be4d059ade)))))) (q (q (q (q (q (w 0x34126b9c203040a 0x19ac6af88e30ad2 0x5a44a14d758cd2 0x35e6005817a9aef) (w 0x1a2410d8d771989 0x221c50a87b90f76 0x23740308d571aea 0x23ac33488e90cda)) (q (w 0x1be46ac4d75913e 0x89c33688dd1aba 0x19ac4738d7510da 0x16b45c74d5991d6) (w 0x356418183010d0a 0x214c46f856d0ed2 0x227c33488e91abe 0x239c6ba886d044e))) (q (q (w 0x1c25c7c8eb0cd6 0x231c3e884030042 0x183c20484130842 0x17142cf81ab0362) (w 0x80c01e81690b32 0x1aec3c48a11137e 0x89c5c781bd0d22 0x15a444f8d7510da)) (q (w 0x23740308d5f11c6 0x19a433588e70cda 0x300c4634b8f91d6 0x300e4e584090826) (w 0x239c03085691aba 0x355c33488e90cd6 0x2394475866d11ba 0x89c6b0886c9ab3)))) (q (q (q (w 0x15a44728d590436 0x2e3c475866b11ce 0x34143dd88869ab3 0x1846af88e30ad2) (w 0x23746ab866911d2 0x3586475866b0cda 0x353c25b86310c95 0x6d456682fa9a9f)) (q (w 0x167c2cc81690406 0x231c35d8a111a9e 0x104c15f82c305fe 0x358c1a18409083a) (w 0x1be43c487a71396 0x22d46b0886d1aba 0x238c2b4885311be 0x19a447480611abe))) (q (q (w 0x19b446e8b8f1aae 0x3586475866b11ce 0x273c14b86bf1af1 0x193413a86230cfe) (w 0x188e1188227045a 0xf2425b8b4d139d 0x34bc2e9897902d2 0x16ac30186070b32)) (q (w 0x1ba43bf86230b3e 0x237c45a86bb0cce 0x35646ab806110a6 0x1d644438231045a) (w 0xbfc63981b50f4e 0x23a46ae86f91ace 0x357c4718d05142a 0x8cc3e886690ad2))))) (q (q (q (q (w 0x2e3c10d866d11ba 0x239c6b0822710da 0xa9a311c8eb0cd6 0x34fc3114b4d85de) (w 0x2e3e27e88da8c47 0x19b4030896f11b9 0x35a468288e311d6 0x1843dd496f8bfe)) (q (w 0x23ac33688dd1aae 0x25bc4438d6911d2 0x34be018810692df 0x23740308d571805) (w 0x357433488e90cda 0x35ca601c8e511d6 0x2e3a6acc67f0d7e 0x141c22284e9074a))) (q (q (w 0x1e544bb86270b9e 0x192432286010efe 0x22d46a786670f6e 0x184311885311be) (w 0x267c16182bf0686 0x107433488e91aae 0x355c4e5866d11ba 0x23a433688dd00c2)) (q (w 0x1e9c3c486f90cd2 0x21b44758c031aba 0x74c35e44e992de 0x29342eb84028c03) (w 0x102421087d100ae 0x2cf2313c413118e 0x171c2b8496f807a 0x231c60587d0967b)))) (q (q (q (w 0x272c20484130842 0x18446e88e91aae 0x3574475866d0cd2 0x13a62748b3d11ca) (w 0x16845958cd10b19 0x5a461a88c6967b 0x188c595858d06ce 0x1afc0bd4b8f8b42)) (q (w 0xc040058c038cfe 0x1c0437483411286 0x30d612b86bb0e06 0x35a46828887142a) (w 0x23746ab85850bfe 0x23ac336806110da 0x13a411682270462 0x17aa668c8df10a6))) (q (q (w 0x74c10a45eb87a6 0x357625b85ea9a9f 0x104c5898c6512f2 0x5a410b8057118e) (w 0x1e244be858d171e 0x22d434886670eb2 0x8b410d862311be 0x355c03082330fa2)) (q (w 0x21b4475866d11ba 0x23a42d084e9044e 0x35742ad4d5f9ad2 0x27ac5c786510c12) (w 0x1bfc4a387a914e6 0x22d437c86fb0dfa 0x238a4a3c5a111be 0x33466688d5d9abe)))))))) (q (q (q (q (q (q (q (w 0x231c38783c91361 0xf402b84b70976 0x1ecc10b89791466 0x221c18081850c4e) (w 0x237c45a8c350682 0x8c4116821b10a6 0x21b46ab82330fa2 0x1c042c284e9044e)) (q (w 0x35c433387250d76 0x13a4113886d0436 0x104c1b9462791d2 0x33443138d5c9363) (w 0x23740308d6911ca 0x359a313c8eb0cda 0x104c4718a15128e 0x287c463818102fe))) (q (q (w 0xbfc18a831100ae 0x7446398211042a 0x23746ab8627113e 0x23a4475866d00c2) (w 0x21b4116821b1ad2 0x13a411987d1044e 0x15c1c0462791ca 0x251e10b8ba10b3a)) (q (w 0x1b0c38a89b11ab5 0x2e3c59e858d001e 0x199c6ab897d1656 0x23ac336806111ba) (w 0x86c31188df116a 0x189c11987d10462 0x341447185a10516 0x17fc274822710da)))) (q (q (q (w 0x30d2311cd6911d2 0x19b403088dd1aae 0x8b442988df11d6 0x221c27482270462) (w 0x26c66b48623142a 0x56438784191ab5 0xc0459ec6310f66 0x1ea41a08b8f0c9a)) (q (w 0x1ee46ab870112fa 0x18446e86bb0cce 0x26c42d088eb0cda 0x86c42988df116a) (w 0x89c4368231045a 0x189c27482330fa2 0x35a43118a1511d2 0x30d62868a329363))) (q (q (w 0x1ba46b38c53139d 0x221c47486bb0e02 0x227c6b48623142a 0x1f444a381691362) (w 0x2374030821b0466 0x89c43688eb0cda 0x18cc59e488789d2 0x25f43d48b8f0c9a)) (q (w 0x237c45a86670f72 0x8c4116821b10a6 0x285431382330fa2 0x221c47185a10c46) (w 0x355c0308d6911d2 0x21b4475866d11ba 0x171c2b884e9044e 0x14c50944e98c4e))))) (q (q (q (q (w 0x189e3bf85d08c47 0x34e2443c0590429 0x13a46aa48e38786 0x251e02a895a89d3) (w 0x13a24adc1cf05f9 0x21cc35d44e99a7e 0x15040998b5290e7 0x17c41dc85de9363)) (q (w 0x284e0b4820e8be3 0x84a50ac0a70ced 0x10646844213836a 0x2e3e01e8212967b) (w 0x18da43ac50d10e9 0x1afc33f463788ce 0x33463b4856c98a7 0x25ca51dc3251475))) (q (q (w 0xc9461a4d3984ae 0x16441c685b2986b 0x5ac14a4d558b1a 0x39c33b4d578572) (w 0x28526aec67f1ab7 0x6f455f4a158142 0x1c7c22b4abf864a 0x358637c833e9abf)) (q (w 0x18de31486370c59 0x1a1436f87a30ada 0x18cc3144d638cfe 0x1d9e3b381590ada) (w 0x16c26b3c0470d01 0x79c306860b0722 0x1fd441b45b183c2 0x26964d282049ad3)))) (q (q (q (w 0x178455380290abd 0x1ae43a084c29ae3 0x7a40f885de8987 0x35d62b5862c9ae7) (w 0x2cba6bbc2c31331 0x5a415441af835e 0x2df65be85ec965f 0x10026bdc3cb0bd9)) (q (w 0xbfc4a84d7d874a 0x96c3d186369aff 0x1edc3be85d49b03 0x5fc5b14d838ad6) (w 0x361e3bc8d549b0b 0x362613d82810549 0x1a426c5c04d065d 0xeac55e4d8d864a))) (q (q (w 0x25be4b785d2957b 0x203a6c7c5071779 0x73c5d74d91856e 0x364e0778d02975f) (w 0x3b26cac3630b35 0x2ff2076c67d0d46 0x85c1b246a38d02 0x86c01e816903fe)) (q (w 0x366611783449b2f 0x2c4437b4d9b8566 0x1bd41864b118156 0x1e3237ac269061b) (w 0x4406b4d9d80b2 0x3686158867e9b3f 0x1f7a076c04901d9 0x31fe63f87cf0826)))))) (q (q (q (q (q (w 0xa724b8c0e312e1 0x8dc10a4da388f6 0x333441741c5838a 0x2a6423687ec999b) (w 0x36560b48d9488db 0x120c3fa809f0fcd 0x3696026811e813f 0x369e11d817f042d)) (q (w 0x13ca6d4c22712a1 0x183a243c74b090e 0xf24585498f931e 0x283e0b98a0e9b57) (w 0x118c1e380470e09 0x13cc27a8c3908aa 0x25dc520838f132a 0x14343db8a330d76))) (q (q (w 0x22fc42e8dad81c6 0x1a126d7c823121e 0x121c53a4db18616 0x25c2243c9771346) (w 0x13ac24749718a1a 0x268c4bb8a750e7a 0x36ce20c870489d7 0x36d63f082b70f91)) (q (w 0x43a592c2271649 0x143c3874db78a0e 0x310c15545118a22 0x36e607584869887) (w 0x310a6ddc0eb14e9 0x310e35886bb012a 0x36f62bd85770c95 0xafc161830302b1)))) (q (q (q (w 0x185c1a04dbf8e1a 0x25dc20786f90a22 0xaaa6e0c9790d22 0xd140b48dc3855e) (w 0xadc5a94dc5840e 0x22225a9c847105e 0x1c126e3c8db0156 0x1a3461c4dc981d2)) (q (w 0x28cc0748db29b97 0x121e25484ad090e 0x13d26d9c38b06e9 0x1edc5198a41078e) (w 0x36b440b4dcd8a16 0x22d446f885311b6 0x37463d2899e9b9f 0x340201cc0390219))) (q (q (w 0x7da680c16719e6 0x3ac4404dd385fe 0x375e01d81089bab 0xfa201cc31b0071) (w 0x2340844dd98056 0xaaa6eec5211bb7 0x142c5444ddf8346 0x4cc19584ea9bc3)) (q (w 0x2a6e54d892889d7 0x89c48988c10d45 0x2f7e1668bde8d47 0x822057c69d015d) (w 0x99c52f469d8da6 0x378e0da8a9e8da7 0xa6a6f2c2270f75 0xe8c29946d18da2))))) (q (q (q (q (w 0x1ba1d1c0d501a2 0x37640864de78062 0x4f40a187c29bb3 0x37ae1b585909bd3) (w 0x37b6189830f1451 0x235a6c8cd91104d 0x33826f7c885056e 0x2762610cc21056e)) (q (w 0x23406a49d98652 0x1e0c2f64df189ae 0x12b420789789be7 0x37de09e826e9beb) (w 0x23bc42a88b71511 0x68e0d181889bf3 0x2c4a6efcddf01b1 0x25da5eec36317ba))) (q (q (w 0x11243824487890e 0xea420781751bf7 0x317c5e88321091a 0x1c941b584af1a66) (w 0x34ce3dc873b0cce 0x1d1a598c1bd1661 0x7a40b347478a1a 0x22ac3a3881083d3)) (q (w 0x37fe0b98c909bfb 0x22ba700c66b124d 0x380e45488ad19f2 0x249a391c7231089) (w 0x2122702c8ad037a 0x33aa703c8b1065e 0x6ca5c3c0b1170e 0x13441840c7818e)))) (q (q (q (w 0x4a44ee4e09913a 0x496092881a9c17 0x383609981410fcd 0x13ae47384eb11ed) (w 0x59a707c0410d61 0xdac4904e11922a 0x1fcc25f88d69c27 0x385e20989789c2b)) (q (w 0x38664568d8b11ed 0x59a70dc4bf115d 0x12fc49847d98fb2 0x386c3f74e1d900e) (w 0x387e669855c9c37 0x4dc40a4e219c3a 0x4dc4124e238fe6 0x4de7118b791006))) (q (q (w 0x41c086847d0121 0x38965538ce29c47 0x47c08d804d18cd 0x381e70388fa9c4f) (w 0x38a645880eb11f5 0x38ae70d8e0b1909 0x1f2a716cb850945 0x46c02087d301d6)) (q (w 0xd6c2724e2f823e 0x389e6a08e2689cb 0x38b2718c0f109fd 0x24aa716c37f155e) (w 0x2352719c8b1037a 0x2c7c5db4e3598c6 0x2f9c5c2898712fe 0x25fe2c2837f155e))))))) (q (q (q (q (q (q (w 0x336258fc5851c59 0x318c46c4cd982ba 0x38de2bf85969c5b 0x128a71cca7b0bbd) (w 0x7542f04e3b86fe 0x2a163488a849c7b 0x104c46489711029 0x25c44794e3f9342)) (q (w 0x16845424e419042 0x322e64588a09c87 0x29a2572c49915c9 0x33ac24f80d508ee) (w 0x16845554e458162 0x391e0588a049557 0x2a7a4c7c5a1131d 0x8a43af4e499492))) (q (q (w 0x27744ab88188ebf 0x20946d688f69c97 0x3936460885f1226 0x1662621c0411885) (w 0x25e2727c1830356 0x12c44734e5199a6 0x10844124e539006 0x4dc4bb4e558f86)) (q (w 0x395e3ac8e20826f 0x9c20fac1f507cd 0x8dc3114271829e 0x27e145809e87cf) (w 0xba2173c32505cd 0xc9417542e9864a 0xb8e19282e285d7 0x26fa172c32505c9)))) (q (q (q (w 0x152462f4623864a 0x26fe2a28c8c8a93 0x382a43ac53b10e9 0x14fc58b4c5f8a82) (w 0x29fe1948a7e8a7f 0x337258bc3271b35 0xcd46a64c8d8aee 0x17ae2bc85ea99bb)) (q (w 0x283a588c3331621 0x4bc4b04a0f8662 0x35361988de492c3 0x28325bec57916f9) (w 0x15044f84a0d864a 0x27c61928d448a83 0x1eea6a1c5431a85 0x55c2d847bb864e))) (q (q (w 0x92e0a9824a82af 0x318a2d8c53b12e1 0xc9443949718a9a 0x1b4619886d090e7) (w 0x3482137c32504dd 0x15146834c6382b6 0x2d4e0d08b529a0f 0x187229dc53b1b59)) (q (w 0xccc69a461d80b2 0x2a5e1928a969a43 0x355a4cfc329133d 0xccc59d4d358662) (w 0x15162a28cb49677 0x2cc265ac54719b9 0x150c3cc4b31864a 0x1e2e194878a8a87))))) (q (q (q (q (w 0x16c23ccc32b1361 0xcd44b845b18252 0x14ee094853a92e3 0x2f8a4d8c41507e9) (w 0x20b445a4cdd804e 0x336c4204d458692 0x189631285d499b7 0x2a122a1c56b0a85)) (q (w 0xdac4794d5799ae 0xf6e0f983da9b37 0x17126abcd57125d 0x12bc4514dad830a) (w 0x412e489f913e 0x249418f832084bb 0x20ea6f2c8eb1256 0x4966f487d5024a))) (q (q (w 0x23aa6f4c05919c5 0x39664848e0b895e 0xdca5adc36316b5 0x168c54447178e2e) (w 0x321440d4a898b4a 0x12fc21087c0990b 0x36160ae8d849cb7 0x2f9c4db81a512fd)) (q (w 0x25fe07082e6834b 0x2dba72eca110c45 0x2eec5614b6f894e 0x1143588095054e) (w 0x30e25ddc7b70f2a 0x228440887cb0082 0x21040d089809873 0x210a72fc845108e)))) (q (q (q (w 0x12bc69449c19382 0x2412694ca1f19c2 0x398649688e7095e 0x2dfa44fc89f115d) (w 0x20044ee856b012a 0x2dfe2538c850fce 0xd8c642c16914b5 0x18b456d85909cc7)) (q (w 0x127c251844506c6 0x30e661c883095b7 0x3012732c13115cd 0x2b6a71cc3c11c72) (w 0xb410a4e678ad6 0x353e0298d4e9cd3 0x19d2735c2270405 0x7c453d4e6d8a9e))) (q (q (w 0x16410a8a610806 0x21120f8c1d30782 0x2c47334a618266 0x2c424884e89cdf) (w 0x1546714e71812a 0x39ce0788bfe99c7 0x4cc73ac98f1081 0x340273bc2270aaa)) (q (w 0x140a73cc2fb062a 0x100273dc02d161a 0x140c24d851f085e 0x39f602a83bf0a0a) (w 0x142c20e80471b91 0x25e43588a750c62 0x4326e4c98112ee 0xc5c0a28031161a)))))) (q (q (q (q (q (w 0x25a408180d6961b 0x39fe1df852d0a06 0x34026cfc2cd1b3d 0x1f02680ce790396) (w 0x16844b1875f058a 0x3a061df88d09cf3 0x1f6c42082c512c1 0x47a4b0ce790ffe)) (q (w 0x1344e58e798d4e 0x3722741c2270826 0x1fdc3f887e90ff6 0x3a0c3f98e7d1b93) (w 0x258c16287fd0fce 0x21c6db4e85812a 0x2fc2ac83170062 0x39f434f89eb1c82))) (q (q (w 0x267c46886fb0dfe 0x1ffc42082c51d06 0x2d44b08e85121a 0x178c3314087812a) (w 0x141c17f869f995e 0x25dc4a887890c5e 0x1bee11386911302 0x36a417f8de305f5)) (q (w 0x258c15782ab02d2 0xb146e84db7844e 0xd940438db70ffe 0x1fda043ce6d1a7e) (w 0x1fc43f387e50a76 0x23ca3f4c7fb0fd2 0x242c42088210a76 0x258c6f1c85b117a)))) (q (q (q (w 0x3bc07a87e9058a 0x21e69f808706ca 0x15ac20c8a6b0b15 0x20044e5876f008e) (w 0x2ec434887b90d62 0x1fec11387e9062e 0x12fc25787e71d06 0x1fee04a84bb096e)) (q (w 0x1f044e580411cf1 0x390625f82271cb6 0x38543fe8e7d0ff5 0x32f43f38e411d06) (w 0x1fee04a84bf0a9e 0x396e07780f50fd1 0x198a3fdc4bf0ff6 0x2ec423982fb03da))) (q (q (w 0x2c0c3f4845d062e 0x14b41b041ed8a9e 0x28f44e54b0386f2 0x3854209804d07ee) (w 0x1f9c0f684591606 0x127c25f87fd044e 0x153c65e84a306c6 0x282c31e8e5b094e)) (q (w 0x25344a787fb093e 0x21c25384bf197a 0x34fc1b28e6d0a9e 0x138c3e940879c1a) (w 0x138c41c41ed8fa2 0x19e471f44e3906e 0xb4012897712f2 0x36a23e8cd3f05f6))))) (q (q (q (q (w 0x138c3e887fb85fe 0xd9404a80870162 0x34fc0f68b0d1a7e 0x39b404380b1012a) (w 0xb43fd82fa83db 0x16843af81ed17c6 0x21c0588d3f06ca 0xd9470781ec8ebf)) (q (w 0x1d7c69f8841012a 0x210474188d11892 0xd9404a80b10ebe 0x2a7a0f6cd3f010e) (w 0x1d7e17d81b50f56 0x3404166895105fe 0xd941138db7121a 0x39b469f808703da))) (q (q (w 0x2c453a84e283db 0x141c34f47ab812a 0x26044bb87890c5e 0x2d3234fc3650d22) (w 0x378c4b1869f055e 0xd9407780f50f56 0x3740438e6d1a7e 0x2c427441ed83da)) (q (w 0x1d7c1578dd08d3f 0xd9434f87fb044e 0x7b425780871a7e 0x377c6cf814a8d3f) (w 0x373c41b47ab859a 0x1e2a3fdc0b10fa3 0x1eac2f181891b86 0xfec31e84770cc6)))) (q (q (q (w 0x282c24f82ef08ba 0x3d43fd8de30fa2 0x1a7c1b2854f01de 0x39b40f684a7095e) (w 0x20d2043c0871a7e 0x14cc4a08e7716f2 0x7c012810d0a0e 0x20fc18b82fb005a)) (q (w 0x39b469f83651012 0x21c099813d0246 0x62407788088313 0x21e043813d0266) (w 0x29d43be84ed1529 0x249c0da87b7163a 0x209418b8bb105f6 0x1c3a0c4c8f70b62))) (q (q (w 0x1a0c28585090b4e 0x25c04c8b1d150a 0x230442f88f70312 0x2c720c4c2c51226) (w 0x7b601685030a0e 0x7b417d82ff0f31 0x200c16288450312 0x39b469f854f12aa)) (q (w 0x38d20c4c0871242 0x21142758be3077e 0x153c04a80b11cc2 0x51403641ed86ca) (w 0x9410d8ac50022 0xc5c17d875f003e 0x245468082cd1c9a 0x23540268d3289d7)))))))))) (q (q (q (q (w 0x2f8c1e183bf124e 0x244c460885f11ce 0x276410e8dc08b4f 0x209473f88d5009a) (w 0x39ec17d8c2305fe 0x63c48988c110be 0x169c15581a302d2 0x340416683651242)) (q (w 0x2ec449345b1922a 0xd8c5348321062e 0x127c25180d708b2 0x68c2d88a0b094e) (w 0x13ac2d382ab02d2 0x62416681ed108a 0x39b469f83651a02 0x6260438921122a))) (q (q (w 0x3bc07a8e4d1089 0x21c69f818906ca 0x36a2043c08714c2 0x37243f3418994ae) (w 0x23ca0f6c963058a 0xb3645488411b76 0x386c6438dbb0fcd 0x7b616681ed097e)) (q (w 0x1f9c73e8e830fe5 0x25844b182c50ffa 0x39f470a44eb812a 0x1ff43f38e411d06) (w 0x23422d3c095097e 0x24344208e7d1d06 0x7b42d3896109d6 0x34fc1b28e6d016a)))) (q (q (q (w 0xb320f6c095010e 0x1d6a275c4af0df6 0x141428184450a0e 0x16c625786fa8b4f) (w 0xefc2d88e1711a1 0x13a425784eb0b4e 0x39b404a81ed0162 0x7b60438d3f06ca)) (q (w 0x31b2275cc130c1d 0x24f416182bf0af2 0x267c65784191276 0x1be43c489cb0ede) (w 0x89c34887b91b52 0x14cc01c45a78b42 0x16c603781a90026 0x7b604381ed1409))) (q (q (w 0x10a42998ddb06c1 0xc402a85b1085e 0x20d42098e748b63 0x270c404883f0b62) (w 0x89c09e81331c1a 0x39b42a781ed0246 0x26020f6cd3f06ca 0x10742d384b70c62)) (w 0x2d3c227131e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(28,76472675437228434505547921),(34,113259361722383),(48,1835103),(66,111838108835818465202454612),(67,5030631862444605782050012257853534),(79,83568722632727),(87,118477903405421912725274630),(99,574459795310133834048288792727),(111,123615100178952994481725446),(118,14955417426364607916704153666395979791),(125,212523165492200682788326650029407069528578917757329434),(126,16711598134),(129,14832607381),(146,123155772473377),(155,4868288383326301690490391341236286),(157,1135011021960085660),(171,111234457600773039487164461),(172,14905419600110310195234),(188,10846928735012546469894),(189,10847144907794660253702),(190,10847144912192706764806),(196,4665414769686774747520169641631776),(206,1135011021960126620),(208,516126),(209,126455515504777),(210,9150666051479267893455),(212,594274089419844137426158207116),(214,534850549165912247018506551433),(215,1040455771153162409),(223,19949416053143706691321862),(224,1342130966160048171),(225,1342130966965354539),(226,842269349196734606),(228,124806315221163),(241,1013428126947156118),(244,1026919682966642856),(245,103915594293390),(246,41210936217145001308602620468915871838),(248,9298240006268235931823),(250,138554573168781),(265,792729752825872427),(282,2271877479334687806636249575604240),(289,131953275027600),(290,7969961829225159319755),(293,247607957310063223078939590662),(298,93694038682141518159069203),(302,163425616602537183590800834566),(311,423370803787333661),(312,1819518574713471015),(315,126034796609696959604080660),(322,544757696257672149703024877708),(323,16443482301),(324,623995531137845708197954027668),(334,9298262511619103187123),(358,569518311391092138006771138582),(361,136901614280855),(363,103366643802266),(369,11584825526706189451290),(370,1414163272303001642),(371,1414163272303001626),(372,1414163272302936090),(373,1414162721943142426),(390,247606446115881701997610811420),(399,1135033563759697991),(400,3948067154217207840806),(406,1396148323769171990),(407,10551947470165694996494),(419,1040432681274720431),(426,14794739153262386675778),(434,95663820357678),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504451858438),(450,8486466158589753508040),(464,131957033476281),(465,5132014197181727406853657904464020),(470,1486237360290627659),(471,1486246156383649867),(472,1486246157188956235),(488,1139528365683449910),(493,76171182140359338062487722),(499,11745468561),(509,14832787611),(510,8265118744350733107257),(534,119861197455510),(540,8892357580805304287377),(547,247615514129579597174357114886),(555,12470404365078758055954),(566,136351656902713),(576,73752592536779443454320793),(579,10322970482954607051452212421943792951843394674694),(602,1117015863091470423),(609,2434136767347830231678982132613144),(613,8412728729038447386839),(618,1026944424662892697),(622,1117015867454570701),(624,1117015867454570648),(625,65894352798847585355022358),(626,9150593986187239162008),(628,1753174),(629,279805884528897659534250999840),(636,66801232180508277658476742),(637,76169300347255247863120028),(648,123314123386407213708361757),(655,1139536064883155144),(660,1139536065151606984),(662,1139531116141191322),(665,1139536064882999453),(667,1135028616763613340),(669,2028481148238286051867616646258717),(670,8412701700842472407194),(671,12987052816778052313120),(672,240188175866973202366140203030),(673,32342566113846465032241174),(674,12765628834750780792858),(676,12322888959833724805134),(677,10551929453568162258958),(687,8412701699742960402574),(694,194620672491619),(695,1884387),(696,1917155),(723,299615645461932319829003722784),(724,13208413748962376736809),(727,13282160193960348811304),(728,42041703709566067126970707948768272529),(729,13282196226605859799080),(730,1121528813870399654),(731,1085494518957662409),(732,123616354679158742481960994),(736,616567892894588971334980010152),(737,1117020816129196200),(738,9150666051479267508390),(757,32947139713123221101887532),(758,1639371844329504812),(760,1085496717511073962),(761,1085496717980573866),(764,1135039063399416012),(765,193138595101796551330933891078),(766,1135039063399170220),(768,129206509232294),(777,1135036313881682090),(778,8892398111550401233038),(779,123617129618052972596756514),(782,132505044115611),(783,1035927981598662798),(785,11142315338119512449038),(786,13355924640160543039530),(787,1914089222441812010),(795,13726043988679308247090),(796,138555110105300),(797,138555110105268),(799,16174022686),(811,13355929156955920621615),(815,1121496924475826326),(816,76171182131347188388020378),(818,8265069139324829949967),(819,28454928446),(827,1751936541212688390),(828,1035945575932575886),(829,1769950939722170374),(830,1787965338231652358),(831,14315123789751604543522),(832,1823994135250616326),(833,1842008533760098310),(834,15089887040847405711394),(835,229255959691314),(836,3449143),(837,34156139261155254525624352),(838,3514655),(839,3547451),(840,27716730942),(841,3186959),(844,3318031),(845,3514641),(846,3468267134875634810894),(848,3514649),(849,72537467858963638821994502),(850,3514653),(851,3383583),(852,2842911),(855,1117015865104793657),(856,3468267126628559273998),(857,14499591230488700059682),(858,14647165183078376472610),(859,14794739135668052885538),(860,14499591248083033849922),(861,28991799358),(862,113811198918822),(863,3186983),(866,3186987),(867,13318999609771288756258),(870,3383599),(872,16624574905800796888285198),(873,614054529363309102048473317400),(875,279805883901564223847603159054),(876,113813011087505),(877,203421664428114),(879,3187043),(880,3383607),(882,13960339654),(884,3547447),(885,2434136757675242939008448914014232),(886,3350841),(887,3383611),(888,3416379),(889,13208332681418425950255),(890,247606446115877198397983440924),(891,10551929453568162258970),(896,3547457),(897,3468267139824309649430),(898,247613398103517356855681761286),(899,3187015),(900,14647165200672710262850),(901,3219787),(902,14942313105852063088706),(903,15052993570294320398402),(904,3252597),(906,3318087),(907,15052930516600733884422),(908,3187019),(909,3318091),(911,3318099),(913,1080943078694838302),(914,3481935),(915,3514703),(917,2028478670243140771177216585777168),(919,129207382007962),(921,10551974509357457203214),(923,1589820702147141702),(924,4219253764885110406635521900691482),(925,3449175),(926,3514711),(930,2892123),(931,104576031436796394391986205),(933,3514715),(936,247616118703174372530829410332),(939,15839551643),(944,114363102478407),(946,225331384312137681361747558431),(947,67133518578305132504567109716080394274),(949,8523422700980246069390),(950,2028404386888390116774549011972102),(951,3449191),(952,299615645240557876847072182304),(953,102816552444058),(954,2271889873848535090615370251567138),(957,1040432681274695830),(958,3416427),(959,3481963),(963,11806195462790361382941),(966,96218677321870),(967,986402131606118542),(969,968388282986971311),(970,3416435),(971,3449203),(972,53330340937759),(974,2454431560583041301546289728946210),(978,21542715454),(980,3449209),(982,8486488679886492393677),(983,1540281106246066198),(984,2028456387322359838346025126608914),(985,15089945614031377539106),(986,8486484158686758821927),(987,27918057534),(988,28186492990),(989,544987235649716256),(990,3800439155134609088574),(991,123616539322239865447612450),(995,1040455772025569454),(1000,4422095179084564351884643206029344),(1004,810742502202146832),(1012,65892213237748761236987928),(1013,28723388447),(1018,963870386016215063),(1046,1540281106246066246),(1061,1067478470241165512),(1074,75264635327071961598066839),(1075,500915750973232424705161973518060919259202),(1077,3394610784962370650134),(1080,1022431478515605702),(1081,423371354281426970),(1082,12765583798204147130397),(1087,931005871208383140415272714336),(1091,113811266068650),(1103,9150593984536695742522),(1137,129208053096635),(1177,8264925050529462878257),(1178,1639370194860736556),(1179,131953073455153),(1180,12322934001327489499206),(1181,196819561537603),(1182,196819561537571),(1183,125359158403281),(1184,113813011112078),(1185,1396148323836420134),(1186,91276186993368266130579473),(1187,120410483581073),(1188,2629919),(1189,9150621011627119288416),(1190,9150621011629736509529),(1192,423372453860212768),(1193,1292567181942718496),(1194,9150666047626010296409),(1195,10551947470165694996502),(1196,86447346669393527331102742),(1197,102816284008602),(1198,932357836364963985),(1199,1589804757080735776),(1202,1441184319573041169),(1203,8264979067335235330075),(1204,1026940026482163865),(1205,12215238719),(1206,1585320401054597151),(1207,109415461452963107158966287),(1208,355810211233259542),(1209,423371354281492506),(1210,4464634535077439062072),(1211,3579091739248066805792),(1212,3579091737048506679328),(1213,1080943081916342302),(1214,3481959),(1215,11584825526706189361181),(1216,36574286196931022201487422),(1217,1058466873409683663),(1218,100615380738099),(1219,74962256293719262832951494),(1220,8892339564757392293904),(1221,8412692695292820635790),(1222,1630427866859126826),(1223,36574175471425634928410672),(1224,1026937277300465809),(1225,1026937277166215368),(1226,3547423),(1227,1058448728514674830),(1228,269902968788123804504984715298),(1229,91277699689437103546294314),(1230,1135039063399309484),(1231,1441214006924009504),(1232,8855419025868775497821),(1233,28723363902),(1234,10588710347877613125646),(1235,113813010628679),(1236,1080949679992578107),(1237,792347517355601882278124781600),(1238,101167351095319),(1239,108205613165563492789141574),(1240,100948885029553636389298190),(1241,120960976576539),(1242,8855198355534348337206),(1243,1040455773166624934),(1244,120960977592518),(1245,1040440377856114857),(1246,8523422700980582056135),(1247,12322906976431257542726),(1248,91282533294896190184472590),(1249,15033565217),(1250,102266259095598),(1251,12483674175),(1252,111225640025567413313937456),(1253,8356652372349728772538716555444256),(1254,1013423728900579470),(1255,1396182408629731366),(1256,118211527385238),(1257,8523413693780991590574),(1258,10551974489564368805902),(1259,2629947),(1261,232747236229651964539936358414),(1262,86441664356061815668711446),(1263,1044962122311065775),(1264,16175071328),(1265,15100739608),(1266,28411970586423007132172302),(1267,1139513522008596634),(1268,1441184870067208224),(1269,3514721),(1270,2892097),(1271,2744623),(1272,747786514375139103323181146126),(1273,86322065391674),(1274,203423811911730),(1275,8412728729038447321295),(1276,1040449725382910154),(1277,1843230),(1278,3481903),(1279,11437814525719537303574),(1280,1026944424327389391),(1281,16913186911),(1282,1035930181158944918),(1283,2810143),(1284,2547999),(1285,1035928531555958934),(1286,423370803921633306),(1287,3800452647788931833870),(1288,3547439),(1289,792729753094307879),(1290,14351864157160289329175),(1291,1040432131183337622),(1292,9335079442422691348680),(1293,15100985398),(1294,9150593984536427307062),(1295,963869287847886934),(1296,14315123807345938333762),(1297,138550546104488),(1298,1058470169864003754),(1299,96218677297307),(1300,98967590600734),(1301,120960977592474),(1302,1491007),(1303,16644841592),(1304,12617998514),(1305,3579091739247529934880),(1306,13023680565607273906190),(1307,240188780772721977534689181728),(1308,1062978718233223343),(1309,1414163272303042586),(1311,2892111),(1312,3416411),(1313,1135044010933280880),(1314,2744607),(1315,114363102445743),(1316,255045873673483133110347685906),(1317,1044962120432017583),(1318,1040432130981970062),(1319,1040443126635159694),(1320,7896143326083057901743),(1321,1035947767908458579),(1322,138548934582331),(1323,1035930179346415677),(1324,1425471),(1325,13208413754460270542886),(1326,13651113082135461191735),(1327,614054529363309102598229131288),(1328,131948912320545),(1329,128649773473822),(1330,1053965465020031072),(1331,11031603344631304355874),(1333,247614002861602096447494873094),(1334,8265123215508995563547),(1335,113812004274351),(1336,8892375592454766067885),(1337,3481969),(1338,3468267126628559306774),(1339,262473513614047507931055063074),(1340,129206173802669),(1341,1135039063399211180),(1342,1080987070167130256),(1343,1441182670238515217),(1344,792727553399988360),(1345,3039543),(1346,4464580491881910616120),(1347,102816753819802),(1348,18777475348516194467834805788690710562),(1349,247607957051759260403119570950),(1350,2170465435547780508135207559380998),(1351,1693419986251063352),(1352,91277847263391892178780174),(1353,1117021357562339383),(1354,1630361895893024810),(1355,1396148323836420118),(1356,136349642858551),(1357,9150639005139001606187),(1358,1085492868750647503),(1359,3468267135425726201894),(1360,13960339627),(1361,15772434587),(1362,1058466322848465038),(1363,15772434575),(1364,11806461176817576706080),(1365,111225640025575111036100625),(1366,1139543212648317098),(1367,125908511481958),(1368,69823878640316744065187990),(1369,11806425144171730042905),(1370,15235408075),(1371,1666385743700254775),(1372,8412692696942356586638),(1373,3652689537967054798854),(1374,109411771653779054783848495),(1375,3948026603128125538351),(1376,1058466323049865370),(1377,1035946125889749142),(1378,131951059410991),(1379,1013428127551529110),(1380,14564376787),(1381,1040449725315760270),(1382,13960339611),(1383,1080992019110232231),(1384,8412710711340798935190),(1385,968388282987135177),(1386,120410617782426),(1387,1080963428250878096),(1388,1026944424662982860),(1389,916183835901998727114280198242),(1390,1026944424931451080),(1391,128107534688406),(1392,1914089222441615402),(1393,15680011712221449371662),(1394,119310837670039),(1395,106389641527148872540094481),(1396,1139539913039519898),(1397,1058466322915647686),(1398,6715398548333900587023),(1399,1080957378722119729),(1400,86441406115155582617075737),(1401,15235342503),(1402,3468402267056396288026),(1403,2028466290842674116885172300431366),(1404,127007620407462),(1405,14765744338),(1406,232749654376493142173167042574),(1407,916185040805901156987932467227),(1408,118207567044679),(1409,626466576730762747728709083290),(1410,15033368672),(1411,1040449725517127830),(1412,1013413832088191132),(1413,32039412254177977467813894),(1415,102815746965565),(1416,26296202859679909463449626),(1417,13577312604388730871887),(1418,1085494518957400233),(1419,1441182120080048145),(1420,126455716888743),(1421,16174727222),(1423,74962256293718162583183510),(1424,15975159621249294188566),(1425,8486475169637500305608),(1426,13577312604388260962351),(1427,12214730806),(1428,129207382007995),(1429,13208413754460270772294),(1430,824256049930616982),(1431,828762948696719399),(1432,94904624852840169098043423),(1433,12765561280205473407007),(1434,12617969311018801094687),(1435,57128644878783260614418486),(1436,120410617757883),(1437,11437373169657520209951),(1438,18777373921608059924081185396179214370),(1439,15839617250),(1440,1697891148406128672),(1441,8670983144970466771151),(1442,100949475365906288218857546),(1443,1058448728716075162),(1444,1040450275608510671),(1445,86441110967250403264249873),(1447,1950092727538876448),(1448,15772434541),(1449,9150404767373192331294),(1450,123615100291544634567647238),(1451,14315123789751940145186),(1452,9298240006267967611082),(1453,118761684787223),(1454,16617195862012337906097615151594356742),(1455,2028466291749552967052931537059858),(1456,136128068501605072126751667825461470355462),(1457,837770698043064486),(1458,122407096840658888262115334),(1459,113812742299790),(1460,252563344724350999822212415494),(1461,120960977551387),(1462,120960976511003),(1463,118207567044691),(1464,2028374673607142817089751238328326),(1465,901329760518984575619112189995),(1466,810743601982406719),(1467,1139531115805253786),(1469,203424885522482),(1470,33853944681719847509622818),(1471,2194747647783595354691221587901187902580497803234001551384),(1472,11806461196059500052505),(1473,120410886193306),(1474,74962256293719262833090758),(1475,534855084556336815274632355976),(1476,981903480452710598),(1477,1612398074985767010),(1478,1026942225639629000),(1479,792729752825061391),(1480,1121523315976626377),(1481,972895730301067417),(1482,1044962121573015718),(1483,12322848430735546228806),(1484,1630361895557636173),(1485,122105972343534686665277474),(1486,1085496717980950733),(1487,1378133375638200343),(1488,127008761258150),(1489,120960977551517),(1490,3813882063805303186184610490907454391804248095),(1491,129207382007965),(1492,102816552403098),(1493,1783483732595408971),(1494,1855517135095595040),(1495,103366643802269),(1496,129205234262173),(1497,127558852821063),(1498,12618036867212637823055),(1499,1040451375187288265),(1500,118761684885527),(1501,2564878374897926976313421726171295807277629471),(1502,120960977158219),(1503,120960977649876),(1504,13761721467540317995042),(1505,1026942225773822109),(1506,262473513392659557448776220706),(1507,1666395639304904723),(1508,1026944424931295389),(1509,66499000730108219589451930),(1510,102266863665302),(1511,1441253589745270816),(1512,1540278906014392339),(1513,1121521666105204940),(1514,1121523315976560841),(1515,990912328907784394),(1516,9334894774494990540970),(1517,522471439153643582),(1518,911193692718559914615343013959),(1519,65288746528717261354746001),(1520,990912328505090250),(1521,986405979695833242),(1522,120410079993883),(1523,1044962122311327951),(1524,8486479672687237652682),(1525,1058466323519676623),(1526,990912328907743437),(1527,1612347497450889286),(1528,1441184319908610073),(1529,129206509420689),(1530,13726043988679308509266),(1531,114363102478481),(1532,114363102486726),(1533,127008023118031),(1534,14905419600110645796898),(1535,8412701696994047139994),(1536,6937391252185562137352696987500616),(1537,2069053383298060412922936460328966),(1538,129206576603278),(1539,114363102445713),(1540,1058472920455176334),(1541,129206576603281),(1542,1058460275534569670),(1543,1085485721589465289),(1544,86441553801713007995387935),(1546,9187564043226314367183),(1547,544759813907237043329574289551),(1548,14631510227),(1549,8523377666084021330070),(1550,100067437764751),(1551,102816485294234),(1552,9150404814659709632569),(1553,1139531114798727325),(1554,1085463728873414798),(1555,1058449279075868826),(1556,129208052957354),(1557,139100435644470),(1558,113813011087535),(1559,1035927981598785678),(1560,1085463728604979342),(1561,623991297499098544450279325740),(1562,29319919523412165397839901),(1563,1040428282691272873),(1564,5801308944722312811832458984415264),(1565,8523422699330979070151),(1566,16979460126),(1567,16979525662),(1568,9335079442422691332250),(1569,3732416481538330180594455690862609),(1570,1896072624640639014),(1571,8412701705241055846598),(1573,1121523865061097589),(1574,1657439569421631536),(1575,1026941125456511118),(1576,8486511180284925698087),(1577,10884029392041627942946),(1578,2072671),(1579,1053962166485147738),(1580,12685099187),(1581,15101280346),(1582,1666395640982986802),(1583,10551974491763392094230),(1584,13577312602188029493265),(1585,1035927981665935533),(1586,12987016787981905813536),(1587,927843788289327131),(1588,1080966175620202523),(1589,8264843959344266731547),(1591,96768768688283),(1592,6936818044912748806298),(1593,846779546095444138),(1594,6899915550115629490349),(1595,1040455773099507878),(1596,8375664084311025746090),(1597,101716571013289),(1598,842269349196808334),(1599,1080977169931051089),(1600,1135026963334570077),(1601,8486484176836822155414),(1602,13208620924441847455814),(1603,9150566928848098377817),(1604,15101018170),(1605,8265123232005697019962),(1606,297137347494716228791800496162),(1607,981903480452710550),(1608,1612347497450889254),(1609,7600878270131204579382),(1610,1035927977034801206),(1611,1139513522210095274),(1612,127008760971369),(1613,819754099772031039),(1614,100066027626524),(1615,1058470170803527855),(1616,1135030266030686301),(1617,102816149790865),(1618,102816082632849),(1619,1026944424327389329),(1620,842273747780321437),(1621,8670996655768945770638),(1622,13577348635934797389872),(1623,13577348635934797389871),(1624,12064621012759039246370),(1625,3948013103325701980174),(1626,86441553675605619815735313),(1627,990912328639144093),(1628,1058466322915647630),(1629,1013423729169260689),(1631,684613670324084766),(1632,1080981022584717456),(1633,1135035755065368651),(1634,11812593830),(1635,16443457747),(1636,824241750708305944),(1637,65288783476248604570755208),(1638,927841582420713487),(1639,153825742750172195952898288667683769876514),(1640,224307486441571),(1641,1135020365459497041),(1642,11812593819),(1643,1135043460975173737),(1644,1040433780853498025),(1645,1035941169831927838),(1646,986405978688929935),(1647,66497856869815823421874316),(1648,1116991675178483832),(1649,1058472370632253585),(1650,129665559276916373820473366),(1651,13355924648408021327914),(1652,1058449279075877039),(1653,968375087236792473),(1654,1666395640378908759),(1655,8412728729038313152669),(1656,124806650757288),(1657,8412557571359201657000),(1658,138554908500148),(1659,111613048217770),(1660,13872496542763753201720),(1661,13651032017341363142683),(1662,123615100178952994213257234),(1663,990912328102273181),(1664,9335079424828693086362),(1665,68915671624569631903293594),(1666,9150666051479267631279),(1667,3357663246472329019406),(1668,2292159898610742275262896285294626),(1669,2039838),(1670,103366643761295),(1671,846779546028294310),(1672,1053941280395296874),(1673,1058470169796796582),(1674,1040432130981970075),(1675,968374535332282392),(1676,8486430115490425069607),(1677,981870484633411611),(1678,1035947768244101210),(1679,8265123242997524987979),(1680,11437373169657520111647),(1681,8633913996085943459883),(1682,85768014356507),(1683,6862891406993494630427),(1684,74961665921321318558793817),(1685,1035926881885814886),(1686,1906744597028558015456429025345550),(1687,6936696433977169445009),(1688,9150620988537844391975),(1690,11437526291494759424041),(1691,27586958531725566733702461551460960173513735553030),(1692,423371354281533466),(1693,11806425148020893278240),(1694,41875225666782005104206695762565955729),(1695,63),(1696,516143),(1697,827014676888993628745944915982),(1698,1540348726412509251),(1699,126454038577185),(1700,8744693534779314937998),(1701,6936696433977169379421),(1702,4464621024276342235168),(1703,129204428857489),(1704,1950125162796302374),(1705,16174989398),(1706,891425031574052344718489354278),(1707,5111781310923741719589952030228536),(1708,3367551376800435427685103380448792050972033058),(1709,117570471193471488694116358),(1710,16616688732437931716369072554770653190),(1711,14942268070955837972498),(1712,1855517135364096048),(1713,61479228956678916948735770943967002658),(1714,9298240006267967332527),(1715,122406174417886809864421391),(1716,963870386016665623),(1717,129207784661162),(1718,6126025544605040431963892701560870),(1719,127005875372207),(1720,8670996659618042208458),(1721,129206173704365),(1722,1666390692912054322),(1723,2454441465010640245104871706296354),(1724,10847144907794660253719),(1725,1639371844329496620),(1726,936862535235256395),(1727,851232010780672032),(1728,123324084731792556202295315),(1729,3948067154217476276266),(1730,837770698043023529),(1731,1010267275345448851108805279782),(1732,103916131229862),(1733,86441553765684210439553055),(1734,27716730939),(1735,120406858768459),(1736,1116992773615460380),(1737,8412557571358597644445),(1738,127558851551271),(1739,423372453121941519),(1740,11806195461140087308305),(1741,8486484108109022879815),(1742,113811198918825),(1744,117269494108169190139822114),(1745,9298262516566905512115),(1746,708130115142863273691581767702),(1747,824254950418817166),(1748,4169387533112218869792),(1749,32039965665507388009103366),(1750,74962256293718160435437736),(1751,38883083195079567191046512832002916383),(1752,123616354679158742280585245),(1753,12027736552154121953286),(1754,1116992772810154000),(1756,1967626492090249233019706968113183),(1757,28413114347620815381717014),(1758,206716307021912),(1759,20106601885204116591857458377887522850),(1762,6491118844266153455190125421264910),(1763,8043744286519219970071),(1765,129660651740331165289259022),(1766,29319919523410516331724826),(1769,8707655931444491026493),(1770,6863008500583537827867),(1771,66498483964537087903039633),(1772,584374197137547170308611612812),(1773,66498779112442267255906444),(1774,66196547657538609962229900),(1776,136129065544313701107162930590431700123682),(1777,69521278110874938382991407),(1778,623992510446745271838536351782),(1779,7674566196924947480712),(1780,1058472370632253615),(1781,13208332681419566997542),(1782,851283145185796126),(1783,1117005969499996217),(1784,75263491412736369298186390),(1785,1783487032405360684),(1786,29319919505397218072313888),(1787,3579091722753446117405),(1788,539769061058762446553242501160),(1789,2028456387020017684960776139456518),(1790,7018293135022669957784852675117087),(1791,13208350699117684908079),(1792,139103925305450),(1793,931005871798895159290219675704),(1794,8855491099955487432747),(1795,10552672637127210827790),(1796,927843781712404495),(1797,1135024761962504281),(1798,10201341985),(1800,1080962878159519856),(1801,8855473044873370263623),(1802,9150512885652569923662),(1803,34155733495850322625019936),(1804,5801363423756554586020167551287327),(1805,9150422813660022513722),(1806,1135043455740551257),(1807,871585957584250565214289461280),(1808,7140032177226189380179673486180384),(1809,56826155070416369027842188),(1810,1058472371437617359),(1811,5801279234161369737517631954739222),(1812,1135026965347295259),(1813,47524931347453296399949773378207080470),(1814,623984042947808946826619641878),(1815,47524322875161557932398246693529968662),(1816,990912328639266973),(1817,1135035761440448555),(1819,127008962789574),(1820,76171182131336742020923534),(1821,1040450275608486038),(1822,129207784521915),(1825,36574175471425635465281592),(1826,65289927187904618030137497),(1827,8486470650093142130841),(1828,140212952428083887964033207506511904194578),(1829,708167594684214036332414230550),(1831,1040455771018895529),(1832,623984044792641006026814373920),(1833,8855401009271242760281),(1834,8855139796093801996316),(1835,8356976753445289605616508563341344),(1836,1135030265761964121),(1838,15975362285431414972430),(1839,74962256289154081695137822),(1840,9150666047630171045977),(1841,13208765064919227703399),(1842,106389641527148872540086289),(1843,916183835901998727114280231015),(1844,111612242813070),(1845,11142342361366476963878),(1846,138555110064225),(1847,916183835901998727114481557607),(1848,103369909774515534557806662),(1849,1026941125121343645),(1851,4665253824485124755385264623706145),(1856,1035948324442390606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501163,get4 s2501163 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501163 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154430485c910cd 0x12dc2d084f709e6 0x127c274463d8976 0x198a34fc4a7095e) (w 0x6a40f780130a66 0x10242f1807300de 0x1a443c4898f195a 0x1c345cd899e8df7)) (q (w 0xc0c1808509083a 0x25dc4bc8dcd0df2 0x37447986911b52 0x22a448588bd10b6) (w 0x34fc1b281ed0b4e 0x3c40c4475b810e 0x21c0f685a70eb6 0x13a20c4cd3f06ca))) (q (q (w 0x624257894d1c8e 0x21c1b2854f0b4e 0x18bc37d41899a7e 0x3dc420883f1cbe) (w 0x89c2a78e0d1386 0x624099812306ca 0x747368d3f010e 0xd922d3c1ed0046)) (q (w 0x3c440446fb9cee 0x1bec099813d0b4e 0x62669f81ed0312 0x1f418186a31c91) (w 0x381459882e904d2 0x244c460885f124e 0x22b407586bb0d1e 0x169e0a285b083db)))) (q (q (q (w 0x25b451989551342 0x1f7c0f68c0b0812 0x1ccc65a88d5008e 0x153c47b8e191b76) (w 0x1d64456891506ca 0x16c64d1868d0d22 0x134104858907f1 0x249c70288d50baa)) (q (w 0x1a8e1d283c3077e 0xc146fb81fd10e5 0x31a437dc825023a 0x16c435185030a4e) (w 0x1c9c508877d108a 0x268c35d87b70d1a 0x34fc73688ad06ca 0x16c60c48921010e))) (q (q (w 0x4740238c2903d9 0xd9447b884514ea 0x1a34014802b01ba 0x21120f6c9211346) (w 0x1a340f680f10df6 0x37445683651346 0x21c0c48d3f0b62 0x25dc222869e810f)) (q (w 0x7b641289a110ea 0x21e0c48a61010d 0xf402986b10f89 0x62604a82a3041e) (w 0x236c40b850d18c9 0x1ecc28845b1918e 0x22cc40a841d0d47 0x25e44bb8dbd10a2))))) (q (q (q (q (w 0x1bee34887a71c2e 0x22d446f86a318c9 0x1a8e463881710a6 0x5a40bf8a5b1a55) (w 0x1a8c25182ab06c6 0x1bec25384af0976 0x6241a082af057e 0x1be43ac876f14de)) (q (w 0x1a443dc821b0466 0x33120c4c1cf12a2 0xc540c446a38436 0xbf417f83170622) (w 0x28820c4c1cf05f6 0x14420e85090d26 0x385c4bc897715ce 0x2f3237dc6910eb2))) (q (q (w 0x32b23adc4a31cc6 0x1ecc342895103ce 0xb0c15f846f0e1e 0x24ec49e8e431302) (w 0x1ee43b787890b42 0x1d7e34887a71b7a 0xcbc37d80050599 0x22f4454884111e6)) (q (w 0x36f420c841d0ebe 0x1a443d3897912ee 0x1f9a37dc9a30d1a 0x1e2e04a80b11c56) (w 0x1f9c70d8957190d 0x2f323d5c0950162 0xb9a3fdca5b02d2 0x272c03e87b30602)))) (q (q (q (w 0x288438785510cee 0x3ac0028dcd09e6 0x210447982cd065e 0x216c45e890b1152) (w 0x128c22283630ff6 0x12ec27487ab0d3e 0x129c25784bf096e 0x1d2c34686910df6)) (q (w 0x1dbc35d868f1346 0x3a0428146fb8f72 0x106420e85070ebe 0x214e70b897912ee) (w 0x1114400856b15fd 0x140c28083a50786 0x1f9c70d852714ea 0x1a3404a80b10f16))) (q (q (w 0x1edc3ca877d1346 0x1ee43b7875b0f17 0x12bc27484bf094e 0x31946c789388eb7) (w 0x11641b18b0311a2 0x2534058869f0946 0x12bc274875b121a 0x1c9c37d8853094e)) (q (w 0x153c34889a30eb2 0x35aa0c4c18903f2 0x624736475b83a6 0x1fea0c4c0871a7e) (w 0x1d7a3fdc7b90ede 0x25e44bb8419083a 0x25453a8cc88ebf 0x16c633c85b090a7)))))) (q (q (q (q (q (w 0x15d431e8d1318ad 0x296c59581690ad2 0x127c251844506c6 0x12bc25f88530b62) (w 0x1dbc49d875f094e 0x1ee43ac87890e96 0x16c62d086911346 0x10242098acd11a1)) (q (w 0x23cc2868a330c7b 0x3bc07a85b11042 0x16c6011802b01ba 0x214c25183630ff5) (w 0x129c25784bf09d2 0x185c3cc475f8ebe 0x8b44108a570a22 0x28cc4e580f10462))) (q (q (w 0x22f442d86910df6 0x3743af88411216 0x1d7c31e89790976 0x21c0fc8d3f0b62) (w 0x25d20c4c18901ba 0x4cc40445b1858a 0xc5c5d74617827a 0x34bc30b463d8c2e)) (q (w 0x98c13d827d0246 0x12bc09984e28df7 0x1d7e099883489c7 0x11143fdc5270a01) (w 0xa9c04a848f09c6 0x185c2a789c30df6 0x268c39e84e9095e 0x13a42578e43055e)))) (q (q (q (w 0x163c5808e429277 0x2f341538169055e 0x1ee43b785a10df6 0x383431e893b0162) (w 0x210231ec54f1386 0x39b431e86fb8266 0x18f60c480871a7e 0x138a49dc0ef0c2d)) (q (w 0x442271c4e9012a 0x59413d827d0746 0x383409182a704c6 0x390c15784e30c2e) (w 0x20c213dc4e9095e 0x924099833912e6 0xe8e70682af19d6 0xd8c10d8a130b1d))) (q (q (w 0x129c2aa84a30c1e 0x9ec05883a31c86 0x1a443dc87890ede 0x3c437d8e0d0b42) (w 0x8c014893b0c2e 0x39b431e80dd003a 0x9ee0c480871a7e 0xe8e2a78e6112ed)) (q (w 0xbfc0bf86a312a1 0x138e0e782fb1a02 0x39c423785b11005 0x25e41e683ef0ea2) (w 0x1cf448988c112ee 0x1a443ac853f1346 0x12fc3c58e608aab 0x140c1df88d50aaa))))) (q (q (q (q (w 0x255c63488f70a4e 0x25408d89dd023e 0x268c34688450a9e 0x1d2c0f64555915a) (w 0x7b647b88ad1346 0x1a5c6fa841f00a1 0x28c341867d0e1e 0xc0c3ce45b1800a)) (q (w 0xb145c08bf1150a 0xd1231ec6910df2 0x17c20f89511b7e 0x384202fc6910df2) (w 0xe4039808b0476 0x1f7c01881450212 0x102431e880300be 0x25dc4bc85070a12))) (q (q (w 0xf448988c110be 0x1e742e6858a8d47 0xbac18183010382 0x13dc03e836312e6) (w 0x111436586830946 0x398434f870d0e1e 0x173625384b70976 0x373400281ed0d46)) (q (w 0x23dc6dd80eb0e66 0x230442f81f90a9e 0x268c3a5868d1226 0x1ee43b786bb0d1e) (w 0x7b648a84e3115a 0x2884002807d0ced 0x317c287811d12e6 0x217c4128c69060a)))) (q (q (q (w 0x1a3442289131182 0x1ba351c8ad1346 0x200c3c5c1450026 0x11bc1b08975058a) (w 0x1a8c07c875108c2 0xeec46a8c7f0a7e 0x140c01383bf0042 0x25e42838409079a)) (q (w 0x245448988c112ee 0x1a8e27386910eb2 0x2b6c2b5875b124d 0x1a8c2538e610ade) (w 0x1dbc271855503da 0x153c3db87b90f2a 0x39b44228921122a 0x7b613d80871a7e))) (q (q (w 0x1dbc04a84a71ccd 0x29d44bb89270f2a 0xe8c2f087b70f72 0x3bc07a89a10ade) (w 0x9ec42289211a7e 0x7b4014802b01ba 0x59c17f8cde8747 0x4410d823712a2)) (q (w 0x1f7c0a2806f00e6 0x102431e805f1006 0x25dc4bc85070a12 0x245448988c110be) (w 0x25439980050b9a 0x1a343a5868f0ede 0x1aec3dc8a751b9a 0x217c0fc854f1346))))))) (q (q (q (q (q (q (w 0x3dc45689131182 0x7406e884511ee 0x76c54545558046 0x21cc15f82c300fa) (w 0xc146fb879912e6 0x142aa80f1104a 0x268c53a868d023a 0x21c69f83a3115a)) (q (w 0x248448988c110be 0x7b406e827b108a 0x5640028680810f 0x9ec530808683db) (w 0x18dc2f38bc0810f 0x754494856b0ba2 0xbec1368249036a 0x1e5417f899f05f2))) (q (q (w 0x1edc6d486f90efa 0xca448b88610d22 0x24644988d01031e 0x63e496887d1246) (w 0x11a42d285a31bc1 0x1084573860f1466 0x9ee34887890eb2 0x25c1608a491a6d)) (q (w 0x11c46b85a7100a 0x211c4ac832f009a 0x246448b88c310c2 0x24b443e82270652) (w 0x23e445783010606 0x218447c827b0fc2 0x268c34689171186 0xc0418186bb1422)))) (q (q (q (w 0x22bc6fb88271b52 0x1a4437c899f044e 0x9ee43e892d0652 0x24e42ea8589153d) (w 0xf0c46b89291536 0x149c28183a5077e 0x1c9c3be882704f6 0xca44d187b71bee)) (q (w 0x22bc496887d044e 0x21c0c789231262 0x9ee1958846831f 0x83c0bf8d011261) (w 0x86c11987e100a6 0xbec17f827b12a2 0x73c043892d1232 0x99c684427b831e))) (q (q (w 0x37344b9841d08c6 0x30d443a834112ee 0xc142868df701ca 0x268c3a586910df2) (w 0x169452f40e5864a 0x1084573860f0176 0x13da05dc7890eb2 0xbc33e83a500fe)) (q (w 0x1f8402880310d2e 0x92450681b50176 0xcbc04a8005054e 0x164423895901d6) (w 0x63c0fc828b07d6 0x209c4d1874b0d1a 0x230c48b88f901ca 0x2544180830310c2))))) (q (q (q (q (w 0x1a4437c8345055e 0x22bc192892d1246 0x2a2205dc08704f6 0x3194307850b0a12) (w 0xc0405d88d70826 0x230c43089510606 0x1a443c48759122e 0x22bc192892d1246)) (q (w 0x2ee04388f904f6 0x71c35a826519c1 0x1446d382150d2e 0x7e448b886107d6) (w 0x2d121d1c7e100a6 0x268c3938df516c2 0x1a443ac8c650a12 0x27441cd807088c7))) (q (q (w 0x118c27484a30706 0xe8c46b8e17094e 0x25641978095000a 0x1f840298031108e) (w 0x86c119822d0462 0x23e407288270176 0x63c48b88c310c2 0x22bc19289a30d1a)) (q (w 0x21c496892304f6 0x246402c8c4e8177 0x39605d8087031e 0x128c423809513b9) (w 0x2d141f984e906c6 0x22bc4138503074a 0x1d421d1c5070826 0x183430783d30b46)))) (q (q (q (w 0x14c734850288c7 0x118c10d82330fc2 0x141c23483a301f2 0x104c70b8c65094e) (w 0x2ec27380e511ae 0x1d643c4868d0e4e 0x245c46186911346 0xc940c7892d1246)) (q (w 0x2ee043827b115e 0x13ca072c3030d09 0x268c3a5897716de 0x29d40548486831f) (w 0x245c461886111d2 0x29d404a818e84f7 0xcac286827b031f 0x3d4423882711f2))) (q (q (w 0x374043892d01de 0x12b44bc427b8176 0x142438243a3883a 0x25646dc80a90146) (w 0x218447c8dcd108e 0x1a3406e89171186 0x22bc19283a31346 0x8b411886d28747)) (q (w 0xc146fb89730f32 0x3c4423882715e2 0x23a44d1868d0746 0xe8e457832501ba) (w 0xc9406e818f108d 0x2ec13d83a3115e 0x21c47c828b125a 0x25e41c48a6a88c7)))))) (q (q (q (q (q (w 0x5a425385911c2e 0x24a42b58bcd15b6 0x1edc3ca8483122e 0x1404a87b90ede) (w 0x36ec4d1868d065e 0x15bc2f088af064a 0xe8c014802b1246 0x1424145892d04f6)) (q (w 0x23e423188470a16 0x26121d1c0870176 0x29d43cc8973012a 0xc144238463864a) (w 0xe8c07888af104e 0x2ec06e808704f6 0x9ee09988468177 0x3202043c0870176))) (q (q (w 0x11fc08740bb8cd6 0x1d643358e1e8747 0x1e9453f44878d22 0x19ac42445558652) (w 0x2b0a2d3c0870b13 0x17cc27d45cd9906 0x75455682fd05f6 0x320440f84e289f7)) (q (w 0x55431646978a1a 0x1c3c34186a382a6 0x20b405480a306d2 0x1cf435ac44f0f5e) (w 0x1ea46de87970da7 0x156428585090f72 0x1c12399c9a313d6 0x1e9605480a30712)))) (q (q (q (w 0x1ccc42d87af105a 0x1ea46de89790e7a 0x156428585090f72 0x35146a989a313d6) (w 0x13a2399c9a30e7a 0x29643998805895e 0x249448684e28e67 0x138c475487d8656)) (q (w 0x142c43e86b511c2 0x25dc6a28dbd0a12 0x1e5c3d489a30e7a 0x1ccc402832b0f72) (w 0x23ea399c5a7010e 0x253e04388058cd6 0x138c47d47338e66 0x75455688fa89c7))) (q (q (w 0x12fc73787e892ab 0x1e5c05d8977094e 0x1ee46f18daf0ede 0x208a05dca5906ca) (w 0x38c3f288211cde 0x25dc0c784a7097e 0x1ee43b787970d2e 0x2ec2b784fb0656)) (q (w 0x1ccc2d3808709f6 0x35fc17d44fb8ade 0xe9419085d503f6 0x1df4202840306c6) (w 0x310a34bc56b0f6e 0x1fa61128555055e 0x2a843f180550d2d 0x1c240dc8df292c3))))) (q (q (q (q (w 0xeac29f85cf0baa 0x19ac462896111b2 0x268c4f585ff0ad6 0x24aa4b0c7b70efa) (w 0x19ac49249638cd6 0x1fa44b18961130b 0x36f4284850b0812 0x1ee43d4897712f2)) (q (w 0x1a5a4b0ca5906ca 0x385421a86979542 0x1ac44b887c1007a 0x15ac56d80950162) (w 0x129c3dc87970ede 0x19ac25f892b0fd2 0xc4c239810e9343 0x2f7c679845d08ee))) (q (q (w 0x2c40a28a0b093e 0x24344a687db0062 0x258425387e91342 0x21c2a78a5906ca) (w 0x258627d87330b4e 0x34424ecc0531849 0x8e40b483630642 0x29bc6ce8219080a)) (q (w 0x102443e848700b2 0x73c4ec8ca912f2 0x282e11c816690fb 0xf410c821502fe) (w 0x25405886b10ffa 0x29bc6ce8a0a8ffb 0x11741ac835f0706 0x12fc3fe849f0946)))) (q (q (q (w 0x21c195887d094e 0x73c65487330b4e 0x201a43ec4fb12c2 0x121c5c080710022) (w 0x1c2243c6910df2 0x191c5dd8e1d0022 0xbfc2438799055e 0x17841e080211762)) (q (w 0x16042f981670c22 0xd9427d8ca90bb6 0x1ccc309821514b2 0x15bc55381d5155a) (w 0x121e2d3808710fa 0x25456d8c191585 0x13ee47988c912e2 0x13ec20480550d2d))) (q (q (w 0x23d44d0856b12f2 0x1ee43cb876f010e 0x23cc19587e90fa6 0x25542d38733090e) (w 0x13ee243856f010e 0x17ce55386130429 0x21bc19588f109c5 0x121e24385a709f6)) (q (w 0xd02271c44f1ae9 0x2314619834503c2 0x2a144ba86f90a16 0x22c227dc69112ee) (w 0x184e19286118cd6 0x1a5e5da86b51069 0x2df40f384ed10e5 0xb0c2b586570baa)))))))) (q (q (q (q (q (q (q (w 0x24ac4318925057e 0x1df44588e3309f6 0x13ee4bb850b0f6e 0x281235ac0950599) (w 0x25450247338f56 0x2546dd88488fd3 0x21c3358a051162 0x21f604384870c26)) (q (w 0xc8434b8363148d 0x16c419749559086 0x1e5c36989a28b63 0x25dc28585090f72) (w 0x16455082188da7 0x1b4c4aa869702d2 0x1ee43cb89a30e7a 0x10244bb850b0a12))) (q (q (w 0x216c2d888a88d2f 0x36f43d786971082 0x1ea4284850b1a8a 0x25dc4bc868d0e7a) (w 0x12bc0fc89a30f72 0x18f43f345b189d2 0x18f6418882b1066 0x1ad431e8dbb0c21)) (q (w 0x142c28480950162 0xc84410463d92ee 0x98c13e810f1046 0xd1417f82af054e) (w 0x841b1821b12a2 0x5a42018405042a 0x17345e680591542 0x141c28684090c7a)))) (q (q (q (w 0x1be42d8897712f2 0x142c3ce42638d22 0x59c20482651466 0x78410a81c71542) (w 0x19243cc83450436 0x163c0aa834f14c6 0x1be43dc876f0b22 0x18f602c84b70d22)) (q (w 0x1a1402882c31b31 0x1c3c18183010d26 0x373423180051442 0x210416680eb065e) (w 0x216c45e890b1152 0x5a40bf835f0c7a 0x2f3422e836307d6 0x1eac24f84a30b9a))) (q (q (w 0x129c25f84b70976 0x1a4434686f904c6 0x184c2d881f91346 0x98e43e8087090e) (w 0x13a42578de91ca1 0x1424285805e859b 0x218c46287e31c0e 0x25e4346891b1162)) (q (w 0x177202fc9a312ee 0xf0402c84030c2a 0x387402f446383a6 0xb3423185cd0162) (w 0x98c0e98aad13b2 0x21c2b7861310fa 0x74c2f94263890e 0x118e19288b0859b))))) (q (q (q (q (w 0x121e11e817f0421 0x2f8a131c263129d 0x24aa2d8c2fb005a 0xbf412489251aea) (w 0x14042818445005a 0x25dc3dc85070f2e 0x98c4718d3f04c6 0x24ac7378e1c8bbb)) (q (w 0x1e5c70585f3924a 0x129c52c87b90ede 0x1e5c56d46138bba 0x1ee43fe856b0ede) (w 0xbf4492892b04be 0x34fc72c81cf1092 0x129c043854f0c26 0x98c47185dd097e))) (q (q (w 0x21222eec0870cd6 0xefc50280951c5a 0x17744e389c504c6 0x271c4bb85070a06) (w 0x2e2a309c2630bba 0x2c45ed84a30c86 0x249449588070ad6 0x1dbc2538505088a)) (q (w 0x2a5449546158f72 0x18541d289251c66 0x13a425f87b70efa 0xf0c2824615895e) (w 0x201c3c58cd28c7b 0x157c1b08a330812 0x7c2c085070a72 0x17842ec8503154e)))) (q (q (q (w 0xf0c5ce84bf0a9e 0x13a430a863d08b2 0x27142b78613095e 0x21c13185dd138e) (w 0xd041618b7c8a73 0x173c31982db0376 0xe945ed862d0baa 0xf342808503088a)) (q (w 0x1be43cb877d0a0e 0x1edc4bb89790ad6 0x22c449586910f72 0x17fc231892510c6) (w 0x25dc283872e8bb3 0x98c2ee85d908c6 0x1e5c2f945d9810e 0x1d6c69f87b90ede))) (q (q (w 0x176425384af09d2 0x19ac131856f0a72 0x190c5ed4263810e 0x25344008b7f0ad6) (w 0x268c346854f1c36 0x14e625f87b90ede 0x127a2ecca9d07fd 0x12bc25f87d110a6)) (q (w 0x32041b28977094e 0x177606e80ef14b2 0x117c2d380bb11f5 0x98c04380ef0bba) (w 0x13ee27d88fa8177 0x12bc25f873309d1 0x27144d1868d09f6 0x21c2ff80bb138e)))))) (q (q (q (q (q (w 0x27ac3f585a68177 0x98c0778c810ab2 0x127c0588e1c89f7 0x13ee27d84a71c16) (w 0x34fc640818f11f5 0x13ec22f80ef0b4e 0x37920c7c26301ba 0xac0c7867908c6)) (q (w 0x2ec011821902d2 0x20e227dc2630052 0x2654231811b00be 0x2540588e210ec6) (w 0x37427d861d0b9a 0xa405d89d9031e 0x395a02fc08704c6 0x17343d580b10d4e))) (q (q (w 0x12bc25f84e90c3a 0x98c01489d900be 0x17e0c780870176 0x22c452a8e3310e5) (w 0x39442048acc8177 0x2ec4e289d912f2 0x37401480f11a7e 0x2f3c722418f81ea)) (q (w 0x2764637814b0436 0x111429c80bb138a 0x1a4442986f90d3e 0x13a425f84a701ba) (w 0x34fc014854f095e 0x17c07a818f01e2 0x15bc5518263010e 0x8c33c405f84c6)))) (q (q (q (w 0x19ac02f40bb8056 0x4cc424405f810e 0x17c043866b0297 0x63e21a8c0a80bf) (w 0x20fa131c56b19cd 0x4c21c44638266 0x14c5408ddd00e6 0x10e611f89d90062)) (q (w 0x24c227dc4350809 0x17c04385398cd6 0x17762298dfa8b4f 0x2baa2f0c435128d) (w 0x21222f9c3bd0a7a 0x23622a3c8fb0a8e 0x2f8a2a6c8490a9a 0x91427e461381ea))) (q (q (w 0x18562b58b2a848b 0x151a31ec91d06c1 0x3d4281469398aa 0xefc5f046978776) (w 0x1ad628d8a028d3f 0x1532369ce371709 0x182a397c0610cda 0x146c2a64733844e)) (q (w 0x1e2e22c8a008a9b 0x33623cec02909fd 0x1a7c39741af835e 0x18448e8ad88f57) (w 0x116448e8a008fa3 0x1eac21287d1048a 0x18433680610e5e 0x1cbe1df8612848b))))) (q (q (q (q (w 0x18433682451405 0x916030866d0a8e 0x91204fc09f1ad1 0x18f22a3c0610a9a) (w 0x146c2b084f906f2 0x151c03085170a32 0x158c12244f9848a 0x91227cc4f900c2)) (q (w 0x1a4c27c80610d6a 0x9160b989ce80c3 0x248227cc24d139d 0x1b92122c895048a) (w 0x91443d451786f2 0x14660e78c2e848b 0x1a422a3c56f1545 0x151447d454d80c2))) (q (q (w 0x1f0a2b0c92b11b2 0x1f8a31ec12f024e 0x1d7c46546918086 0x1ad609989028d27) (w 0x210a3afc1331071 0x49c40c47ab8d6a 0x4ac3f247d19072 0xd5c1ac85348fcb)) (q (w 0x1840b9869c8ffb 0x1d7e3af88ec8d3b 0x23da3f2c1270fc9 0x20ea429c8c90826) (w 0x1f3a43dc8ed1b16 0x20ea43ec835025e 0x185e30b881b024e 0x238e41a84131089)))) (q (q (q (w 0xcfa4a3c2bf0cfd 0x2cac420494d844e 0x25562368344929f 0x1f943f381351011) (w 0x1f960938828826b 0x1a724b0c3291a75 0x5cc3e449a1809a 0x104c49349c58fb6)) (q (w 0x1841fc83f70756 0x86c17f8c72938f 0x11e459149d98682 0xd7c29a447988e6) (w 0x5cc44a435d86ba 0x26844224a039242 0xc324d0c921112a 0x4e43e24a1384ea))) (q (q (w 0x27641a24a3d9012 0x9ee13d890693b3 0x291e4458133105d 0x28f252bc06115e9) (w 0x11e422e463d8c7a 0x33bc5db4a3d9646 0x18408d4a599792 0x47e030811e8237)) (q (w 0x1572246c0610919 0x1842ac455d80c2 0x476030811c8ab3 0x13d2090c0610241) (w 0x18427944f580c2 0x13c603084f089e7 0x155a2adc0610ab5 0x184248455780c2))))))) (q (q (q (q (q (q (w 0x124e03084928923 0x13da247c061091d 0x1844e544f780c2 0xfd603083f49397) (w 0xfca1fbc06107ed 0x1841fc43f380c2 0x279603089e487f3 0x276a358c0610d61)) (q (w 0x18457e49db80c2 0x25de030897694bf 0x2b9a51bc061146d 0x1844ee4a6980c2) (w 0x1c0e030870293bb 0x1aea4bac06112e9 0x1843dc46bb80c2 0x1ede03087b68f73))) (q (q (w 0x199a4d1c0611345 0x184506466780c2 0x29ae0308a74941b 0x363253ac061172d) (w 0x1841b24a8980c2 0x2ab60308c0086cb 0xc824bcc06112f1 0x1845ed432180c2)) (q (w 0x9be030826e9587 0x2602519c0611465 0x184696498180c2 0x25ce030897295b7) (w 0x2afa3ddc0610f75 0x1844a84abf80c2 0x2b9e0308d8292a3 0x2d4a54fc061153d)))) (q (q (q (w 0x1846dc4af180c2 0x283e0308a0e95eb 0x373257ec0611b2d 0x1844394b0d80c2) (w 0x2c760308df690e7 0x36a2591c0611a99 0x18469c4b4580c2 0x2d4e0308d56969b)) (q (w 0x26c25b0c0611c85 0x18472549b180c2 0x2de60308e2e96df 0x389a542c0611509) (w 0x18409b4b7f80c2 0x13ae03084ea826f 0x155202fc06100bd 0x184043455580c2))) (q (q (w 0x6260308188810f 0x1dc25c2c0611c2d 0x1844c7477180c2 0x2e2e0308dba931f) (w 0x39925cbc0611b49 0x1842d34b9b80c2 0x169e6e589a280c3 0x28f25dac74b1345)) (q (w 0x8541b24bbb95ba 0x2f3e39e84909783 0x27e3fa809f105d 0x124a5edc21706c9) (w 0xdac2494a07940e 0x2f8e0de88f497c3 0x30061d58d4311c9 0x304e08d89571a4d))))) (q (q (q (q (w 0x289260cc043023d 0x10408f4a2583a2 0x2d6e5ad83f6984b 0x2962614c0310211) (w 0x12f43874a598a3a 0xd8c1fb44b98972 0xeac0de8ada9867 0x310e4f6855c986b)) (q (w 0x258410d8d6f06c9 0x72463b4c498686 0x4720e4c2370422 0x259607089651292) (w 0x1e242ad83d30c19 0xfda627c4190eb2 0x142c2ad4c55809a 0x9fc67a4c578816))) (q (q (w 0x9fe33482a7093e 0x1a0a636c0e10239 0x3cc6814c7f812e 0x32d60d38d849907) (w 0x1c124d2c9a5023d 0x80a65ec4650106 0x64c3b64cc98326 0x81c102807b0016)) (q (w 0x2654508811f023a 0x28fc2ad476d84da 0x29fe6218a7e99a7 0x323249ac1bd1269) (w 0x33246ac4c438336 0xd143b683429993 0x1e408d476d8e02 0x371203cc097017e)))) (q (q (q (w 0x196266fc7011422 0x2b3c155427f84fe 0xb44251827f0732 0x27ac2ab4cef89a6) (w 0x36a2abc4af1346 0x1aea684c109127e 0x349e0908d11932a 0x379a696c3e10bbd)) (q (w 0x7cc0884d2f80aa 0x1da699c5fd03ea 0x34e601d8109019e 0x177a69dc54d1ac1) (w 0xca45a24d438bea 0x351610d8950968b 0xfda6a6c1bd1419 0x28fe209855d147e))) (q (q (w 0x28da6a1c3b51a85 0xe5c5754a37844e 0x8a44a24d53873a 0x6142ce49459a82) (w 0x35862278a569aaf 0x13da6b4c73d1059 0x15ac4944d6b889e 0x1aa635484f69aeb)) (q (w 0x35fe39489950239 0x22b26c1c31505f5 0x1e042f64d8b84ae 0x363e01686129b1b) (w 0x365e0f381df05d1 0xbaa6ccc44f0925 0x35fc1fa42eb84ae 0x75e6c781d69aff)))))) (q (q (q (q (q (w 0x4725d6c54d1759 0x283c4404d8f8082 0x13ca4f8c9f11152 0x1cec6cc4d9f889e) (w 0x228c3c3881a9b4b 0x28cc5368a6a9b4f 0x2dbc60988a094db 0x304e09f855496df)) (q (w 0x156a6d4c7970f71 0x92459d4daf8a0e 0x183c2a687889b6f 0x36ee1b4858a9b73) (w 0x1c1c6dfc44f1559 0x370e119860c9b83 0x199c5d68a731391 0x48424583f89393))) (q (q (w 0x89c5d64dc58e4e 0x300660083f49b93 0x113c343c6870f6d 0x373602681209b97) (w 0x13dc09083f10925 0x2d3e5a786ba9b9f 0x375a570cae10ccd 0x252408d452f8a5e)) (q (w 0x5740b082409ba3 0x375e3bf86668483 0x30ea619cc330b35 0x264420184050766) (w 0x377e210855a9877 0x1dd26f0c4130ab9 0xa346aa47758332 0x378e39389a2851b)))) (q (q (q (w 0x2b8260ecc1d0809 0x29c06f4ae18756 0x13da06fc11d023e 0x37ce2278de58756) (w 0x37d644488851126 0x20d441c8df31085 0x2a5c3238a5c9be7 0x1d3437480ab166a)) (q (w 0x113c3a487970e76 0x1d2650889f08c8f 0xba400281bb1515 0x268c3468a6b023a) (w 0x1d3619287b70de2 0x297625484ad0e1d 0x4e609c830512a1 0xdac5e7cbcf1345))) (q (q (w 0x7841398a8a9bef 0x1e405f81970006 0xe08f80c1068a 0x288203cc4470919) (w 0x2e3205fc41b083e 0x3062018405072e 0x65e69f81270f0d 0x19b4139c0871209)) (q (w 0xe5e49781850cd2 0x7bc708441b8556 0xe5c140821118f6 0x73c687841b039e) (w 0xc1a04397872e 0x86402982468007 0x37441a0441b998a 0x49c6e88342883f))))) (q (q (q (q (w 0xbfc637821b1a7e 0x3bc41280dd108a 0x111e1cb809505fa 0x1f7c422812f13c9) (w 0x84401e80530436 0xbfc22382a30432 0x289a223c397012a 0x111c17b82fb0546)) (q (w 0x1eda1cbc1cf072e 0x21ac47d44479a7e 0xde406984e9012a 0x141c5e4851d0026) (w 0x22c29784d50ace 0x32ec1d2866d02ce 0x10cc02b840506c6 0x1e1e1df85368a5f))) (q (q (w 0x2da144c2fd0511 0x35414482a30f26 0x113c5da84f08513 0xb243c984e90fa2) (w 0x59c01682190512 0x2b741b0847b08fa 0x141c1ec80c10f0e 0x15c65d83a50cda)) (q (w 0x3062978d3f0866 0x12343c3c73d1345 0x13a43c787d1089e 0x159c25384cd09aa) (w 0xd8c69f852f0182 0x3062198057080a 0x2b32297cdd70ba9 0x13542b3478f8866)))) (q (q (q (w 0x12446e3883890d7 0xadc45749e5905a 0x10cc56680c0944f 0x32ec1db84d48183) (w 0x31ee69f8bac9517 0x11f41448d0f855e 0x4c5e4836108f6 0x2a84010821900de)) (q (w 0xf643c780c10cda 0x59c65d84330ace 0x15c11b821b1516 0x1d2435d40c18476) (w 0x206459988108513 0x1f444d543d99012 0x13d23a4cd3f1142 0x1d241ec878f81c6))) (q (q (w 0x1aec3db87011482 0x26ae42482af1a7e 0x2dbc1ec878f0fa1 0x1aec3db89951482) (w 0x21244d580d5012a 0x34fc0d481ef19ee 0x2f241b0850708fa 0x135400986730ace)) (q (w 0xb401083b700de 0x3043368433004e 0x2fda060c3bf074a 0x209a060c0c10866) (w 0x3ac45643d9824e 0x2c8435d478f91ee 0x283612b8a0c9357 0x2654102811f0e45))))))))) (q (q (q (q (q (q (q (q (w 0xe742214a8b9422 0x259619289649643 0xacc1818d5d0239 0x25444ca80a70562) (w 0x2fde35d86b1175a 0x285417383010cfd 0x356c6d04dd18232 0x92c6e88a6b0e06)) (q (w 0x1246d0c6bb0d1e 0xd145fb83030566 0x2fde2a686f90686 0x65414a82db0681) (w 0xccc0d04dd18322 0x35c61de8d708343 0x37826ebc6f912c1 0x67c4cb4dfb9c36))) (q (q (w 0x352705c1d1042a 0xfe2032c0d700ca 0x4bc61240d7809a 0x2f961d28be4984b) (w 0xb26164825f054d 0x2f6e10d822717b5 0x383e2c185810cc5 0x2542622cc450f71)) (q (w 0x331410d82d705fe 0x14c4e18d3f0046 0x282c10842d78546 0xb5a243c25f090e) (w 0x31843e242d78ce2 0x138c4634a0b908a 0x231e46488d311a2 0x38343fc812b1075)))) (q (q (q (w 0x299653289009c23 0x232a70bca41088d 0x366270cc83b12e2 0x282c41a4d9986d6) (w 0x34b61eb8d2c9417 0x121a70fc2271089 0x317447a4e21839e 0x368c1d1829c98bb)) (q (w 0x21dc2a1886e8747 0x123a2a1c86d10f2 0x268a436cdf714a6 0x394c482486f8652) (w 0x231c43684e890ef 0x21bc3dc873d0f2e 0x28ca2a1c5430652 0x125c59c486d8a1a))) (q (q (w 0x24ba2d8c0f50b62 0x89c46a4879844e 0x2e5c3538dd694a7 0x389e4b888d49baf) (w 0x38b64248e2b968a 0x29165cb8a4501ad 0x2e5e424897111b1 0x30a2717c669012a)) (q (w 0x48c30b89c301de 0x73c16b82189c6b 0x25471642d78546 0xbec17f8e2c9c6f) (w 0x375e6eb8e269c5b 0x34fc4228a371075 0x19a43378e36946f 0xbfc16b8d3f06ca))))) (q (q (q (q (w 0x1962713c02305f6 0xa7c04680c5053a 0x11fc26386589c6f 0x97c71b80b50122) (w 0x1bec4844e37853e 0x13a443787270a92 0x102421f835b1712 0x6c40d5838300ee)) (q (w 0x194c68185bf0b7a 0x140c71a8e370afe 0x19bc69f83650cd2 0x6c0118027007a) (w 0x185c09182d700b6 0x16e3388e270d26 0x2ffc06d8a3d0169 0x340c2df85bd0362))) (q (q (w 0xbec081857f0ca6 0x8c66e85428207 0x33740588e1099bb 0x2b942cd856f0cc2) (w 0xa1c0818659094e 0x389c091861700b6 0x924013802305f6 0x19bc151829f012a)) (q (w 0x16e16b86690ce2 0x41447f8b8d005d 0x40e30b8e0d1c6a 0x2362082ce2b146d) (w 0xbfc08188491bae 0x2102081cd3f05f6 0x4dc5824a37809a 0x40c07a80ef1942)))) (q (q (q (w 0x2c426784c70122 0x19a433880950c82 0x150a081c4a71a7e 0x4de2b780f51546) (w 0x414231c46311fd 0x140459c8507171a 0xbec33082ff0a86 0x135c26d845b026e)) (q (w 0x166c2b78103016a 0x19c404a84a715ca 0x40e69f83650cd2 0xa74717847f1c69) (w 0xd9433486711b46 0x1b2082cd3f05ae 0x340c01881b10356 0x48c30b89c301de))) (q (q (w 0x2b144a841378afe 0xd943348e2c853b 0x25433881371a7e 0x136e02d82d70cde) (w 0x2e3606e8a6b1091 0x19c404a813709b6 0x136e02d8d3f0cd2 0x16c26d81030cb1)) (q (w 0xa8c14f825f0492 0x16e08282d70cde 0x540d989a51451 0x270c1218ac5008a) (w 0x185a00acd3f06ca 0x545cb81231a7a 0x2c426784c70122 0x166425385b10a86)))))) (q (q (q (q (q (w 0x34fc1b280950cb2 0x1b44e140158ae2 0x320451941038246 0x2e2405a8e19028a) (w 0x102429e843f06b6 0x9404a8a8100e2 0x1c61c1802d003e 0x2a2c4d287911415)) (q (w 0x40c0388ac5008a 0x16fc2de81b10356 0x167c2bf865302ce 0x75400f802d002a) (w 0x9417682f30396 0xd94082805b036a 0x19c43348d3f05ae 0xa7c04a825f0492))) (q (q (w 0x2c1200ac66f0546 0x249202dcd3f1466 0x1ee43b7892b17de 0x101c2de8d3f06c6) (w 0x72c0ea802d02ce 0x19a400a825f004a 0x2c3a038c57f0b3e 0x21245358b4501ba)) (q (w 0x3282082cd3f125e 0x4120d8c0f501de 0x34fc1b28669012a 0x1c616b866f00e2) (w 0x34fc04a8b8d05f5 0x31c08441b383aa 0x15471b83e50486 0xbc19181670bfa)))) (q (q (q (w 0x2d40d982ef14f2 0x7d42b7859b06fe 0xf042ef8e3d0b02 0xa8c14f825f03aa) (w 0xb5c33480150cde 0x15414e40c780e2 0xc422141b39a7e 0x2504201802f006a)) (q (w 0x184c67a8864806b 0xd920fac6691672 0x19a469f82d7020a 0x2122082c0950cde) (w 0x2b340d8840914da 0x6c669f80f501de 0x19641d18ca100b5 0x19e40fa84090932))) (q (q (w 0x7c0168aa1080e 0x97c32082fb004a 0x1c42b88599053e 0x19c433480c70362) (w 0x7e04a82a3002a 0x7e00f82ed0209 0xa1c1ae893f0cb1 0x6a471b83bf1c6a)) (q (w 0xbb41898137006a 0xb5c334866f053e 0x5402a80ef0246 0x7c30b89c30062) (w 0x75c29a40358ce2 0x2a841ef80b108fa 0x43471181070396 0xc401a82fb1762))))) (q (q (q (q (w 0x48c30b89c301de 0x19c433482d7003e 0x2b2a00ac01504be 0x20ea00fc9b7156a) (w 0x2a8c330403594d6 0x1c623b845a80b7 0x22c44148c6d1091 0x416688832e818f)) (q (w 0x183a09bc3251715 0xe4462141b1844e 0x6860d08d2683af 0x22c20fac1d31499) (w 0x293405d42438cd2 0x1ac56642878052 0xf5c202429d99aa 0x276c41d429f880e))) (q (q (w 0x42216bc9051266 0x26b44b942ed81ba 0x164c56742ef94d6 0xc8e00a82aa85e7) (w 0x2fb2197c4450919 0x5845ec435d8a46 0xf9625785588747 0x3102191c3230549)) (q (w 0x3812221c35908b2 0xcc44cd447d844e 0x136e1958c24899f 0x302291c32518d9) (w 0xca473540c18292 0xd7e1af84428a87 0x2de2221c3251639 0xd6423c4593866a)))) (q (q (q (w 0x16c61928c3488f3 0x4e22dfc1511789 0x49c4b24139864a 0x1dd62bb87748c27) (w 0x2bd2143c023050d 0x350461c4865864a 0x25961a68cbc9267 0x37a4cdc1451a71)) (q (w 0x120c4f240df8666 0x17761a685dc8667 0x24d221cc1450871 0x3504545493583be) (w 0x14ee19a853a934b 0x337a195c32b0ed9 0x190402f476d8652 0x1a76198869c80bf))) (q (q (w 0x10e20c4c6410311 0x2c4677443981e2 0x26866a089a0935b 0x4724f2c64116a5) (w 0x254e020822512a6 0x33c2505c3630925 0x256a18ac3150622 0xadc417495b81ea)) (q (w 0x29e60558be094db 0x100a545cafd1a41 0x236a425c9411096 0x2ad660083f71b36) (w 0x13dc27880dd1a95 0xbce1cc82f295eb 0x1d621ccc6911091 0x299462246918a9a))))))) (q (q (q (q (q (q (w 0x9c29e4b059202 0x17f459f453d8046 0x21247148560963b 0x3dc00e811096a7) (w 0x1fbc16288ae81ef 0x2324075889c96f3 0x3ac6f24b8b906a 0x2cb60cf8b2c971b)) (q (w 0x28ca5cbccc311f5 0x25425e2c131082a 0x43430b4bd99a7e 0x8cc4e44be18246) (w 0x241c4a5887e97df 0x29b4423487f920a 0x289e51388809803 0x309644a82b71259))) (q (q (w 0x1f1261acb851259 0x20ea61cc8450466 0x13446a46658cca 0xf44ea4c45908a) (w 0x295652a88b093ab 0x123207bc0f70215 0x6143004c6d86d6 0x32061df8e728c03)) (q (w 0x15bc3168249142d 0x384c46a4cbd8ad2 0x224405588409987 0x337e01e83f899bb) (w 0x2772677c4131159 0x324c66e4cf58156 0x336c247848d166a 0x74c20d4c93891a)))) (q (q (q (w 0x24de49b89508837 0x349e17281db0b7d 0x34e63f382c5108d 0x303a07dc38f01f5) (w 0x2fe61bc8a9d17f2 0x185a69ec66d0c2d 0x37b45d74d4193f6 0x25425d7cd41194a)) (q (w 0x14a44244ca59872 0x2aa44944529907e 0x333c4944aa99126 0x16942d188611186) (w 0x183c30685770b42 0x15165da8544999f 0x34a30ac36b0c29 0xd12141c0d90506))) (q (q (w 0x34944084d41824e 0x346e68d88a101c6 0x234a692c3051029 0x1a346e24d4b837a) (w 0x368e0de88729b37 0x1f4a55acde31569 0x37544444dc5825e 0x1f7c097832a9bab)) (q (w 0x217c48988c1158a 0x329669f8ca49baf 0x21144238cdb129d 0x21140938824929f) (w 0x37b6113860c9bcb 0x23d446d861511e5 0x30d448348db91f2 0x12b42884c3591ae))))) (q (q (q (q (w 0x1c3a706c55b12da 0x11ac59585e50716 0x168467c856b0c12 0x19fc35f817b16c2) (w 0x2a5c180800b0f66 0x1ea435d86e91286 0x15343c487b90ede 0x384e118822d064e)) (q (w 0x173a12ac0a504a9 0x163270cc3c7079e 0x22a2711c19b0326 0x224a713c8ab0ad6) (w 0x12bc4bc4c95992a 0x38b60de84ce9c57 0x2fae5f58d5306c1 0xfe26a9c7790b65))) (q (q (w 0x1b2c0e14e2f8e4e 0x10cc2188ac49c6f 0x39062d08dfe9c7f 0x390e3ef812f1089) (w 0x136626c842b0acd 0x1b4a722c3c11859 0xa12329c5970ca6 0x3ac27b42858062)) (q (w 0x18b2723c44f0da7 0x392e1248e499b52 0x124a726cd110239 0x10419549a7934e) (w 0x19a46944e51844a 0x394e23880d29a53 0xc8a72bcb0f1689 0x113c47d4e5b8caa)))) (q (q (q (w 0x23bc67688de9cbf 0x123246fc57b0aea 0x371441c4ced895e 0x20e427188429cc7) (w 0x1044224e659082 0x25e46724e678fbe 0x1bec4a54ce59346 0x9ec1138db9131e)) (q (w 0x211409989049cd7 0x37b2735ce6b1cdb 0x394435d4e6f83ce 0xd0410d8dd29ce3) (w 0x11dc7294dd3868a 0x13ae11384ea9ca7 0x207a28cc0590a31 0x212241fc83f024e))) (q (q (w 0x39d63368e738fca 0x2a840174e778c2e 0x15456683b70066 0x1cc01084028067) (w 0x48c21980550182 0x20fc31e81350c2e 0x39e633687e4907f 0x124a73dc83f1029)) (q (w 0x19a44144e7d8f0e 0x86c1138bc09cff 0x3a0601e86b09783 0x273c14c80a70495) (w 0x3314408880902d2 0x8b41b287c31946 0x86c11382330462 0x1aec38086e9067e)))))) (q (q (q (q (q (w 0x204c40e880f1b22 0x2b5a125ce7f104e 0x185c4a8415d82ba 0x17c0c28cc50436) (w 0x206c73f88270496 0x92e4148d3f0cda 0x92c1b286171689 0x92e414866d1a7e)) (q (w 0xcfe40d866d1051 0xca456bc9c912f1 0x206c30b8e83844e 0x39fc41388290cda) (w 0x3a14209833e9d0b 0x1aec0b48d509d0b 0xbec12480230432 0x209c52a81cf1462))) (q (q (w 0x39fc64e880f05fe 0x209c30b87ba993b 0x32743368e7f101e 0x35461258e85101a) (w 0x353c4088e131045 0x86c11987c31946 0x19b440d84131aa2 0x20744078d91193a)) (q (w 0x39fc41388131016 0x92e742880d0496 0x614662821b15ad 0x206c30b841300be) (w 0x39fc413866d1a7e 0x20a41258e85101a 0x1f0e0128ba88497 0xd940928e551d05)))) (q (q (q (w 0x39fc413805900aa 0x92c40a8d3f0bfe 0x2f6a406c66d1036 0x199c5d6897d190a) (w 0x20840438d910c2e 0x34fc2ff8e7f104e 0x101c1b1866d1036 0x25e256bc24b102a)) (q (w 0x2b2c40b84af0c2e 0x209c201840915ae 0x92c40a8d3f1cfe 0x20a4406866d1036) (w 0x2b5e5e0860e901b 0x5cc407805f067d 0x296c0b4821906ca 0x2b5c204840506c6))) (q (q (w 0x1534333878912fa 0x39fc41388210b42 0x1e405488089043 0x106420e84af0922) (w 0x39fc413880b103a 0xd8c3dc873b1032 0x10245fd8817080a 0xb40138821077e)) (q (w 0x92c40a880d1a7e 0x185c4e54079867e 0x2f04414866d1036 0x39fc413854d00f2) (w 0x2034013802d1a7e 0x2094335882880f3 0x18642cc407980f2 0xd14545854a8497))))) (q (q (q (q (w 0xcfe38089950dd2 0x30721edc3db0bb5 0xdfc5f389b70c36 0x2abc14f83608923) (w 0x1d1427845db86fe 0x10b6579842c8c33 0x82e01e820b1865 0x5440aa8ce710b9)) (q (w 0x240c2a288ca8e8b 0x20360d284e88a8b 0x377a40bcbf11ab9 0x25ba410c229146a) (w 0x25be33386b10efe 0x1c3a51ac52719fd 0x25dc4bc8509081e 0x268c4f58c570972))) (q (q (w 0x8841608bac9517 0x12e41ea806295af 0x1a6c5198979017a 0x12fc53f40639346) (w 0x13da05ec141058a 0x1d2c0748a6b00fe 0x334c1fa41419346 0x141428083a50a0e)) (q (w 0x1d646d784fc87ab 0x4746bf86a7074a 0x1dc21eac3d501ba 0xf3c4cc44bf897e) (w 0x11440518dce8d37 0x104c24483f688a3 0x9e450b4489970a 0x21b609e886c84f3)))) (q (q (q (w 0x12e24ccc02d080d 0x61402f4a7f98fe 0x6ac0cf859a97f7 0x6ae2128c0c833f) (w 0x1c0a212c1ef18f1 0x30765358b4f05ba 0xbda619c645169d 0x6141088347084a)) (q (w 0x31842cf820a884b 0x140c1d28afe8417 0x31863fd8527088a 0x1c24129844d0c59) (w 0x2df43c087830cee 0x7940cc86030bda 0x82454f838d0012 0x25f435d8a111922))) (q (q (w 0xf2c3db87950cce 0x2fe20f2c56b0a5e 0x378c4df425386b2 0x17b61578dc8889b) (w 0x183a384c3051699 0x30623c1c64d067a 0x2a7a5adc04316b6 0x18b25bec8730676)) (q (w 0x142c5104c198102 0x7ec1724c7f8a12 0xcec19e82571286 0x28344d98686990b) (w 0xbfc5a649b384ae 0x1f240218884993b 0x33fe04d89e299a7 0x100a6a8c51b0a01)))))))) (q (q (q (q (q (q (q (w 0x1342d84d5d8862 0xc1c12882e68b63 0xdfc0158c2c860f 0x1bdc6d286aa9aff) (w 0x101c44b83630156 0xa1c47483d911f2 0x3d407780590056 0x1aae06e8d7f108e)) (q (w 0x15bc1908c9f1251 0x864616816906c6 0x248c69f80590056 0x7bc44346ab8d56) (w 0x367460f82fb19c2 0x31d467046ab8d56 0x82a474cb2d0ef6 0x47c3568a730e4a))) (q (q (w 0x24b420b88e9012a 0x61448c8e2104be 0x1f84097821b007a 0x23e2105c84700a6) (w 0x169a12fc9291966 0x6fc42383d90092 0x18b42e781df08aa 0x24a42b583ab19ce)) (q (w 0x3404413817f1a26 0x1e5c3bf8931062e 0x230c47c87b90cce 0x235c0fc82d91232) (w 0x34fc3b982fb0ade 0xf6649186ab0492 0x241c09e8d451989 0x34046a8882702fe)))) (q (q (q (w 0xbec17f89191846 0x1e5c31684451262 0x1d6c494856b0f72 0x92469f877307b2) (w 0xf6617e856f1246 0x7bc108818504c1 0x307c17e82fb19c2 0x33822d3c1d107b2)) (q (w 0x74460f8e0b18fa 0x1dcc69f820a8d5b 0xbf435685a7186e 0x74435588d707b2) (w 0x19cc483420b8046 0x97c20b8415125a 0x1f84097884684bf 0x26c45b68b4a8b4f))) (q (q (w 0x268c28387250d1a 0x1ab620a8a330cce 0x15c43398d050ee5 0x37401e86ad120e) (w 0x82c4d1868d1696 0x1f8442388d70b4e 0xf62356cd3f00a6 0x2d2c06e86ad039e)) (q (w 0x211c69f89a30d1a 0x14c2d387e111ae 0x34fc01e825e8b4f 0x82e2d3820b11ae) (w 0x1f8212fc67304f5 0x82e02c820b00a6 0x30042d3cc3918f5 0x26a46f289508d5b))))) (q (q (q (q (w 0xcf454248e9915a 0x1e242d584110c1e 0x1347264b6d8a9a 0x376a63ac8d9186f) (w 0x327e0108ca70056 0x37d2670c12f0fb5 0x4ac3e04d058dee 0x4bc3f34d138f8a)) (q (w 0x1b4209fcd13027e 0x1b460a88153029e 0xfd2228c0e908a1 0xac469347e796be) (w 0x38c25afc19504ae 0x13f2689c3bf1786 0x1a7e1df869f0f16 0x1a7c56e89f70a2d))) (q (q (w 0x95c10089aa8a2f 0x211a198c331141a 0x76c1a1469f997e 0xa3c33f830305c6) (w 0x1a3c38082b30562 0x1e2e4d488ac85c7 0x59a65fc2ff169d 0x2eb2693c23b046e)) (q (w 0x95c3814d4588da 0x199c2b586269aa3 0x34fc46888d30c4f 0x2b8468e85d09aff) (w 0x23e2570c6670efe 0xf9268ec8ed095e 0x1cde28684af0e6e 0x369645583211151)))) (q (q (q (w 0x211441d897b0c19 0x373e54487889b5f 0x182a6edc5a11921 0x22020ebc60d03ae) (w 0x37d645588a91bfe 0x25da59ec41d1679 0x1e7c31b4e138a0e 0x228c5c2889c9c43)) (q (w 0x95c6a64e31915a 0x39fe02481209cab 0x22143e4837f180d 0x3a162048b850842) (w 0x2252272c35709c9 0xc2c4a84e87970a 0xb0c15f8b3d0d0a 0x144433488970ee2))) (q (q (w 0x22342ae8c2b083a 0x28b42538883109a 0x28b4348880f0a1e 0x1a44094882e8d23) (w 0x4f44bb4691901e 0x129c5168691101e 0x1a44336888a8d23 0x1e1c3d746919132)) (q (w 0x24413e82f88f5f 0x11c434880f30216 0x9f618b88988123 0x384c3488cb70122) (w 0x222c25387ed025a 0x432048ca2d1436 0x14945ff83dd04fa 0x3cc447896909a2)))))) (q (q (q (q (q (w 0x32da048c0910d22 0x129c4bb85071592 0x1a445168a1b1116 0x286c445813304fb) (w 0x19dc63f40918122 0x2a44bc89770712 0x4cc1eec7af0146 0x13a44d1873d0666)) (q (w 0x129c441884d111a 0x22244178a1b1116 0x286c099888a9c27 0x33e067806e9d13) (w 0x1f2401d811100aa 0x22546f08b9b110a 0x10242838b370cd6 0x3a244bc89771132))) (q (q (w 0x384c4b489a313d6 0x222c34884a7111e 0x22244178a2d1436 0x11b43b888949737) (w 0x129c33488970cd6 0x222c51687ed025a 0x2445cd88991436 0x15a44064091905e)) (q (w 0x1c3c2328ac3155a 0xc0c35986850e26 0x181c44888850686 0x223444a89811bc2) (w 0x1be44408883109a 0x268c39e854d0eb2 0x286c4458977079a 0xb0c15f8391094e)))) (q (q (q (w 0x2c6c096c8970c8a 0x26063b88b26901b 0x2cf438780e50685 0x22643358895083a) (w 0xb0c406864b0c62 0x21344468981057e 0x1be444b88811106 0x25dc1e6854d0f4e)) (q (w 0x20362538a1b1116 0x1c3c18187bf1759 0x18c43198c330c8a 0x4cc406896c8f7f) (w 0x222c253854d0eb2 0x2444178a2d1436 0x22643368a46901b 0x40465385669303))) (q (q (w 0x7bc18e4101811a 0x2ab614082d4948f 0x2f2401d806710d5 0x40406940678026) (w 0x29aa080c03b09aa 0x14745de486b81ba 0x30ce0208a0e9737 0x384e69089431061)) (q (w 0x1e7c3bc828d0c6d 0xac415986b70d0a 0x1e7e3578da6851b 0x2d0615b8b410c99) (w 0x3a2609380e3186d 0x35e614b8d790529 0x22044448105105d 0x5cc5d088409d17))))) (q (q (q (q (w 0x12bc5b04e8d82d2 0x26f64de87c69d1f 0x23b2748c3310341 0x81a749c8190252) (w 0x285433f816b0446 0x11bc5614223822e 0xe446dd4e958892 0x224464a8e950ea2)) (q (w 0x1a4407c8883111a 0x26044bc8977079a 0x1dbc50d888b094e 0x4b43254dbb8f72) (w 0x22243a8827d08de 0x1ea407c8883111a 0x1dc420e83cd0f72 0x225c4bb869112f2))) (q (q (w 0x34fc50d888b112a 0x31fa096c4a71302 0x2234274812d1b82 0x1ee439d89771106) (w 0x129c4c08979083a 0x286c44588951a7e 0x129c4bc80fd1d0a 0x286c44589810b0a)) (q (w 0x4b658d88951a7e 0x284a13ec3dd0665 0x6640f083910f7e 0x25545c08a8512ea) (w 0x13a44b487ed08da 0x1be444b882f04fa 0x25e407e850b0e76 0x28b44bb87b90a9a)))) (q (q (q (w 0x213444684a71112 0x3e444789811106 0x9f650d888b0d22 0x2a3c54283910ea1) (w 0x3e4441888d08da 0xf343dc87a90d22 0x286c445897712f2 0x25a444b8981094e)) (q (w 0x3f413e84e7111e 0x192e07e880c8723 0x22140968beb1b75 0x192c0a287c9082a) (w 0x223c1c884e909c2 0x25e413e84e70d22 0x286c44584a71302 0x2032096ca2d01fa))) (q (q (w 0x286c2728691028a 0x10843e4827d825a 0x225407e896b12f2 0x260425388990cd6) (w 0x13921c8ca1b1116 0x13860968a1b01fa 0x129c4bc8421164d 0x28b450d888b1302)) (q (w 0x1a4427081450f92 0x3c44cd40918122 0x105444a87c9047e 0x10244bb8507170a) (w 0x1386253898112f2 0x1384442835d1131 0xd5c26f83910d22 0x222c516812d06b6))))))) (q (q (w 0x14243d2435d9436 0xd7444483330f5e 0x25dc3dc89790e76 0x213444684a709d2) (w 0x286c44589811106 0x20bc516812d078a 0x2a2c05f85fa86bb 0x26404b86830cee)) (q (w 0x25e408281370a12 0x220c426888d12ee 0x286c44584a71302 0x20bc516839103f2) (w 0x134c3f680911102 0x4df86ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(1,29233222134314316329596798736378567027281979711510),(10,1121499123834839191),(15,1040449725315465358),(25,114363102503057),(26,8264573724673114849302),(28,76472675437228434505547921),(34,113259361722383),(45,9298240006267967332522),(47,126456119107681),(48,136354878382177),(49,555357440132510705730700025521857013948433),(50,65288783350142316842197135),(51,564568665895151981096003018889),(56,14363025557),(60,1277980),(66,111838108835818465202454612),(67,1117024664419754081),(72,119309562462262),(79,117659959230487),(87,118477903405421912725274630),(93,126458200187035),(94,4464548958985185861649),(95,117269494288329120636485649),(96,8412728721339046895761),(99,86447494099214432364396558),(103,537328847096122236276697055372),(107,12322780866295170981919),(111,8296213649545309759541139105619982),(114,123616354679162591376637986),(118,14955417426364607916704153666395979791),(123,66498963705999737239085204),(125,25942769225122153660669548427196984680334556897306),(126,16711598134),(128,4624946511013085029141205778276488),(129,8264934056631018258465),(130,3357586677029776121870),(141,10551816850933027127318),(142,10551816850933027127310),(143,10551816850933027094542),(144,10551816850382935736334),(146,123155772473377),(150,119310703312950),(154,10470228001),(155,409860003831472150),(156,32438814482449),(157,1135011021960085660),(159,10201727009),(160,3357640721874572009491),(165,16912228385),(171,111234457600773039487164461),(172,14905419600110310195234),(174,131953543487632),(188,10846928735012546469894),(189,10847144907794660253702),(190,10847144912192706764806),(196,72544035503376916722491424),(199,132506923425937),(203,1441184320109928477),(206,1135011021960126620),(207,127006882013353),(208,247715023680618510),(209,126455515504777),(210,9150666051479267893455),(212,594274089419844137426158207116),(213,1058469621383405766),(214,534850549165912247018506551433),(215,1040455771220271273),(216,1657386792259289135),(217,8855369479122558771232),(223,19949416053143706691321862),(224,1342130966160048171),(225,1342130966965354539),(226,842269349196734606),(228,69823362217046124644319377),(235,61146921975065661993044060364001869858),(241,1013428126947156118),(242,148380892491308591964679094607644648063010),(244,1026919682966642856),(245,103915594293390),(246,2028404384168011861222355860865039),(248,9298240006268235931823),(250,1058472918307430542),(261,1116995523670302840),(265,792729752825872427),(273,27587103532848423718288243475398351234539381317655),(282,2271877479334687806636249575604240),(288,131953543487662),(289,16711630906),(290,767595368392434672892147269682),(293,1085494518957351078),(297,1085492868951957705),(298,93694961032858202682998803),(302,163425616602537183590800834566),(303,136355616063521),(305,13355924651156800397354),(311,32438814507037),(312,1819518574713471015),(313,9150666050929377599600),(315,126034796609696959604080660),(316,8523229028602338467990),(317,136354475212833),(318,1117012016814497846),(319,75264192533156596718952598),(321,7969808679346279465096),(322,544757696257672149703024877713),(323,963884131993116827),(324,579425458483194294470552444942),(326,503677388429966783051636885695758470578210),(334,932341340938920081),(335,113813212414094),(356,842273747780182166),(358,138554237534383),(361,136901614280855),(363,39881383564145352704094190535471972366),(369,589433529093255469902198100119915325505559),(370,1414163272303001642),(371,1414163272303001626),(372,1414163272302936090),(373,1414162722278686746),(374,8117288054694178029595),(375,455617245100933824002987909146),(377,131957033328807),(387,1414162722144362522),(390,247606446115881701997610811420),(394,1139535512979595432),(399,1135033563759697991),(400,481941789675601958),(401,1121499123901980838),(405,8782530966338077492384473463119886),(406,1396148323769171990),(407,1540347076943732806),(408,2176963524517500731407),(409,12618554831197564493894),(415,130869429986006400537722911),(419,1040432681274720431),(426,14794739153262386675778),(430,119311374401590),(431,1139531116678127770),(434,11677450286),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504451858438),(450,8486466158589753508040),(456,119309226852406),(459,1080966727188471920),(460,138548129423375),(464,131957033476281),(465,1139513522277163178),(470,1486237360290627659),(471,1486246156383649867),(472,1486246157188956235),(488,1139528365683449910),(490,4442367667335618643084914249162766),(492,74961887160650264221007992),(493,9298240006267967348906),(494,136129065503741455166281348689209151717407),(498,12987052816778924843040),(499,11745468561),(505,1504246261309063238),(506,1504246261309063182),(507,1504246261309030414),(508,1504245711217672206),(509,14832787611),(510,8265118744350733107257),(525,8855495597511828373670),(527,18740564065534770753519638),(530,69823841746828046554751146),(534,1022436976610304150),(540,72846193333463555530498193),(545,53330273763357),(547,416),(550,3948013103325702045758),(552,7018560560291902968517783527350291),(555,12470404365078758055954),(561,15369764897),(566,136351656902713),(572,1035949424760234190),(574,8855491099951259574315),(576,73752592536779443454320793),(579,596756014607177867081553363110),(580,6774604611388197632482549650612238),(582,1540279456911474758),(583,1540279456911474710),(584,72846304045475188767637681),(585,1540278906820018198),(602,1117015863091470423),(604,123314123386405014953541657),(607,36574175444386443367284761),(609,2434136767347830231678982132613144),(613,8412728729038447386839),(615,11142297321521979711530),(618,1026944424662892697),(620,8302025738900263403673),(621,1288055334031769617),(622,1117015867454570701),(623,1121515616441425974),(624,298123412890472391656158562089234648776758),(625,13651072556336153288754),(626,1117015867454496920),(628,1753174),(629,34155991763778153507840032),(632,1558296054712647754),(633,1558296054712647706),(634,1558296054712582170),(635,1558295504352788506),(636,1396182408629755942),(637,1085481322938507406),(648,123314123386407213708361757),(651,1026944424797200591),(652,1035941726299537583),(655,1139536064883155144),(657,10551803340134145040398),(660,123709890822174),(662,1139531116141191322),(663,481939041164967978),(665,1139536064882999453),(667,1135028616763613340),(668,16644972664),(669,247617327665806394568661524509),(670,1026941125591105679),(671,12987052816778052313120),(672,240188175866973202366140203030),(673,1360149213027319846),(674,579423645831947342402778808346),(675,15772467355),(676,12322888959833724805134),(677,10551929453568162258958),(678,3383358),(682,30789479956497),(683,4464548965584940433470),(684,1585320401323098144),(685,1585320401323032608),(686,1585320401054597152),(687,8412701699742960402574),(688,104581381609640746623402010),(694,194620672491619),(695,1884387),(696,1917155),(708,1974302),(713,708167595791243854139286085654),(723,1080943079164477470),(724,13208413748962376736809),(727,13282160193960348811304),(728,264946674421302480245042307103),(729,13282196226605859799080),(730,1121528813870399654),(731,1085494518957662409),(732,123616354679158742481960994),(735,32040223802814887383883816),(736,616567892894588971334980010152),(737,1117020816129196200),(738,9150666051479267508390),(742,1035947775492735126),(748,8892357580805170086086),(749,69823399137573463825432678),(750,30226355597675110175358982),(752,132505849684113),(757,32947139713123221101887532),(758,833228057631645728),(760,1085496717511073962),(761,71032804604059206840533146),(764,1135039063399416012),(765,193138595101796551330933891078),(766,1135039063399170220),(768,1058472919918108847),(776,16174759994),(777,2176931990524217401358),(778,108203325476540737525571663),(779,15033663521),(780,1589821252104241226),(782,132505044115611),(783,1035927981598662798),(785,11142315338119512449038),(786,13355924640160543039530),(787,486447590540820522),(795,13726043988679308247090),(796,138555110105300),(797,138555110105268),(798,10470162465),(799,16174022686),(803,104878779373510317423648799),(809,1080990919330308294),(811,13355929156955920621615),(815,1121496924475826326),(816,76171182131347188388020378),(818,1008919572671488015),(819,3473470),(827,1751936541212688390),(828,1035945575932575886),(829,1769950939722170374),(830,1787965338231652358),(831,14315123789751604543522),(832,1823994135250616326),(833,1842008533760098310),(834,15089887040847405711394),(835,63777177845810),(836,3449143),(837,34156139261155254525624352),(838,3514655),(839,3547451),(840,119309226704950),(841,123159127375905),(843,120960977576123),(844,3318031),(845,269902968788146322503121567778),(846,463901001343385614),(847,1116976276981882910),(848,3514649),(849,24830951459),(850,3514653),(851,3383583),(852,1292583126337929242),(853,9150517408498885935224),(854,9150666024535728586782),(855,1117015865104793657),(856,279240771163570190),(857,14499591230488700059682),(858,1053965465220816927),(859,14794739135668052885538),(860,14499591248083033849922),(861,3539006),(862,113811198918822),(863,3186983),(866,3186987),(867,13318999609771288756258),(870,3383599),(872,247723820377620494),(873,12765556771658043711519),(875,279805883901564223847603159054),(876,113813011087505),(877,203421664428114),(879,3187043),(880,3383607),(882,13960339654),(884,3547447),(885,2434136757675242939008448914014232),(886,3350841),(887,3383611),(888,3416379),(889,13208332681418425950255),(890,247606446115877198397983440924),(891,10551929453568162258970),(893,126450683093025),(896,3547457),(897,279253966913945622),(898,247613398103517356855681761286),(899,3187015),(900,32439284244506),(901,3219787),(902,14942313105852063088706),(903,15052993570294320398402),(904,3252597),(906,3318087),(907,15052930516600733884422),(908,3187019),(909,3318091),(911,3318099),(913,1080943078694838302),(914,3481935),(915,3514703),(917,2028478670243140771177216585777168),(919,120410886234299),(921,1657386792527921199),(923,36573585121568231732281373),(924,4219253764885110406635521900691482),(925,3449175),(926,3514711),(930,1630431714076123171),(931,104576031436796394391986205),(932,11806898094157930905656),(933,3514715),(934,1193225992035504769351963476334033625973735442),(936,247616118703174372530829410332),(939,15839551643),(941,129207784661167),(943,123159932780577),(944,114363102478407),(946,225331384312137681361747558431),(947,67133518578305132504567109716080394274),(949,8523422700980246069390),(950,130872972157180921396854798),(951,3449191),(952,36574175444400737421295648),(953,102816552444058),(954,277330306866150144393750085666),(957,1040432681274695830),(958,3416427),(959,3481963),(961,931042135182645058132087799841),(963,2809918),(965,1080966175620202557),(966,96218677321870),(967,8855419042361449373723),(969,968388282986971311),(970,3416435),(971,3449203),(972,53330340937759),(974,990912328639266987),(975,6490985159134728991235024645242912),(981,128657893703713),(982,8486488679886492393677),(983,409875950441316374),(984,2028456387322359838346025126608914),(985,15089945614031377539106),(986,8486484158686758821927),(987,3407934),(988,3440702),(989,66524144861216),(990,3800439155134609088574),(993,102816552272015),(995,1040455772025569454),(1000,119857237147681),(1004,810742502202146832),(1010,138548934352927),(1011,454633859402235799525011484646539853447182),(1012,1035930181158944791),(1013,28723388447),(1018,963870386016215063),(1021,1139531116342124698),(1022,1135030266232520905),(1026,16175022170),(1030,1117012016814620726),(1035,3568255355678995814374085643310471410817900550),(1040,2292152473387841580771056183025678),(1046,1540281106246066246),(1055,13892812833),(1061,8744783628215493673102),(1065,8855419053355559501905),(1074,29319845736439718850330655),(1075,500915750973232424705161973518060919259202),(1077,698092029250625558),(1078,436899197003218973),(1079,3506223),(1080,1022431478515605702),(1081,32989308600346),(1082,12765583798204147130397),(1083,8855446079355061403737),(1084,138554571628591),(1085,708169410360348741612343779360),(1086,113259361976353),(1087,931005871798895180185370263648),(1091,113811266068650),(1103,9150593984536695742522),(1123,916146359718113035518801985586),(1133,7261716727097430492021553135042639),(1135,203424282624101),(1137,1080977166776803358),(1140,8855274910680699355184),(1177,708167595791297950662873440288),(1178,13429720619805338624043),(1179,8855220860884745682976),(1180,12322934001327489499206),(1181,102814739865633),(1182,196819561537571),(1183,125359158403281),(1184,113813011112078),(1185,1396148323836420134),(1186,11142342353119804121105),(1187,117270269065076169429549090),(1188,2629919),(1189,9150621011627119288416),(1190,11806425148020893351983),(1191,886440030384621480387759759390),(1192,34088887386144),(1193,18740564025002374107185169),(1195,10551947470165694996502),(1196,86447346669393527331102742),(1197,120409074057391),(1198,932357836364963985),(1199,1589804757080735776),(1200,1441214007192444960),(1201,16175153258),(1202,247616118444883924500303011846),(1203,8264979067335235330075),(1204,1026940026482163865),(1206,1585320401054597151),(1207,4219253737380756607687866854924310),(1208,355810211233259542),(1209,32989308665882),(1210,544999332492329016),(1211,436899747295903776),(1212,436897547735777312),(1213,1080943081916342302),(1214,3481959),(1215,11584825526706189361181),(1216,12214255649),(1217,1058466873409683663),(1218,16175120486),(1219,74962256293719262832951494),(1220,8892339564757392293904),(1221,8412692695292820635790),(1222,1630427866859126826),(1223,4464621029225822404656),(1224,1026937277300465809),(1225,1026937277166215368),(1226,3547423),(1227,1058448728514674830),(1228,113812742430862),(1229,4462667441652123926058495919726737),(1230,1135039063399309484),(1231,1441214006924009504),(1232,72544035498868367010684970),(1233,3506238),(1234,1072128614883190181315853074446),(1235,103370795438902506085302294),(1236,1080949679992578107),(1237,279253416822489110),(1238,9187559539076192723097),(1239,108205613165563492789141574),(1240,12322861933837510909966),(1241,66499000275160534987759658),(1242,8855198355534348337206),(1243,1040455773166624934),(1244,120960977592518),(1245,1040440377856114857),(1246,571997215260460432664879874222),(1247,12322906976431257542726),(1248,91282533294896190184472590),(1249,15033565217),(1250,8486322008206566809616),(1251,827016490425324027076103684110),(1252,36574175408367542355755040),(1253,1020099166546597742856253079584),(1254,1013423728900579470),(1255,1396182408629731366),(1256,118211527385238),(1257,8523413693780991590574),(1258,10552181678238582693913),(1259,2629947),(1260,96720965439677298788204576),(1261,14508844000472858901004302),(1262,10551803340134145040406),(1263,1044962122311065775),(1264,16175071328),(1265,15100739608),(1266,76171182108771459246047288),(1267,1139513522008596634),(1268,1441184870067208224),(1269,3514721),(1270,2892097),(1271,2744623),(1272,747786514375157185341655736334),(1273,86322065391674),(1274,203423811911730),(1275,8412728729038447321295),(1276,1040449725382910154),(1277,1843230),(1278,3481903),(1279,11437814525719537303574),(1280,1026944424327389391),(1281,8855473083357954695207),(1282,1035930181158944918),(1283,1292580927314640918),(1284,2547999),(1285,1540340479806816278),(1286,32439284351002),(1287,463901001410535438),(1288,3547439),(1290,14351864157160289329175),(1291,1040432131183337622),(1292,9335079442422691348680),(1293,15100985398),(1294,9150593984536427307062),(1295,963869287847886934),(1296,14315123807345938333762),(1297,138550546104488),(1298,1058470169864003759),(1299,1116994974383554617),(1300,98967590600734),(1301,120960977592474),(1302,1491007),(1303,16644841592),(1304,12617998514),(1305,436899746759032864),(1306,1139531115805499549),(1307,1035883994690215951),(1308,1062978718233223343),(1309,1414163272303042586),(1310,69521389070625237620080840),(1311,34155733468823776454246414),(1312,3416411),(1313,1135044010933280880),(1314,195616893917576373410698878998),(1315,1135011022429913265),(1316,255045873673483133110347685906),(1317,1044962120432017583),(1318,1040432130981970062),(1319,1040443126635159694),(1320,7896143326083057901743),(1321,1080977165501472815),(1322,138550948626493),(1323,414381199000584218),(1324,8523422706478744264861),(1325,13208413754460270542886),(1326,123314123386405015691821122),(1327,16926990841650492131688462),(1328,131948912320545),(1329,128649773473822),(1330,1053968771675086944),(1331,11031603344631304355874),(1332,12987016787981636993041),(1333,279240771163602966),(1334,100063678767134),(1335,113812004274351),(1336,8892375592454766067885),(1337,3481969),(1338,1504253408134668358),(1339,262473513614047507931055063074),(1340,103366957998188231465033759),(1341,1135039063399211180),(1342,1080987070167130256),(1343,16617317561419301641822435184342130694),(1344,792727553399988360),(1345,3039543),(1346,544992735422562360),(1347,102816753819802),(1348,3383355),(1350,2170465435547780508135207559380998),(1351,1693419986251063352),(1352,91277847263391892178780174),(1353,1117021357562339383),(1354,1630361895893024810),(1355,1396148323836420118),(1356,136349642858551),(1357,9150639005139001606187),(1358,1085492868750647503),(1359,279249568330498086),(1360,13960339627),(1361,15772434587),(1362,1058466322848465038),(1363,15772434575),(1364,792356587177355422850800287776),(1365,111225640025575111036100625),(1366,1116996623853338792),(1367,125908511481958),(1368,69823878640316744065187990),(1369,11806425144171730042905),(1370,579425459663930040273724751886),(1371,1666385743700254775),(1372,8412692696942356586638),(1373,3652689537967054798854),(1374,109411771653779054783848495),(1375,481918149437308975),(1376,1058466323049865370),(1377,63778251751486),(1378,131951059410991),(1379,1013428127551529110),(1380,14564376787),(1381,1040449725315760270),(1382,13960339611),(1383,1080992019110232231),(1384,8412710711340798935190),(1385,968388282987135177),(1386,120410617782426),(1387,279249018171949081),(1388,1026944424662982860),(1389,198094285300995605387404460046),(1390,1026944424931451080),(1391,128107534688406),(1392,69521277894704903840317482),(1393,15680011712221449371662),(1394,119310837670039),(1395,481941789944037418),(1396,1139539913039519898),(1397,1058466322915647686),(1398,6715398548333900587023),(1399,1080957378722119729),(1400,1116992767172804638),(1401,15235342503),(1402,856711332602670283501880361034),(1403,2028466290842674116885172300431366),(1404,127007620407462),(1405,14765744338),(1406,34088149114895),(1407,916185040805901156987932467227),(1408,118207567044679),(1409,626466576730762747728709083290),(1410,70730646958593210692648998),(1411,1040449725517127830),(1412,1013413832088191132),(1413,32039412254177977467813894),(1414,3579078220201102409754),(1415,102815746965565),(1416,26296202859679909463449626),(1417,13577312604388730871887),(1418,1085494518957400233),(1419,1441182120080048145),(1420,126455716888743),(1422,9298240006267967471788),(1423,74962256293718162583183510),(1424,8855446081008154804368),(1425,544997681010171936),(1426,13577312604388260962351),(1428,129207382007995),(1429,13208413754460270772294),(1430,100617193595030),(1431,828762948696719399),(1432,94904624852840169098043423),(1433,12765561280205473407007),(1434,12617969311018801094687),(1435,57128644878783260614418486),(1436,120410617757883),(1437,11437373169657520209951),(1438,2292159902540046377448017102250018),(1439,15839617250),(1440,36574286156376083284811808),(1441,8670983144970466771151),(1442,62126433886240),(1443,1058448728716075162),(1444,1040450275608510671),(1445,86441110967250403264249873),(1446,32989308706842),(1447,34088887451680),(1448,15772434541),(1449,104581381609640746624172124),(1450,123615100291544634567647238),(1451,14315123789751940145186),(1452,9298240006267967611082),(1453,55501070128021961757398629006233034769),(1454,16617195862012337906097615151594356742),(1455,6368939089060312379136007819632686),(1456,4464621029226359275576),(1457,837770698043064486),(1458,122407096840658888262115334),(1459,113812742299790),(1460,252563344724350999822212415494),(1461,120960977551387),(1462,36574175403863393710882849),(1463,708167595791297905581151739926),(1464,2028374673607142817089751238328326),(1465,901329760518984575619112189995),(1466,810743601982406719),(1467,1139531115805253786),(1468,1116994972370288697),(1469,203424885522482),(1470,18740527131519724716040218),(1471,708163969013839053447290413078),(1473,120410886193306),(1474,4169401058206027333664),(1475,534855084556336815274632355976),(1476,981903480452710598),(1477,981897980947316763),(1478,104576031409769848825667615),(1479,792729752825061391),(1480,1121523315976626377),(1481,972895730301067417),(1482,1044962121573015718),(1483,1135035763588194379),(1484,1630361895557636173),(1485,1013430323218956363),(1486,1085496717980950733),(1487,1378133375638200343),(1488,127008761258150),(1489,120960977551517),(1490,3813882063805303186184610490907454391804248095),(1491,129207382007965),(1492,102816552403098),(1493,1783483732595408971),(1494,34088618950688),(1495,842269347316768798),(1496,129205234262173),(1497,127558852821063),(1498,2842686),(1499,1040451375187288265),(1500,118761684885527),(1501,569521335145023207765188395208),(1502,120960977158219),(1503,120960977649876),(1504,765690009562366001),(1505,1026942225773822109),(1506,3579082724900241399825),(1507,1666395639304904723),(1508,1026944424931295389),(1509,66499000730108219589451930),(1510,102266863665302),(1511,396364600662540310),(1512,1540278906014392339),(1513,1121521666105204940),(1514,1121523315976560841),(1515,990912328907784394),(1516,4026925088),(1517,747675611052884017),(1518,911193692718559914615343013959),(1519,65288746528717261354746001),(1520,8265132240304329556001),(1521,8634058060696819982379),(1522,120402764980251),(1523,1044962122311327951),(1524,8486479672687237652682),(1526,990912328907743437),(1527,36574175408367542355623953),(1528,1441184319908610073),(1529,129206509420689),(1530,13726043988679308509266),(1531,16616952421096962606098828193041743903),(1532,8892357582454773113033),(1533,824254950284402785),(1534,14905419600110645796898),(1535,8412701696994047139994),(1536,136351656124446),(1537,2069053383298060412922936460328966),(1538,129206576603278),(1539,114363102445713),(1540,1058472920455176334),(1541,129206576603281),(1542,1058460275534569670),(1543,1085485721589465289),(1544,86441553801713007995387935),(1545,30789479899153),(1546,9187564043226314367183),(1547,544759813907237043329574289551),(1548,1666385743699992595),(1549,8523377666084021330070),(1550,18740527172059267785285654),(1551,102816485294234),(1552,9150404814659709632569),(1553,1139531114798727325),(1554,1117024661197946937),(1555,1058449279075868826),(1556,8117288054694580748433),(1557,139100435644470),(1558,113813011087535),(1559,1035927981598785678),(1560,1085463728604979342),(1561,3800277003555106447377),(1562,614090803299794646622169186336),(1563,2914864812663677116442),(1564,131951059410974),(1565,69823878784447326914224270),(1566,16979460126),(1567,16979525662),(1568,9335079442422691332250),(1569,297137347494716231541116469282),(1570,1080977167783157775),(1571,8412701705241055846598),(1572,96722588789153246166351904),(1573,1121523865061097589),(1574,1657439569421631536),(1575,15200626076826045120544),(1576,8486511180284925698087),(1577,10884029392041627942946),(1578,12322785372643577421855),(1579,12986944727088460570656),(1580,12685099187),(1581,15101280346),(1582,111834272372428192084607026),(1583,10551974491763392094230),(1584,61484137663792735386492117807066996763),(1585,1035927981665935533),(1586,12987016787981905813536),(1587,927843788289327131),(1588,1080966175620202523),(1589,8264843959344266731547),(1590,12618036865563303231567),(1591,96768768688283),(1592,6936818044912748806298),(1593,846779546095444138),(1594,76169926973529023909715994),(1595,1040455773099507878),(1596,8375664084311025746090),(1597,3758489632),(1598,842269349196808334),(1599,117269494288334069109948482),(1600,1026941125456887965),(1601,68916852234211894783967389),(1602,94912114086816708009779233),(1603,9150566928848098377817),(1604,15101018170),(1605,8265123232005697019962),(1606,297137347494716228791800496162),(1607,981903480452710550),(1608,1612347497450889254),(1609,103371644007166285533864018),(1610,1053968768856514614),(1611,1139513522210095274),(1612,127008760971369),(1613,819754099772031039),(1614,103907808698394),(1615,4624946529148891009929788924305553),(1616,1135030266030686301),(1617,102816149790865),(1618,1080943079432912926),(1619,1026944424327389329),(1620,842273747780321437),(1621,8670996655768945770638),(1622,13577348635934797389872),(1623,13577348635934797389871),(1624,12064621012759039246370),(1625,3948013103325701980174),(1626,837770147884556457),(1627,990912328639144093),(1628,1058466322915647630),(1629,1013423729169260689),(1630,13651613032277540520018),(1631,103908010033184),(1632,1080981022584717456),(1633,8855473096552094556231),(1634,11812593830),(1635,16443457747),(1636,3367551376800435435113348226649338853659590690),(1637,65288783476248604570755208),(1638,927841582420713487),(1639,61149518423077930108209971155012288556),(1640,224307486441571),(1641,7600878292668978028559),(1642,11812593819),(1643,1135043460975173737),(1644,1040433780853498025),(1645,1035941169831927838),(1646,1035927976699158551),(1647,1504280895925338182),(1648,1035907085977788447),(1649,1058472370632253585),(1650,554663031952622184744351957014),(1651,13355924648408021327914),(1652,1058449279075877039),(1653,968375087236792473),(1654,12618117935304398225478),(1655,8855274878243026100282),(1656,124806650757288),(1657,8412557571359201657000),(1658,86441406101657428185833501),(1659,111613048217770),(1660,13872496542763753201720),(1661,13651032017341363142683),(1662,123615100178952994213257234),(1663,1013393482733314071),(1664,9335079424828693086362),(1665,68915671624569631903293594),(1666,57494912166266088324436131545224568858),(1667,3357663246472329019406),(1668,37887237359087562859652910133361606792),(1669,2039838),(1670,103366643761295),(1671,12415533088),(1672,2351166),(1673,8412701701392563765405),(1674,1040432130981970075),(1675,968374535332282392),(1676,8486430115490425069607),(1677,981886983817388059),(1678,9150593986729276547159),(1679,8265123242997524987979),(1680,11437373169657520111647),(1681,8633913996085943459883),(1682,927827290380279867),(1683,1026919682966675601),(1684,76472823195839605027176537),(1685,1035926881885814886),(1686,129206643695786),(1687,7674777867757506666632),(1688,9150620988537844391975),(1689,623994324093756131316914692244),(1690,11437526291494759424041),(1691,27586958531725566733702461551460960173513735553030),(1692,136349642858526),(1693,34088887451696),(1694,16979820577),(1695,63),(1696,11806195461140557062173),(1697,1139539912234213546),(1698,9150404799259163885600),(1699,126454038577185),(1700,8744693534779314937998),(1701,8634004010904221769771),(1702,481917599077490714),(1703,129204428857489),(1704,279255616248537110),(1705,15053083657681976754216),(1706,891425031574052344718489354278),(1707,1040455772025577647),(1708,3367551376800435427685103380448792050972033058),(1709,117570471193471488694116358),(1710,1085491219147604110),(1711,14942268070955837972498),(1712,414381199336128538),(1713,61479228956678916948735770943967002658),(1714,9298240006267967332527),(1715,122406174417886809864421391),(1716,1932094273827299398),(1717,1558295504688332826),(1718,6126025544605040431963892701560870),(1719,127005875372207),(1720,1058471271926030543),(1721,129206173704365),(1722,1117021358502240355),(1723,2454441465010640245104871706296354),(1724,6288274916705013683695291581448232),(1725,1639371844329496620),(1726,936862535235256395),(1727,8634112167667311427626),(1728,123324084731792556202295315),(1729,1139513521673158810),(1730,837770698043023529),(1731,1010267275345448851108805279782),(1732,103916131229862),(1733,1080966172666945587),(1734,1747458235386396716),(1735,86440483710397902728937489),(1736,1116992773615460380),(1737,8412557571358597644445),(1738,127558851551271),(1739,1414190210337841178),(1740,12618036867212570648598),(1741,8701369146621527943908864100089870),(1742,113811198918825),(1743,1558296054712688666),(1744,1115127104774112050517557689388554705292091398),(1745,481918149437284378),(1746,70730646787437730873163814),(1747,792349331851433204911765389344),(1748,3039294),(1749,32039965665507388009103366),(1750,74962256293718160435437736),(1751,111230030850586753274085406),(1752,123616354679158742280585245),(1753,12027736552154121953286),(1754,1116992772810154000),(1755,11437787517865735675935),(1756,508963937866727472),(1758,206716307021912),(1759,846849518089044367295929499720),(1760,963220717485148571653146001480),(1761,1657386792527724561),(1762,981863889644036127),(1763,8043744286519219970071),(1764,508940846511808544),(1765,522467590393020466),(1766,86441110967258649601458198),(1767,3022907),(1768,6491138614733418638985928229855264),(1769,792352958149339777466880163872),(1770,8043618185727237677083),(1771,130875075059018910893596686),(1772,584374197137547170308611612812),(1773,13208413754460539248678),(1774,66196547657538609962229900),(1775,12987016787981905428497),(1776,12987016787981637378080),(1777,2744382),(1778,131951865233441),(1779,7674566196924947480712),(1780,1058472370632253615),(1781,13208332681419566997542),(1782,1657386792527724591),(1783,1117005969499996217),(1784,75263491412736369298186390),(1785,104580717454789893985386522),(1786,886435798775119776134115835951),(1787,3800425643785434152982),(1788,539769061058762446553242501160),(1789,7140022254965532469084536254709792),(1790,7018293135022669957784852675117087),(1791,13208350699117684908079),(1792,139103925305450),(1793,931005871798895159290219675704),(1794,8855491099955487432747),(1795,10552672637127210827790),(1796,927843781712404495),(1797,1058448728514699406),(1798,67797767440828522424378892325744795677),(1799,139103590645948),(1800,15033630753),(1801,11437819043063127269414),(1802,9150512885652569923662),(1803,347),(1804,1630361895557537869),(1805,9150422813660022513722),(1806,1135043455740551257),(1807,131944684052510),(1808,14759061656807043137586),(1809,1612345298024603689),(1810,1058472371437617359),(1811,1053968769124950074),(1812,1135026965347295259),(1813,4464548962835691454496),(1814,91277847448039477437923375),(1815,1932087675817869326),(1816,594278926303777227467062198304),(1817,1135035761440448555),(1818,1008927275360616481),(1819,1819512527466627115),(1820,76171182131336742020923534),(1821,1040450275608486038),(1822,129207784521915),(1823,1013424829015400495),(1824,108203325476540737525309487),(1825,131951059927073),(1826,129206509420719),(1827,12765556774406822780959),(1828,53881573195826),(1829,98412868026430),(1830,279240771163602958),(1831,1040455771018895529),(1832,1072086299601811589398001868817),(1833,7859263322892843270280),(1834,481917599413035034),(1835,6899847980174004314144),(1836,1135030265761964121),(1837,1121524412870746278),(1838,15975362285431414972430),(1839,138553095544915),(1840,9150666047630171045977),(1841,119856431841313),(1842,111834272426527461632000030),(1843,1080943082922696719),(1844,111612242813070),(1845,614090803521236618307998965793),(1846,131956428636193),(1847,13577312588992681992237),(1848,247607957420707649377523720209),(1849,16912711713),(1850,15100772385),(1851,1277985),(1852,123705527377951),(1853,85767141728284),(1854,391858252256100374),(1855,86441110967249853172858887),(1856,644048833722179606),(1857,4464621025927287398432),(1859,594266228560839708080760864800),(1860,3357663239873715494941),(1861,65893320177481930640719886),(1862,8338833575081543000094),(1863,36574175471427284665614392),(1864,2176963524517836308502),(1865,8265123215508592926751),(1866,441403896612167742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501163 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c44480f10d21 0x22141d9895c8c97 0x26043378895170a 0xecc5e583fe8f4b) (w 0x1e943e48415110a 0x14944bc84090c96 0x129c1ae84df1112 0x286c44586911302)) (q (w 0xd765168391025a 0x100c0788495182d 0x221406483b307fe 0xe4434884e1101a) (w 0x141c09684e509ba 0xd744bc840912ee 0x222c2538a2d1302 0x100c66940c99436))) (q (q (w 0xf44bc840904fa 0x244440882f020a 0x286c44580c91112 0x26042538a2d06ba) (w 0x2fc0a08676825b 0x9f409687c9074a 0x41409b8509000a 0x25dc4bc80c91112)) (q (w 0x20bc048888106ba 0x220c426888d094e 0x28b450d888b1302 0x2214743888a8123) (w 0xc0c6b140bf9302 0x4b604a876c8193 0x336213ecdc91209 0xd021aec1830646)))) (q (q (q (w 0x19a45114341856e 0x277c47f805f1232 0x57c0b1857d0afe 0x19b448e439182ca) (w 0x326c5ba83910767 0xe460b1816502be 0x58c0b2815f1445 0x13761c88b4e892b)) (q (w 0x254226fc51d196d 0x13861c883b308c6 0x1dc224ac66b0929 0x21a272c2b7095e) (w 0x23fc2bf857d13be 0x28ca292c4950766 0x141c3dd864b967a 0x12dc17f83010cc6))) (q (q (w 0x15cc2c1877109ba 0xe4445d88590b02 0x125448a83b311fe 0x57c0b28c211232) (w 0x118a26ec1630516 0x19a426e45738766 0x223c334852489bb 0x1376453857309ba)) (q (w 0x23c427182dd1ac1 0x166428385271a56 0xbfc3cb81690cc6 0x13843dc8a9f103e) (w 0x15fc2c1857d0886 0x89c1d988ff0b02 0x24540b1816502be 0xe441b281bd092a))))) (q (q (q (q (w 0x223c33480868a4b 0x23fc2c28a9f02e6 0x125448a82270766 0x1a461c88365037a) (w 0x104c2a189ef137d 0x165c467816906c6 0x1a444868aaf0b32 0x23fc2bf857d11e2)) (q (w 0x6f424a89150766 0x1494470839106ca 0xbfc29386628a4b 0x149422184e1103e) (w 0xd9459f82271222 0x16042c1857d09ba 0x24541d988ff0722 0x57c51188a7092a))) (q (q (w 0x2472221c16302ca 0x2f6c3dd44dd8cd2 0x15c0c4818b111e 0x377c46787d917ce) (w 0x24641c8857f18ca 0x28a43f589eb09ba 0x15f40b1816502be 0xecc47f8495122a)) (q (w 0x277c0c444e18ae6 0xbfc5a78c210a4b 0x15fc27085071c1e 0x58c0b2815f0ae6) (w 0x24542be83b311fe 0x137448c8391092a 0x58c0b2815f1446 0x24640c48c2089bb)))) (q (q (q (w 0x129c467865917ce 0x160c2be897718ca 0xabc1d988ff0afe 0x58c0b2815f1b92) (w 0xd942a687590ae6 0xe4424a891509ba 0x141c331891c89c3 0xd945a282ff09c2)) (q (w 0x16042c1857309ba 0x137624a89150722 0x2d14447852506c9 0x207c48c813d09ca) (w 0x198c17f83170cd2 0x16042bf85830afa 0x24541d988ff0722 0x137450f8443092a))) (q (q (w 0x4f60af816502c6 0x288a221c4211b85 0x5940b18507027a 0x594694413d82be) (w 0x13741d9816302be 0x23fc1c8891d12ee 0xecc231813d0766 0x57e1148c32827b)) (q (w 0x1f14333822515c5 0x58e01e8d3f00aa 0x26920b2c0551385 0x25ec15e80630b72) (w 0x304c35d81b315ae 0xf469f84590bb2 0x9c4158833107a 0x4f43e28143044a)))))) (q (q (q (q (q (w 0x24cc0b48e5a80c7 0x202443a82070cb2 0x29044fe868d055e 0x199c4d18c130212) (w 0x331c23b84730f6e 0x50c112844508ba 0x53403188390f8a 0x125c24d80b11a2e)) (q (w 0x6c011803d012a 0x211c2a78d3f06ca 0x1baa031c05900be 0x27f4136820702da) (w 0x199c2aa895103ba 0x18c05a81630172 0xa2c01e884100be 0xd94112882b107a))) (q (q (w 0x1f140a18d3f00b2 0x8c5c1845e80c7 0x5a44104163804e 0x17cc2818af90a0e) (w 0x19bc4228a7d1712 0x50c2a78023007a 0x345c05e884706fe 0x9c4fc84090f8a)) (q (w 0x58c24b8d3f06ca 0x6ce09e805900c6 0x5a4422859f0dad 0x34fc4db8c1517ce) (w 0xe440d985708723 0x102468b80bd108e 0x18c0b1802713f2 0x1641b287c5044a)))) (q (q (q (w 0x211a031c03d1a7e 0x20ec02f80bd9a16 0x1e1c247416393f6 0x6ce41b8847095e) (w 0x10c471f8db91089 0x34fc1b286e50812 0x101c39d8a0a8723 0x164526802d0f72)) (q (w 0x48c06d43b39a7e 0x60c1508bef002e 0x11dc42287c5108e 0x10c421986710b36) (w 0x167c204842b1402 0x129c1b183910dca 0x1ee439d848f0926 0x58c05a83b31a7e))) (q (q (w 0x4f404a8445106e 0x101c02a806282c7 0x1ee439d849306c6 0x58c41d845f077e) (w 0x20dc22280951a7e 0x19c469c8bac82c7 0x10cc09f8c391a7e 0x2c424d86730dca)) (q (w 0x34e425f439182c6 0x34fc4228d0b108e 0x2c4708883b1a2e 0x156a1d9c1630722) (w 0x424404850d0c32 0xe94010802b0812 0x18c0a68407080a 0x384441d849b088a))))) (q (q (q (q (w 0x11cc23b80b10722 0x118e0b184591072 0x126c2318435180d 0x39a4616446382c6) (w 0xece23183b2892b 0x4f412989930bb1 0xecc1df845c84a7 0x20ec031840688c7)) (q (w 0x58c24d84630722 0x1544c8840080c7 0xecc23180630723 0x18e09e81630936) (w 0x270a0b1cd3f0d61 0x2e240b1813d0a2e 0x18c36c8497012a 0x2540b143b3807a))) (q (q (w 0x18f2200c03d00c6 0x1004231c1230212 0x11dc36c80230036 0x1ac21d9c3b308e6) (w 0x12fe69f84018082 0x1aa21d9c3b3080d 0x1f2c2c984dd81d6 0xaf41a244e18fa6)) (q (w 0x11c37c8a8d03fa 0x153456b81410a5e 0x1f4c3ee856b0d62 0x1f043ed83bf0782) (w 0xe9469f87d70f9a 0x1044ed42bd897e 0xbf427044bf844a 0x7c0b482a3097e)))) (q (q (q (w 0xaf41df802d0056 0xecc09f83a5088a 0xaf604a80630162 0x1f2c25fc4dd12ad) (w 0x1f4c5ec82ff05ea 0x53423b8a0089bb 0x346c2838af5021e 0x4f422284f709e2)) (q (w 0xfc40b410f9c2e 0xd1408f811b0582 0xc0c35d8701132a 0x215447787f71142) (w 0xbfc17a810f116e 0x2f6201fc13f1a7e 0x1014010803f027e 0x86c10c82a309ba))) (q (q (w 0xefc016802b042a 0x4fc69f82bd06ca 0x18c1d983a50162 0xecc0138095088a) (w 0x1b410d8bac807f 0xaf66e488ac821f 0x43c0358cbf03ed 0x19a40b380190bf2)) (q (w 0x384415782d3059e 0x18413e4019827a 0x7c1b28e110032 0x8642198435085e) (w 0xabc0588d3f080a 0xedc01f80550542 0xb41d980210782 0x167c0d840198766))))))) (q (q (q (q (q (q (w 0x21c00a86590f1e 0x1e243cb862d14ca 0x9242a687b914d6 0x86400f82a506ca) (w 0x125c22280951a7e 0x2c12087c4750812 0x241c48289010b42 0x5a4567865900c2)) (q (w 0x2654714811a83ef 0x12fc456427d8f22 0xbf413e81b111ee 0x2f9c1b2859f0cd2) (w 0xa8c0fb8a4d034a 0x111404a8d3f021e 0x15c423a8409092e 0x264421a842f1c22))) (q (q (w 0x2c403184050866 0xfc02a8019074a 0xac01683c1077e 0x118a00cc13d0766) (w 0x42201fc0230036 0x51c087c0210056 0x7de00c845e828f 0x26e213ec13d0721)) (q (w 0x640fb845b08e6 0x34fc5b5811a8033 0x20fa0fbc3bf012a 0x7de09e81f71902) (w 0x20fc07880311bb9 0x26540fb42a18246 0xd6423984930e7e 0x111404a84e908b6)))) (q (q (q (w 0x6424d836300c6 0x7de0a28c2880c7 0xa8e21981490acd 0x6424d806308bd) (w 0x1046da8bac8033 0x18e69f84331c7e 0x1f243ed8dff0fb9 0xb0672c8930854b)) (q (w 0x101a169c019016d 0x212469f83c11d02 0x19ac53e86e485eb 0x2e2404a89c305ea) (w 0x2fcc16984970936 0x36ba17ac2d30936 0x2654539811f0e46 0xb5c2ad87630eba))) (q (q (w 0x56c53d8527024a 0x141c2f18169030e 0xd9428185df15f2 0x8c012853d0ade) (w 0xef469f8d711c8a 0x2bac2048aa5007a 0x2bac2ec8991027a 0x25417a8459077a)) (q (w 0x4f4169849b0032 0x210455580bc830f 0xb5e3e2883b108a 0x167c5618c4b0fc1) (w 0x1f74152856b1bb6 0x5cc3dc876f02be 0x399c098811e82bf 0x57a152c7df120a))))) (q (q (q (q (w 0x1aec374817313fe 0x2404098840082bf 0x2bb435841318fb6 0xa94098815f1302) (w 0x268c3c4868d05ae 0x30b41b289d30a9a 0x25469f85d904fa 0x126c24b8019088a)) (q (w 0x61c169857108b2 0x211a098c3bf027a 0x376c2cf82af0cb2 0xd940b98dff0532) (w 0x18b412b88310a32 0x2544228cc714c6 0x1ba44218497088a 0x1ee43cb876f0d76))) (q (q (w 0x4c400c882f1082 0x162469f818705a6 0xa9668581a482bf 0x124444342d78ae2) (w 0x274c02c899905ae 0x126c00c815f0ae2 0x12520afc18705a6 0x15c44e9849100b2)) (q (w 0x1644cc8c2e85af 0x29aa16bc2d7031a 0x274c0c642f59a36 0x185c17a418d8ee6) (w 0x101c01581f7031a 0x1b9416b8a7d00aa 0x6404a8d3f0166 0x11dc0c3857102be)))) (q (q (q (w 0x125c24d8b8908e6 0x185a0c3c13105a6 0x8620c6c123021e 0xbd602c82d79332) (w 0xe462c981f716dd 0x424087801b080d 0x13cc1988c8a8767 0xecc68d8e930242)) (q (w 0x34fc1c881231302 0xe440118b668723 0xd944d1868d0e96 0x25469f80b305ea) (w 0x11cc23b815f088a 0x4c424b849b1712 0x61e00c82d3030e 0x29ac06e802d1751))) (q (q (w 0x1ac401e84071a7e 0x11cc0c38e351a7e 0x6404a8b8908ee 0xb4c098849b092e) (w 0x38cc4a2413182be 0x18c358415f925e 0x10cc69f83650d5a 0x30046e440638862)) (q (w 0x51c2034187908a 0x11dc031803f0c7a 0x1b942198a010ac6 0xb4c24d80950ce2) (w 0x4f400c80b30262 0x19c40d28c2e807f 0x101401684310ae2 0xfc7228059185a)))))) (q (q (q (q (q (w 0x64169849b0262 0xfe65a82468033 0x228c48282291c59 0x222c48187d51202) (w 0x18e35d8a331422 0x262a098c1bd0d39 0x8a609e84990992 0xa22169c0190939)) (q (w 0x4f41b28571137a 0xbd616086508513 0xe461ad83b917ad 0x262a1b0c13d06c1) (w 0x4f44b443b3827a 0xee609e851e876f 0x2b62200c13d1401 0x4f44c3445f827a))) (q (q (w 0x11d609e84d488c7 0x2f4a0b3c13d02cd 0x4f449f4491827a 0x125e09e8bc2892b) (w 0x311a24cc13d0a65 0x4f43b544bf827a 0x137609e855e89ab 0x3102270c13d1431)) (q (w 0x4f455c44f3827a 0x149609e8ca68a3f 0x2a72299c13d13ed 0x4f4679453d827a) (w 0x157e09e8d028aab 0x2ac22b9c13d15a1 0x4f45ff457d827a 0x160609e85d88aff)))) (q (q (q (w 0x2c0a2c1c13d1a01 0x4f421c4593827a 0x16e609e8adc8873 0x34222ecc13d1791) (w 0x4f45dd45f3827a 0x186609e8c828bf3 0x7a2060c13d0181 0x4f44c841e9827a)) (q (w 0x1a4609e8d708cb3 0x121a354c13d1b25 0x4f44254487827a 0x1b5e09e8bf88d5b) (w 0x30ea36cc13d1901 0x4f465546eb827a 0x1d7609e8a588e47 0x344a3b5c13d193d))) (q (q (w 0x4f428b4787827a 0x1e9609e8d268a2f 0x402033c13d00cd 0x4f42654101827a) (w 0x132e0458106827b 0xbfc19c8db705f1 0x1ede3578b3a8f53 0x270a3dfc7e707ed)) (q (w 0xa445d647d9975e 0x226c58789608fcf 0x3742ea81b5037a 0x1df434686f9023a) (w 0xcd436786d50d9a 0x3932367c34f0696 0x226c72b833501ba 0x1b3c10281b50c46))))) (q (q (q (q (w 0x6471d4335866a 0x19ac46246cf9692 0x1fb624886ce8dab 0x20361a6834f156d) (w 0x1b4a40fcde301ad 0x207a369c34d0696 0x22cc40fc34b0692 0x212e33488c49043)) (q (w 0x19b445c81331065 0x230c36a88c11646 0x212e434884b118a 0x203242cc1dd14ed) (w 0xd24676480d9b52 0xc944064875869a 0xc9c4d143259136 0x13dc07a88b6901b))) (q (q (w 0xd341a58b4701ba 0xe8c64b8166910f 0x14bc0da88c51b3a 0xd3c1a58887117e) (w 0x20343a583270516 0xd341a78e4b1096 0x117a192c325064e 0x19b446241ab8356)) (q (w 0x1c9c49c88b9064f 0x230419288b3101a 0xc961a583490daa 0x20361a6834f1c91) (w 0x1b54460484b8492 0x221e182897e8dab 0xb7415783231135 0x20cc0998951175a)))) (q (q (q (w 0x16440b4880d1172 0x220c69f87b90ede 0x22f41a4834f064a 0x7fc10b8868911f) (w 0x17c461888f0436 0x1dbc01e859102d2 0xd243dc86b114d6 0x20cc0998d3f069e)) (q (w 0x22f445c83251106 0x1dbc4d7488f812a 0x223c40687b90492 0x34fc1a78349117a) (w 0x1b4a1a7c3251106 0x1b4e4198d3f176a 0x2bcc46085ed0551 0x32e455287cd086a))) (q (q (w 0x4cc69f803d0082 0xc9444188b91066 0xdec2c088c08553 0x140c2bf8c490a42) (w 0x47440980dd05ba 0x92438082a90a46 0x1fac40686bb0d1a 0x220c41981331a7e)) (q (w 0xef41a788b9064a 0x2b02154c6d3116e 0xaa404a801910d6 0x22e441981331a7e) (w 0x22dc34886d3116e 0x34fc410889b0da6 0x34fc40f42a99066 0x12544fc45219066)))))))) (q (q (q (q (q (q (q (w 0x140c5c185ed8d9e 0x148445980f5077a 0x1b3a1dec2a9069e 0x1b4e1a785219836) (w 0xd2c1a4804d1a0d 0xef445b88331a7e 0x204c18b8bb0903f 0xd2433488c30e6e)) (q (w 0x22dc45c88330266 0x207c45986d3116a 0xef646282a9077a 0x1b9433580551641) (w 0xdfc1e08d43080e 0x1b4e0ea834f0d9e 0x34fc1a583491489 0x1cde45c88330266))) (q (q (w 0x23143698e7d1169 0xaa469f834d0692 0xef404a87371166 0xd341a48e7c8553) (w 0x102427586d4869b 0x2f9c25386e50b3e 0xd3445a86cf06fe 0x20cc0998d3f012a)) (q (w 0xaa42b8834f1172 0x4cc1138334877b 0x230219ac8b91066 0x11c401e833504a6) (w 0x1b3c1bf8b0709aa 0x230a19ac34f117e 0x9243f888750cbe 0x268c406809d0e7a)))) (q (q (q (w 0xef419a88b5069a 0x220c69f88331172 0x20cc41082a9064a 0x30c43e6409d9a7e) (w 0x1aea154c03d1182 0x105415443359a7e 0xd241f983f91272 0x22e469f8de30696)) (q (w 0x21a41928883030a 0x285a154c34f013a 0x2744348d3f1096 0xd261928883069e) (w 0x47c45a803d003d 0x22cc1a48095069a 0x61419a89950552 0x4cc69f809d10d2))) (q (q (w 0x22e419288831066 0x13141d9409d869e 0x272154c37f0d9e 0xed41b0409d864e) (w 0x25c67e432586f6 0x4bc5d64327813a 0x111425043498466 0xd2e2c5862d06c6)) (q (w 0x194432786330ee9 0xd3e28e8566869b 0x14021d9c40b0ab5 0xd821dac45908f2) (w 0x28dc68c43bd88b2 0x31f460f81668943 0x15ca0e8c1d11c16 0x15ca262c53508e6))))) (q (q (q (q (w 0x259424744eb877a 0x50c4af8dde8a6b 0x27419d864a8287 0x8c4186850d0ae7) (w 0x4ac424464b845a 0x25e428688528c9f 0x30945a7450d92ee 0xca42a686f912c2)) (q (w 0x23546f78dc88653 0x1f9c446832a8ca3 0x25c40268207029e 0x27433389fd0d76) (w 0x19446e482271802 0x27402586768cbf 0x1b4e04e8a148d77 0x6d416d82f71159))) (q (q (w 0x2d5c35d82090dab 0x1eec124807d04d2 0x24b46128299052a 0x244c42f88951406) (w 0x1ee434486510cbe 0xca417f866713fa 0x92417f86d48cbf 0x1a7400286768dab)) (q (w 0xa6403e89210daa 0x9a45ab8a03184a 0xca43dc8689048a 0x22540fc87bb1226) (w 0x91604e885f125a 0x11c41db865910e1 0x2c7c4018e3b06fe 0x25404d84e9160e)))) (q (q (q (w 0x1a3444a86b10a96 0x9a433f46d59346 0x7fc14c8295142a 0x87456282210daa) (w 0x1ee419487bb0d12 0x24b444a885f1226 0x91604e8245184a 0x13a436ac09509a9)) (q (w 0x9a413a8dca8e6f 0x3a40048b688f9b 0x1ac45358e7d095a 0x1ac604e844f0f5e) (w 0x1c123f8c2cf1b09 0x12ac57b84f114ea 0x1c1604e844f0966 0x216a406c73d1b31))) (q (q (w 0x5560a781551bd6 0x1572409cd3f1345 0xb146d344b18962 0x34fc688481f9a7e) (w 0x20ce69f89789043 0x103c425ca1518fd 0x34fc04e897912ee 0x31fc1c5844c90d3)) (q (w 0x21ae04e8d3f0aa2 0x7423d8c09d0f61 0x152c37b803d01ba 0xa5c504811a90e3) (w 0x2b7c5ca48759a7e 0x15422f8b209107 0x223e20383ff093a 0x226e36784d30349)))))) (q (q (q (q (q (w 0x229e62a872710dd 0x241202dc1d500b5 0x1e2c5a748b38cda 0x7f429148b59a7e) (w 0x268c47488730d1a 0x1e2c41288ad108a 0x148a45bcd3f1bca 0x9440ed819503da)) (q (w 0x21cc45a88e90d1a 0x217c4d18a6b12e6 0x209445688451226 0x34fc04e8de50f16) (w 0x2f3c1f7897883db 0x175c10842519a7e 0x7b663481ec8a47 0x249a3c5c6711209))) (q (q (w 0x19c08048b58ad6 0x22e6336892e8203 0x1efa2a6cd3f0a99 0x22ee69f89a30e4e) (w 0x358245ecd3f12ed 0x102445d48bf9a7e 0xd044a4854a9183 0x19c03948c39a7e)) (q (w 0x19e21980c100ea 0x27469f8e7106c9 0x1e3c12b8874918b 0x2dcc67348cf915a) (w 0x27442548e18756 0x81e69f82069097 0x80a102cd3f0409 0x34fc10442039a7e)))) (q (q (q (w 0xd1669f83448413 0x46a1a1cd3f0685 0x34fc08f411b9a7e 0x47669f811c823f) (w 0xa5a090cd3f0241 0x34fc14c42979a7e 0x23a669f89ca8533 0xa6a14acd3f0529)) (q (w 0x274546429b9a7e 0x1c0e69f870291e3 0x25d23b2cd3f0ec9 0x34fc3dc48ff9a7e) (w 0x199e69f86668f73 0x233ec09d0cf9 0x2743404001813a 0x1a0e04e86828d03))) (q (q (w 0x1d42433c09d10cd 0x2741aa4751813a 0x1c3604e870c86ab 0x1c3a486c09d1441) (w 0x27435c470f813a 0x19de04e86768d73 0x29aa33dc09d0cf5 0x34fc5a549119a7e)) (q (w 0x246604e8ba4922b 0xd923decd3f0f79 0x2745b243659a7e 0x24ce04e8b54923b) (w 0x29220dfc09d037d 0x34fc659493f813a 0xc8669f8320928b 0x28ca4a4cd3f1585))))) (q (q (q (q (w 0x34fc2a049519a7e 0x255669f8d6c8a83 0x34da4abcd3f15b5 0x341a4aecd3f013a) (w 0x2746b3495f9a7e 0x25ae04e8d5a92d3 0x17aa4bacd3f15cd 0x34fc54f45eb813a)) (q (w 0x144604e851092ef 0x2c324bccd3f15f9 0x27429d497b9a7e 0x3b604e80ec8a77) (w 0x2d824bfcd3f13c9 0x34fc6ac49879a7e 0x264669f8a849317 0x1dc24c9cd3f1709))) (q (q (w 0x34fc4c747719a7e 0x266669f89d8931f 0xcaa4d1cd3f14ad 0x34fc664432b813a) (w 0x26be69f8c48934b 0x12e22abcd3f0aad 0x2743a644b9813a 0x34fc04e8da08e9b)) (q (w 0x37e04e80de9373 0xe69f809d0005 0x37da4decd3f1391 0x34fc5fb49bf9a7e) (w 0x27439549c9813a 0x130e04e84c28e57 0x29724e5cd3f1ba1 0x34fc29749d9813a)))) (q (q (q (w 0xd669f80348a5f 0x17ea4edcd3f179d 0x34fc06345fb813a 0xbbe69f82ee818f) (w 0x1a1a4f2cd3f1609 0x34fc4a946879a7e 0x27be69f8ab492a7 0x35024fbcd3f1869)) (q (w 0x34fc49b49ff9a7e 0x280669f8b4e926f 0x2cf2504cd3f17dd 0x27407d4a0b813a) (w 0x1a2e69f868a81f7 0x41212acd3f04a9 0x27470641059a7e 0x285669f8d9a9427))) (q (q (w 0x39c250bcd3f1551 0x39aa50ccd3f013a 0x34fc2a24a1f9a7e 0x288669f8dc88a8b) (w 0x363a514cd3f1789 0x34fc6dc4a2d9a7e 0x28de69f8bc09467 0x205a522c09d1ca1)) (q (w 0x34fc6e94817813a 0x97604e825c9493 0x339219fcd3f067d 0x34fc4b74a579a7e) (w 0xf5669f83d492df 0x31d20a0cd3f0281 0x34fc4364a599a7e 0x297669f8b7c90db))))))) (q (q (q (q (q (q (w 0x79604e8d3f03c9 0xb8a535cd3f186d 0x27463f42e39a7e 0x29fe04e8a7e94ef) (w 0x26ca542cd3f1839 0x34fc22649b39a7e 0x122669f8488889b 0x2d6a545cd3f1c55)) (q (w 0x34fc2284a8d9a7e 0x253669f894c88a3 0x61a54ecd3f16d9 0x34fc6a241879a7e) (w 0x139669f84e4953f 0xd02552cd3f1681 0x34fc74743419a7e 0xa2669f82889553))) (q (q (w 0x6ca555cd3f1d15 0x34fc73e41b39a7e 0x2ac669f8d50955f 0x18a3d7cd3f0f5d) (w 0x34fc71840639a7e 0x2ade69f8dcc956b 0x189a55ccd3f1cfd 0x34fc57046279a7e)) (q (w 0x2a4669f8a909583 0x26aa561cd3f1b49 0x34fc11149ab9a7e 0x34fc69d4223813a) (w 0x2b4669f8d78959f 0xf7205fcd3f017d 0x3a2204ec09d1a7e 0x34fc74a43dd9a7e)))) (q (q (q (w 0xaf669f82bc95af 0x107a3f3cd3f0fcd 0x34fc1a4441f9a7e 0x1e7e69f879e8693) (w 0x15ca0a1cd3f0285 0x34fc32545739a7e 0x143669f850c8c97 0x197a328cd3f0ca1)) (q (w 0x34fc122465f9a7e 0x2b6669f8dca848b 0x1ac23e6cd3f0f99 0x1ba414c46b19a7e) (w 0x22541b28a03066a 0x6262ff818895b7 0x28c0f680f11705 0x375a56ec8e7108a))) (q (q (w 0x101c1b2803d00aa 0x2b744ed8363185a 0x239c19a8845077e 0xb446f84adf8e5e) (w 0x21dc73081ed028a 0x100c1b1843317a2 0x1f7c02a86eb080e 0x211456f8add09b6)) (q (w 0xcd44ca87b90e76 0x21de1df872f11ce 0xa843c38c691221 0x1f7c02a86eb1282) (w 0xefc42280b509b6 0x25419a89950e5e 0x812150c8770032 0x1bae1a184db85be))))) (q (q (q (q (w 0x1a343808a11023a 0x100a437c86f066a 0x1644ef8cc50c36 0xcbc3c34877830a) (w 0x357427482c106c6 0x7c2ce8ba10b6a 0x188c4148169007a 0x2844112813912ee)) (q (w 0x6f440983350e7a 0x24ac1df887706ca 0x17843f188b10ae2 0x94c23884be803f) (w 0x7a09cc37f0d9e 0x2e0a00fc1390e5e 0x94e1df84830176 0xd943e282251381))) (q (q (w 0x12fe33989c2865f 0xcbc25f87e9023d 0x204c19a868d1422 0x7c2f0803d00b2) (w 0x241c40f87f8865f 0x129c24884c90aba 0xd463588a28abb 0x19bc49840359076)) (q (w 0x127c04a803500be 0xcd44f587010aba 0x1e1c09284591026 0x102429e842708b2) (w 0x303c2f08d5d0806 0xefc00f825309d2 0x170c5384035865e 0xbf409d819d02b6)))) (q (q (q (w 0x125c01284eb05f6 0x140c60784dd0032 0x1cbc07a8b390cde 0x7e1df801f006a) (w 0xd943f189531091 0x3c41438a550c7a 0x4e43978b8301ba 0x178400f86910ade)) (q (w 0x2d14422401f877e 0x4e610d8bd8806b 0x2d1445b413b99aa 0x4ec1b280dd003e) (w 0x304039413b94aa 0x185c31e81350866 0x8c00e813b0246 0xd652a8034803b))) (q (q (w 0x22b441286130fbd 0xd945628035168a 0x7c01e805500b2 0x137201aca55107e) (w 0x7401a813b877e 0xd600c8a04803b 0xefc129c05909b9 0x223a197c01d01e2)) (q (w 0xefc3c3835706f2 0x13ae4e883fe884f 0xefc5c18035084d 0xefc5c1455d81e2) (w 0x170e00e80f10b6b 0x5341538c590219 0x15c45f3889b0742 0x11c45d384010032)))))) (q (q (q (q (q (w 0x27e421380550036 0x170c56586cf0bda 0x74078832f0aba 0x24da00dc01f077e) (w 0x940b282fb05fe 0x7c26e851700aa 0x6c07a83bf0e5e 0x215c47e88c4803b)) (q (w 0x7e04387d51076 0x6c07a82530039 0x124400f401b877e 0x29bc36b827d0946) (w 0xd842c985ed0a36 0x140c00c8d3d165a 0x28d42c1852d06be 0xefc39780f51672))) (q (q (w 0x164c275401d8036 0x140c1af80190772 0x6c1df8b830a0a 0x10141ce849c803f) (w 0x5361fd83b906f2 0x2b2c0a6803509f9 0x8c00e801b077e 0x192454d4035803e)) (q (w 0x28845198977091a 0x204c3488a370e7a 0x185c0b485950542 0x19ac334866d179a) (w 0x3c401483650812 0x101c1b1844509d2 0x6c27e8019140a 0x8c1df801d006a)))) (q (q (q (w 0xd600f8acd003e 0x8c01a89410771 0x6e00d83bf003e 0x1a44561826f00f1) (w 0x86410d856f02d2 0x3c466a8e77149a 0x30b426e83630052 0xefc00e801b00b2)) (q (w 0xefc565861f0037 0x1641df84dd00b2 0xd841ef8bec803b 0x16400e84031282) (w 0x12d44ed401f877e 0x19d42708e53013e 0x29545ec403589d2 0x1a430b80350cd2))) (q (q (w 0x250400f8a7d053a 0x2dc07a840306c6 0x86c078861d0036 0x16400e8c2d19aa) (w 0x11b420f401f877e 0x18f46528e530fea 0x159400b84fd14aa 0x19c42dc84010cda)) (q (w 0x1e3430e801f1976 0xefc02c84031282 0x3d4078802901ba 0x5e00e801b016e) (w 0x760558a070ded 0x11c423b81ad1ca5 0x16400b84dc803f 0x28742464017877e))))) (q (q (q (q (w 0x145c0b2813a806b 0x2b4c2da409f8b6a 0xefc51585b90a66 0x10245d48062829b) (w 0x9402a858107fe 0x17b42b7869108b2 0x5341df85030a0e 0x5c1b2813b013e)) (q (w 0x1a3406340638036 0xde436c8ba91026 0xf400d80630b26 0x116404f813b004a) (w 0xefc5c183bf0a0a 0x27e2b7869080c7 0x1f744e283210fb5 0x204c3468849145a))) (q (q (w 0xd8c29e845909c2 0x4944a084030cf2 0xefc2f084071aba 0x8c07880dd0036) (w 0x5c1b2809f00c6 0x1f7472a87ca824b 0x1a3408e8a2d15da 0xeb209dc3651026)) (q (w 0x195c29787210bca 0x225469188810d06 0x28c4268c951126 0x536223877d0156) (w 0x203c440830505d1 0x1a3c07880dd1a46 0x6c03180f5066a 0x6b600b8365013e)))) (q (q (q (w 0x1a0c2d187170641 0x22a44278df502e6 0x208a129ce55115a 0x28412988ab0e12) (w 0x474002814d035a 0x1ee4488868d0ede 0x37427383eb1026 0x49400b836501e2)) (q (w 0x6c03180f5013e 0x210c72a8830829b 0x2ec03141ad905e 0x9f612c829a84df) (w 0x22ac023817304a6 0x1ba474881a11152 0xa763dc876f066a 0x208c10f83070445))) (q (q (w 0x27c442e890f1156 0x284053811704a6 0x1dbc1378483053a 0xcd43dc8a110d1e) (w 0x6b40a689811bca 0x6c1f5809f024a 0x3c406e801706ca 0x228a04fc06301ea)) (q (w 0x20443e581290866 0x3740d083310082 0xd94078840301ea 0x13a44c080ab002e) (w 0x8c1df809f1596 0x1382092c01b00c6 0x1a44424856913ea 0x95c3dc88430f2e))))))))) (q (q (q (q (q (q (q (q (w 0x49441881299caa 0x37400b83651302 0x8c1df894101ea 0xd92092c01b00c6) (w 0x250406e80170252 0x8c1df801b105e 0x4a603180f51062 0x10cc39e86690069)) (q (w 0x111400e813b1026 0x250406e801709c2 0x49420383630806 0x27c56584e90252) (w 0x3d400d8023077e 0x2ac488403580c6 0xd40a6c8990277 0x13a4094812501ba))) (q (q (w 0x8c1df809f1596 0x242201ac01b00c6 0x260c5a185070a82 0x2ac00e844509c2) (w 0x101c1b1894101ba 0x4a409284030812 0x177c3568acb09d2 0x8c1df80350052)) (q (w 0x47200ec09f00c6 0xd62198aed1042 0x222c44c83d11065 0x494094801d006a) (w 0x27c56584030812 0x5c03180dd0046 0x1d4200bc3bf0036 0x25b453a84ad0952)))) (q (q (q (w 0x1d64333872512a2 0x25408f401b8a9a 0x9d40f08774803b 0x26443cc8c7b081e) (w 0xd60998a8b11fe 0x1f8a031cb0107ed 0x496424809f825e 0x2e5c4098a151345)) (q (w 0x127c6b984e91c52 0x9c16a8a230abe 0x69c0f488d908ba 0x1bc03b803d0182) (w 0x40447d850701fe 0x159c069828301b2 0x4c3f2834f0ce2 0x48c1b081250a4a))) (q (q (w 0xd92060c4751092 0x23ec51b892b0b62 0xa0418e81eb1162 0xa420488d90bbe) (w 0x44401180ef01e2 0x3542b382a31a66 0x404497810f03ee 0x1f94339808d0a56)) (q (w 0x30442484750246 0x201a060c849013e 0x30642480c10256 0x3fe4c38b0114b5) (w 0x339c2e781df037d 0x25f433341018756 0x48c5ec41259922 0x6b62278aae8253))))) (q (q (q (q (w 0x18d4044824f04ed 0x1ae43598301057e 0x2260bc86c10cf6 0xc0433f86d31089) (w 0x77e42f8913115a 0x87e4b9828f1221 0xc0c4be87970519 0x199c3dc8c7b0ad6)) (q (w 0x244c49387bb17b2 0x26c467422390be 0x2c4439b424f856a 0x1e3c4568257119e) (w 0x1ba44e589b884a7 0xcd450681050df2 0x2484111826f9512 0x2722111c85f1226))) (q (q (w 0x88c44d88d504de 0x88e2b8885f1226 0x23dc11183031401 0x233c053824f1006) (w 0x95c3c78b1109d2 0x19dc33f4223915a 0x9be0998830849f 0xb9213bc66b087d)) (q (w 0x1a243478a970672 0xa0e12b87b9066a 0x189a147c507117d 0x154c45f41e583ca) (w 0x34426680b6853b 0x204a05bc08b1996 0x2aba068c36b1c5e 0x1ba419a42a189de)))) (q (q (q (w 0xc1e6c5889485ab 0x310a197c0b11a71 0xd146f0826d0726 0xcc637c87590686) (w 0xaee15d809b10e9 0xaea13cc2790ef5 0x275c1a042bb84ae 0x14fc425435f9476)) (q (w 0xe86431891b13d6 0x1e645ec86a501f5 0x3ee3f588bd12a2 0xf244a843d181c6) (w 0x204c393840b07ea 0x18340f3833087f7 0x35bc1b2441f8c1e 0x1241b783f8884f))) (q (q (w 0x271c42983f688db 0xe2c33b8a7688e3 0x13b41f983f50012 0x19ec057449181d2) (w 0x21a425b890c815f 0x64411a44b58da6 0x1eec4e783010606 0x29ac1b244dd8682)) (q (w 0x13b6195833489d7 0x424008808b02cd 0x14c0918cd50206 0x13be30b89c30062) (w 0x1fe216ac2d51285 0x19ec389450593c6 0x3a4470481a08a2f 0x3fc04a82988a5b)))))) (q (q (q (q (q (w 0x8a436740ff82e6 0xdf41b0422989aa 0x15061dd857e8a67 0x240c4518e5d0669) (w 0x159637d89008abb 0x7a2137c26f1145 0x15fe10b8219034e 0x2ddc0a5c14b1211)) (q (w 0x26aa2c0c61701e2 0x260402682571d1a 0x6f404a80b112ae 0x1e940d3836501b2) (w 0x1bc03684090436 0xedc1b081670026 0x1a4c01c87ab0ae2 0x9c1dd808b011a))) (q (q (w 0x63400b80f10786 0x48c0a585270062 0x9bc4e186171c22 0x291a01cc581074a) (w 0xc40fb810d0116 0xd94022828880db 0x165c0588c6315de 0xe544e88a47063a)) (q (w 0x22c220810d073e 0xb401080270a4a 0x140c22c814707ae 0x13342b3866d15f6) (w 0x48c33980f10ae2 0xe400b851d174e 0xa1423b8afa8043 0x8409f80310212)))) (q (q (q (w 0xe4091851d01e2 0x100a010c0391cea 0x129c36740398cb2 0x278c336864e828f) (w 0xa1645388d2831b 0x27cc44e8e091289 0x210a144c0dd1b46 0x29341b28289050a)) (q (w 0x2c425183630706 0x48c04680f705fe 0x2ab2142c0210a56 0x34e06a80d30022) (w 0xa265a6852d1061 0xc740348281016d 0x7dc33683e719aa 0x2de292852b011a))) (q (q (w 0x25405b828906c9 0x177c142898101a6 0xbfc06e80230052 0x1dac07b81f71a66) (w 0x48c2958671011a 0x10ec21e84090042 0x19b421b845f0a4a 0x323a05bce77031a)) (q (w 0x2ac2142ccc1099a 0x254144cb4d0672 0x4bc3e580eb050a 0x4fc33980211cc6) (w 0x323a142c9fb016e 0x330414289810162 0x2dc09f84cd0ce6 0xd6c22e40b78042))))) (q (q (q (q (w 0xc7604681f6850b 0x9de22e835b04ed 0xc6e18d831902cd 0xe5401082770295) (w 0x10242264277816e 0xd8c34980210ebe 0x16545e6439f816e 0xf841cf87ab167e)) (q (w 0x2c413b849f076e 0xe541c180b71c22 0xe7e05b814a84ef 0x2ac404a8285093d) (w 0x2604137866b087e 0xf5e01080b7072a 0xf861f085ef087d 0x19a41eb82b704f5))) (q (q (w 0x2dc1cf82771302 0x1e5c67d83f287af 0x204c3dc8a0d0e4e 0xf5c1db8d2d036a) (w 0xf8459f856904ae 0x26041cf844d0f56 0x10241b1839504ee 0x843af826f1c22)) (q (w 0x129213bc0b70d26 0xa1670883b7050a 0x8c567821b0205 0x3dc08482b705fe) (w 0x33405880c51302 0x185c0108123050a 0x1254269827b04ee 0x2dc70883b707c6)))) (q (q (q (w 0x11cc1768288818b 0x48c251849d012a 0x3140108b88819b 0x234066428584ee) (w 0x270c30b8031050a 0x3145c9898104de 0x2de05b8e1104ee 0x198c240801901a5)) (q (w 0x178c317814b0932 0x1e243d3860919f2 0x21c60085a10a9a 0x2344e1812304f6) (w 0x298409986171c22 0x19a40a540198aca 0x663678019018b 0x5a4260838b14b5))) (q (q (w 0x6d43d9820f0e86 0x25cc439899104d6 0x15c10d833b067a 0x252c1b2860f0f06) (w 0x1dbc062827b143e 0x15343dc87890f4e 0x23f441d890501d6 0x1b3c2b2801910ae)) (q (w 0x10bc32c83b708c2 0x1d7c05c8429086a 0x120c70889c304de 0x6605b84090042) (w 0x2dc219866d013d 0x263c423409f8032 0x102404f8c391082 0x10c426686cf1c86))))))) (q (q (q (q (q (q (w 0x2dc219813f0ce2 0xde416940198032 0x159c2ec809f958e 0x270c31e84cd016f) (w 0x1e2066c123027e 0x14a42ec80d3824e 0x640918567013e 0xe940b28402813f)) (q (w 0x83e409874b1666 0x9de1578ceb0d5d 0x28dc142c05706c9 0x6d413b8acf129a) (w 0x1be44b988730492 0x11a439542778a9a 0x182c4c383cf071e 0x9dc19d83390c1e))) (q (q (w 0x1e2402e83eb1296 0x52a13bc8fd0a9a 0x9dc48282d38cd6 0x33409980eb041e) (w 0xd92107c56504f6 0x19ac53080ff0f26 0x17c4c08c010296 0x1ba43b7820f1076)) (q (w 0x9bc00c83350f72 0x159413d80210ebe 0xcc1b0409f813e 0x6406684d10992) (w 0x117c05b409f813e 0x27c70881350066 0x27e00c8123019a 0x352205bc18d1c21)))) (q (q (q (w 0x2cfc5ac8b1d004e 0x14c1b240cd8ace 0xc403b821b13e2 0x28440668de7007a) (w 0x35c1b240cd866a 0x2d4c5ac82cd074a 0x2c4066887d13f6 0xe6c393874b0b9a)) (q (w 0x14dc5c4881306c6 0x141c2fc847906ae 0x13342b386730cda 0x27c00c80210246) (w 0x52c066c56f016e 0x18c4342870e81ff 0x95c2d486290c66 0xd8c1b38b931302))) (q (q (w 0x15ac2f285e71656 0x1ee43b785a1127a 0x15ac1d585cf0af2 0x130435c8740826b) (w 0x10444c3864d08d6 0x182447e833d081a 0x2cfc2f18b13195a 0x120c2d081350f56)) (q (w 0x9ec3af856f0172 0x1df42a687a70f12 0x1a4c2b284470f2a 0x27c05b80cd04de) (w 0x2e60668e6d0042 0xc6401387a500e5 0x178c1b28dd907d2 0xeac13185cf037a))))) (q (q (q (q (w 0x9bc09187ab0ad6 0x270c01d86930ebe 0x17d459f403b8c2e 0x13441db84990076) (w 0x1df407f866b0172 0x33430b8565088e 0x27c00c80210ade 0x283c1b2403b816e)) (q (w 0x1bc10d87a5007a 0xc404580c300ee 0x291c0118072813f 0x2e601880f703ee) (w 0x48c058809f1301 0x1bc011806c813f 0x128a066c03100ee 0x8c1c18109013e))) (q (q (w 0xc4269856502ca 0x185c33480cd0026 0xec33889c31c22 0x2e204fc1230032) (w 0x62c06182190482 0xa41c18b930946 0x27c039806d159a 0x8406680110026)) (q (w 0x19a43378e1109a6 0x19c44e186170062 0x1ce09180190076 0x4423d80cb0b81) (w 0xcc6978361098a 0x8403987fd147a 0x384426989c30c2e 0x19bc09180190ce2)))) (q (q (q (w 0x14a201dc03b0cd2 0x159c5db875d01a6 0xec00c80210246 0x9fc1798bcc80e7) (w 0x27e0588b9305a2 0x2edc065c4990295 0x1cc30b803b0042 0xa0418d80b881ff)) (q (w 0x117404680d501ee 0x48c0588bdf093e 0x270c30b80190042 0x327205cc0ff00e6) (w 0x35608480f701ba 0x8c1f4865d0219 0x30c03780cd004e 0x23422e8361093e))) (q (q (w 0x185c01880190246 0x2edc07f80731386 0x260406a803b0042 0x9bc01081230172) (w 0x1cc4e186170062 0x8c067403b81fe 0x185c0918be10222 0x134400c80cb1386)) (q (w 0x13344e186170062 0x32c30b40738076 0x17d455e87aa8173 0xfa44cd806d0bc6) (w 0x48c223877d0172 0x270c30b803104de 0x14c011869306ca 0x1d7c00c8165004e)))))) (q (q (q (q (q (w 0x132426883610042 0x8601d84cd1386 0x1bc008831b0295 0x270c01880730042) (w 0x48c01d84cd0c2e 0x41a00cc0b70032 0x31c2010c08b061e 0xc4c07781cb0d52)) (q (w 0x185c00c816102b6 0x2cb424a80768077 0x43463880b117be 0x4409180190042) (w 0x1ce18b814a80db 0x2f7a03bc6170032 0x1dc036408b8162 0x844e1803b02ce))) (q (q (w 0x64708861701de 0x28d45db406d8246 0x25dc0b9814b0aca 0x48c1ce808b1302) (w 0x270c30b8e110032 0xf7c0398be080ef 0x17cc046807706c2 0xd94037821b034e)) (q (w 0x73c01680251502 0x59c008806d036a 0x6409180ef0042 0xec4e186171c22) (w 0xee30b89c30062 0x159c08484770a49 0x1474295845c80db 0x234292406d80da)))) (q (q (q (w 0x1ba039c1f70ace 0x158c2ec80130f86 0x1b424f80b100e6 0x6409180ef0062) (w 0x278c3f1803b099a 0x39cc424864f025e 0x19b401d40138076 0x18c4c940138026)) (q (w 0xee11384ec8033 0x18e251851f0949 0x12d2036c67d1755 0x15343ac813718ae) (w 0x1ce209895080df 0x1de486870706e9 0x17aa045c0491265 0x1824700408d836e))) (q (q (w 0x1e24321892b0bd6 0x154425b84bb0a9a 0x250c2c3856c816f 0x1444285830d010a) (w 0x1a1438f870d0ed2 0x2ee431540b982b2 0x66405c824d052e 0x243c42e80b70c9a)) (q (w 0x111c3ca854d0f4e 0x12ec25383350dd2 0x78425788e5096e 0x30e4b18926816f) (w 0x30a065c64d0c0e 0x254406586330ae6 0x12dc50b8a01016e 0x1be4145890f10ba))))) (q (q (q (q (w 0x2de320854d0f4e 0xc82061c0e91221 0x80a065c0070012 0xd92066c1950326) (w 0x3d42c140cf8472 0x3fe63e836481ab 0x58a083ce0b06c9 0xc0c4d2410984a2)) (q (w 0x4d618189e88223 0x206a0c5c9ed135d 0x21c41b2418d8a4e 0x69e4cc8364832b) (w 0x35a20e8c1d106c9 0x14d204ec7eb013a 0x1cf41c48009079a 0x276c4888163117a))) (q (q (w 0x23bc52b88ed1026 0x29da0fbc7af10aa 0x20b41c48dbf0e0e 0x204c45e88330e7a) (w 0x20d43de88388407 0x31b2107c8371082 0x1c9453a840f0bba 0x22f441980a90e76)) (q (w 0xdac4df87b90cce 0x90634086c28473 0x259c476417b82f6 0x25ec5858d6a84a3) (w 0x2d7a13bc8130e96 0xae40bd427f866e 0x1ba412b8a970536 0x6bc6d64281866a)))) (q (q (q (w 0xbb6055832c8573 0x104c1b58a751231 0x1dc442242f398ca 0x1a0a18cc8471802) (w 0x25ec4ec80a30152 0x248218dc2030d62 0x9c2196c8d11326 0x15dc48642718e1a)) (q (w 0x15ac024858b0cee 0xbcc53a8bd10a92 0x554632836b0826 0xd5e20e883285e7) (w 0x129c089828f0acd 0x1cf4091882d155e 0x822147c44f1026 0x159a1bcc151029e))) (q (q (w 0x375418d438f8bb2 0x111c3ca86a31116 0x1ac41284395889e 0x1a8c1ca80ab0dee) (w 0x111c346879511be 0xe56274844f1026 0x1dea1ceca1d017d 0x314c568439f8afe)) (q (w 0x85610a836487af 0xf7e104847d040d 0xe7a1f0cdbd122d 0x13d213cc18504f2) (w 0x9e21cfc95107da 0x244408e8095007a 0x2f321f1c8130d1a 0x3ac30843e78162)))))))) (q (q (q (q (q (q (w 0x12d21f4c80507c6 0x229445788810a7e 0xfb640989eb18ae 0x24a443486d310d5) (w 0x243a1f9c917112e 0x103e3c0857511c2 0x2262208c25709b9 0x24441cf89310742)) (q (w 0x2424409868d023a 0x111c520866b1c52 0x129c54643a187d2 0xd346e384150853) (w 0xd040f08ab109ba 0x272415b853f04ae 0x23b445088f91112 0xfa41d0885511de))) (q (q (w 0x1c9c34685ff0b0a 0x1ba4380881313d6 0x7e42a687a7066a 0x344af43a185a6) (w 0x1a343358e0687d3 0xe841b2804d1026 0x2a940be42d385a6 0x1b042d786310602)) (q (w 0x19ec3bc870f16ae 0x88400586830cee 0xec400680d68743 0xb843b3871b0d02) (w 0xfb445142e18412 0x10be0a0867687db 0x2234449890d0756 0x1bc369840e8863)))) (q (q (q (w 0xfcc284853f0862 0x1d144f58c57073e 0x1a3408e80491222 0x19cc169439f9026) (w 0xfce11f8d6e85a7 0x1b52207c6730ebd 0x1a8c6d54431807a 0x113c45f80a31ad6)) (q (w 0xf402384d509d2 0x4143a58795012a 0x3ac4098447026e 0xc6c4c48402886f) (w 0x113c6b586a3074a 0x10426a84e911be 0x29043ca8095007a 0x16142238137020a))) (q (q (w 0x6444dc443b81d6 0x1eec4a180a70606 0x37bc09b810506be 0x22745c588d7110a) (w 0xcd437488cd10a2 0xf8c52c8364887b 0x11061698b8b087f 0x22c222fce2907c5)) (q (w 0xb4c22f83650876 0x10ee339866b0882 0x4120a3c14709d1 0x22c4218c1370862) (w 0x110433983948883 0x1614335843b11b2 0xf9c70a42d385a6 0x10ee39c840487cf))))) (q (q (q (q (w 0x3032220c6731211 0x201c26483b70a7a 0x5a401e8a9088bf 0x2012239c59d080a) (w 0x19cc34942d385a6 0x11ee339814a88f3 0xb4e169847d8cd6 0x1c9c1b2849107c5)) (q (w 0x264c4098e8312a2 0x22bc45188ad0826 0x2284452884f113a 0x125607583e28923) (w 0xd92260c0eb09d6 0x14c0fa44c587c6 0x6f41d7814080a7 0x19fc4d280af0e32))) (q (q (w 0xb0c1818a110636 0x25ec02382c5057e 0x28845a28137066a 0x12541b282270076) (w 0x2354466885111ae 0x3ac14585850982 0x131653584c4892b 0x125607584951196)) (q (w 0x2c4264c1851799 0x2a2c643836509d2 0x23b420989931d06 0x125446488f911ee) (w 0x192a248c2d30922 0xfb45008703049a 0x228c45684b70f76 0x22744578881144e)))) (q (q (q (w 0x1256452884f156a 0x8c4268c6d30cfd 0x272409b83030602 0x24b4275c25712e6) (w 0x3ac48b8861112e 0x1bc25d886889eb 0x117423b80f680df 0x233a07bc145093e)) (q (w 0x217c4898c2500de 0x142e16984f5112a 0x15dc3218bc715ed 0x24e435185eb1626) (w 0x127c1b18445089a 0x254274822d0946 0x1c9c3c487950092 0x129c25d84b7137a))) (q (q (w 0x41409b89511516 0x264c409854d088e 0xb4c27a850b0826 0x8cc42581428a17) (w 0x2edc24c80f70f9e 0x236425384bb012a 0x1fcc17f8d2509d2 0xd7c272877110ea)) (q (w 0x22146f782570576 0x2354466885111ae 0x124424a80eb0a16 0x8c44dc414385a6) (w 0x29c08282bb8f76 0x95c1af88750606 0x215c47e8907120a 0x3ac0a1888b0d5e)))))) (q (q (q (q (q (w 0x50e24882d3092a 0x141c04a82ff01ed 0x28043a484e90fa6 0x25442538c870e06) (w 0xadc27287010466 0x1eec209899304ae 0x23dc4768889066a 0x50c46488a111f2)) (q (w 0x32240a1c2d30922 0x125633688d88923 0x12460a184910982 0x126616988b90285) (w 0x2264431891b0575 0x2d3444c42bb8606 0x414024866d0576 0x322407584f50932))) (q (q (w 0x125416981430922 0x50e0a18c5b0286 0xaee119842111d1 0x1fbc5bc8e1b0005) (w 0x1ac401e84e90452 0x22941f5858502c6 0x204c34686a1109e 0x9e2001c3350e02)) (q (w 0x46401d836500ae 0x213c4528003012a 0x22bc2a682bb0f96 0x135418d84e88007) (w 0x474248c095007a 0x204c34680031222 0x213c45283eb0b0a 0x2d8a001c8ad1146)))) (q (q (q (w 0xabc0c28d6f02ba 0x1f2c50c834906ca 0x1266456884f114a 0x15c4260c5d71499) (w 0x142e65d82b900ae 0x19b40a4806714a9 0xec510803d16f2 0x26bc24c850b06ca)) (q (w 0x213c45283350e02 0xb4c4508003115a 0x124409b40038286 0x3ac1f58585020a) (w 0x245c43089070293 0x217c48981488923 0x54c4d24499920a 0xc0c46f8d4d037a))) (q (q (w 0x13541138437057e 0x2541b2899f12c2 0x1c045088795007a 0x111c082813707c6) (w 0xa2c1f58585066a 0x1b3c274443781d6 0x1262285c4a7095e 0x50c1698491086e)) (q (w 0x7d42b844918006 0xc9224cc2b900ae 0x100c6fc88f508c2 0x102420e81bd080a) (w 0xf416189a5189e 0xec51082271d06 0xc0c180849906ca 0x284415d89af0fa6))))) (w 0x161419a854d0e02 0x2154001828b0286 0xb4c47b88f911de 0x192c49111da)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217926),(1,614088082995249547462066831391),(9,1761313),(10,1121499123834839191),(11,1794255),(12,6774857167175438271718990585004046),(13,16617317563898506783108653452416507932),(14,1288112508703596558),(15,64383085321286005657092240),(16,56523960509000859153277068),(25,114363102503057),(26,20106845318691549277119608290722201631),(28,954876934013198478),(29,34155843964615892427595790),(31,72542412189929220768891024),(34,113259361722383),(41,1058472918307430545),(45,1135039063265132731),(47,126456119107681),(48,136354878382177),(49,968387732626915470),(50,65288783350142316842197135),(51,68009715026031669142495374),(54,32039854976035746497052678),(55,164713282907300588284508478824441612328983),(56,14363025557),(57,508960090381475872),(59,252569994259112268749202841606),(60,1277980),(66,111838108835818465202454612),(67,1117024664419754081),(68,38091735754146744303198525659517859394725582487558),(69,123615579906890551015989263),(70,269902968529905427266192924715),(72,14564114486),(78,247617327665905495750696239135),(79,75264487681061776205996185),(87,25993897523210070901538822),(91,579392512302747952907630862368),(92,1247025065784709751099246833457263123199616743087707919009788010496034),(93,126458200187035),(94,983070),(95,8855446074959027961910),(96,1135030814846926881),(97,409845160357314579),(98,16711942177),(99,10552672619533011517454),(100,503637843613113687644375517503099821686818),(101,58830784421895),(102,1360118426701742121),(103,132503030833198),(104,463918595677175822),(105,10469253151),(106,1139531114798833832),(107,12322780866295170981919),(111,1012721392360838498943123038222),(114,123616354679162591376637986),(118,1825612476385536330874805383479311),(123,36558191984233866239909207300465934481),(125,2028481148540296019733353320390682),(126,16711598134),(127,842268248410013742),(128,7342497225312352008643822783447046),(129,8264934056631018258465),(130,409860003831472142),(131,1058448728111824942),(132,29319698144468330805977110),(135,990903529190432916),(136,3367551376800415157656411500290138221190660130),(141,1288047087694594070),(142,1288047087694594062),(143,1288047087694561294),(144,1288046537603203086),(146,58830852251686),(148,10805018672),(150,130872971697813208642543630),(152,3948067134974747598862),(154,1441184319573172256),(155,409860003831472150),(156,11878760480),(157,391843406298734618),(158,1013431426891849943),(159,10201727009),(160,409868250168680467),(161,74961924193767043591569439),(163,127007485272150),(164,4685749155846524583941656270864415),(165,16913268769),(166,9297978716112698990618),(170,1612415116274950179),(171,111234457600773039487164461),(172,14905419600110310195234),(174,131953543487632),(175,747791954910496507628202745873),(177,17594266599438),(178,123159195017249),(179,12081004712),(188,10846928735012546469894),(189,30829305680793253087166470),(190,10847144912192706764806),(195,9150666024529219026974),(196,8486326499166240120864),(197,13024441748165763760160),(198,9335061429124296605724),(199,132506923425937),(202,708172733762614003680923615263),(203,1441184320109928477),(206,1135011021960126620),(207,127006882013353),(208,247715023680618510),(209,126455515504777),(210,9150666051479267893455),(211,11806758473766678151200),(212,594274089419844137426158207116),(213,8670983143871089336518),(214,50033618108438),(215,1040455771220271273),(216,1657386792259289135),(217,9150548884212012007446),(223,2140029502325308669958),(224,1342130966160048171),(225,1342130966965354539),(226,842269349196734606),(228,69823362217046124644319377),(232,1058448727105191982),(235,61146921975065661993044060364001869858),(239,594267438039940034535935508503),(241,1013428126947156118),(242,264950301936595051686457032738),(244,98967926169768),(245,103915594293390),(246,1080966175620202514),(248,9298240006268235931823),(250,1058472918307430542),(251,554663031952622188590629380118),(257,252569994738786168058883457056),(258,1360113478899417102),(259,1360113478899384334),(260,1360112928808026126),(261,1116995523670302840),(263,8486484176286729830430),(265,792729752825872427),(266,96768432914478),(271,18136064266755552825303066),(273,4868357726708106321942651355791391),(276,1040449725315358862),(282,2271877479334687806636249575604240),(284,2089335806503677274189877647507487),(288,162180246945798),(289,16711630906),(290,614090802672497257324189319199),(293,1085494518957351078),(295,30225064149929771279728646),(296,8265123232001669980187),(297,326709458124557071363288012248810514546719),(298,11437373171306787553299),(302,17531416866987304116436998),(303,136355616063521),(305,13355924651156800397354),(311,123157785034785),(312,289708195437664667596891717671),(313,9150666050929377599600),(315,17614238563213073692367610128231448582),(316,1040432130981806222),(317,136354475212833),(318,1396146123604934675),(319,777458384895053158769477689390),(320,2454424119643551527221861237800966),(321,265742617403465750),(322,113809185431598),(323,963884131993116827),(324,265742616799428630),(326,503677388429966783051636885695758470578210),(327,68009751608732953795108895),(330,1396146674501828646),(331,1396146674501828630),(332,1396146674501730326),(333,1396146124410372118),(334,3579078226799849906202),(335,113813212414094),(336,3357699275819103510550),(337,8302025743848468324497),(338,8855477611153751400478),(340,1040455223410811022),(348,74962256293718160636829871),(349,15200662114420499152913),(350,8855274856800871374880),(352,1135043460573347929),(356,842273747780182166),(358,138554237534383),(361,9150670555078358155295),(362,32439351566374),(363,932353986262253710),(368,685564712868342682121733782127868803403152529361814912675010934263118378559488014),(369,71952335094390630085134960507564015639),(370,1414163272303001642),(371,1414163272303001626),(372,1414163272302936090),(373,1414162722278686746),(374,11437373171306787553311),(375,55617339480852335115362330),(377,2194797043434361205291442776475159045388926410907260813343),(378,931007081019835672894481694776),(387,1080966177365033011),(390,247606446115881701997610811420),(394,1139535512979595432),(396,74962256072970853817778206),(397,16949685427405916440410709178099949594),(398,8117526745474831425681),(399,1135033563759697991),(400,58830784872486),(401,1121499123901980838),(402,614088083216754593192313356319),(403,1841990941372784663),(404,9150666024530091565088),(405,1072086298937728802744458010638),(406,72544035606949261717733408),(407,9150553435095270105118),(408,560805281397815644977811022251331831480352),(409,12618554831197564493894),(410,432),(415,15975272211790069760031),(416,1441218405239021600),(417,175925887369248),(418,175925618933792),(419,1040432681274720431),(420,62126165319697),(421,7505377983709173423876106913333298),(422,62476170250782487533876831007606669346),(423,8302021240248908120221),(426,1805998431794724936),(427,508960090112991264),(430,1121523313157791913),(431,4464382314254637989914),(432,14228750536),(434,1425454),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504451858438),(444,166029410197518),(450,8486466158589753508040),(455,8302007725051442626717),(456,1058466873409716429),(458,37222805977165799085288116127361400863),(459,1080966727188471920),(460,138548129423375),(462,74962256262186367517638710),(463,33070332911130015918285395317629849648041340166170),(464,90553181084859544609938703693874585354345996773154834),(465,1139513522277163178),(470,1486237360290627659),(471,1486246156383649867),(472,1486246157188956235),(473,12986944727638216384544),(474,8486488680436583743642),(475,119311441690777),(476,139103053766856),(478,986406530055766216),(488,2028481148541439834960613202976797),(490,542281209391555010140188172302),(491,421967084667289578646179748031015021772834),(492,74961887160650264221007992),(493,9298240006267967348906),(494,409870999954382877),(495,91282754872004453815599118),(496,206724829847640),(497,8523220016995036815386),(498,12987052816778924843040),(499,5030569958189049701855945177112654),(500,3357663246469174509575),(502,337597330142431757359596737468186002448407),(505,1085494516071653521),(506,1504246261309063182),(507,1504246261309030414),(508,1504245711217672206),(509,436892599731879950),(510,8265118744350733107257),(512,123709286916303),(519,132505781616673),(520,435612939698086789559169020405141632974864),(525,8855495597511828373670),(527,4594454426482128090202614201080814515964362784),(530,69823841746828046554751146),(531,127005875372078),(532,6775032974305175844178465715904529),(534,1022436976610304150),(535,117571393598229168649396230),(536,69823399114991684550918175),(539,38385880456145530979265675086698643487),(540,8892317028064202793105),(541,515045623493168444301780860954),(542,5030577385829285409592761982910495),(543,76170849959325822519336986),(544,16913408096),(545,1657386792527863825),(547,416),(550,481935193277063238),(552,856757880895007686586643243027),(555,12470404365078758055954),(559,623994626251410553930956455960),(561,9150666051479267770566),(566,12322888955435275247623),(568,6774919089568719059797132448415758),(569,6125859696912937899834266526113839),(570,123709622419609),(572,132504976212001),(573,16913408033),(574,1974305),(576,73752592536779443454320793),(579,72844680538322124993282214),(580,826978101976098343806891646990),(582,1540279456911474758),(583,1540279456911474710),(585,1540278906820018198),(586,15101182030),(587,121510733349021),(592,69520835506110756309753871),(600,12986944724889504055321),(602,1349331213576606419231832020547063060069867543),(604,15052993577442018426905),(607,16174415905),(608,71032915320550245952512142),(609,297135835857889432578000748568),(610,8523219964218478682138),(612,1040433780786323606),(613,56826191963904516446953612),(615,11142297321521979711530),(616,247604632505755320172889235479),(618,1040449725315334286),(620,8302025738900263403673),(621,91276150149420264703877134),(622,3568541202006726980068712615176941253043683344),(623,1013430326775996573),(624,1139531116342493384),(625,13651072556336153288754),(626,4464621025927757226016),(628,1753174),(629,18777373906751267483648785780507402266),(630,30224916589484681816432654),(631,67707963258541419214872609),(632,1558296054712647754),(633,1139531116342476954),(634,5030631847935023668585188399775775),(635,1558295504352788506),(636,1396182408629755942),(637,1085481322938507406),(642,10201333784),(645,1040445321497026649),(646,72543592885088743304986653),(648,15052993577442286829597),(651,179772432990214),(652,1035941726299537583),(656,1040451375120113814),(657,8670992143371145175206),(663,58830449360938),(665,1040449725651321031),(668,16644972664),(669,30226724568569435916591133),(671,12987052816778052313120),(672,986401031759044762),(673,1360149213027319846),(674,70730425516595134570651674),(675,15772467355),(676,12322888959833724805134),(677,10551929453568162258958),(678,413),(682,842273747646120104),(683,544988887400505424),(684,1585320401323098144),(685,1585320401323032608),(686,70730425426523139070091278),(687,6899906535768945041562),(688,104581381609640746623402010),(690,126458870415393),(694,194620672491619),(695,1884387),(696,1917155),(697,2292159902540341538861246558117922),(702,8523238036351483216022),(703,833264898855452814),(705,1139513522344231066),(708,1974302),(723,1080943079164477470),(724,13208413748962376736809),(729,13282196226605859799080),(731,1085494518957662409),(732,123709890977992),(735,32040223802814887383883816),(738,9150666051479267508390),(742,1035947775492735126),(748,123709890822301),(749,69823399137573463825432678),(750,30226355597675110175358982),(757,4021867640762111950892),(760,1085496717511073962),(765,23575750736072334194630662),(766,1135039063399170220),(768,1058472919918108847),(776,16174759994),(778,108203325476540737525571663),(779,15033663521),(780,8080516178031825715357),(785,11142315338119512449038),(786,13355924640160543039530),(787,59380809392170),(795,13726043988679308247090),(796,138555110105300),(797,138555110105268),(798,10470162465),(799,16174022686),(803,104878779373510317423648799),(805,18777373921610175654896431445544673314),(808,74962256181103973447884832),(809,1080990919330308294),(811,13355929156955920621615),(812,116562259992721),(815,74962256289203565623631904),(816,76171182131347188388020378),(818,1008919572671488015),(819,424),(827,213857293451270),(828,1035945575932575886),(829,216056316706822),(830,218255339962374),(831,14315123789751604543522),(832,222653386473478),(833,224852409729030),(834,15089887040847405711394),(835,7785300018),(836,3449143),(837,4169450593402606714912),(838,3514655),(839,3547451),(840,129207784661199),(841,123159127375905),(843,120960977576123),(844,3318031),(845,269902968788146322503121567778),(846,463901001343385614),(847,1116976276981882910),(849,24830951459),(851,3383583),(853,9150517408498885935224),(855,1117015865104793657),(856,2069045967446364228017054028128278),(857,14499591230488700059682),(858,1053965465220816927),(859,14794739135668052885538),(860,1769969634775760968),(861,14351922699557398528015),(862,113811198918822),(863,3186983),(866,3186987),(867,13318999609771288756258),(870,3383599),(871,127008090284239),(872,247723820377620494),(873,1751930493898842135),(877,203421664428114),(879,3187043),(880,3383607),(882,13960339654),(884,3547447),(885,792372901218956279758641651726),(886,3350841),(887,3383611),(888,3416379),(889,13208332681418425950255),(890,247606446115877198397983440924),(891,10551929453568162258970),(893,126450683093025),(896,3547457),(897,30790016974870),(898,3858483556694606079812073033871099106724823046),(901,3219787),(902,1824012830304206920),(903,1837523629186318408),(904,3252597),(906,3318087),(908,3187019),(913,1058466322848104590),(914,3481935),(915,3514703),(921,1657386792527921199),(923,1040445322906222615),(926,3514711),(931,104576031436796394391986205),(933,3514715),(934,145657469609199642671983077534381105168402),(936,30226576990133590396829724),(939,15839551643),(941,129207784661167),(943,123159932780577),(944,114363102478407),(946,27506272499040244306853919),(947,67133518578305132504567109716080394274),(950,130872972157180921396854798),(951,3449191),(952,4464621025927824343072),(953,102816552444058),(958,3416427),(959,3481963),(961,931042135182645058132087799841),(965,136905304703072),(966,96218677321870),(967,8855419042361449373723),(970,3416435),(971,3449203),(972,53330340937759),(974,990912328639266987),(975,792356586808438597562869219360),(978,98967926202513),(980,767579347320991775760293568543),(981,128657893703713),(982,8486488679886492393677),(983,50033685356566),(984,247614305093061503704348508178),(985,15089945614031377539106),(986,8486484158686758821927),(987,6288161063098064325695458599387167),(988,420),(989,66524144861216),(990,463920795304517711),(991,55497297290311987246705503494408912910),(995,1040455772025569454),(998,50033618034741),(1000,119857237147681),(1004,1008909132612509726),(1010,138548934352927),(1011,247724370401951767),(1014,1121523315238363340),(1016,1121498574078992553),(1021,1139531116342124698),(1030,15827770336038032629782),(1033,428),(1035,435578046205519662110949182453532078579718),(1046,1540281106246066246),(1049,53332220182560),(1055,13892812833),(1065,8855419053355559501905),(1068,262473513724754998369123106850),(1074,29319845736439718850330655),(1075,61146942257474661218891842470466420808),(1077,960673812940915499691307376719),(1078,53332421509149),(1079,2176931999320511864846),(1082,16926990841650492131721238),(1084,138554571628591),(1085,708169410360348741612343779360),(1087,931005871798895180185370263648),(1089,1040449724912812182),(1091,1414162721943052317),(1101,8855477611153751400601),(1103,9150593984536695742522),(1107,360331405596942367),(1113,139104327958624),(1114,1080992560946405475),(1116,16107970672),(1117,2028466291749552971558727704526862),(1118,53332488683552),(1119,50583642497050),(1120,4239271222677328702707396220436494),(1121,36573216047057574356574222),(1123,916146359718113035518801985586),(1133,7261716727097430492021553135042639),(1135,203424282624101),(1137,1080977166776803358),(1140,124523824041332732282142752),(1144,264949393471234821048244518918),(1158,1747451636638908488),(1160,17594266632214),(1162,10551893412126692425745),(1166,14942272545964605792262),(1177,15089702383366206349318),(1178,13429720619805338624043),(1180,12322934001327489499206),(1181,102814739865633),(1182,196819561537571),(1183,31133529438104465258635282),(1185,1396148323836420134),(1187,117270269065076169429549090),(1188,7785431122),(1189,9150621011627119288416),(1190,1441214007192518703),(1191,886440030384621480387759759390),(1192,53332488618016),(1194,747805852612901954708832616486),(1196,86447346669393527331102742),(1197,120409074057391),(1198,411077715827796721407849408258558233034758),(1199,409871001766641678),(1200,1441214007192444960),(1202,247616118444883924500303011846),(1204,14942074387581001416719),(1205,14351832620417824284678),(1206,1585320401054597151),(1207,515045622238861879591110434838),(1208,355810211233259542),(1209,32989308665882),(1210,58830784905258),(1211,26391433527334),(1212,3288653839),(1213,436899196801646618),(1214,3481959),(1215,9298240003512141021240),(1216,12214255649),(1218,16175120486),(1219,544997684231733304),(1221,411078048925814595148352666896638757109794),(1222,1630427866859126826),(1223,544997684231667760),(1224,66527433523256),(1225,508960090113040416),(1226,3547423),(1227,1058448728514674830),(1230,1135039063399309484),(1231,1441214006924009504),(1232,72544035498868367010684970),(1233,50583642456090),(1234,411078048925822023393198867443441444667426),(1235,103370795438902506085302294),(1236,1080949679992578107),(1238,9187559539076192723097),(1239,11806956639300933353504),(1240,12322861933837510909966),(1241,8117553744526231134250),(1242,8855198355534348337206),(1243,1040455773166624934),(1244,16616546745664767841152858179516882950),(1245,1040440377856114857),(1246,4464621021529240895520),(1248,91282533294896190184472590),(1249,15033565217),(1252,247611886318976968973818789919),(1253,792375319070627035314632597536),(1254,1013423728900579470),(1255,1396182408629731366),(1257,8523413693780991590574),(1258,10552181678238582693913),(1260,15052993577442018517068),(1262,10551803340134145040406),(1263,1044962122311065775),(1264,16175071328),(1266,8634112177562647789606),(1267,1139513522008596634),(1269,3514721),(1271,70730646931632084994351118),(1273,86322065391674),(1274,203423811911730),(1275,74962256262181963698995232),(1276,1040449725382910154),(1277,1843230),(1278,3481903),(1279,1441182670305615901),(1280,4026990624),(1281,8855473083357954695207),(1282,1035930181158944918),(1284,4464621021529240764433),(1285,279804675603033005058632851490),(1286,32439284351002),(1287,463901001410535438),(1288,3547439),(1289,8276094658304262991257186722897949),(1291,96723216208173269390852128),(1292,3689560502618242146321),(1293,15100985398),(1294,9150593984536427307062),(1295,74962256289213454383177761),(1296,62126165450784),(1298,1058470169864003759),(1299,1116994974383554617),(1300,436899746691670033),(1302,10551749296938616569873),(1303,16644841592),(1304,12617998514),(1305,62129386946608),(1307,93468018745393),(1308,1062978718233223343),(1309,1414163272303042586),(1311,34155733468823776454246414),(1312,3416411),(1313,1135044010933280880),(1314,130869909533786226404089873),(1316,96722773211589328304013344),(1317,1044962120432017583),(1318,1040432130981970062),(1319,1040443126635159694),(1320,7896143326083057901743),(1321,1080977165501472815),(1322,138550948626493),(1325,13208413754460270542886),(1326,2176927492972508094490),(1327,16926990841650492131688462),(1328,131948912320545),(1329,128649773473822),(1330,1053968771675086944),(1331,11031603344631304355874),(1332,12987016787981636993041),(1333,355810211233259546),(1334,100063678767134),(1337,3481969),(1338,1504253408134668358),(1339,14315123814493904920648),(1340,103366957998188231465033759),(1341,1135039063399211180),(1343,2028481147634191950832189986496518),(1345,3039543),(1346,2176968032515577339926),(1347,102816753819802),(1348,3383355),(1349,544988887064903712),(1351,1693419986251063352),(1352,11142315338119445266446),(1353,1117021357562339383),(1354,1630361895893024810),(1355,1396148323836420118),(1356,136349642858551),(1357,9150639005139001606187),(1358,4464621020979418177569),(1359,1116992773346951200),(1360,13960339627),(1361,15772434587),(1363,15772434575),(1364,4464621029226963460152),(1365,8043618185727237685262),(1367,47834259308566),(1368,32439351566358),(1369,11806425144171730042905),(1370,72543814246066556087255072),(1371,10551893420373029634070),(1372,10551893411576601034759),(1373,3652689537967054798854),(1375,481918149437308975),(1376,8486484118005969707050),(1377,8634112156669644849190),(1380,14564376787),(1382,13960339611),(1383,4026990640),(1384,767611684168065468537604784168),(1386,120410617782426),(1387,53882311598165),(1388,63777782030386),(1389,72544035498902454085812246),(1394,119310837670039),(1396,1139539913039519898),(1400,1116992767172804638),(1401,15235342503),(1403,2028466290842674116885172300431366),(1407,916185040805901156987932467227),(1408,118207567044679),(1411,1040449725517127830),(1412,1013413832088191132),(1413,32039412254177977467813894),(1417,13577312604388730871887),(1418,1085494518957400233),(1419,1441182120080048145),(1420,126455716888743),(1423,74962256293718162583183510),(1425,544997681010171936),(1426,13577312604388260962351),(1428,129207382007995),(1429,13208413754460270772294),(1430,100617193595030),(1431,828762948696719399),(1432,94904624852840169098043423),(1434,12617969311018801094687),(1435,57128644878783260614418486),(1437,11437373169657520209951),(1442,62126433886240),(1443,1058448728716075162),(1446,32989308706842),(1448,15772434541),(1451,14315123789751940145186),(1454,16617195862012337906097615151594356742),(1457,837770698043064486),(1464,2028374673607142817089751238328326),(1469,203424885522482),(1471,708163969013839053447290413078),(1473,120410886193306),(1475,534855084556336815274632355976),(1476,981903480452710598),(1477,981897980947316763),(1478,104576031409769848825667615),(1479,792729752825061391),(1480,1121523315976626377),(1483,1135035763588194379),(1484,1630361895557636173),(1485,1013430323218956363),(1486,1085496717980950733),(1487,1378133375638200343),(1488,127008761258150),(1489,120960977551517),(1491,129207382007965),(1492,102816552403098),(1495,842269347316768798),(1496,129205234262173),(1497,127558852821063),(1502,120960977158219),(1503,120960977649876),(1507,1666395639304904723),(1510,102266863665302),(1512,1540278906014392339),(1514,1121523315976560841),(1516,4026925088),(1518,911193692718559914615343013959),(1521,8634058060696819982379),(1522,120402764980251),(1523,1044962122311327951),(1524,8486479672687237652682),(1528,1441184319908610073),(1530,13726043988679308509266),(1533,824254950284402785),(1534,14905419600110645796898),(1536,136351656124446),(1537,2069053383298060412922936460328966),(1538,129206576603278),(1540,1058472920455176334),(1541,129206576603281),(1544,86441553801713007995387935),(1548,1666385743699992595),(1551,102816485294234),(1553,1139531114798727325),(1554,1117024661197946937),(1555,1058449279075868826),(1557,139100435644470),(1558,113813011087535),(1566,16979460126),(1567,16979525662),(1570,1080977167783157775),(1573,1121523865061097589),(1574,1657439569421631536),(1575,15200626076826045120544),(1576,8486511180284925698087),(1578,12322785372643577421855),(1581,15101280346),(1582,111834272372428192084607026),(1583,10551974491763392094230),(1584,61484137663792735386492117807066996763),(1586,12987016787981905813536),(1587,927843788289327131),(1588,1080966175620202523),(1590,12618036865563303231567),(1591,96768768688283),(1592,6936818044912748806298),(1593,846779546095444138),(1595,1040455773099507878),(1596,8375664084311025746090),(1597,3758489632),(1602,94912114086816708009779233),(1604,15101018170),(1606,297137347494716228791800496162),(1609,103371644007166285533864018),(1610,1053968768856514614),(1612,127008760971369),(1616,1135030266030686301),(1617,102816149790865),(1620,842273747780321437),(1622,13577348635934797389872),(1623,13577348635934797389871),(1624,12064621012759039246370),(1630,13651613032277540520018),(1633,8855473096552094556231),(1634,11812593830),(1638,927841582420713487),(1639,61149518423077930108209971155012288556),(1640,224307486441571),(1643,1135043460975173737),(1645,1035941169831927838),(1646,1035927976699158551),(1647,1504280895925338182),(1648,1035907085977788447),(1649,1058472370632253585),(1652,1058449279075877039),(1655,8855274878243026100282),(1656,124806650757288),(1658,86441406101657428185833501),(1659,111613048217770),(1660,13872496542763753201720),(1663,1013393482733314071),(1666,57494912166266088324436131545224568858),(1669,2039838),(1670,103366643761295),(1671,12415533088),(1674,1040432130981970075),(1677,981886983817388059),(1678,9150593986729276547159),(1679,8265123242997524987979),(1680,11437373169657520111647),(1681,8633913996085943459883),(1682,927827290380279867),(1686,129206643695786),(1688,9150620988537844391975),(1690,11437526291494759424041),(1692,136349642858526),(1694,16979820577),(1699,126454038577185),(1701,8634004010904221769771),(1702,481917599077490714),(1703,129204428857489),(1705,15053083657681976754216),(1706,891425031574052344718489354278),(1707,1040455772025577647),(1711,14942268070955837972498),(1713,61479228956678916948735770943967002658),(1714,9298240006267967332527),(1717,1558295504688332826),(1719,127005875372207),(1722,1117021358502240355),(1723,2454441465010640245104871706296354),(1725,1639371844329496620),(1726,936862535235256395),(1727,8634112167667311427626),(1728,123324084731792556202295315),(1729,1139513521673158810),(1730,837770698043023529),(1731,1010267275345448851108805279782),(1732,103916131229862),(1734,1747458235386396716),(1736,1116992773615460380),(1738,127558851551271),(1739,1414190210337841178),(1740,12618036867212570648598),(1743,1558296054712688666),(1749,32039965665507388009103366),(1750,74962256293718160435437736),(1752,123616354679158742280585245),(1753,12027736552154121953286),(1760,963220717485148571653146001480),(1762,981863889644036127),(1763,8043744286519219970071),(1767,3022907),(1770,8043618185727237677083),(1773,13208413754460539248678),(1776,12987016787981637378080),(1780,1058472370632253615),(1782,1657386792527724591),(1783,1117005969499996217),(1785,104580717454789893985386522),(1786,886435798775119776134115835951),(1788,539769061058762446553242501160),(1789,7140022254965532469084536254709792),(1790,7018293135022669957784852675117087),(1791,13208350699117684908079),(1793,931005871798895159290219675704),(1794,8855491099955487432747),(1795,10552672637127210827790),(1796,927843781712404495),(1800,15033630753),(1801,11437819043063127269414),(1804,1630361895557537869),(1806,1135043455740551257),(1807,131944684052510),(1808,14759061656807043137586),(1809,1612345298024603689),(1810,1058472371437617359),(1811,1053968769124950074),(1812,1135026965347295259),(1814,91277847448039477437923375),(1819,1819512527466627115),(1820,76171182131336742020923534),(1822,129207784521915),(1823,1013424829015400495),(1824,108203325476540737525309487),(1825,131951059927073),(1826,129206509420719),(1827,12765556774406822780959),(1831,1040455771018895529),(1834,481917599413035034),(1836,1135030265761964121),(1837,1121524412870746278),(1839,138553095544915),(1840,9150666047630171045977),(1841,119856431841313),(1842,111834272426527461632000030),(1843,1080943082922696719),(1847,13577312588992681992237),(1851,1277985),(1852,123705527377951),(1853,85767141728284),(1857,4464621025927287398432),(1864,2176963524517836308502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501163 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9445c8437145d 0x316c16981430006 0xf40824003864a 0x22544568c2504a6) (w 0x94e001814305a6 0x22bc51387711145 0x1b3c2538431064b 0x50c1f58585072a)) (q (w 0x1dc21cac2530006 0x222427282b7028e 0xe5447c88f711da 0x51e001814305a6) (w 0x6ae367837f0355 0x2ac249833f0e7d 0xaa41b184e9089e 0x1f2c2198057080a))) (q (q (w 0x289c59183650692 0x51c1298a2f1102 0x286a129c1430006 0xf415484e91822) (w 0x94c19a8105132a 0x316c0a380030286 0x22e44824003828e 0x50e001813305a6)) (q (w 0x2adc1038095165d 0x9241a383650cca 0xabc19c833d12e6 0xcd44ca8a110266) (w 0x2543d88aae828f 0xae42b48cbd15ae 0x18b2129c01309d2 0x2a416d868319a2)))) (q (q (q (w 0x89c55b894d040a 0x51c12983650cca 0x23f442b84e90b0a 0x265450887010266) (w 0xa220a3c013066a 0xe9c0a389810156 0x1e5422884f7171a 0x22fc4ca873d0e96)) (q (w 0x113c19a8813088e 0x1a4c137875f04a2 0x4c09984e905a6 0x14520a3c1430006) (w 0x1d3c3b4856d15ae 0x19da129c6770d06 0x2abc090874f0012 0x18b404a851504b6))) (q (q (w 0xae42b48cbd15ae 0xf243518335132a 0x113c409874b09ee 0x1da154c0eb117e) (w 0x4841c580090956 0x265455b8aaf0f5e 0x1d2c27b83c9066a 0x1de45f844f1026)) (q (w 0x2a4051862304a5 0xd941138077022e 0x1a8c1e48a2f0552 0x1d2c3ca84f711be) (w 0x204c22388bf1422 0x49c09982d3066a 0x51c64480eb089e 0xc00984e90286))))) (q (q (q (q (w 0x50e0a38c5b0b0a 0x2ac64480eb0511 0x2ac2129c01309d2 0x228447c8289856e) (w 0x50c4c080ab04a6 0xc00984e9028e 0x28c3118b0a8287 0x89c03b81170152)) (q (w 0x13dc15483c906ca 0x22fc508874b0f2a 0x161419a8813088e 0x13a422781270266) (w 0x9bc1f581478026 0x241447e885704f6 0x15c4d342538266 0x1b9c1b283a50e7a))) (q (q (w 0x191c54b8e9109ee 0x94c4c086af0156 0x1d7c4e18251089e 0x13a4169826f04f6) (w 0x50c00180130266 0x15602a806684a7 0x19e0918e431006 0x48c3e580550fdd)) (q (w 0x1d8414742a9907e 0xe940a387e10866 0x1e5427b88df0d46 0xfac40984470e96) (w 0x3ac00984e9089e 0x94c41f80670552 0xc097812b0286 0x19b43f1406785a6)))) (q (q (q (w 0x129c1bd838e828f 0x10cc02b843b080a 0x3ac7488365028e 0x26040558e7b1912) (w 0x13a4091844f00ce 0xc0098127025e 0x19e129814307d6 0x1f4473180550fed)) (q (w 0x4ac0a1825300ce 0x4da001c0030246 0xcc4307405580de 0x15e430540678826) (w 0x6f44d2406f8aee 0x1c3c072874c8287 0x25ec284841d0146 0x224c4328a8b026e))) (q (q (w 0xafc161888d109a 0x39607582b70d5e 0xc405a8d890995 0x293413c87a50052) (w 0x15e02b8185042e 0x10c5148be51361 0x227445187cb098a 0x7d20a3c8130e4e)) (q (w 0x132404a8163007a 0x39c1d082e084a7 0xde40b188130e4e 0x87411083351422) (w 0xaa629f83fb14d6 0x1f543e787e10fae 0xd94022886f044a 0x1d643ca814704a6)))))) (q (q (q (q (q (w 0x139c2c2854d088e 0x1162ff80030b8e 0xaa211fc23f1a9d 0x15343ac88d91236) (w 0xcd450887010dd6 0xaa602688d884a7 0x94e15482531211 0x8fc1b2866b087e)) (q (w 0x111c3ca86110a72 0xc2738585008a 0x2262022c5ff0b8e 0xb4e498823f8f76) (w 0x704170c6810d95 0x265439384288663 0xe3e19a88131066 0x1b0c3b38a8315a1))) (q (q (w 0x29c214c681072b 0x8ac1178a5f0142 0x246c3f18257056e 0x8ae2c2889910c6) (w 0x24c2117c497174d 0x184433582d30456 0x19ac1cc85c7008a 0x1f82115c66b11b2)) (q (w 0xb4e48b88611432 0x29ac223879504a5 0x214450c87ce84a7 0x8ac1698253119a) (w 0x139c2c286110cd6 0x8ae2ff85c70006 0x13a44148883045d 0x2cec4438169012a)))) (q (q (q (w 0x1b8437789cf152e 0xadc12b83450df2 0x8d40c882d4845f 0x1742ff83030602) (w 0xb4e48d8863056e 0x2c0c881db0851 0x1bbc4e78a9705ca 0xb4c1a086f90dc2)) (q (w 0x95c2e3858501ce 0xb4e48d8863056e 0x1b8c378833105d5 0x29c11a81911286) (w 0x21d418183010142 0x246c11782d306be 0x1742ff85c710c6 0x94c44c82b704ae))) (q (q (w 0x19ac49885c709ce 0x17fc022822b0c22 0x19ac46c85850006 0x14e0298364808b) (w 0x104c45781471d06 0x51e456889d1146 0xa5c1ca807f1abd 0x190c05c82690c56)) (q (w 0x8b411885eb1626 0x12dc3c486e90f2a 0x2a2c3dd8a010976 0x153419a844712a2) (w 0x213c4528b23064a 0x22044518413115e 0x139c2c28147144e 0x22b444e85c70006))))) (q (q (q (q (w 0x130415c40b9808a 0x51e01e804d06ca 0x2a24033c78900cd 0x24b443085850606) (w 0x1d440708d968457 0xe4c23483d30bd6 0x27ac3078c651bc2 0x1bf437f86ef14e6)) (q (w 0x8ac4d7868b0df2 0x104c48b85c709ce 0x353c3f0422b925a 0x86c113823306ca) (w 0x2e9a115c92d0456 0xb4e634822f8a4e 0x26a216ac0450006 0x1be41a18393845e))) (q (q (w 0x2f3404a811b0d4e 0xb545358365030a 0x46e02280030172 0x86c1698a6b084d) (w 0x46e02280030236 0xae40c285230a05 0xd9428380dd0436 0x3a0c4a884c5137a)) (q (w 0x8ac08d84131326 0x46e05c80450006 0x9fc6b183011401 0x8b4118868f0f2a) (w 0x272419a8447044e 0x218444b892d04ae 0xe4c1af422b922e 0x8ac001889505a6)))) (q (q (q (w 0x1aca169c5850b8e 0x16fc38989b3109a 0xfec53a804906ee 0x28040cb83010ea2) (w 0x2c4c2bb86490c86 0x1c9c11682310bd6 0x26f428386f90f12 0x204c54584bb096e)) (q (w 0x264c74189511512 0x46c11582d30826 0xc2e384e70b0a 0x13a208dc0b9008a) (w 0xb4e46b84af07ce 0x36140b0c1610835 0xb4c3b882af16c6 0xb4e46b88d5030a))) (q (q (w 0x244403f8631178d 0x1a144b586770e1e 0x11c18187950cfe 0xafc1618419083a) (w 0x3a0c01d8b45088e 0x8bc40a42d59442 0x8be12b86ef110e 0x18b422280f10a01)) (q (w 0x15b456886e30f2a 0x19fc29386df0d7e 0x8b411883011a4a 0x8bc37c83450682) (w 0xb4c4428def04ae 0x214446b82d506ca 0x161408d88d5119a 0x2e402280030b8e))))))) (q (q (q (q (q (q (w 0x8be2098e828237 0x46e08d80450ce9 0xec169c2b906c9 0x140c31681470ad2) (w 0x206c3fd8527088a 0xc1406e82dd1212 0x23f442b89af098a 0x51e4828a890df2)) (q (w 0xc0c180823107ad 0x2c8c1a089c90727 0x51c44586af04ae 0x111c37c86e90f2a) (w 0x241c4658a89066a 0x46c482885711fa 0xc2c280450172 0xd44b58946808b))) (q (q (w 0x1e9c50883e106f2 0xcd40548221043a 0x424535886f0a9a 0x12bc4c984af009a) (w 0x8c402489b88173 0x4264e48163045a 0x19e37c813500cd 0x11600180170089)) (q (w 0x22c208dc0170005 0x37426241358a36 0x4d644e81350a06 0x13120a3c6730089) (w 0x146c46c807901c2 0x34521cac0030a3a 0x29ac24a43998052 0x140c06e839906ca)))) (q (q (q (w 0xc0228135072a 0x280209ac0030786 0x8ac457439594aa 0x3224022422b91ae) (w 0x38404a89108733 0x4f41be80790946 0x4f600185b90a3a 0x2954070835f1131)) (q (w 0x19b40018ba700f2 0x8ac0228399027a 0x16142e38135028e 0x3b612c80ec827b) (w 0x24440b1870301f2 0x289c055866d072a 0x139c427889d1102 0x286c055828886bf))) (q (q (w 0x8ac09e84e906be 0x171c2c28135028e 0xc00b80450006 0x39c0248280808b) (w 0x185c293814a826b 0x11430b8003174e 0x1abc0558ab0827b 0x14745d341479302)) (q (w 0xc022812700f2 0x16dc44f4045827a 0x228c45888bd0772 0x31a09ec5070ae2) (w 0x35bc1b288d9009a 0x204c5ec868d0436 0x22b2063c66b14aa 0x1ce44e88a300e6))))) (q (q (q (q (w 0x3846348c651035 0x349407d422b898a 0x2144465881518ce 0x2a243ac822b119a) (w 0x31e28380c700e6 0xf9450e8cf5104d 0x1d64346879f117a 0x13a454488130df2)) (q (w 0x38451d889881f7 0xcd4500868f1b22 0x16dc115c3b914aa 0x1142b8813d01f6) (w 0x4f606380030a0e 0x209c40a8135101d 0x24440b18b7f0d46 0x127404a844518be))) (q (q (w 0x1e5c409868d0946 0xdf411541358f72 0x1e7c2ac84a7026a 0x2a2407d86f90eb2) (w 0x1614063813d00e6 0x2422063c5070006 0x15343ac893107ca 0x1142b885b709d2)) (q (w 0x24bc632890881f7 0x3ec2a6875911b2 0xc0638527092e 0x149c48440c78a0e) (w 0xc06386170266 0xd642db8bbe818f 0x14042a083bc81f7 0x126c5e6413d81e2)))) (q (q (q (w 0x2fec06e85010457 0xa062b883e31aae 0x644005824102f9 0x2a44073862306f2) (w 0x94c262804d12e2 0xcd4508828b0b0a 0x337c527424191b2 0x8ac46584ff074a)) (q (w 0x61414080dd06c6 0x9041b283e31aae 0x19ac2ff84e71262 0x1c9c00180c70ae2) (w 0x355a129c0451026 0x24c412083650702 0x19ac2ff84e704a6 0xc02286110ae2))) (q (q (w 0x1142b8800301f6 0x95c44340fb818e 0x9064578897104e 0xe3a129c3411131) (w 0x246c2084281882a 0x212144c89910c6 0x1cc42bd857506a6 0x2c07380010742)) (q (w 0x2a44535837907f6 0xa04144804d12e2 0x15343ac86f90a7e 0x28443dc87970d12) (w 0x242411f8483066a 0x236449589311162 0xc27385850cd6 0x602280fb0bfe)))))) (q (q (q (q (q (w 0x2e454584150511 0x1ee4344854d0df2 0x236449888b11212 0x3ec00084e90cd6) (w 0x812000c5850bfe 0x13411380670d9a 0x22bc483892d1536 0x2161b2886111ae)) (q (w 0x2274451822f1159 0x249c1d08a908173 0xfec07382271226 0x25c429f886f06f2) (w 0x28442c2804d098a 0x3ee2a68759066a 0x233442882d511a9 0x199401d40fb81f6))) (q (q (w 0x215c47e8905045f 0xd9404280b901f6 0x1142b885850572 0xdf409e40858002) (w 0x2ac27480b98946 0x90408484a7012a 0x22bc44b892d13ee 0x1a3c48b886111ae)) (q (w 0xc243d940fb866a 0xc4086413d8a22 0x4f4408814513e6 0x1eec1a087cb05fe) (w 0x1cc29f8dfb0576 0x227445188ad1102 0x1be427388a5109e 0x2b42086c54d0eb2)))) (q (q (q (w 0x19fc35f896b14d6 0xc0c18080a70322 0x1eec1a08a851286 0x244c44a8c25060e) (w 0x153437c88d510be 0x28da09ec7b90d12 0xe9401e85030052 0x4d41b1893907ee)) (q (w 0x104c40987270b0a 0x29d2014c993094e 0x2c4a09ac3d317ba 0x1d420a2c5770af2) (w 0x11a4273802901f2 0x5144c9875918ca 0x13a409a854d0f12 0x264c20984af11d2))) (q (q (w 0x15c4001853f18ca 0x1c9c2a687890eb2 0x1614022813d1026 0xd1412b83928053) (w 0x37bc44286510f32 0x1be401488cd10a2 0x4f43dc86890a9a 0xe4c1a040298b0a)) (q (w 0x2c8c3dd8257026b 0x215c47e888b0d5e 0x3ec086813d0052 0x15343dc86f90d12) (w 0xc2c28001010a 0x326417a4001818e 0x1574548833d02d2 0xfcc3358365009a))))) (q (q (q (q (w 0x15343d381330ae2 0xa600983351422 0x4c137814709d1 0x134113855c810b) (w 0xa448282b906ca 0x1eac3498133010a 0x4137827b1386 0x2772000c0450ae2)) (q (w 0xa63a8890d0da6 0x1d441b184490919 0x102420e83e1080a 0x2a2c1f284af189e) (w 0x1cf42a687a70eb2 0x5c00040859026 0x18946a640018006 0x13cc27080dd074a))) (q (q (w 0x65a063c445037a 0x1be40708305043e 0x29c08f40fb8a9a 0x53c2a1885e821b) (w 0x58c0458910827b 0x29c05086828117 0x19cc00041478116 0x87e026803a832f)) (q (w 0x245c43088d7125a 0x22b4704803a8503 0x2144c8a5109e 0x21e437542f58cda) (w 0xa2417a82a9023a 0x28440cb82b906ca 0x204c19a86f90d1a 0xc1e02285710a9a)))) (q (q (q (w 0x22b47048227040d 0x1346a58a5c86a7 0x28441a983df022a 0x6bc2e24353866a) (w 0xae41b2835302d2 0x402286730ae2 0x227208dc11b060e 0x58c488884f01da)) (q (w 0x3b607c8ab10e06 0x6be52a82530481 0x33fc27484cd0171 0xadc07680950156) (w 0x6bc28e8a1b1262 0xcd437c868f05ea 0x400184e70a9a 0x286c00040038236))) (q (q (w 0xcfc19a40b98236 0xc0d284e9144e 0x46c0cb80b90ae2 0xadc49840ed808a) (w 0x2ac0768a85035f 0x65c0d284e90172 0x11417a80030ae2 0x6bc55888b08007)) (q (w 0x260400984e90156 0x4001866d0236 0x22746fe88a28003 0x151447640039142) (w 0x3b65608d7e8173 0x54440c881d00a9 0x28ec50680fb1a4a 0x346c001879f0482)))))))) (q (q (q (q (q (q (q (w 0x1d2c2a686f90516 0xe19a868f1026 0x16a438181db0de9 0xfb43dd834104c6) (w 0x22ac51388a91c4e 0x2294427889d115e 0x153437c828b1142 0x111c3be87b90ede)) (q (w 0xe00180f90002 0x204c3a580eb073d 0x28a41fd802880ab 0x137429f86310086) (w 0x23bc47c88f318ba 0x1be4145805510aa 0x204c346854d0eb2 0x95c3dc87970d12))) (q (q (w 0x46e21e88c88053 0x23cc47a804d0261 0xa614580550052 0x241c43d891509b9) (w 0xa4128885711fa 0xa2c00182570236 0x204c346854d0df2 0x111c3be87b90d12)) (q (w 0x14441d940298002 0xc240ac86850e1a 0x4c6109836480ab 0x4145988a0d007a) (w 0xcd4347825701d6 0x90612d80ae832f 0x3740708c611035 0x12dc319864a8573)))) (q (q (q (w 0xc943dd83411c06 0x62417ac881144e 0x22842a686f90f4e 0x213c45788a3115a) (w 0x6263358001114a 0x219a183c087112d 0x319429f84b70826 0x221444680bf112a)) (q (w 0x19ac183805f1122 0x42a687890eb2 0x23e427a88d6817f 0x25ac0a2867e860f) (w 0x2832184cb8b0f1e 0x644184811d171e 0xc0c0b4814f0016 0x273c10d8a850602))) (q (q (w 0xc1c3dd82b70682 0xa2c12b865f06ca 0x1e2437c866b017e 0x1a24409868d0a9a) (w 0x1c1205fc0010f72 0x28c2278c6d06d6 0xc242e684e88613 0x41409b8049012a)) (q (w 0x23f448389011196 0x1c9c05f88ed10ae 0x4409874b0e7a 0xb8c4cf81c0817f) (w 0xc0c34086770d96 0x225c5068b4d0142 0x3ac0828005010e 0x218447c892d12b2))))) (q (q (q (q (w 0x153437c8335122e 0xeba0e0c8130d1a 0x1440a086950e16 0xc0c6bb40518bf6) (w 0xca45108caf0602 0x25ec15d800500a2 0x375444a8105026e 0x2244446884d1112)) (q (w 0x146000854d0f12 0x3ac4b588ef0cfd 0xf40ff813085c7 0x644171811d141a) (w 0xc0c0b4814f0016 0x273c10d8a850602 0x95c3dd82b70682 0x1be40e0805f00a2))) (q (q (w 0x1a24409868d0a9a 0x2e1f580010f72 0x5a44bc8d0f0555 0x1dbc031836314b6) (w 0x36aa028c03d0f72 0x1445f8e470146 0x8b411885be8263 0x1eec5068b230c66)) (q (w 0x13a4028888b10fe 0x41409b80950262 0x23f44838901120a 0x2c476825110ae) (w 0x1e9c3a580bf07d6 0x19ac000854d1026 0x1342005c1890b8e 0x8b41188a010602)))) (q (q (q (w 0x225c4e4810904fe 0x245c46b8281010e 0x1a3c49688af10c2 0x15bc4838691066a) (w 0x12ec43340518b8e 0x1cc4c98789096e 0x227420988a50a9a 0x2c02885c7115a)) (q (w 0x1a4400088a90cd6 0x626000800b0ade 0x250c181816f03bd 0x22546128341150a) (w 0x2a2437c892100be 0x5be00087b90d12 0x104c466885105a9 0xc0460141c19d06))) (q (q (w 0x273c1168231014e 0x95c3dd81090682 0x2344485885b1122 0x1ee43448a890df2) (w 0x14fc25b88668503 0x514209899318ca 0x15cc505886685ab 0x1dc418084b70976)) (q (w 0x22146f787bb0682 0x168449e82d5119a 0x5bc0e0805f0502 0x19ac00580510b8e) (w 0x2a243c487590df2 0x40c487b90ede 0x4005856f0d22 0x5be2b7875a80a3)))))) (q (q (q (q (q (w 0x62647e8857045d 0x6240b7c16f06c9 0x14433589050016 0x2e00580170002) (w 0x1463358001010d 0x22020e0c307115d 0x2252001c00b0006 0xa6005866b0052)) (q (w 0x1c3c04486d30115 0x162c5cc836f121a 0x15ac0a7822d0462 0x376c4de84b70b42) (w 0x104c4c98c650502 0xc05f8029028a 0x197c08d81c10a7e 0x15343c4875900a2))) (q (q (w 0x111c3be87b90ede 0x2282001c0010cd6 0x213c45788ad05ea 0x15343d386f9114a) (w 0x17ec58b89b88053 0x28472a8a0d0376 0x225c0758105014e 0x218447c892912b2)) (q (w 0x1a342a686f9122e 0x88c44a40bf9026 0x5042fd411b984a 0xfac0fc8407074a) (w 0xb1412041c1807a 0xd945108b3101ca 0x2cac06583630382 0x222464a8aab026e)))) (q (q (q (w 0x1dbc4498891109a 0xaec19a868f0f72 0x14401480bf0236 0x2c2a6800307d6) (w 0x472072c66b0002 0x29c05082e30bf6 0x8b41188301029e 0x2c8c1a089cf052e)) (q (w 0x39412b87bb056e 0xa405f811b0576 0x1be400183eb00a2 0x1a24409868d0a9a) (w 0x4335800b0f72 0x19dc225890c8007 0x2e341b38b990282 0x1d2c46580b91a3e))) (q (q (w 0x215c48188ed1026 0x96c49f402991fa 0x2d1459885e70602 0xb5c1b240b9995e) (w 0x5a401480b9017f 0x376c1b1800f007a 0x24044828b2b020a 0x240c45188fd120e)) (q (w 0xc53288ed04a2 0x1ee43b7854d0f12 0x111c3be83350d1e 0xe000866b0016) (w 0x12dc11680550ea1 0x2e643dd83410b52 0x1cc4408ab50a7e 0x22b44548e27113a))))) (q (q (q (q (w 0x229442788af1156 0x1dbc2a687590df2 0x51c3aa40298f72 0x11a407d8b990a26) (w 0x27dc44b856b18ca 0x248c494892d11ae 0x1562a6875910c2 0x28042d4830303bd)) (q (w 0x309444a856b150a 0x1ee43b78921124e 0x3c04440738002 0x2cac5cc822d0462) (w 0x14fc2098c651466 0x22144468c951bb6 0x1df42a687591126 0x1ee43b785a1127a))) (q (q (w 0x2dc2b5834a8113 0x1dc42748095094e 0x95c15b84e5052e 0x1cc14085a10112) (w 0x14432f802900aa 0x1ee43cb876f0d12 0x19ac00584470efa 0xa600184e70002)) (q (w 0x247c485885b0285 0x156658837280a3 0x1eec15b8b230269 0x242c42d889104ae) (w 0x1a242a686f91242 0x5c01440738f72 0x86c10940298006 0xfc41b2860f0baa)))) (q (q (q (w 0x1e24465818907de 0x5c044c03d0a9a 0x376c4a5811d02d2 0x240448282b91656) (w 0x299448188a3120e 0x1e5c3be80030052 0x1ee4223868d0ede 0x4335800b1026)) (q (w 0x2e02f89308007 0x2d5a014c0031161 0x25ac48a40b78da6 0x6440b982350cfe) (w 0x273c180830302ee 0x246c43182570682 0x24c411f89251132 0x17fc014800b11b2))) (q (q (w 0x204c346854d0df2 0x400187b90d12 0x1342005c0031212 0xbac18083031396) (w 0x17c11f88990682 0x38a448d8863026e 0x1a242a686f911f6 0x1a4419a868f0f72)) (q (w 0x15bc49888b10053 0x2c00189090002 0xb5401488d88017 0x24bc2a687590f12) (w 0x171c2b789251262 0x2c00180011162 0x115a005c0031212 0x119c34281970e6a))))))) (q (q (q (q (q (q (w 0xc0418181690142 0x1c0c59d862d0c52 0xd044a185a90436 0x226411f8257056e) (w 0x1ba43b7879700be 0xcd42b587b90e02 0x24c448d88631256 0xc00588b1124a)) (q (w 0xe00189090002 0xb6c2e88d7b0a5d 0x1a143c287a30c6e 0x1ee43cb83010606) (w 0x6640c881248017 0x15ac5008c7b0016 0x47400286808017 0x18dc12d82dd1222))) (q (q (w 0xc0c34281590f46 0x1e5c409868d0602 0x28bc00140298f72 0x39633980028173) (w 0x32b430781e70d35 0x168415f82c3066e 0x4d633680028237 0x46c4cf82cd06c9)) (q (w 0x15343c486f90ade 0x24bc431891b124a 0x353c3f141438b8e 0x2d1410d823306ca) (w 0x405c814317b2 0x50e0728135125e 0x5e4535815f0845 0x1b044b585e50712)))) (q (q (q (w 0x19fc656860f0e5a 0xb0c19b86850d66 0x28442a68789056e 0x24bc431891b066a) (w 0xc0c180800f1256 0x179430441479162 0xe2c387415f9c32 0x25fc67c87b308d6)) (q (w 0x1e9c180814718f6 0x218c48d88b10a9a 0x24ac2b58b2b1bb6 0x24bc3dc876f124a) (w 0xb0c1168b70828f 0x2f641a08b45057e 0x3c0af81471402 0x24ac2b58ddb1656))) (q (q (w 0x218c4978cd70286 0x1df409a89251236 0x111c37c87890ede 0x153c000854d0f72) (w 0xe07280b90006 0x240205cc3a5080d 0x146c0c640e58ce6 0x8c411689b8826b)) (q (w 0x19b448041439392 0x57e15782ee828f 0x28020bcc4a7130d 0xf1c036415f82be) (w 0x1b6054854907f2 0x11446cc80a90e09 0x1c9c34687bd06d6 0x636409874b0e7a))))) (q (q (q (q (w 0x65e4e1801319c5 0x19dc06580a90241 0x2b5c12d85150e9e 0x65c4818a6509c6) (w 0x35ac1e4818d0d26 0x22fc346874b0f2e 0x159409388130f72 0x215c13d88a30002)) (q (w 0x4c274813311fa 0x4cc3af82510006 0x19b471441218006 0x11a408b88c0832f) (w 0x366422887bd051e 0x23e446b836b117e 0x1a3427488611246 0x237c409874b0e7a))) (q (q (w 0x77e00987b90f2e 0xc09981471249 0x63462d41e78002 0x1dbc274815503ce) (w 0x4c3dc879711be 0xc090819703be 0x77e09084950002 0x159a0cbc1970241)) (q (w 0x48c09f843317d2 0x10cc3f141e78026 0x19b40f384d9070a 0xe9409780130246) (w 0x13a445f8d6b0a0e 0x316c409874b0026 0xc00081df032e 0xf3443341218242)))) (q (q (q (w 0xd543a9419786a2 0xf3430441df8a2a 0x12cc54e41e78bca 0x1a4a109c01309d2) (w 0x79c3874223802e 0x1884206878283cf 0x13a455c84930bba 0x15343d387890026)) (q (w 0x84c409873d0d1a 0x185c5d38a64845f 0x2cac0998127026a 0x15941b587b90ede) (w 0x19ac482801309d2 0x4cc000827b1196 0x52c00b81210006 0x34209ac0030242))) (q (q (w 0x249446c87e51736 0x406e81150cda 0x484001801309d2 0xe4404a80c0846b) (w 0x1854595892b045e 0x19cc28e88b90b42 0x218c46c87e5063e 0x28bc33689251236)) (q (w 0x1ee43b7812109d2 0x8d400080030026 0x1eb423a40c1826a 0x1f8c40384330546) (w 0x1e428e80130cda 0x4bc00081350182 0x484001812b024e 0xa060c66f0007)))))) (q (q (q (q (q (w 0xde419541218cd2 0x140a1412b9422 0x24144458109020a 0x215c47e88cb11da) (w 0xfec28941099146 0x373c0a2412f8eaa 0x8be209892e826b 0x131211ac2310689)) (q (w 0x13aa11fc8d91c52 0x23ec43188991c52 0x24bc46c88b1026a 0x304090823f0212) (w 0x8fe677889c8213 0x43211ac2b30469 0xe1c1c1410d8092 0x1453f84a30986))) (q (q (w 0x25ec2538509012a 0x20cc4a88137020a 0x24bc48d88630826 0x3ac24186410cd2) (w 0x19a446c42418486 0x10ba120c2410503 0x25441d5886b06de 0x8fc4558833089a)) (q (w 0x229442788a9113a 0xc0848240852f 0x276441642418182 0x28c09887b10d06) (w 0x4144bd8509000a 0x90c0758865026e 0x204c3a5873d0b8e 0x113c3dc87970d46)))) (q (q (q (w 0xcb41b4882c8263 0x28c341870f13b2 0x4144bd8509000a 0xa5c0758865026e) (w 0x1e5c46f86a30262 0x113c40987b90e7a 0x424001824109d2 0x19a447d40eb8182)) (q (w 0x12b417941058006 0x3ac082410989d2 0x416334890881d7 0x3ae07581318006) (w 0x62a09bc2430005 0x141c24b8c6514aa 0x19540b08b628317 0x4ac3c841618b7a))) (q (q (w 0x134113860f1236 0xd940c281608483 0x167c49784130482 0xf41ea41618006) (w 0x61452581f50456 0x11a438c890c83eb 0x156c1c583c90762 0x1d8c62a83f512da)) (q (w 0x9042bb812b0e52 0x7d41b2804d044e 0x139c0b0822f125e 0x3ac2e381210182) (w 0x127c4ca801c82c3 0x28fc1fb84a70e52 0x293c3ce41f58826 0x62c0fa803d149a))))) (q (q (q (q (w 0x355c1b1822b1486 0xc2dd8571030a 0x304090892e8317 0x7d4209824083eb) (w 0x3ac2cf818b06ca 0x31520c5c1610242 0x15dc09587291766 0x24bc20982270482)) (q (w 0x15c44ef8365009a 0x30409081610316 0x3741e18b8282c3 0x62e0b080eb098a) (w 0x24ac1d483d30ba5 0x12a425682df0ea2 0x264c4d78c65028a 0x1be42738669125e))) (q (q (w 0x3842a687890eb2 0x1df40c584e9098a 0x3ac0018161088e 0xc14080c1026e) (w 0x3c6078854081c3 0x1a0a0b0c9d90471 0x244402489651832 0x2e6425c8327023e)) (q (w 0x1d6c25e88ab1c4e 0x22942b7809f0fde 0x20cc2538951109e 0x1e5c409868d047e) (w 0x1dbc3be81090f72 0x11a43ac87270e7a 0x204c3dc844706ca 0xa244a888330a9a)))) (q (q (q (w 0xc45488ad047e 0x32340f3410989ce 0x2fc425e891f0f66 0xd9404f87ff0eb6) (w 0x129c2348231045a 0xcb4033821f18ca 0x1904485885b1242 0x1e243ac86f90ade)) (q (w 0x104c00c411f8a9a 0x1c9c0b18095125e 0x319449740199026 0x12e20c5c54d0eb2) (w 0x218c4038a7f0116 0x27c495856b1732 0x24bc4c98145094e 0x1d6c0c5854d0f12))) (q (q (w 0x15bc09080190092 0x42408f84470efa 0xc07580e10182 0x200c04c88168033) (w 0x89c110821d1226 0x29ac4b8837910de 0x641b289ad009a 0x153419a86f91422)) (q (w 0x38406081090006 0x12240b1401981d6 0x2492045c8130e4e 0x244c0b040998cd2) (w 0x47404580a91266 0x204c34683fb02c6 0x3e4205801a8117 0x2f4448981ed02c2))))))))) (q (q (q (q (q (q (q (q (w 0x27e409873d06d6 0x104c0a28a130035 0x15343c48759013e 0x22c024868306d6) (w 0x204c39e836b17a2 0x1ee43b781550132 0x304084801909d2 0x38407584e70006)) (q (w 0x6409088d88033 0x169401440198262 0x107c5ec401b8b16 0x472045c54d0f12) (w 0x1a3408681431266 0xc0c4dc40999026 0x8d401d8b45008e 0x4ba04fc54d0df2))) (q (q (w 0x31940a1809908d2 0x15343ac81351326 0x204c346810d01f6 0x6409088988133) (w 0x24bc431809881c3 0x38404cc4e7026e 0x236407580c10242 0x26444c40e18242)) (q (w 0x53c0bd409991b2 0x134c40340fb8326 0x35c1dc8bbc8213 0x14ca08fc36306fa) (w 0x48624f84a308b2 0x2a5c07380fb0535 0x131c2ed40fb84ae 0x482097c5850d9e)))) (q (q (q (w 0x45426d4121876e 0x9d42d2824e8263 0x18b4314834b00fe 0x1ee43cb876f05ce) (w 0x4d604a83350d1e 0x19fc08485a91261 0x1b4c2bd8275026a 0x28342b581dd0c52)) (q (w 0x1e5c3b78b4d04ae 0x244404d80a70f72 0x4d61d289748213 0x5dc0b1800914b5) (w 0x263dc876f014e 0x4de20c819712a1 0x2840a881dd0661 0x50e0028b4d141a))) (q (q (w 0x12ec1ab4155823a 0x62e23288bc82c3 0x29c050851706e5 0x93447841938156) (w 0x58c14d804704b2 0x23c20cbc7b90d12 0x96412681e506e2 0x37d414d8ac30b4a)) (q (w 0x22a442788a502e6 0x1dbc34488ab1102 0x1a0471b41e78f72 0x46434e8a0f03b6) (w 0x4da0f6c0a1014e 0x2a8a09bc54d0f12 0x13f4281844516f6 0x141c3dc87970786))))) (q (q (q (q (w 0xd2a0fac8e312a2 0x298c12b8a97012a 0x1e5c3b783350dd2 0x5fc1b2422b8f72) (w 0x74e0e9836482ff 0xd92108c21106c9 0x8f41b24217842e 0x86610c8364845f)) (q (w 0xd920e7c1cf06c9 0x8341b24185830a 0x16602c8364841b 0xd920c0c18106c9) (w 0x8dc1b242318476 0x71e0e38364846f 0xd9211cca5106c9 0x1e341b241eb83d6))) (q (q (w 0x8f651c83648477 0xd9211fc1f91409 0x7e43e342418ee6 0xa260fc89d28503) (w 0xd9214bcc7306c9 0x265c1b242a398de 0xb3666283648573 0xd9216bca4d06c9)) (q (w 0x7e40d442dd93be 0xb9e63c83648353 0xd92175cca306c9 0x36b41b241c5838a) (w 0xbce0fc89c085df 0xd9217acc2d06c9 0x37a41b241f183e2 0xc2621c8364860f)))) (q (q (q (w 0x68a192c1f91631 0x28941b241a383f2 0xcae6138364864f 0xd92196cb4706c9) (w 0xe5c1b241c98392 0xcfe67483648663 0xd921a5c95b06c9 0xd1c1b24287850e)) (q (w 0xd462438364868f 0xd921a9cbaf06c9 0x1af41b243558c02 0xd7e20d836486af) (w 0xd921b3c51906c9 0x10941b243699aca 0xdf61ec836486e3 0xd92105c20b06c9))) (q (q (w 0x2fec1b243818d56 0xe1e7228364870b 0xd921c7c7d906c9 0x7e456d403f807e) (w 0xe462bf836483f3 0xd921c9c4ef06c9 0x7041b243958fe2 0x9e613c83648383)) (q (w 0x13a202bc05706c9 0x367c27443658026 0x8b413a8158872f 0x19341a081370e1a) (w 0x12dc25d8345046a 0x261c37c87a706ca 0x20ac4188a891552 0x171c42285a1107a)))))) (q (q (q (q (q (w 0x300442088471076 0x2124335828b0006 0xbfc5ec41378006 0xc4fd81368733) (w 0xe7e0b48218826f 0x110a1d0c669026d 0xb8c3c789d90bd2 0x17ec12888df03ee)) (q (w 0x53c00387231266 0xbb406e80e7007a 0xfac37b854b0156 0x2b44ae425189d2) (w 0x133c14d825502a2 0x216426742e382e6 0x358a1d4c84f1152 0x95c18182e310b6))) (q (q (w 0x8d4510826d0752 0x153437c8227168a 0x1e5c19a86e91422 0x15d431442e38f72) (w 0x1f417043af8af6 0x140a881dd0386 0x133c4a182950532 0x358a1d8c173141e)) (q (w 0xc0c4a1830102d6 0xec4454885b04ae 0x25321d9c227129a 0xea21d8c2270762) (w 0x89c5a282350562 0x1be445288ad057a 0xea619a8a110a9a 0x95414d80050ced)))) (q (q (q (w 0x358c33f8173141e 0xac41728151036e 0x89c1d983390566 0x6de12b83af06ca) (w 0x163c343859f1895 0x128c24f8363088a 0xcd4374829b012a 0x22c212ac7b90ede)) (q (w 0x25ac0aa42e58742 0x78418080a70cfe 0x26543cc8c7b150a 0x1ee43cb83af066a) (w 0x25ac488415584ae 0x95433f829102ee 0x9445ec84d30606 0xad4158827f100e))) (q (q (w 0x38411a8155055e 0x218c4848925125e 0x1a3c3cb83af1092 0x1be43c489950dd2) (w 0x171c2a683350f72 0xb9412b83a1026e 0x5de070884882ab 0x78627484d304a9)) (q (w 0x2494171880702e6 0x19045108ab3055e 0x1e5c1d7854d0df2 0xea449782570f72) (w 0xe8409b85c702aa 0x5541d0814a82ab 0x24420aac1370ce2 0x21247038e290286))))) (q (q (q (q (w 0x21220a1c335132a 0x19bc09b40eb81d6 0x12bc18c413782aa 0x20ea0aac8471076) (w 0xdfc1c342518632 0xb96257820284ab 0x4dc022815509d1 0x4dc12a83198516)) (q (w 0xe1e02288308673 0x202428381f501ed 0x2544253869f012a 0x169c38182ff060a) (w 0x20ec57888e304a2 0x114145884714da 0xce41c38257026e 0x27ea07bc319026e))) (q (q (w 0x3de07b8137008a 0xc040c8814f07ad 0x280463d89430606 0x1e5c1d783350dd2) (w 0x384a0a7c2570f72 0x2b405285ad02f6 0xcd438189910dd2 0x20ec0bdc4af04ae)) (q (w 0x29b407b83650b0a 0x20c4422828b108e 0x27ec09b80451056 0x162207bc137008a) (w 0x3dc0c8c137008a 0xc0469a824e81ef 0x1ba405680a50606 0xcd43818365159e)))) (q (q (q (w 0x20f4510822704ae 0x29b442288311056 0x4dc022828b108e 0xa6a022c19101ee) (w 0x11207bc0ad02e2 0x38441841718cd2 0x89c04541919146 0x5de0bb890883eb)) (q (w 0x50a182c26f0321 0x24ba0a1c1710b8e 0x9fc431890900ce 0x53c3478797075e) (w 0x153419a87b911b2 0x5c40a5406784ae 0xc660b888b084ff 0x2d1411a82b10191))) (q (q (w 0xebc431892f1442 0x1ee437c879704ae 0x19042c285c70a9a 0x5c402281370632) (w 0x5c0a140c984fe 0x11433780c90632 0x104c0fa80668193 0x171c431892f11b2)) (q (w 0x3242c286411162 0x242409b804502e2 0x9fc022866f02e2 0x8aa022c0450ce2) (w 0x211427484a70b42 0x20c4600815504a2 0xa2c00188471082 0x3263348067808a))))))) (q (q (q (q (q (q (w 0x3ec1d281bb1529 0xf400386791372 0x2ac2a586f705da 0x1df419a86e9132a) (w 0x95c1d784e9088e 0x242209bc7b90f2e 0x324424828b0132 0x90c0334099802e)) (q (w 0x218c714810880cf 0x218c11a8137124a 0x153437c892b125e 0x3240338099008a) (w 0x3aa033c0c91092 0x19e04c80670192 0x300441d8aa91089 0x52c334800304f6))) (q (q (w 0xa2c03383650aca 0x234c16a891e80cf 0x1d6448189271252 0x248a04cc54d0f12) (w 0x19b4033407380e6 0x3ae45a89208193 0x324084c0031091 0x3882033c0670ce2)) (q (w 0x32647886b704b2 0xf7c2a181dd0196 0x16842d289610562 0x22ac45682bd02e6) (w 0x22944548e271bea 0x153437c828b109e 0x1e5c3b783351422 0x4de03380450f72)))) (q (q (q (w 0xb8c0b982af03c1 0x249c48f83b31002 0xebc374854d0df2 0x19c09b879704ae) (w 0x11419a8a110f72 0x2c8c55989290c82 0x19c2a686f9124e 0xcdc4a14143808a)) (q (w 0x95c55f81731c5a 0x5c4334807282e3 0x284414581370286 0x1ce03383350dd2) (w 0x23c4316826b1291 0x2b405285430916 0x79c0b986f30b4a 0x389c6fa88ab115a))) (q (q (w 0x284414588a51152 0x1ee43cb876f066a 0xec2056c067008a 0x249c48f81b7056e) (w 0x1ba4508854d0df2 0x1ee43cb83350d1e 0xd940568067008a 0x3374141413780e6)) (q (w 0x2b409b81bd02e2 0x2844145807306ca 0x1ce03383350dd2 0x5c449240ad9162) (w 0x19c03980ad1256 0x11419a8a110dd2 0x1bdc00380fa80cf 0x1ce17680ab0a96))))) (q (q (q (q (w 0x2b603380011061 0x226c09789d50fdd 0x19c2b888310322 0x228c0228335132a) (w 0x2b633480ac81f7 0x53c14580011801 0x29a43e041378b0a 0x129c1fe8803050a)) (q (w 0x2e44367889b025e 0x2b43348136825f 0x19b4137414380ce 0x20ac0bd884482e3) (w 0x413d8c011076 0xd9403385850516 0x50e334814302e2 0x19c40b8c00113f5))) (q (q (w 0x22820a1c0670286 0x13a405586b1002e 0xc141f58bd501f6 0x213c2c285711146) (w 0x19c4188003008a 0x20c4001867101f7 0x13a4039884882f7 0x15c41458177025e)) (q (w 0x1ba44ca854d0eb2 0xad40a18045066a 0x5ec09b8585029e 0x5ec09b867100ce) (w 0x50c0a5407380ce 0x5c4033407380e6 0x1ce039867100e6 0x19a4000c001030d)))) (q (q (q (w 0x4be145806700e6 0x95c1d78863013d 0x212449787b90f2e 0x27e039812f01f6) (w 0x207dc1510279 0x27c14580670ce2 0x89c50b400180e6 0x1c40854067924e)) (q (w 0x93a038c5270ff6 0xc0418180a502d6 0x6f455f82830a86 0x1e5c1d78a110f56) (w 0x1ba412b80f70f72 0x19b41b28045066a 0xcec0988844813f 0x27c4938e55157e))) (q (q (w 0x284407d80ad04ae 0x40228073066a 0x24aa056c8b1013f 0x2122022c09f008a) (w 0x11472a8abf0262 0xcd4508809f0002 0x321403980ad04ae 0x1ba43478001015a)) (q (w 0x1fb2000c073066a 0x2022c37f053e 0xdec1b040738cd6 0x2b636385b2813f) (w 0x433780730211 0x20ea039c8990003 0x20bc42380f780be 0x20ba084c0030002)))))) (q (q (q (q (q (w 0x424001800106aa 0x80c00b8888825f 0x223444584e9143a 0x4bc2b882d3034a) (w 0x4242c283eb0002 0x4bc3348072825f 0x4bc33481f080e7 0x4de334812e8263)) (q (w 0x204c3a58aff1ad5 0x111c3be87b90f2e 0x15ac495413d889e 0x57c1b1801a8287) (w 0x23ec71480cb0382 0xcd44ca891b1c0e 0x6e43187b90ede 0x57c1a48e230051))) (q (q (w 0x218c48d8e290036 0x24ac0a187b90ede 0x190400b892f124a 0x4c403981371162) (w 0x6e09b8849025e 0x4c600d835500e5 0x1a403584d701b5 0xfc32c82d1011e)) (q (w 0x71c55080b503d2 0xe5413c82d7042e 0x1640c28571136e 0x4bc00d80730262) (w 0x6c00983068037 0x4f41df875e807f 0xa142b58679074a 0xd9400989c30aca)))) (q (q (q (w 0x6c137803f0f56 0x270c02b8616807f 0x44c080130246 0x27ea00dc01b007e) (w 0x19c400d803f8006 0x15c4169401b8036 0x6c060882e80af 0x211c02f80698002)) (q (w 0x6c001863f0006 0x422035c01b0cde 0xd5403540738ce6 0x186c11c408f80d2) (w 0xb744db8ba1059a 0x61400d808f0ae2 0x3da00dc06900d6 0x46a034c8470ce6))) (q (q (w 0xca4510806b8f12 0x225c446884d1512 0x44408981112a 0x28842a6806a811f) (w 0x23c448406b8652 0x23e2e3801b0002 0xc423803f01ed 0xaec027408f811e)) (q (w 0x19b431186991116 0xc0c44c8a1102b2 0xcd40ba816d0602 0xca411389770a9a) (w 0x348c44b88911126 0x21344468981112a 0xc1f580011102 0x20ea047c08f0036))))) (q (q (q (q (w 0x27ec07b40b5810e 0x1cc001808f108e 0x18603089e080e7 0x1ccc51983cf1269) (w 0x1e142b686290c8a 0x262c34282db0ed2 0xb0c3c48a110f2e 0xcd43dc83010606)) (q (w 0x89c5a28a210a9a 0x20ac41e85c7187a 0x20c4000801b0b0a 0x21240018073108e) (w 0xc04088408f8006 0xcd45a28a211422 0x102437240c1844e 0x36e1bf88451d06))) (q (q (w 0x20ac2c280c11089 0x3de42181bd107a 0x27e423983a51319 0x1232084c1bd06fe) (w 0x20e41b1837b018e 0xfac2b8820308e6 0x204c39e883d0b0a 0x111c3be83351422)) (q (w 0x212441984091086 0x1df4204810909d2 0xcd422388331422 0x6c418808f1086) (w 0xc42380730a16 0x6c04780f70c7e 0xc418800100e6 0x20e46e0890c811f)))) (q (q (q (w 0x5c23083d30b56 0x19646f685571466 0x89c41e83eb0812 0x15343c488130e7a) (w 0x270c41d850b1816 0x1cc1b288470b0a 0x27ec001808f0036 0x162442240c78006)) (q (w 0x28ca063c003018e 0x442cf80750812 0x462e285991c9e 0x1a5451985ab0d71) (w 0xe4027840908c2 0x195c1d283cb0806 0x17400885690a5e 0x211c1f58e111386))) (q (q (w 0x111c3be8123107a 0x1c01e8169044e 0x28440de88450a86 0x89c17989fb066a) (w 0x28444188073108a 0x6c0638843066a 0xc000882f011e 0x20b41b18472800f)) (q (w 0x20c400b88390ae2 0x2844409873d06ca 0x6c0638843066a 0x1c04789c3086a) (w 0x211c039883b0a16 0x1e00386730006 0x2414008c1bd0181 0x447e88571206)))))))) (q (q (q (q (w 0x407e80068073 0x1ce1218006809f 0x8fa03ac669000d 0x13c7148911012a) (w 0x212400d856f0d22 0x52447d408f80ea 0x23c48488631236 0x2124039801700ea)) (q (w 0x23e003867100ea 0x23c03ac0750295 0x18da047c0070ce2 0x11c4b4825d0f42) (w 0x115403e862c818f 0x1e5413680c70186 0x22842238b450076 0x22b44188e27057a))) (q (q (w 0x1904000884f114a 0x3de00d808f000e 0x23d413b838906e5 0xb7c4f2858f1466) (w 0x5644bb85a5037a 0x1c4c3dc876f127e 0x1bc02389690cf6 0x2002084c54d0f12)) (q (w 0x28c04b84e9135a 0x96c0738d4d1222 0x14204bc01b000e 0x21bc13683030212) (w 0x41138b451442 0xcd4508801b07d6 0x33401482e880a3 0x249c075878f0016)))) (q (q (w 0x14448989211c0a 0x1df450880fb012e 0x190422383350de2 0x6c047804f000e) (w 0x24fa005c01701ee 0x5b43ca86851b02 0x25dc223826d0606 0x89c0de8c7b17b2)) (q (w 0x21144208a631086 0x3dc005882b107a 0x6c04780070c82 0x464358400b802e) (w 0x2f8c06040298636 0x4113806f0292 0x15343c485850036 0x9f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,16644522015),(3,16644694202),(4,36574175471404191230189575),(5,8855473106454075359264),(8,2292177235212343844014721656438816),(9,1761313),(10,1121499123834839191),(11,1794255),(12,8265069188811980013599),(13,13893058606),(14,1288112508703596558),(15,64383085321286005657092240),(16,56523960509000859153277068),(20,16949685427405916440410709178099949583),(25,114363102503057),(26,20106845318691549277119608290722201631),(28,4868357728521495006350589345259552),(29,34155843964615892427595790),(31,16644841658),(34,1121523315238363278),(39,318542681318454548239097042961826371076127),(41,1058472918307184686),(42,16617094427677771867898303765843034118),(43,74962256307231708298010670),(44,13892706350),(45,1135039063265132731),(47,126456119107681),(48,1117025214175903927),(49,968387732626915470),(50,65288783350142316842197135),(51,792356587398950580700332810272),(52,1117025214175567902),(53,337599988517142666742031381751688763555872),(54,3724368744993824620565539639631365104235331598),(55,202317723639856),(56,76472638728403265172775066),(57,13893058618),(58,123159195369505),(59,2454424132036369528499849518071830),(60,1277980),(66,337594504640363669817656736642406369460252),(67,1117024664419754081),(68,33068972508494168070093288055569003944754427453455),(69,2434168957718266375670545084858400),(70,269902968529905427266192924715),(71,15772278970),(72,14564114486),(76,614090803668837671669940961312),(78,247617327665905495750696239135),(79,1040448076048335047),(86,2434166482744992814041768730624034),(87,25993897523210070901538822),(90,9150666050929377599518),(91,247604632505777842019316785175),(92,113812742193227),(93,126458200187035),(94,983070),(95,932353985658077230),(97,409845160357314579),(98,16711942177),(99,503637843450745458188726019632675999072271),(100,33798563553646512200770007990350973792487385350150),(101,58830784421895),(103,132503030833198),(104,463918595677175822),(105,10469253151),(106,1139531114798833832),(107,12322780866295170981919),(109,4868350298161951048756061979017246),(111,1012721392360838498943123038222),(112,8265069188806208651295),(114,132506587021408),(117,1080992568865325155),(118,70730646931627688827117610),(120,120410282197149),(125,166042362306595),(126,16711598134),(127,842268248410013742),(128,7342497225312352008643822783447046),(129,8264934056631018258465),(130,16711942240),(131,1058448728111824942),(134,10551893424771143294983),(135,990903529190432916),(141,7464226349789387355821755966365730),(142,1288047087694594062),(143,55500400845644456337817044060641550367),(144,8523382168583398432918),(146,58830852251686),(148,10805018672),(149,130869909538296972857040910),(150,130872971697813208642543630),(154,111607611711530),(156,11878760480),(157,391843406298734618),(159,10201727009),(160,409868250168680467),(162,1657386792058101839),(163,139103656788064),(164,4685749155846524583941656270864415),(165,16913268769),(166,9297978716112698990618),(170,74962256262168767344410654),(171,111234457600773039487164461),(172,14905419600110310195234),(174,131953543487632),(176,544997683828957216),(177,17594266599438),(178,123159195017249),(179,12081004712),(183,129208053096494),(188,977347647177023544),(190,10847144912192706764806),(191,100616656707630),(192,127004935774254),(194,127005875298350),(195,9150666024529219026974),(196,67707446465937139724189727),(197,436897548071493664),(198,299612623036675793368895471647),(199,132506923425937),(201,23576710133417695477227543),(202,708172733762614003680923615263),(203,17780452820771225753503271505069596694),(206,1135011021960126620),(207,127006882013353),(208,247715023680618510),(209,126455045496879),(210,9150666051479267893455),(211,11806758473766678151200),(212,594274089346003109689253003311),(213,1058472921126330575),(214,50033618108438),(215,138555108565047),(216,1657386792259289135),(217,9150548884212012007446),(223,2140029502325308669958),(224,34397790533355212293517456751487737862),(225,1342130966965354539),(226,842268247806033966),(227,11611234350),(228,69823362217045024662757422),(231,12550758446),(232,1058448727105191982),(233,15771983918),(235,61146921975065661993044060364001869858),(239,30226687684108831536250908),(241,1013428126947156118),(242,264950301936595051686457032738),(245,103915459821614),(246,2150190451166623591223145204506647),(251,554663031952622188590629380118),(252,72544035498868365467181078),(257,252569994738786168058883457056),(258,1360113478899417102),(259,1360113478899384334),(260,1360112928808026126),(261,1116995521522630702),(262,94019452526638),(263,8486484176286729830430),(264,96768433111086),(265,544997682620997665),(266,96768432914478),(268,93469629595694),(271,34155844108738227463258143),(273,123159999791137),(276,1040449725315358862),(279,132503030800430),(280,97318121644078),(282,1441214006856851488),(283,97318390079534),(285,93469830922286),(286,1062978718233223214),(288,102816552271918),(290,614090802672497257324189319199),(293,1085494518957351078),(297,11807051214343889190944),(298,1058472920455176238),(303,136355616063521),(305,13355924651156800397354),(312,289708195437664667596891717671),(313,9150666050929377599600),(317,136354475212833),(318,1396146123604934675),(320,1040455772025569327),(322,113809185431598),(323,963884131992952878),(324,8523413693780991590447),(326,503677388429966783051636885695758470578210),(327,68009751608732953795108895),(330,1396146674501828646),(331,846779546095403054),(332,1396146674501730326),(333,1396146124410372118),(334,3579078226799849906202),(336,3357699275819103510550),(337,96768433020974),(338,8855477611153751400478),(340,1135020358949396495),(348,1058448727910498350),(349,15200662114420499152913),(352,1135043460573347929),(356,842273747780182166),(361,74962256293718160636829742),(366,1044962122311065646),(368,164379270201350),(370,299612320805247913508926504992),(371,8375664084310824402990),(373,102816149545006),(375,74962256293718160435380270),(378,113813011087406),(388,8892317018168329642030),(390,247606446115881701997610811420),(394,1139535512979595432),(397,16949685427405916440410709178099949594),(398,8117526745474831425681),(399,1135033563759697991),(400,58830784872486),(401,1121499123901980838),(402,126455716831279),(403,1058470169864003630),(404,9150666024530091565088),(405,1058449279075696686),(406,1058448728715903022),(407,9150553435095270105118),(408,1080966727187955758),(409,12618554831197564493894),(410,432),(415,1058449279075876910),(416,1441218405239021600),(417,175925887369248),(418,175925618933792),(419,1040432681274720302),(420,62126165319697),(421,120409074057262),(422,62476170250782487533876831007606669346),(423,8302021240248908120221),(424,72844680538322124657705006),(425,842252847998574622),(427,113810863341614),(430,1121523313157791913),(431,8855495595862292480046),(434,704545),(435,1035941726299537454),(436,9298240006267967332398),(440,69823841746828046554710062),(442,12027736546106405347334),(443,12027736550504451858438),(444,166029410197518),(446,74961887160647514367918126),(448,9150517408498549981230),(450,824250549150687278),(455,1008909123955466270),(456,833264898251276334),(457,67707963258539768671485985),(459,1558363124989124634),(460,12683968544),(462,74962256262186367517638710),(463,93468018196519),(465,1139513522277163178),(470,1486237360290627659),(471,24831107122),(472,6491138687270960293936908026175535),(474,8486488680436583743642),(488,2028481148541439834960613202976797),(493,9298240006267967348906),(494,409870999954382877),(496,206724829847640),(498,12987052816778924843040),(500,3357663246469174509575),(506,1504246261309063182),(507,1504246261309030414),(509,436892599731879950),(512,123709286916303),(519,132505781616673),(531,127005875372078),(534,1022436976610304150),(544,16913408096),(545,1657386792527863825),(547,416),(550,481935193277063238),(552,856757880895007686586643243027),(559,623994626251410553930956455960),(561,9150666051479267770566),(566,12322888955435275247623),(568,6774919089568719059797132448415758),(572,132504976212001),(573,16913408033),(574,1974305),(576,73752592536779443454320793),(582,1540279456911474758),(583,1540279456911474710),(585,1540278906820018198),(586,15101182030),(592,69520835506110756309753871),(600,12986944724889504055321),(602,1349331213576606419231832020547063060069867543),(607,16174415905),(615,11142297321521979711530),(616,247604632505755320172889235479),(618,1040449725315334286),(623,1013430326775996573),(625,13651072556336153288754),(628,1753174),(630,30224916589484681816432654),(632,1558296054712647754),(635,1558295504352788506),(636,1396182408629755942),(637,1085481322938507406),(642,10201333784),(646,72543592885088743304986653),(648,15052993577442286829597),(651,179772432990214),(656,1040451375120113814),(663,58830449360938),(669,30226724568569435916591133),(671,12987052816778052313120),(673,1360149213027319846),(675,15772467355),(677,10551929453568162258958),(678,413),(682,842273747646120104),(683,544988887400505424),(687,6899906535768945041562),(688,104581381609640746623402010),(690,126458870415393),(695,1884387),(696,1917155),(702,8523238036351483216022),(705,1139513522344231066),(708,1974302),(724,13208413748962376736809),(731,1085494518957662409),(742,1035947775492735126),(748,123709890822301),(750,30226355597675110175358982),(760,1085496717511073962),(766,1135039063399170220),(778,108203325476540737525571663),(779,15033663521),(780,8080516178031825715357),(787,59380809392170),(795,13726043988679308247090),(796,138555110105300),(797,138555110105268),(798,10470162465),(799,16174022686),(808,74962256181103973447884832),(809,1080990919330308294),(812,116562259992721),(815,74962256289203565623631904),(816,76171182131347188388020378),(818,1008919572671488015),(819,424),(827,213857293451270),(830,218255339962374),(831,14315123789751604543522),(832,222653386473478),(833,224852409729030),(835,7785300018),(836,3449143),(838,3514655),(841,123159127375905),(843,120960977576123),(846,463901001343385614),(849,24830951459),(855,1117015865104793657),(856,2069045967446364228017054028128278),(858,1053965465220816927),(861,14351922699557398528015),(863,3186983),(866,3186987),(871,127008090284239),(872,247723820377620494),(873,1751930493898842135),(877,203421664428114),(882,13960339654),(884,3547447),(886,3350841),(889,13208332681418425950255),(891,10551929453568162258970),(893,126450683093025),(896,3547457),(897,30790016974870),(902,1824012830304206920),(904,3252597),(906,3318087),(913,1058466322848104590),(914,3481935),(915,3514703),(921,1657386792527921199),(923,1040445322906222615),(926,3514711),(931,104576031436796394391986205),(933,3514715),(936,30226576990133590396829724),(939,15839551643),(943,123159932780577),(946,27506272499040244306853919),(947,67133518578305132504567109716080394274),(950,130872972157180921396854798),(951,3449191),(958,3416427),(959,3481963),(965,136905304703072),(970,3416435),(971,3449203),(980,767579347320991775760293568543),(981,128657893703713),(983,50033685356566),(984,247614305093061503704348508178),(985,15089945614031377539106),(986,8486484158686758821927),(987,6288161063098064325695458599387167),(988,420),(989,66524144861216),(990,463920795304517711),(991,55497297290311987246705503494408912910),(998,50033618034741),(1011,247724370401951767),(1014,1121523315238363340),(1030,15827770336038032629782),(1033,428),(1046,1540281106246066246),(1065,8855419053355559501905),(1078,53332421509149),(1084,138554571628591),(1087,931005871798895180185370263648),(1101,8855477611153751400601),(1107,360331405596942367),(1113,139104327958624),(1116,16107970672),(1117,2028466291749552971558727704526862),(1118,53332488683552),(1121,36573216047057574356574222),(1123,916146359718113035518801985586),(1133,7261716727097430492021553135042639),(1135,203424282624101),(1137,1080977166776803358),(1140,124523824041332732282142752),(1144,264949393471234821048244518918),(1158,1747451636638908488),(1160,17594266632214),(1166,14942272545964605792262),(1181,102814739865633),(1189,9150621011627119288416),(1190,1441214007192518703),(1191,886440030384621480387759759390),(1192,53332488618016),(1194,747805852612901954708832616486),(1198,411077715827796721407849408258558233034758),(1199,409871001766641678),(1200,1441214007192444960),(1204,14942074387581001416719),(1207,515045622238861879591110434838),(1208,355810211233259542),(1211,26391433527334),(1214,3481959),(1216,12214255649),(1218,16175120486),(1221,411078048925814595148352666896638757109794),(1223,544997684231667760),(1224,66527433523256),(1225,508960090113040416),(1226,3547423),(1230,1135039063399309484),(1231,1441214006924009504),(1232,72544035498868367010684970),(1233,50583642456090),(1234,411078048925822023393198867443441444667426),(1242,8855198355534348337206),(1245,1040440377856114857),(1246,4464621021529240895520),(1249,15033565217),(1254,1013423728900579470),(1255,1396182408629731366),(1260,15052993577442018517068),(1264,16175071328),(1267,1139513522008596634),(1269,3514721),(1271,70730646931632084994351118),(1273,86322065391674),(1274,203423811911730),(1275,74962256262181963698995232),(1277,1843230),(1278,3481903),(1279,1441182670305615901),(1280,4026990624),(1281,8855473083357954695207),(1284,4464621021529240764433),(1287,463901001410535438),(1288,3547439),(1291,96723216208173269390852128),(1292,3689560502618242146321),(1294,9150593984536427307062),(1295,74962256289213454383177761),(1296,62126165450784),(1302,10551749296938616569873),(1304,12617998514),(1305,62129386946608),(1307,93468018745393),(1312,3416411),(1314,130869909533786226404089873),(1316,96722773211589328304013344),(1321,1080977165501472815),(1325,13208413754460270542886),(1328,131948912320545),(1329,128649773473822),(1330,1053968771675086944),(1331,11031603344631304355874),(1333,355810211233259546),(1334,100063678767134),(1337,3481969),(1339,14315123814493904920648),(1340,103366957998188231465033759),(1341,1135039063399211180),(1347,102816753819802),(1348,3383355),(1351,1693419986251063352),(1353,1117021357562339383),(1356,136349642858551),(1359,1116992773346951200),(1360,13960339627),(1361,15772434587),(1363,15772434575),(1367,47834259308566),(1373,3652689537967054798854),(1376,8486484118005969707050),(1380,14564376787),(1382,13960339611),(1383,4026990640),(1386,120410617782426),(1387,53882311598165),(1388,63777782030386),(1394,119310837670039),(1396,1139539913039519898),(1400,1116992767172804638),(1401,15235342503),(1403,2028466290842674116885172300431366),(1408,118207567044679),(1411,1040449725517127830),(1412,1013413832088191132),(1418,1085494518957400233),(1423,74962256293718162583183510),(1425,544997681010171936),(1426,13577312604388260962351),(1428,129207382007995),(1429,13208413754460270772294),(1430,100617193595030),(1434,12617969311018801094687),(1435,57128644878783260614418486),(1442,62126433886240),(1448,15772434541),(1451,14315123789751940145186),(1454,16617195862012337906097615151594356742),(1473,120410886193306),(1475,534855084556336815274632355976),(1476,981903480452710598),(1483,1135035763588194379),(1486,1085496717980950733),(1487,1378133375638200343),(1489,120960977551517),(1492,102816552403098),(1496,129205234262173),(1512,1540278906014392339),(1516,4026925088),(1523,1044962122311327951),(1530,13726043988679308509266),(1534,14905419600110645796898),(1536,136351656124446),(1538,129206576603278),(1540,1058472920455176334),(1541,129206576603281),(1551,102816485294234),(1553,1139531114798727325),(1554,1117024661197946937),(1557,139100435644470),(1567,16979525662),(1570,1080977167783157775),(1574,1657439569421631536),(1575,15200626076826045120544),(1576,8486511180284925698087),(1586,12987016787981905813536),(1592,6936818044912748806298),(1595,1040455773099507878),(1597,3758489632),(1609,103371644007166285533864018),(1610,1053968768856514614),(1616,1135030266030686301),(1620,842273747780321437),(1623,13577348635934797389871),(1633,8855473096552094556231),(1638,927841582420713487),(1639,61149518423077930108209971155012288556),(1643,1135043460975173737),(1645,1035941169831927838),(1646,1035927976699158551),(1648,1035907085977788447),(1656,124806650757288),(1659,111613048217770),(1666,57494912166266088324436131545224568858),(1669,2039838),(1670,103366643761295),(1678,9150593986729276547159),(1679,8265123242997524987979),(1680,11437373169657520111647),(1686,129206643695786),(1688,9150620988537844391975),(1692,136349642858526),(1694,16979820577),(1699,126454038577185),(1705,15053083657681976754216),(1706,891425031574052344718489354278),(1717,1558295504688332826),(1722,1117021358502240355),(1726,936862535235256395),(1729,1139513521673158810),(1731,1010267275345448851108805279782),(1734,1747458235386396716),(1738,127558851551271),(1740,12618036867212570648598),(1743,1558296054712688666),(1752,123616354679158742280585245),(1753,12027736552154121953286),(1762,981863889644036127),(1763,8043744286519219970071),(1773,13208413754460539248678),(1782,1657386792527724591),(1783,1117005969499996217),(1785,104580717454789893985386522),(1788,539769061058762446553242501160),(1791,13208350699117684908079),(1800,15033630753),(1806,1135043455740551257),(1807,131944684052510),(1809,1612345298024603689),(1810,1058472371437617359),(1820,76171182131336742020923534),(1822,129207784521915),(1823,1013424829015400495),(1824,108203325476540737525309487),(1825,131951059927073),(1831,1040455771018895529),(1836,1135030265761964121),(1837,1121524412870746278),(1839,138553095544915),(1840,9150666047630171045977),(1842,111834272426527461632000030),(1843,1080943082922696719),(1847,13577312588992681992237),(1851,1277985),(1852,123705527377951),(1857,4464621025927287398432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2501163 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c489814911ed 0x16140398039002e 0x6c19a8a1101f6 0x27a01cc08f0016) (w 0xce32c84050066 0x20f442280111085 0x161401c88311056 0x6c04780010016)) (q (w 0x19c403a80070ce2 0x1e003866f000e 0x282404380530f89 0x211441d89930826) (w 0xc423882f106a 0x2e33480070002 0x441780e11115 0x644244011800e))) (q (q (w 0x2e008800b000e 0x6e1038d9507ed 0x20d42098e83187d 0x2c00c88451076) (w 0x644248011000e 0x17a005c0070022 0x20ec334884705a6 0x15c400880070032)) (q (w 0x1c00c88490016 0x3a0c05e400b8022 0x211441d84130016 0x1c0088019106a) (w 0x460e982148017 0x89c74188610115 0x1bb416340198826 0x12c404589d90b4a)))) (q (q (q (w 0x313c20989931466 0x1bc5108b4504da 0xe6113854d0f12 0x19c400189fb0015) (w 0x2d44c0400b8016 0xfc001800b0002 0xe4c118835e809f 0x4c00381850392)) (q (w 0x2c70880011302 0x25dc56b808c80a3 0x166c2cb81690ad2 0x12c2ee848d06c6) (w 0x28cc1e9859f0036 0x141c0288227164a 0x1e244fe87250e7a 0x199c40982130aae))) (q (q (w 0x20ac41885c71512 0x1c4718835107a 0x2c1b2883b095e 0x402b89808097) (w 0xc0456740518016 0x179c2d6898b057e 0x89c59281bd1466 0x199c53989fd00a2)) (q (w 0x20ec471804b0f56 0x20c400588470002 0xc41a883d1056 0xfc0278585000e) (w 0x2c01f89c28003 0x10246f640018002 0x442240078bc6 0x29843c540018006))))) (q (q (q (q (w 0x2c0628000807f 0x12e2b486da8017 0x600086710015 0xe00188490cd6) (w 0x6001866f0001 0x37c288400385b2 0x2005cc6507e2 0xa141cf404f839e)) (q (w 0x224444987c91bb6 0x309435782b70576 0x153437c8381034e 0x430b866712fa) (w 0x144442687b280a3 0x58415b82bf11d2 0x333c49140538a9a 0x28dc1588bd90616))) (q (q (w 0x11a4029820b112e 0x264c63281450826 0x69c61286af1bde 0x308c30b805100f2) (w 0x1e243ac86f9009e 0x146000816f0a9a 0x226442488630015 0x23642978b2b0af2)) (q (w 0x15343ac856b0c4e 0x199c4be8335132a 0x2e497892502c2 0x1e6a028c0510ce9) (w 0x11144888bf50da6 0xe9428184fd01ba 0x15ac28384690a5e 0x2364492899318ca)))) (q (q (q (w 0x15343ac889910c6 0x2029c7b90f2e 0x4d45c140579752 0xc4400040739242) (w 0x236187800080eb 0x2047c1cd0001 0x3d4000409783aa 0x2d60798000813f)) (q (w 0x205ec0ef0001 0xbec00040c185ee 0x33617c8000818b 0x206fc3170001) (w 0xc0e140e185fa 0x3be0e5800081cf 0x2079c3130001 0xc4f940f585e2))) (q (q (w 0x426518800081ef 0x2088cb290001 0x8f4000412f9762 0x4d659b80008263) (w 0x209bc6610001 0xc0df413d8482 0x51614b80008287 0x2e7a0a4cc710001)) (q (w 0xae4000414f8006 0x3fe07f800082bf 0x20b6ca870001 0x157c00041718aaa) (w 0x5ee67b800082ef 0x20c8c00312a9 0xb9c00041b78afa 0x6f665480008377)))))) (q (q (q (q (q (w 0xc320dfc2eb0001 0x71400041c38006 0x7262c18000838b 0x20e5c6970001) (w 0x69c00041cd9276 0x73e71e8000834f 0x20eac3270001 0xcb400041e18656)) (q (w 0x7a630c800083cf 0x20f8c3310001 0x41c00041f5867e 0x82e1a58000820f) (w 0x210bc3150001 0x54000422b8646 0x8e61a88000802b 0x211ec2c90001))) (q (q (w 0xd4c000423f8746 0x90e68680008483 0x2127c3670001 0x396c000425186d2) (w 0x96e1b8800084af 0x212ec37d0001 0xe04000426b983e 0x9de26f800084df)) (q (w 0x213cc7a90001 0x744000427f871e 0xa0e6c1800083a3 0x20cac1950001) (w 0xc080405b80b6 0xa5e4f380008203 0x2010c0210001 0xc0f6400181aa)))) (q (q (q (w 0xe00180c681ab 0x2f62063c23b02cd 0x18b20f6c1db03ba 0x28403e807f192a) (w 0x7b60f6814280fb 0x3fe13580ff018d 0x242449581ed00a5 0x47400286690c82)) (q (w 0x244403e8335132a 0x1ee43cb805701ba 0x19a400b892f1092 0x52c0b78051009e) (w 0x5e2028c0510cd2 0x25405784a3058a 0x22408e816300f6 0x5a400788dd06c6))) (q (q (w 0x29946ed86151656 0x215c46589031296 0x21c41d89071202 0x199c4ca897d0efe) (w 0x5c0f8828b066a 0x8aa007c16f00a2 0x1f8a029c2cf02fe 0x7bc1a18233037e)) (q (w 0x7c4062828305fe 0x153437c805302e2 0x3c105804f013e 0x1854111400f80a2) (w 0x25f43d581f104f6 0x3c2b283650cce 0x7a2044c16f00a2 0x185c0448053009e))))) (q (q (q (q (w 0x2802007c051001e 0x29e446b40518d5e 0x287425788471246 0x248a044c4e91926) (w 0xbfc09c40af9aea 0x27c02b41398546 0xc2430b416f809e 0x24220bcce111386)) (q (w 0x13c12e8211070a 0x3320f6c66f0cd6 0x33c11781710732 0x3c0bc81ed0436) (w 0x2492007c09f02de 0x12dc1e9875104c6 0x264c63281611582 0x1d6449783af11b2))) (q (q (w 0x1e5c333877f0a9a 0x3320bcc9310f72 0x8d40e141ed8492 0x9a40a985e71132) (w 0x2c129892f02f2 0x15e449883350e02 0x312005c92b01da 0x4d41e8417985fe)) (q (w 0x21344468889101e 0xbfc06f834115e2 0x2aea09ac3350e02 0x240a0823504ea) (w 0x2404483888b00a2 0x2212028c3350e02 0x82e448888904c6 0x254431785070cc5)))) (q (q (q (w 0x1e9c30186050c9a 0x2352111c5e30a9a 0x8be49088f704c6 0x88e3dd82b70445) (w 0x248c46b826311f1 0x3b4105822f0446 0x74c07a800b0132 0x199c3bf813d036a)) (q (w 0x1732076c24f001e 0x244427480f5812a 0x1d2c19a89951a0a 0x1eec417420b9026) (w 0x51410d820b0447 0x1f40804135826a 0x2bc47c8911014e 0x4d4423889711ae))) (q (q (w 0x199c3bf80dd0132 0x2a8c07687b90f2e 0x3c09e824f0ade 0x76c0ee83428133) (w 0x2444053807d0286 0x26442488990016 0x1ee438087971546 0x374007856f066a)) (q (w 0x23da005c24f027a 0x2a8c04cc8c911b6 0x224076c56f089e 0x199c4be88130e7a) (w 0x93c005801306ca 0x402005c13d001e 0xd1443f822d00a2 0x50438087a70efe))))))) (q (q (q (q (q (q (w 0x153433380090d5e 0x222c4818d1f066a 0x23b44808907120a 0x20ea004c5471196) (w 0x215c47e8901031a 0x241b288cb11da 0x2c41d8907049e 0x4f2004c00f027a)) (q (w 0x19a4004400b9546 0x2260a0810080a3 0x23645cb856b021a 0x94447d89251256) (w 0x1dfc19a89950ade 0x93c42488990cce 0x9fa028c00f00a2 0x22028c0510266))) (q (q (w 0x6b2004c051020a 0x15bc005405186c6 0x41633580088017 0x1c0415b804f034d) (w 0x43644c8931066a 0x15ac0444105820a 0x1dfc492892b172e 0x19bc08240898cce)) (q (w 0x2ac40640098012 0x270c34982411026 0xd944c085650ebe 0x26007824f0012) (w 0x742082c05f04dd 0x4d62b78aa3154e 0x2fa082c04f0209 0x376c1b1816900b2)))) (q (q (q (w 0x240c333897d1656 0x2fc4f081f0817f 0x414480890714ca 0x27205fc009026a) (w 0x2f412e409d895e 0x98c3a381b5104e 0x248c47c88d71252 0x1dfc409874b108e)) (q (w 0x24007805f0cce 0x257a02fc0bf026a 0x504080804906de 0x347c465818d06ca) (w 0x23b4481890714ca 0x20ec48088fd10ae 0x2fc333877f00be 0x942024c00f026a))) (q (q (w 0x24aa02fc6690cde 0x2fe2b7805f0cd2 0x32c071880b0381 0xc840b1891106c6) (w 0x13c0b48095037a 0x5c4165822b054e 0x17414281c502ce 0x9b40e1405d80a6)) (q (w 0x2f6443685e71c46 0x8cc21084430692 0x15343c488630fc6 0x38e2b5866712fa) (w 0x38c2bc84430fad 0x15343c4866900ba 0x13c14380e080bb 0x14c14281c502e2))))) (q (q (q (q (w 0x7c402e88fa81c7 0x19a449280bf0cd2 0x270a02ec6691092 0x17205fc01301c6) (w 0x2402480bf0cde 0xb2c115405d801e 0x14c0e3820d02ce 0x19a402e8908817f)) (q (w 0x374070405d8092 0x5604a80151222 0x104c226836f0111 0x249449588fb11b2) (w 0x3c0f886691092 0x1242b7805f00ba 0x11b408040098012 0x22071c3ab0ad6))) (q (q (w 0x1d92004c0490cde 0x9fc1b5844f0756 0x1eac2b2875f0d26 0x1dfc071410186ca) (w 0x204c0a086670e4e 0x23b44818d1f1196 0x404004883b1202 0x3c2b7805f00ba)) (q (w 0x3cc0b340098092 0x19b4004400f811a 0x9740bc82528093 0x13c336854d0df2) (w 0x88c423405d8012 0x38e04f805c80bf 0x17406e800b0415 0x12442480e3049e)))) (q (q (q (w 0x1760da80568017 0x1e431e81270481 0x19b418f40e3816a 0x37cc07680ab155e) (w 0x4f406e867301c6 0x204c333874b12fa 0x26041b280130012 0x19c409a824f0016)) (q (w 0x19c4004400b8012 0x13c02c80fe81db 0xe6c0078b8680b3 0x78c155838302fe) (w 0xb1428280b1099a 0x31417f8a01055e 0x4c1da804f04ba 0x3e00580090a9e))) (q (q (w 0x13c5c1802701fd 0x27ba007c059001e 0x1732021c043082e 0x3fe16285050162) (w 0x4c07f81791401 0x8dc0b840ff84ba 0x1f8c0df81018462 0x38412488c70086)) (q (w 0x1e5c02480ff1092 0x153c007804f0f72 0x7c409a80590012 0x19cc00486710016) (w 0x14488400f8012 0x16409868d023a 0x3c02781390181 0xd8c52d89248087)))))) (q (q (q (q (q (w 0x2c0f8802b05ea 0x3a005c16904de 0x27ec0938079017a 0xd5a015c0090086) (w 0x124027800f0016 0x862005c66712fa 0x204c346811d007a 0x26404488d88087)) (q (w 0x1404a809f0b9a 0x199c4be80dd1222 0x124424800b001e 0x2e5c6b54059826a) (w 0xd940718099118e 0x92400580590026 0x1d2c4be87970056 0x37440986670f72))) (q (q (w 0x19cc0248135001e 0x2aba004c0ed0012 0x347450e844f0156 0x204c39e84e90666) (w 0x3e3db888a8017 0x2422015c66d0d5d 0x80a024c8fb013a 0x2234444888b143a)) (q (w 0x19b40aa84e90276 0x31a02cc4e90b0a 0x4f411f80750046 0x9540044075809e) (w 0xd5c57984068113 0x2660ea824302f6 0x38e203ac04f00ea 0x31e15181ef0046)))) (q (q (q (w 0xa140f7815d1611 0x91a071c2190422 0x4600881eb139a 0x4401e88c31131) (w 0x2124071818115e6 0xf6c04484e90cea 0x2f404c82ff00ea 0x13c09e800904de)) (q (w 0x1d601181068023 0x2543ca89f50949 0xe72044c911088e 0x17c04484e9032a) (w 0x2bcc33688130d1a 0x90c10d824902be 0x37410b81f50182 0x4403a8aa30ad2))) (q (q (w 0x2ca008c13d009e 0x11745c484a5099a 0x7bc3ab85fd06b6 0x19d40218af30546) (w 0x13c551884901ba 0x10e008816f027a 0x2124021814d09d1 0x10e008813d01ba)) (q (w 0x17c0a6808909d1 0x86c124815f15e6 0x10c0fa80c10486 0x15a402780dd0022) (w 0x162008c13d1546 0x5bc2b881a507d6 0x2409e80dd0022 0x1660a688488087))))) (q (q (q (q (w 0x240d284e90086 0x442b8813d01ba 0x214c4de88f88087 0x309435787470a1a) (w 0x69c409874b1bde 0x86c50b80bd00f2 0x47401e82150cda 0x1c04409868d01ba)) (q (w 0x30040d3405f866a 0x5bc027813d00be 0x4402183350e02 0x1e40d789fe8023) (w 0x85410d80bd1132 0x4f406e811d007a 0x1c04409868d009e 0x444248011066a))) (q (q (w 0x39da008c10d0cd6 0x46008813d017a 0x10e1778e4f084d 0x29ec4ce81290acd) (w 0x9c098865d0cea 0x33c4596819f15ca 0x86c06282ff03de 0xd5c108810102ba)) (q (w 0x15c40af81d304b6 0x2400881850086 0x6142b8815f0046 0x9e00480110086) (w 0x33c1a381bb0495 0x61402782110472 0x460048011004e 0x9e290889b0165)))) (q (q (q (w 0x4433480c70131 0x13a2021c13d009e 0x10c2b8802700b2 0x240088669013e) (w 0x57a013c13d01ba 0x25408e803d085a 0x37440989110d1a 0x29041cb8dc68087)) (q (w 0x212422389110086 0x19c4650825101ba 0x32842b040438cd2 0x37433888130e96) (w 0x9c04f80bd0086 0x9e0088669027a 0x4f405e86710c2d 0x443378011004e))) (q (q (w 0x7840bb819c804f 0x95c16e404383ce 0x14c10880430ae2 0xb2c1c880bf0cd2) (w 0x2400881850456 0xb2c1c88023004e 0x9c0c280110456 0x335c6ff40098012)) (q (w 0x4644c89251256 0x37c69e83290011 0x197c004402385fe 0xadc0358890804f) (w 0x3ec510806f1a62 0x15343c482270a86 0x3482021c66713fa 0x13e4228a03184a)))))))) (q (q (q (q (q (q (q (w 0x8e01182610199 0x150c10284cf0941 0x268446a4053844e 0x9c4fe898100a6) (w 0x9e00480170cce 0x61c32f80430489 0x337408a80768087 0x133c69887b51082)) (q (w 0x27f41138543040a 0x237c4c083650cce 0x2422387950026 0xd944c0804f00a7) (w 0x9c3dc86890086 0x9e0da80090b8e 0x226432f8b230489 0x1ca021c9311092))) (q (q (w 0x199c4be892b0022 0x16600480430026 0x1640298c2503f1 0x212402183650156) (w 0x6d400480271132 0x35408e40238046 0x5e4194402782c6 0xec2021c0230012)) (q (w 0x2409981470056 0x29b41d8402b9302 0x1a240158841108e 0x199c3dc86f913fa) (w 0xae4c080090a9a 0x51c6ff866d1295 0x211a029c0090266 0xac02988411c82)))) (q (q (q (w 0x1ee44be8689009e 0x10c1b289810cce 0xf6c0a4402b8012 0x260402780110ade) (w 0x25f4344804306ca 0x8c01586670f72 0x6d40a440118012 0x77453381908047)) (q (w 0x10e33480108057 0x27f411384cf1249 0x2d1417f80230cce 0x1b1407340239132) (w 0xac414a404f8cfe 0x8c4974053849a 0x382011c0090086 0x19c46284043836a))) (q (q (w 0x92402140598012 0x4cc02c829b0a86 0x27f44c083650156 0x243dc86890cce) (w 0x8c334803f1092 0x37c03840118022 0x273c12c89688047 0x2174494890f17fa)) (q (w 0x79420388508087 0x14bc1b18577074a 0x10c2b58321024a 0x1a74267803d009a) (w 0x1a24029866713fa 0x15dc47840438f72 0x1f40538221024a 0x1a340b18a0f004e))))) (q (q (q (q (w 0x1a2402987971026 0xa32013c1510f72 0x1eec0ee8917015e 0x9c0fe8c7b17b2) (w 0x25f42ff804302a2 0x9e3dc87970cce 0x3632021c66b0021 0x14bc0ba83cb0cee)) (q (w 0x199c4fe82090c4e 0x14c05b829880b3 0x246c15b805f8f76 0x1ee4344893110c6) (w 0x214402f406b82e6 0x1ee43448def119a 0x1ac004405f809a 0x10c492804300d7))) (q (q (w 0x1a240f689ce80e3 0x5cc50087b905fe 0x1c4420884714da 0x10e02188990012) (w 0x7940dc84d1032d 0x24ac2b583210b52 0x199c4be88631236 0x1ee4344817309f2)) (q (w 0x6643418d8680e3 0x58c507807d014e 0x5cc2c687b90f2e 0x235a039c66712fa) (w 0xd8c01e804d09f6 0x286437980730fc2 0x1c448b8861015e 0x1c6333897d0bfe)))) (q (q (q (w 0xf420284350fc5 0x6640dc80ac80e7 0x354a03aca0f0d3a 0x341c681990d06) (w 0x2261908125040e 0x10e008866f0085 0x2a04cc33d141d 0x19cc391840506c6)) (q (w 0xf40268479086a 0xa6400984bf0132 0xd9405587b90d12 0x19bc4c0800902e6) (w 0x392056c0110086 0x4405680af8df6 0x388c6aa40ad8086 0x17fc549856b056e))) (q (q (w 0x2644b487770cde 0xa6414d815304b2 0xd944c080ab02e6 0x1ee4344866712fa) (w 0x4405680af0012 0x4600885890086 0x9aa021c1b504d5 0x150a04cc011012e)) (q (w 0x2d144cf82b30056 0xe340c9402b844e 0x65c6ff8321015b 0x150c19b83eb00de) (w 0x267c07d82b300ce 0x19a4194865f048a 0x27f42a687890df2 0x2ce0b9866712fa)))))) (q (q (q (q (q (w 0x169410f8193032d 0x37fc1c6857702a2 0x5cc190866712fa 0x150c03781dd009e) (w 0x2d144cf80fb0566 0x15343c486f9044e 0x13e0b9866713fa 0x2ce13280b3125e)) (q (w 0xadc49286691245 0x1be40598921133e 0x1fc31640b38a9a 0x32c47882590536) (w 0x16941138543141e 0x210c53181731bfe 0x2cc41e8841108a 0x199c4be89fd04ca))) (q (q (w 0x1fe3dc87970d12 0xd8c2048d7d0a5d 0x376c595898f0402 0x2ce01e866712fa) (w 0x333405980fd112d 0x3254449803b044e 0x2234448882f112a 0x2404c807f109a)) (q (w 0x5cc4bb407f8022 0x199c4fe82048133 0x2fe337807e816f 0x1fa063c2e101cd) (w 0x28413e40cd930a 0x33405f806a819f 0x10e021809880d7 0x1fc335806b1091)))) (q (q (q (w 0x1ae03f866b1132 0x26040048043015d 0x348203fc01100d6 0x1ee43448099867a) (w 0xd9400480af02e6 0x1fc2c4806b1302 0x1e4018802080ff 0x210467081271a8e)) (q (w 0x86008806b0246 0x4403580431301 0xd92008c0210012 0x1ee434489810132) (w 0x840b980111c3e 0x2403f806b1302 0x2572010c5470023 0x10e11a82b10522))) (q (q (w 0x24844cf8961044e 0x64a035c85b1216 0x1fe6ff83210b46 0x3ac37980ad0b19) (w 0x5cc333897d10be 0x249433780708133 0x13a038c0090042 0x5cc038809900a6)) (q (w 0x3745358911124a 0x843dc86890022 0x2b32027c8490012 0x23443ed806b086a) (w 0x794190406b8012 0x5cc334802680e3 0x1fe0b9807e804f 0x1fc48780530055))))) (q (q (q (q (w 0x5cc013809901f6 0x29ac002807d00d6 0x1be406e8911145a 0x1ba44ca8a110a9a) (w 0x1ee43cb876f066a 0x66c06440058012 0x32c0fe87bb18f6 0x1ee43b78dff0f2e)) (q (w 0x5cc02980710372 0x1a02013c3350dd2 0x273c14c8259001a 0x89c5fe8075056e) (w 0x28440298027040e 0x37fc1c683350dd2 0x5cc19087b90ede 0x20ac41e884314c6))) (q (q (w 0x4402780051082 0x18da002c0210012 0x89c0a7826d0166 0x153437c899f168a) (w 0x325461587b90f2e 0x29ac44288931122 0x1f44b487a10dba 0x4743dc87971222)) (q (w 0xcd44ca801101ba 0x20bc42680210012 0x160028899000a 0x294c4cf80431689) (w 0x13a426a88cd11aa 0x244437b80950142 0x1be40268047007a 0x284407d89950a9a)))) (q (q (q (w 0x1bc4ae400d866a 0x1be45a28235044e 0xcd4508854d0f12 0x9e02281a48043) (w 0xa6c14c82670041 0x3ec3748047019e 0xa82010c3351422 0xf2c20383ad06c6)) (q (w 0x1df429785d1074a 0x31344b7402b888e 0x1c0a021c54d0f12 0xac55d824d0562) (w 0x11c01e867d0e3a 0x5ac1008119009a 0xe2c138402b8012 0x1c0c247868708d6))) (q (q (w 0xac040808317a2 0x1bc02185e70bca 0x1e2401081ff0402 0x3ec409873d0a9a) (w 0x46400483351422 0x8433482448043 0xf42b8802709d2 0x860048005001a)) (q (w 0x9e3bb815702b1 0xae02686690ca1 0xac010866900cd 0x862a686f90012) (w 0x265448886f70e6d 0x7fc3dd402b866a 0x10e02688d700be 0x82027c1ff0531))))))) (q (q (q (q (q (q (w 0xa2400440218cd6 0x14c4898bfc80bf 0x1ba41038681044e 0xde40b180a70142) (w 0x14e00483351422 0x241b1811f08e1 0x134c4c889f680cf 0x166c251859f094e)) (q (w 0x22cc401854f00ce 0xebc095899f14a6 0x14c0b482930522 0x204c393854d0df2) (w 0x26c04a87b90f2e 0xcd44ca811d01ba 0x58c05584e900be 0x14e33585710012))) (q (q (w 0x14a035c7e7040d 0x61a010c0050042 0x2401080538cd2 0x14c00440218cd6) (w 0x2234426803a80a7 0x1c633588950012 0x1f60108075905e 0x2740428db10a21)) (q (w 0x222c74183e5083a 0x213444b82c30cda 0x2d141368227111a 0x19a403fc0091442) (w 0x15343ac866b112a 0xf466686cf09d2 0x84048882f00fa 0x14a010c0050012)))) (q (q (q (w 0x25c2ef40538cd6 0x2ba4090407d8786 0xfec29f84b511ee 0x244c49688031166) (w 0xde4274822701ba 0x26c055806b14d6 0x19443ac8a11012a 0x242a6833502c6)) (q (w 0x19ac02980050042 0x19a400480530086 0x2f446d98b348043 0x9c38a896908a6) (w 0x28443c480fb00de 0x153415982b10e7a 0x28845a28813066a 0x1aa013c047044e))) (q (q (w 0x89c0b183351422 0x2a645104081848a 0x20401e8229048a 0x14c00280090cd6) (w 0x58a040c6690042 0x204041c4e90156 0x2c8c013409980a6 0x2404c8245004f)) (q (w 0xfac02980050b0a 0x20427486690042 0x2a7c374804e8043 0x82027ca99066a) (w 0x333403840218cd6 0x14e010882f0012 0x1fa038c02100e9 0xf4615881313d6))))) (q (q (q (q (w 0x14c36784e900e2 0x84048882f0cd2 0x21e40354021800a 0x2419a81631422) (w 0x14e01088490042 0x81c10481db018d 0x824149862c80e3 0x2b542b481b5088a)) (q (w 0xcd45088b9d0be2 0x201a03ac7b90f2e 0x25400480750242 0x70c126876680eb) (w 0x24c41ee891d0682 0x1d446c891b11f6 0xde406e821d0442 0x28443cb811d00d6))) (q (q (w 0x26c053868d0e02 0x58c40983350f72 0x20c2e385850012 0x14c01080050cde) (w 0x22029c0211092 0x212401080530552 0xec49740538042 0xcd450883791236)) (q (w 0x8415480090042 0x1b4c486406b8012 0x161429f834d096e 0x4841e284411236) (w 0x26c40380950bfe 0xe2428b837680eb 0x1fe5cb80d707ea 0xadc3dd821d00e9)))) (q (q (q (w 0x1e9c40989eb0012 0x1614498807f0a9a 0x241bc854b0e4e 0x29c05083351422) (w 0x1d6409868d02c6 0x1d2040c8f10411 0x1a342a584e90cde 0x19bc02188d91026)) (q (w 0x24010800500d6 0x84424404380a6 0xa4c03840438086 0x2c1c2b484450c5a) (w 0x29c07d84e900be 0x1e5c04a80a10156 0xcd43dc81631422 0x20a029c5c70012))) (q (q (w 0x14e029857100be 0x240228229009d 0x13e01e80050086 0x9e00483eb004d) (w 0x23dc12286b10f15 0x1c8c02784e9004e 0x284406e811901f6 0x16140048335001a)) (q (w 0x10c029803d07d6 0x144140406b800a 0x464013801711ee 0x15c402f800d09d2) (w 0x1614004805300d6 0x145a006c0050086 0x121406183750d46 0x7dc0058d1d0716)))))) (q (q (q (q (q (w 0x2e27487b90f2e 0x13a41bf845f0d9d 0x340b1809b0156 0x9e00280210086) (w 0xd8c2748e5f0925 0x4640398723009e 0x204c015873d01ba 0x140108043001a)) (q (w 0x240138041007a 0x2ac1f5800a804f 0x5c339804709d2 0x34337858502c6) (w 0x15c414484e90156 0x240028043004e 0x8444c80211092 0x44432d807c800b))) (q (q (w 0x19a42c280188017 0xbfc0978814801b 0x21444648b450a76 0x624004800d119a) (w 0x4ba006c00b0012 0x23dc1ee882501be 0x2c004800d11aa 0x24b404e88f68017)) (q (w 0x254580400d920a 0x104c4b88993114e 0x3140f9899c8043 0x44404f809700fa) (w 0x2401088d8804f 0xae167835c8043 0x24bc00580211211 0xe446c40218016)))) (q (q (q (w 0x24bc40989eb0312 0x13a419a8a1101f6 0x2c33a86410042 0x2e00280090516) (w 0x13419a812d12e1 0x60c04781668043 0xa9c15680e102da 0x10e11380208073)) (q (w 0x19b400488d9125e 0x22a005c0050016 0x6441585850c82 0x20d42c2883b11c6) (w 0x2c4fd8845044e 0x19a402d400b8012 0x235a00cc00b0ade 0x3ec03788d10236))) (q (q (w 0x89c50887890042 0xcd42a68a21168a 0x6400285c70012 0x6400282730016) (w 0x21c0c440198016 0x13e3368018808f 0x8446c4027804e 0x3d40b14051844e)) (q (w 0x13c0138051188a 0x9e0058009000a 0x87a00cc6710031 0x15343c4822700de) (w 0x634661806c80a7 0x244c49688e71242 0x25c4535807b00a6 0x23644098727009a))))) (q (q (q (q (w 0x13c19a8a1101f6 0x171c00480270032 0x263c61f40198016 0x2114113800b1082) (w 0x212400c88e30012 0x2d4465740278032 0x15343c48671108e 0x210442280271076)) (q (w 0x24005856f0032 0x70c29d88c88017 0x23340ad81d90002 0x2c463b401990a2) (w 0x4240b881b70306 0xabc17f87f30032 0x2d1416182c5057e 0x10c46588d71442))) (q (q (w 0x1433480470ae2 0x128a00cc00b0012 0x1c9c2b880670ca6 0x29ac06e8163012a) (w 0x9e46a80091026 0xabc15589b50001 0x398404e803511ee 0xa2c2c2802711ce)) (q (w 0x24b4482885f1226 0x21c46a8163012a 0x6462289050cd2 0x60058009000a) (w 0x400480510009 0x1db2000c001125e 0x125200cc995003a 0x400480050086)))) (q (q (q (w 0x22a000c0011172 0x20ac41d88e31d06 0x44228227106a 0x44fd85850012) (w 0xfbc058876c803b 0x253c595898f106e 0x1dbc68588471a72 0x15ac19a87b91442)) (q (w 0x210c113801d1082 0x2c0008835108a 0x222000c0050012 0x1ec2b5805903f6) (w 0x2e19a8a1106f2 0x2d5c35f817d0101 0x19bc000401d8442 0x12dc0c5862a804f))) (q (q (w 0x14fc3b3870d0c62 0x27ac484893107f6 0x1ee43cb83af1026 0x8841bc80390492) (w 0x284404a80dd043a 0xcd44b88a6b0042 0x19ac2e3804d0b0a 0xfa403f40438012)) (q (w 0x11e0268b9711f6 0x387440382c50699 0x129c032404f9262 0x141c01782af117a) (w 0xeec07780931492 0x17dc01b81cb01e2 0x8f4090816706b6 0x1f8c29f8047009e))))))))) (q (q (q (q (q (q (q (w 0x16142ff89091262 0x27ac3938b150cd6 0x15343d387011026 0x29ac03d80dd012a) (w 0xcd4508837912e2 0x84112821d009a 0x15c42db84830012 0xafc00e402f8086)) (q (w 0x23ac72c80350152 0x246c48489311256 0x13419a8a1106f2 0x29ac03d8021005e) (w 0x17fc145804312e2 0x43358585004e 0x43398009000a 0x76000866b11b2))) (q (q (w 0x14010c67300c1 0x7600e80270002 0x74424866b0001 0x16c2b486368003) (w 0x30436482490e22 0x150c0da81dd01ce 0x9b417f822b02d2 0x24bc5108b45055e)) (q (w 0x1ee43cb85c70c82 0x2433783351422 0x241401488f6803b 0x76334801c804f) (w 0x1fb437280251a59 0x96000837f008a 0x249a00ec01d0009 0x87411389210016)))) (q (q (q (w 0x19040b1811d0032 0x2e409868d066a 0x15dc2bc87331225 0x6643c80188053) (w 0x30a017c009066a 0x5c00188fb0146 0x150c0dc81d70b96 0xabc136822b02d2)) (q (w 0x21e44758a21168a 0x1904145892f1256 0x1ee43cb854d0f12 0x11419a8a1101f6) (w 0x1614004802f007a 0x14000801d0cde 0x18c05d40038cd2 0x6d41b18015018a))) (q (q (w 0x8ac0b485430642 0x28845a282af05fe 0x2844497892b124a 0x24005803d066a) (w 0x433480030cde 0x27d2001c01d000a 0xe458385690492 0xec006400b963e)) (q (w 0x3619a8a1101f6 0x237c006866d0031 0x37400584e9002e 0x1a343cb8095023a) (w 0x204c19a87b902c6 0x400280030012 0xc2c2878df88017 0xb0c0b08c4f07ca))))) (q (q (q (q (w 0x153447c88ed010a 0x36136881313d6 0x25c60280070bbd 0x15343c480090782) (w 0x399c2198c04800f 0x237c07d8007004e 0x1ee400b8a110f2e 0xf460484e9066a)) (q (w 0x16141f580090016 0x1f3450040078002 0x2a448e8159057e 0x239c47b821d0442) (w 0x237c01d84ed125a 0x1a340b1811d002e 0x3ec3dc87971026 0x2e00483351422))) (q (q (w 0x2a844d284091cdd 0x561368227036a 0x102448185c91bd9 0x374566831b1ad6) (w 0x9243168015018a 0xbfc006844f0212 0x9c5108b45044e 0xfac14584e90cda)) (q (w 0x15343c488130e96 0xf419a8a1101f6 0x5c3dc879711be 0x15c40d2800b0012) (w 0x3451040198b0a 0x20b2006c227168a 0xd6423183630582 0x204c39e87e30066)))) (q (q (q (w 0x9c006803d034a 0x64475803d07d6 0x1e5c00b88df0082 0x3ec2c2800b0f72) (w 0x15c40d283351422 0x2b34062400d8012 0xbfc3f18433002a 0x1e241458a21168a)) (q (w 0x10400c800d0a9a 0x1ee43cb801711be 0x284407d85850016 0x242b881a5066a) (w 0x40038019125e 0x73a003c003000a 0x362b7800b8782 0x299401d82270165))) (q (q (w 0x24044828903120e 0x562a687890052 0x24c4495856b0165 0xec113866d124a) (w 0x542a687890052 0x3400480fb010e 0x5445c83351422 0x34043800901f6)) (q (w 0xc00383351422 0x1f8a003c0050002 0x24522866b031e 0x129c1f08863066a) (w 0x19ac2a687a70d9e 0x24c44318048802b 0x13a400b88df0033 0x19ac3dc8797002a)))))) (q (q (q (q (q (w 0x2c429040158ce6 0x129c4c882c5100e 0x167c498801d8d9e 0x15c4335801717ce) (w 0x644754015802a 0x19cc3dc879711be 0x143358015002e 0x5600080070006)) (q (w 0xc00a8021000d 0x36c41d4003800a 0x401281ab108e 0x2a003c0090006) (w 0x20e4084844f0096 0x2d1400b879705fe 0x211400388370f72 0x162400080030012))) (q (q (w 0x1e000800d0006 0x1c2b880030549 0x27ec41d400b8002 0x20e4685884705ca) (w 0xfac0058837002e 0x42c28003107a 0x211c2cf801c8017 0x4337801717ce)) (q (w 0x19ac00180070ae2 0x2a006c0050016 0xb9431f40158cde 0x5442380171072) (w 0x1614005800d106e 0xc41e800107d6 0x6e406580548017 0x16442a182070b46)))) (q (q (q (w 0xaaa006c2270b1a 0x340b4822b065e 0xabc41e882b0906 0x924084400d9c46) (w 0x3441b80171cca 0x28845a2826d05fe 0x284453183eb108a 0x1ee43cb876f066a)) (q (w 0x1c421800b1082 0x1400080090006 0x433780688003 0x600280030016) (w 0x8a001c6711211 0x103445d4005816a 0x13455784ab0f62 0x218c22787af08a2))) (q (q (w 0x23ec497893111b2 0x204c3a5873d0d1a 0x232403b88d6800f 0x19b400286168017) (w 0x1600080130246 0x70a006c279159d 0x9340b580b703ba 0x3c6908227129a)) (q (w 0x19b435789050cca 0x1c0409381331302 0xcd450880fb0dd2 0xd942a687890052) (w 0x89c15b800c801f 0xd9400488f711f2 0x1a006c3350dd2 0x17405b400f801e))))) (q (q (q (q (w 0x19c430b8665016a 0x4099803f044e 0xb402b40158012 0x2d433a851d1746) (w 0x49c002801500f2 0x19a400140158002 0x5400780010266 0x242a687890052)) (q (w 0x41b289810156 0x4002847a8007 0xf34278400f8006 0xdb43d88b5d0f7e) (w 0x54255825e802b 0x3a455788df0cde 0x1ebc393874b0f2e 0x204c3dc81a1089e))) (q (q (w 0x134368800f081e 0x4c004800308f2 0x41b289810156 0x7a401586748007) (w 0x199411380b7036a 0x3e0998617120a 0x102446c804d07e9 0x48c24784a7069e)) (q (w 0x2e8c1d28277088a 0x204c39e87270a3a 0x2b242b3401586ca 0x4c09183f50812) (w 0x5408b88d9074a 0x14745d188130e4e 0x49c007807904ee 0x240018001000a)))) (q (q (q (w 0x56168822a801f 0x2b641d3846f03bd 0x37412484f71346 0x1d2c06f80c50182) (w 0x84c33a844f1026 0x6d40b4801504f6 0x199411380b7040e 0x1a4c708875f120a)) (q (w 0x237c19a8a110c2e 0x4c1b287b90f2e 0x19c400cc1270266 0x240008003001e) (w 0x860698000803b 0x2bdc15784ab151d 0x2a40b482ab09ee 0x84c10380950226))) (q (q (w 0x21e4003844f08a2 0x1a3447d892f1262 0x1e9c409874b0e7a 0xcd450880fb0a9a) (w 0xd943dc879711be 0x7433680078026 0xc004800f0032 0x6433688d90002)) (q (w 0x40018009001e 0x45c08a800a8033 0x237c00e8019009a 0x2400787b90f2e) (w 0x161400083650026 0x2e0a005c00108fa 0x2d402680d1074a 0x4c2b286170d26))))))) (q (q (q (q (q (q (w 0x11dc087400f86ca 0x9dc28e8b8308b6 0x48c0078021016a 0x2400580010026) (w 0x540d180d8801f 0x9ec04a84a705a2 0x1d7c0c68d990f7a 0x48c2b286931c22)) (q (w 0x1e5c46f88130e7a 0x6600983650f72 0x1343368671000d 0xcd450880fb0032) (w 0x4001800b001e 0x3ec00c84950012 0x400783351422 0x1e004800b0006))) (q (q (w 0x10241bc828f0031 0x103c19a88a71422 0x11e41b5804d001e 0xc0058007015e) (w 0xe00083650012 0xf405c4007802e 0x204c3a581a109ee 0x2f4298831c8017)) (q (w 0x185c4e181650066 0x40a5800f9c22 0x39e400040178006 0x3607b800c8033) (w 0x175c05b8e3f07fd 0x18b412480e1036a 0x15c43dc87970ad2 0x2c06e81150502)))) (q (q (q (w 0x342278aaf06c6 0xd944c080ab0012 0x40018671000e 0x302a006c0170032) (w 0x120200ecdc50866 0x10cc200813f003e 0xa3c2ec8095094e 0xd8c1bd8aaf091a)) (q (w 0x204c39e80030246 0x7e0008365089e 0x33c431682491375 0x60c0b340218ad2) (w 0x18ec00f80210b3a 0x19b409780f3011a 0x113c3dc87970ce2 0x5c00c800d003a))) (q (q (w 0x41b28003000e 0x11fc046810a801b 0x7c2ec86390c76 0x19c4336812306f6) (w 0x1b9200ec0010006 0x7200fc4630856 0x15c447d801f017a 0x19c43368007001a)) (q (w 0x3600180170032 0x2e55783630015 0x154c23483c903bd 0x2abc6cf8d6b0716) (w 0x440558b3501ba 0x204c3a5873d1302 0x343dc879711be 0xd942278013000e))))) (q (q (q (q (w 0xc408140198002 0x760d1832502ca 0x4405580dd0015 0x113c00680031302) (w 0x41b280070ebe 0x7600e80148017 0x3400180090016 0x470886171386)) (q (w 0x7240ad81a88017 0x59405e84090062 0x48c0048019143e 0x1d7c4e1800d0006) (w 0x2c30b80f9000e 0x2e000814b0002 0x1b9200cc56f1c49 0x10cc00fc28f06c6))) (q (q (w 0x335c0d8402186ca 0x8c204801e8047 0x19c447d80211c86 0x1e24001800b0cda) (w 0xd94004800d0a9a 0x52a005c0070002 0x1ad42718249052e 0x2f4003840f0032)) (q (w 0x5c05787b90f2e 0xc1b280130c2e 0x2c33980010016 0xc00288488007) (w 0x2e0018d0a800f 0x29453b86bb0f7d 0x84c2578557151e 0x2c4238c010366)))) (q (q (q (w 0x204c2a687270f4e 0x26040038839089e 0x20ac00083650026 0x20d40048845107a) (w 0x1e001883b11c6 0xac0e681c91091 0x1ec6b5400b9076 0x20b400d86bb07e2)) (q (w 0x1d2c508859f14ee 0x84c2ab87270e7a 0x204c19a87af1466 0x12bc33a80051072) (w 0xd94003800b108e 0x89c41e882b0002 0x238c41a8009108a 0x83a002c0031076))) (q (q (w 0x37405a8839053a 0x4da003c3650026 0x210c04b80c501be 0x15bc00a81690642) (w 0x2e00880031082 0x4002800f1091 0x2c50f40058006 0xd944718cdb000e)) (q (w 0x470886171076 0x1e00280090006 0x441d81cd0021 0x270a005c003000a) (w 0x21c7088617003a 0x2400280070016 0x1624001883b0002 0x189fb0006)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h62 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501163 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3935,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1141,(R Z2006 u111 111),Z2871⟩,⟨⟨(R u1 Z423 1),Z4034,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),Z2166,Z3325⟩,⟨⟨Z715,Z4135,Z715,Z715⟩,(R u32 Z1501 32),(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨Z950,(R (R Z1794 u67 67) u97 97),(R u98 (R u82 Z2586 82) 98),Z3810⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3955,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u32 Z1187 32),Z2031,(R u57 Z2920 57)⟩,⟨⟨Z524,Z4055,Z524,Z524⟩,Z1375,(R Z2220 u123 123),Z3437⟩,⟨⟨Z750,Z4154,Z750,Z750⟩,(R Z1550 u96 96),Z2362,Z3670⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),Z2652,Z3848⟩⟩,⟨⟨⟨Z308,(R Z3975 u79 79),Z308,Z308⟩,(R Z1230 u96 96),Z2060,Z3071⟩,⟨⟨Z590,Z4095,Z590,Z590⟩,(R u32 Z1411 32),Z2245,Z3500⟩,⟨(R u32 Z796 32),(R (R u32 Z1629 32) u64 64),(R u63 Z2392 63),Z3726⟩,⟨(R Z1046 u5 5),(R u69 Z1894 69),Z2696,Z3895⟩⟩,⟨⟨⟨Z378,Z4013,Z378,Z378⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),Z2117,Z3222⟩,⟨⟨Z621,Z4117,Z621,Z621⟩,Z1464,Z2272,Z3572⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2473 128),Z3763⟩,⟨(R u18 Z1087 18),(R u98 Z1943 98),(R (R Z2752 u119 119) u125 125),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3940 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1155 u55 55),Z2011,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,Z1337,Z2179,Z3333⟩,⟨⟨Z719,(R Z4140 u62 62),Z719,Z719⟩,(R u32 Z1512 32),Z2330,Z3635⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1800 34),Z2610,Z3826⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z3960 u62 62),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1192,Z2041,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z530,Z4059,Z530,Z530⟩,(R Z1391 u123 123),Z2224,Z3462⟩,⟨⟨Z781,Z4160,Z781,Z781⟩,(R u63 (R u32 Z1562 32) 63),Z2367,Z3688⟩,⟨(R u82 Z1008 82),Z1855,Z2656,Z3860⟩⟩,⟨⟨⟨Z318,(R (R Z3980 u62 62) u79 79),Z318,Z318⟩,Z1235,(R u57 Z2067 57),Z3091⟩,⟨⟨Z598,Z4104,Z598,Z598⟩,Z1423,Z2253,Z3521⟩,⟨Z821,(R u34 (R u1 Z1663 1) 34),(R u63 Z2399 63),Z3737⟩,⟨Z1053,(R u34 Z1910 34),Z2706,Z3901⟩⟩,⟨⟨⟨Z398,Z4020,Z398,Z398⟩,(R u18 Z1293 18),(R u34 Z2128 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,(R Z1471 u61 61),Z2281,Z3579⟩,⟨Z917,Z1754,Z2488,Z3774⟩,⟨(R u82 Z1103 82),Z1955,Z2769,Z3920⟩⟩⟩,⟨⟨⟨⟨Z184,Z3945,Z184,Z184⟩,(R (R Z1177 u95 95) u119 119),Z2017,(R u128 Z2899 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4044,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1349,(R Z2195 u59 59),Z3341⟩,⟨⟨Z723,Z4144,Z723,Z723⟩,Z1533,Z2344,Z3642⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),(R (R Z2620 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z3965 u79 79),(R u69 Z275 69),(R u69 Z275 69)⟩,(R u32 Z1200 32),Z2045,(R u57 Z2968 57)⟩,⟨⟨Z548,(R Z4064 u62 62),Z548,Z548⟩,(R u32 Z1395 32),Z2230,Z3467⟩,⟨⟨Z786,(R Z4167 u62 62),Z786,Z786⟩,(R u63 Z1571 63),Z2374,Z3703⟩,⟨(R u82 Z1012 82),(R Z1877 u5 5),Z2671,Z3875⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3993,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1242 57),Z2077,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,Z1430,Z2258,Z3539⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),Z2446,Z3745⟩,⟨Z1064,(R u34 Z1918 34),(R (R Z2722 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z402,Z4025,Z402,Z402⟩,(R u18 Z1303 18),(R u98 Z2145 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u69 Z653 69),Z4126,(R u69 Z653 69),(R u69 Z653 69)⟩,Z1481,(R Z2297 u61 61),Z3591⟩,⟨Z934,Z1766,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3789⟩,⟨(R u82 Z1115 82),Z1971,Z2782,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3951,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1181 u95 95) u119 119),Z2025,(R u128 Z2903 128)⟩,⟨⟨Z517,(R Z4049 u62 62),Z517,Z517⟩,(R Z1366 u59 59),Z2205,Z3388⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,Z1545,Z2357,Z3661⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨Z287,(R Z3971 u79 79),Z287,Z287⟩,Z1212,Z2053,(R Z3012 u121 121)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,Z1403,Z2236,Z3493⟩,⟨(R u32 Z791 32),(R u32 Z1618 32),Z2381,Z3718⟩,⟨Z1027,Z1886,Z2680,Z3883⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4002,(R u69 Z342 69),(R u69 Z342 69)⟩,(R u57 Z1251 57),Z2091,(R Z3121 u123 123)⟩,⟨⟨Z616,(R Z4113 u62 62),Z616,Z616⟩,Z1447,Z2267,Z3546⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),(R Z2458 u64 64),Z3758⟩,⟨Z1076,(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4029,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1316 82),(R u98 Z2154 98),Z3318⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R (R Z1496 u95 95) u125 125),Z2307,Z3614⟩,⟨Z938,Z1777,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z1129,(R Z1984 u55 55),Z2800,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z3936,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1151 u55 55),(R (R Z2008 u111 111) u119 119),Z2872⟩,⟨⟨(R u1 Z424 1),Z4036,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1328 82),Z2170,Z3327⟩,⟨⟨Z716,Z4136,Z716,Z716⟩,(R u32 Z1502 32),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z952,(R (R Z1795 u67 67) u97 97),(R u98 (R u82 Z2587 82) 98),Z3813⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3956,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1189,Z2033,(R u57 Z2921 57)⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,Z1381,(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,(R Z1552 u96 96),Z2363,Z3680⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z2653,Z3849⟩⟩,⟨⟨⟨Z309,(R Z3976 u79 79),Z309,Z309⟩,(R Z1232 u96 96),Z2063,Z3085⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,(R u32 Z1412 32),Z2247,Z3505⟩,⟨(R u32 Z797 32),(R (R u32 Z1630 32) u64 64),(R u63 Z2394 63),Z3732⟩,⟨(R Z1048 u5 5),(R u69 Z1898 69),Z2697,Z3896⟩⟩,⟨⟨⟨Z379,(R Z4015 u62 62),Z379,Z379⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,Z1468,Z2274,Z3574⟩,⟨(R u82 Z912 82),Z1746,(R u128 Z2475 128),Z3764⟩,⟨(R u18 Z1088 18),(R u98 Z1944 98),Z2753,(R Z3917 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,Z2013,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,Z1341,Z2185,Z3335⟩,⟨⟨Z720,Z4141,Z720,Z720⟩,(R u32 Z1514 32),Z2331,Z3637⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z3961 u79 79),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u32 Z1196 32),Z2042,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z531,Z4060,Z531,Z531⟩,(R (R Z1392 u95 95) u123 123),Z2226,Z3463⟩,⟨⟨(R u32 Z783 32),(R Z4161 u62 62),(R u32 Z783 32),(R u32 Z783 32)⟩,(R u63 (R u32 Z1563 32) 63),Z2368,Z3691⟩,⟨(R u82 Z1009 82),Z1866,Z2664,Z3861⟩⟩,⟨⟨⟨Z319,Z3981,Z319,Z319⟩,Z1236,(R u57 Z2070 57),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,Z1424,Z2254,Z3524⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 (R u1 Z1666 1) 34),(R u63 Z2401 63),Z3739⟩,⟨(R u69 Z1057 69),(R u34 Z1911 34),Z2707,Z3902⟩⟩,⟨⟨⟨Z399,Z4022,Z399,Z399⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z634,(R Z4123 u62 62),Z634,Z634⟩,(R Z1473 u61 61),Z2283,Z3582⟩,⟨Z922,Z1763,(R u57 Z2499 57),Z3784⟩,⟨(R u82 Z1107 82),Z1958,(R Z2778 u62 62),Z3922⟩⟩⟩,⟨⟨⟨⟨Z185,Z3947,Z185,Z185⟩,(R Z1178 u119 119),Z2019,(R u128 Z2900 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4045,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1355,(R Z2196 u59 59),Z3382⟩,⟨⟨Z725,Z4145,Z725,Z725⟩,Z1534,(R Z2354 u62 62),Z3644⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),Z2630,Z3833⟩⟩,⟨⟨⟨(R u69 Z277 69),(R Z3967 u79 79),(R u69 Z277 69),(R u69 Z277 69)⟩,(R u32 Z1202 32),Z2046,(R u57 Z2969 57)⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4079,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,(R u32 Z1399 32),Z2231,Z3488⟩,⟨(R u32 Z787 32),(R u63 Z1572 63),Z2375,Z3704⟩,⟨Z1021,Z1880,Z2673,Z3880⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3995,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u128 Z3114 128)⟩,⟨⟨Z613,Z4109,Z613,Z613⟩,Z1436,Z2259,Z3540⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1726 34),Z2448,Z3746⟩,⟨(R u69 Z1065 69),(R u34 Z1922 34),(R (R Z2724 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z403,Z4026,Z403,Z403⟩,(R u18 Z1305 18),(R u98 Z2148 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z654,Z4127,Z654,Z654⟩,Z1490,(R Z2299 u61 61),Z3596⟩,⟨Z935,Z1768,Z2541,Z3792⟩,⟨(R u82 Z1120 82),(R Z1979 u55 55),Z2783,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3952,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1182,Z2026,Z2904⟩,⟨⟨Z518,Z4051,Z518,Z518⟩,(R Z1367 u59 59),Z2211,Z3397⟩,⟨⟨Z747,(R Z4151 u62 62),Z747,Z747⟩,Z1546,Z2358,Z3663⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),(R (R Z2645 u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨Z288,(R Z3972 u79 79),Z288,Z288⟩,Z1214,Z2055,(R Z3013 u121 121)⟩,⟨⟨Z575,Z4088,Z575,Z575⟩,Z1404,Z2240,Z3495⟩,⟨Z792,(R u32 Z1620 32),(R u63 Z2385 63),Z3719⟩,⟨Z1032,(R u69 Z1887 69),Z2681,Z3884⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4005,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,(R u57 Z1254 57),(R (R (R Z2114 u73 73) u97 97) u121 121),(R u128 Z3217 128)⟩,⟨⟨Z617,Z4114,Z617,Z617⟩,Z1452,Z2269,Z3559⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R Z2459 u64 64),Z3760⟩,⟨(R u18 Z1077 18),(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4030,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),(R u98 Z2160 98),Z3319⟩,⟨⟨Z694,(R Z4132 u62 62),Z694,Z694⟩,(R (R Z1497 u95 95) u125 125),Z2309,Z3616⟩,⟨Z940,Z1778,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z1130,Z1985,Z2802,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1153 u55 55),(R (R Z2009 u111 111) u119 119),Z2875⟩,⟨⟨(R u1 Z426 1),Z4038,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),Z2172,Z3328⟩,⟨⟨Z717,Z4137,Z717,Z717⟩,(R u32 Z1503 32),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨Z961,(R (R Z1796 u67 67) u97 97),Z2594,Z3817⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3957,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u32 Z1190 32),Z2039,(R u57 Z2932 57)⟩,⟨⟨Z528,Z4057,Z528,Z528⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨⟨Z779,(R Z4157 u62 62),Z779,Z779⟩,(R u63 (R u32 Z1557 32) 63),Z2364,Z3684⟩,⟨(R u82 Z1000 82),Z1852,Z2654,Z3854⟩⟩,⟨⟨⟨Z310,(R Z3977 u79 79),Z310,Z310⟩,(R Z1233 u96 96),Z2064,Z3086⟩,⟨⟨Z595,(R Z4101 u62 62),Z595,Z595⟩,(R u32 Z1413 32),Z2250,Z3517⟩,⟨Z814,(R (R u32 Z1631 32) u64 64),(R u63 Z2396 63),Z3733⟩,⟨Z1051,Z1905,Z2699,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z384,Z4017,Z384,Z384⟩,Z1288,(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨⟨Z628,Z4119,Z628,Z628⟩,(R Z1469 u61 61),Z2275,Z3575⟩,⟨(R u82 Z914 82),Z1751,(R u128 Z2481 128),Z3765⟩,⟨(R u18 Z1089 18),(R u98 Z1948 98),Z2756,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,Z2014,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z498,Z4042,Z498,Z498⟩,Z1343,(R Z2191 u59 59),Z3337⟩,⟨⟨Z721,Z4142,Z721,Z721⟩,(R Z1525 u62 62),Z2333,Z3639⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z3963 u79 79),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u32 Z1197 32),Z2043,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z532,Z4061,Z532,Z532⟩,(R (R Z1393 u95 95) u123 123),Z2228,Z3464⟩,⟨⟨Z784,Z4163,Z784,Z784⟩,(R u63 Z1566 63),Z2369,Z3696⟩,⟨(R u82 Z1010 82),(R Z1874 u5 5),Z2665,Z3866⟩⟩,⟨⟨⟨Z320,Z3983,Z320,Z320⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z600,Z4106,Z600,Z600⟩,Z1428,Z2256,Z3536⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 (R u1 Z1668 1) 34),(R u63 Z2402 63),Z3741⟩,⟨Z1058,(R u34 Z1916 34),Z2719,Z3904⟩⟩,⟨⟨⟨Z400,Z4023,Z400,Z400⟩,(R u18 Z1299 18),(R u34 Z2132 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1478,Z2285,Z3587⟩,⟨Z924,Z1764,Z2511,Z3786⟩,⟨(R u82 Z1109 82),Z1962,(R Z2779 u62 62),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3949,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1179 u95 95) u119 119),Z2020,Z2901⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,(R Z1363 u59 59),Z2198,Z3384⟩,⟨⟨Z726,Z4146,Z726,Z726⟩,Z1535,(R Z2355 u62 62),Z3649⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),Z2636,Z3835⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z3969 u79 79),(R u69 Z282 69),(R u69 Z282 69)⟩,Z1205,Z2047,Z2981⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4081,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,(R u32 Z1400 32),Z2233,Z3489⟩,⟨(R u32 Z789 32),(R u63 Z1573 63),Z2376,Z3706⟩,⟨Z1023,Z1881,Z2678,Z3881⟩⟩,⟨⟨⟨(R u69 Z330 69),Z3997,(R u69 Z330 69),(R u69 Z330 69)⟩,Z1247,(R u57 Z2083 57),(R u128 Z3115 128)⟩,⟨⟨Z614,Z4110,Z614,Z614⟩,(R Z1442 u96 96),Z2262,Z3542⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2453,Z3749⟩,⟨(R u69 Z1069 69),(R u34 Z1923 34),(R (R Z2726 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z404,Z4027,Z404,Z404⟩,(R u18 Z1306 18),(R u98 Z2151 98),(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R u69 Z664 69),Z4128,(R u69 Z664 69),(R u69 Z664 69)⟩,(R Z1494 u95 95),(R Z2300 u61 61),Z3602⟩,⟨Z936,Z1769,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u82 Z1121 82),(R Z1982 u55 55),Z2787,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3953,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u32 Z1184 32),Z2028,(R u128 Z2905 128)⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,Z1369,(R (R Z2217 u111 111) u123 123),Z3424⟩,⟨⟨Z748,(R Z4152 u62 62),Z748,Z748⟩,(R Z1548 u96 96),Z2359,Z3665⟩,⟨(R u18 Z986 18),(R u98 Z1836 98),(R (R Z2646 u119 119) u123 123),Z3845⟩⟩,⟨⟨⟨Z300,(R Z3973 u79 79),Z300,Z300⟩,Z1215,Z2057,(R Z3015 u121 121)⟩,⟨⟨Z585,Z4091,Z585,Z585⟩,(R u32 Z1406 32),Z2241,Z3496⟩,⟨(R u32 Z793 32),(R u32 Z1623 32),(R u63 Z2388 63),Z3722⟩,⟨Z1038,Z1892,Z2682,Z3885⟩⟩,⟨⟨⟨Z353,Z4007,Z353,Z353⟩,Z1256,(R (R (R Z2115 u73 73) u97 97) u121 121),(R u128 Z3218 128)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,Z1453,Z2270,Z3560⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),(R Z2460 u64 64),Z3761⟩,⟨(R u18 Z1081 18),(R u98 Z1938 98),(R Z2749 u119 119),Z3913⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4032,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),(R u98 Z2161 98),Z3321⟩,⟨⟨Z695,Z4133,Z695,Z695⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨Z941,Z1780,(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z1132,Z1997,Z2805,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R Z3939 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1154 u55 55),(R (R Z2010 u111 111) u119 119),Z2878⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,(R u82 Z1332 82),Z2174,Z3331⟩,⟨⟨Z718,Z4139,Z718,Z718⟩,Z1506,Z2329,Z3633⟩,⟨(R (R Z964 u67 67) u81 81),Z1799,Z2598,Z3823⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3959,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u32 Z1191 32),Z2040,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,(R (R Z1390 u95 95) u123 123),Z2223,Z3460⟩,⟨⟨(R u32 Z780 32),Z4158,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u63 (R u32 Z1560 32) 63),Z2365,Z3686⟩,⟨(R u82 Z1007 82),Z1854,Z2655,Z3858⟩⟩,⟨⟨⟨Z317,(R Z3979 u79 79),Z317,Z317⟩,(R Z1234 u96 96),Z2065,Z3087⟩,⟨⟨Z596,Z4103,Z596,Z596⟩,Z1418,Z2252,Z3519⟩,⟨Z816,(R (R u32 Z1632 32) u64 64),(R u63 Z2398 63),Z3735⟩,⟨(R u69 Z1052 69),(R u34 Z1906 34),Z2700,Z3900⟩⟩,⟨⟨⟨Z392,Z4018,Z392,Z392⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z630,Z4120,Z630,Z630⟩,(R Z1470 u61 61),Z2276,Z3578⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1752,(R Z2483 u111 111),Z3773⟩,⟨(R u18 Z1094 18),(R u98 Z1950 98),Z2757,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),Z2016,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z501,Z4043,Z501,Z501⟩,Z1344,(R Z2193 u59 59),Z3339⟩,⟨⟨Z722,Z4143,Z722,Z722⟩,Z1532,Z2342,Z3641⟩,⟨Z970,(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z3964 u79 79),(R u69 Z244 69),(R u69 Z244 69)⟩,(R u32 Z1199 32),Z2044,Z2965⟩,⟨⟨Z536,Z4063,Z536,Z536⟩,Z1394,Z2229,Z3465⟩,⟨⟨(R u32 Z785 32),(R Z4164 u62 62),(R u32 Z785 32),(R u32 Z785 32)⟩,(R u63 Z1569 63),Z2370,Z3697⟩,⟨(R u82 Z1011 82),(R Z1875 u5 5),Z2670,Z3868⟩⟩,⟨⟨⟨(R Z322 u5 5),Z3985,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1241,(R u57 Z2076 57),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z606,Z4107,Z606,Z606⟩,Z1429,Z2257,Z3538⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2435,Z3742⟩,⟨(R u69 Z1063 69),(R u34 Z1917 34),(R (R Z2721 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z401,Z4024,Z401,Z401⟩,(R u18 Z1302 18),(R u34 Z2134 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u69 Z652 69),Z4125,(R u69 Z652 69),(R u69 Z652 69)⟩,Z1479,Z2294,Z3589⟩,⟨Z926,Z1765,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3787⟩,⟨(R u82 Z1113 82),Z1965,Z2781,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3950,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1180 u95 95) u119 119),Z2021,(R u128 Z2902 128)⟩,⟨⟨Z513,Z4048,Z513,Z513⟩,(R Z1364 u59 59),Z2200,Z3385⟩,⟨⟨Z729,Z4149,Z729,Z729⟩,Z1536,Z2356,Z3651⟩,⟨(R u18 Z982 18),(R u98 Z1827 98),(R (R Z2641 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u69 Z283 69),(R Z3970 u79 79),(R u69 Z283 69),(R u69 Z283 69)⟩,Z1211,Z2052,(R Z2991 u62 62)⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4083,(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,(R u32 Z1401 32),Z2235,Z3491⟩,⟨Z790,(R u32 Z1617 32),Z2380,Z3716⟩,⟨Z1025,(R u69 Z1882 69),Z2679,Z3882⟩⟩,⟨⟨⟨Z336,Z3999,Z336,Z336⟩,(R u57 Z1248 57),Z2086,Z3117⟩,⟨⟨Z615,Z4112,Z615,Z615⟩,(R Z1446 u96 96),Z2265,Z3543⟩,⟨(R u18 Z890 18),(R u98 Z1735 98),(R Z2456 u64 64),Z3756⟩,⟨(R Z1071 u81 81),(R u98 Z1932 98),Z2745,Z3910⟩⟩,⟨⟨⟨Z405,Z4028,Z405,Z405⟩,Z1311,(R u98 Z2152 98),Z3317⟩,⟨⟨(R (R Z667 u73 73) u79 79),Z4129,(R (R Z667 u73 73) u79 79),(R (R Z667 u73 73) u79 79)⟩,(R (R Z1495 u95 95) u125 125),(R Z2302 u61 61),Z3613⟩,⟨Z937,Z1770,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z1126,(R Z1983 u55 55),Z2795,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3954,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1186,Z2029,(R Z2908 u119 119)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,Z1370,(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨⟨Z749,Z4153,Z749,Z749⟩,(R Z1549 u96 96),Z2361,Z3668⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2647,Z3847⟩⟩,⟨⟨⟨Z305,(R Z3974 u79 79),Z305,Z305⟩,Z1218,Z2058,(R Z3016 u121 121)⟩,⟨⟨Z588,Z4093,Z588,Z588⟩,(R u32 Z1407 32),Z2242,Z3498⟩,⟨(R u32 Z794 32),(R (R u32 Z1628 32) u64 64),(R u63 Z2390 63),Z3724⟩,⟨(R Z1044 u5 5),(R u69 Z1893 69),Z2693,Z3886⟩⟩,⟨⟨⟨Z363,Z4009,Z363,Z363⟩,Z1262,(R (R (R Z2116 u73 73) u97 97) u121 121),(R u128 Z3219 128)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1455,Z2271,Z3564⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R Z2461 u64 64),Z3762⟩,⟨(R u18 Z1083 18),(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4033 u62 62),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3323⟩,⟨⟨Z704,Z4134,Z704,Z704⟩,Z1500,(R Z2324 u111 111),Z3618⟩,⟨Z948,Z1789,(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨Z1135,(R (R Z2005 u111 111) u119 119),Z2859,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
