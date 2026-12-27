import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1875654 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7047028807) (lf 3293443) (lf 141838208024582)) (node (lf 116558434312338) (lf 16443449557) (lf 3490145) (lf 116558434312338)) (node (lf 161631833481222) (lf 66528037642343) (lf 1490998) (lf 161631833481222)) (node (lf 66524279119897) (lf 1666395090623021106) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 1122313) (lf 7181262859) (lf 3326247) (lf 1122313)) (node (lf 31338296188951) (lf 8120901705) (lf 3506539) (lf 31338296188951)) (node (lf 58827831877675) (lf 13355938164155175485482) (lf 58827831877675) (lf 58827831877675)) (node (lf 11584834534455804051482) (lf 136905641320661) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 13624500363) (lf 7449747527) (lf 3178821) (lf 13624500363)) (node (lf 12550627475) (lf 761885) (lf 3252619) (lf 12550627475)) (node (lf 16174686353) (lf 13429788193594314162220) (lf 16174686353) (lf 16174686353)) (node (lf 139100906021021) (lf 136905574121688) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7674638247921714299016) (lf 131955422757064) (lf 3408215) (lf 7674638247921714299016)) (node (lf 2214830097) (lf 194621209362531) (lf 3408255) (lf 2214830097)) (node (lf 34638441930803) (lf 62129454063665) (lf 34638441930803) (lf 34638441930803)) (node (lf 106115221553312) (lf 139104060407996) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 9799024774) (lf 14027399367) (lf 3482023) (lf 9799024774)) (node (lf 30238247673863) (lf 5973368903) (lf 3309923) (lf 30238247673863)) (node (lf 127005875298439) (lf 1621357445551800392) (lf 1917034) (lf 127005875298439)) (node (lf 136902151184567) (lf 134156727894194) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1138699) (lf 7315497035) (lf 3162419) (lf 1138699)) (node (lf 6789122479188201341064) (lf 136354006204616) (lf 3285391) (lf 6789122479188201341064)) (node (lf 12483649674) (lf 129758144512170) (lf 12483649674) (lf 12483649674)) (node (lf 103366643826858) (lf 138554908754132) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 112159850864778) (lf 1504262754050555918) (lf 3293509) (lf 112159850864778)) (node (lf 85837127663781805736280084) (lf 121510263619740) (lf 3449251) (lf 85837127663781805736280084)) (node (lf 102816619585683) (lf 139104396091597) (lf 102816619585683) (lf 102816619585683)) (node (lf 4362592311) (lf 1121530463204868280) (lf 4362592311) (lf 4362592311))) (node (node (lf 1204243) (lf 63227623530515) (lf 3539287) (lf 1204243)) (node (lf 4362346521) (lf 16242229475) (lf 3539327) (lf 4362346521)) (node (lf 11437233557518980268054) (lf 132507057856689) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1745097) (lf 8658067577) (lf 1745097) (lf 1745097)))) (node (node (node (lf 4764852231) (lf 15638077641) (lf 3522841) (lf 4764852231)) (node (lf 3691175943) (lf 188021991850006) (lf 3424615) (lf 3691175943)) (node (lf 1908903) (lf 136904835915977) (lf 2064508) (lf 1908903)) (node (lf 12953526425) (lf 68727597867123) (lf 12953526425) (lf 12953526425))) (node (node (lf 2885902347) (lf 14832738507) (lf 3162431) (lf 2885902347)) (node (lf 1269787) (lf 190221686292554) (lf 3457393) (lf 1269787)) (node (lf 7315267629) (lf 68727060930667) (lf 7315267629) (lf 7315267629)) (node (lf 1548349) (lf 66527500640313) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 7583965261) (lf 3490121) (lf 9731956871)) (node (lf 1319063) (lf 1585337443753328720) (lf 3375485) (lf 1319063)) (node (lf 102266796662930) (lf 7584211051) (lf 102266796662930) (lf 102266796662930)) (node (lf 35738221944865) (lf 14020102025498824900668) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 12013707411) (lf 1744981) (lf 3473755) (lf 12013707411)) (node (lf 10805780625) (lf 13208364209916567142438) (lf 131951059927056) (lf 10805780625)) (node (lf 101167352135846) (lf 1085497268139327664) (lf 101167352135846) (lf 101167352135846)) (node (lf 598087) (lf 1056889) (lf 598087) (lf 598087)))) (node (node (node (lf 11208351879) (lf 7181279307) (lf 3195173) (lf 11208351879)) (node (lf 12282159251) (lf 991321) (lf 3309929) (lf 12282159251)) (node (lf 1515657) (lf 1925227) (lf 1515657) (lf 1515657)) (node (lf 1531963) (lf 68727597867093) (lf 1531963) (lf 1531963))) (node (node (lf 11476787339) (lf 15906611405) (lf 3440961) (lf 11476787339)) (node (lf 3959644171) (lf 1810525) (lf 3391859) (lf 3959644171)) (node (lf 62126769446929) (lf 68727060930637) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723570810909) (lf 13872528070709319761976) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 97317584773261) (lf 7583965201) (lf 3440975) (lf 97317584773261)) (node (lf 1318945) (lf 1585337443484827680) (lf 3473789) (lf 1318945)) (node (lf 4094107701) (lf 909419) (lf 4094107701) (lf 4094107701)) (node (lf 96718788228420168508112928) (lf 139104664527037) (lf 96718788228420168508112928) (lf 96718788228420168508112928))) (node (node (lf 14161436819) (lf 14832804051) (lf 3375457) (lf 14161436819)) (node (lf 106113677893785) (lf 1044962122311188646) (lf 136349643374616) (lf 106113677893785)) (node (lf 1515577) (lf 1990771) (lf 1515577) (lf 1515577)) (node (lf 581639) (lf 1056833) (lf 581639) (lf 581639))))) (node (node (node (node (lf 1138823) (lf 7047094345) (lf 3326211) (lf 1138823)) (node (lf 116558702747794) (lf 14564368533) (lf 3514795) (lf 116558702747794)) (node (lf 12282290311) (lf 62129454243913) (lf 1523770) (lf 12282290311)) (node (lf 66524816023577) (lf 134706483716307) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 84122371432583) (lf 129206375243915) (lf 3162411) (lf 84122371432583)) (node (lf 84628054252200188107210760) (lf 8120901657) (lf 3178861) (lf 84628054252200188107210760)) (node (lf 58827831861259) (lf 130307900334283) (lf 58827831861259) (lf 58827831861259)) (node (lf 11584834534455803985946) (lf 139104664576213) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 7453250302387237781643) (lf 7449698375) (lf 3195205) (lf 7453250302387237781643)) (node (lf 12550627467) (lf 8389369885) (lf 3375481) (lf 12550627467)) (node (lf 132504104607889) (lf 139104396091627) (lf 132504104607889) (lf 132504104607889)) (node (lf 139101174472861) (lf 136905574121656) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 7674638256168252850316) (lf 114912656949392) (lf 3424599) (lf 7674638256168252850316)) (node (lf 4362346525) (lf 194621209395299) (lf 3441023) (lf 4362346525)) (node (lf 34638441930775) (lf 111225898279995991999184976) (lf 34638441930775) (lf 34638441930775)) (node (lf 869298094524989600) (lf 1056831) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1105927) (lf 14564270279) (lf 3547567) (lf 1105927)) (node (lf 1677910023) (lf 188022394601542) (lf 3342691) (lf 1677910023)) (node (lf 1450151) (lf 1621361844068098120) (lf 1966192) (lf 1450151)) (node (lf 12416639129) (lf 134156727763122) (lf 12416639129) (lf 12416639129))) (node (node (lf 1812062219) (lf 7315628109) (lf 3506487) (lf 1812062219)) (node (lf 7969822190145161576596) (lf 119311240331416) (lf 3375473) (lf 7969822190145161576596)) (node (lf 15704875146) (lf 129758144315562) (lf 15704875146) (lf 15704875146)) (node (lf 103366643826842) (lf 138555110105300) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1171471) (lf 1504262753647902734) (lf 3342661) (lf 1171471)) (node (lf 8117414157133615939732) (lf 6241853521) (lf 3506553) (lf 8117414157133615939732)) (node (lf 133603213631667) (lf 131957302051020) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228341815) (lf 2072701) (lf 4228341815) (lf 4228341815))) (node (node (lf 1812127763) (lf 942163) (lf 3359067) (lf 1812127763)) (node (lf 4362346513) (lf 16242262243) (lf 83572547584016) (lf 4362346513)) (node (lf 101717107957927) (lf 132507057660081) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745101) (lf 8658067569) (lf 1745101) (lf 1745101)))) (node (node (node (lf 2617434119) (lf 15638143177) (lf 3244315) (lf 2617434119)) (node (lf 100615582834835) (lf 1777753) (lf 3457383) (lf 100615582834835)) (node (lf 1515697) (lf 16712016103) (lf 131953610063926) (lf 1515697)) (node (lf 16711688377) (lf 66528306159669) (lf 16711688377) (lf 16711688377))) (node (node (lf 10403029131) (lf 15906480331) (lf 3211583) (lf 10403029131)) (node (lf 1946378251) (lf 190221686292506) (lf 3482023) (lf 1946378251)) (node (lf 7315365933) (lf 62129722712141) (lf 7315365933) (lf 7315365933)) (node (lf 68723570860061) (lf 13872528070710125199448) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 18143082831881) (lf 663625) (lf 3391821) (lf 18143082831881)) (node (lf 1319055) (lf 1585317652275527712) (lf 3391869) (lf 1319055)) (node (lf 133053122240658) (lf 7584211047) (lf 133053122240658) (lf 133053122240658)) (node (lf 96718788228421268288241696) (lf 14020102025498824769596) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 12013723795) (lf 6241853525) (lf 3490139) (lf 12013723795)) (node (lf 12953329817) (lf 13208364209366475784230) (lf 85772107743256) (lf 12953329817)) (node (lf 101167352135830) (lf 132506990543024) (lf 101167352135830) (lf 101167352135830)) (node (lf 6912811079) (lf 8658034753) (lf 6912811079) (lf 6912811079)))) (node (node (node (lf 11208417415) (lf 58829040082955) (lf 3227941) (lf 11208417415)) (node (lf 12282159239) (lf 729113) (lf 3359083) (lf 12282159239)) (node (lf 1908921) (lf 13355938164705535475786) (lf 1908921) (lf 1908921)) (node (lf 34638710399027) (lf 68727597867061) (lf 34638710399027) (lf 34638710399027))) (node (node (lf 13624270987) (lf 15906480269) (lf 3506497) (lf 13624270987)) (node (lf 10404224881745549475850) (lf 761941) (lf 3424627) (lf 10404224881745549475850)) (node (lf 1369129474381414416) (lf 68727060930605) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 68723570745373) (lf 136905641238713) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 114910844559497) (lf 7583965257) (lf 3457359) (lf 114910844559497)) (node (lf 18143888220177) (lf 1859683) (lf 3506557) (lf 18143888220177)) (node (lf 3825639445) (lf 909415) (lf 3825639445) (lf 3825639445)) (node (lf 106115490054320) (lf 139104597410012) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 15944596496403) (lf 16443416787) (lf 3408225) (lf 15944596496403)) (node (lf 19596214316) (lf 127558852591782) (lf 1277980) (lf 19596214316)) (node (lf 66524816023607) (lf 1666395641519816786) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794631) (lf 3162371) (lf 6912794631) (lf 6912794631))))) (node (node (node (node (lf 1204359) (lf 7047028745) (lf 3350935) (lf 1204359)) (node (lf 1237015) (lf 16443482325) (lf 3539297) (lf 1237015)) (node (lf 15503646887) (lf 66527500755017) (lf 1572928) (lf 15503646887)) (node (lf 12953526455) (lf 134706483716275) (lf 12953526455) (lf 12953526455))) (node (node (lf 10268844169) (lf 13691871370) (lf 3309867) (lf 10268844169)) (node (lf 84628054252200188107194376) (lf 136903762026649) (lf 3244397) (lf 84628054252200188107194376)) (node (lf 1342104577746755594) (lf 130307900334251) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 103916399648939) (lf 138555110105330) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 42333143965709) (lf 1504262754050588742) (lf 3227973) (lf 42333143965709)) (node (lf 1286173) (lf 8389369941) (lf 3408249) (lf 1286173)) (node (lf 1466419) (lf 132507057873101) (lf 1466419) (lf 1466419)) (node (lf 138551351550108) (lf 136905573990584) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 7674638256168252850312) (lf 1728595) (lf 3473751) (lf 7674638256168252850312)) (node (lf 35736342700049) (lf 133606435250403) (lf 3473791) (lf 35736342700049)) (node (lf 34638307581975) (lf 111225898279995991998988336) (lf 34638307581975) (lf 34638307581975)) (node (lf 178126521466952) (lf 909375) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1543626759) (lf 15638012103) (lf 3383707) (lf 1543626759)) (node (lf 3691192343) (lf 188022394601494) (lf 3359079) (lf 3691192343)) (node (lf 1515687) (lf 136905372803303) (lf 1982578) (lf 1515687)) (node (lf 16711622839) (lf 133605831098546) (lf 16711622839) (lf 16711622839))) (node (node (lf 2885804043) (lf 100344827939109294114947084) (lf 3522871) (lf 2885804043)) (node (lf 7969822186296669536392) (lf 6241804363) (lf 3408241) (lf 7969822186296669536392)) (node (lf 7315234859) (lf 129207784521898) (lf 7315234859) (lf 7315234859)) (node (lf 103366643761306) (lf 2039929) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1140973575) (lf 1712209) (lf 3375433) (lf 1140973575)) (node (lf 8117414155484147122316) (lf 6241853473) (lf 3187075) (lf 8117414155484147122316)) (node (lf 133602945163411) (lf 138554371817676) (lf 133602945163411) (lf 133602945163411)) (node (lf 1432179870104240182) (lf 68727329366109) (lf 1432179870104240182) (lf 1432179870104240182))) (node (node (lf 3422740499) (lf 679955) (lf 3391835) (lf 3422740499)) (node (lf 10805813401) (lf 1892455) (lf 85771570872336) (lf 10805813401)) (node (lf 101717107957911) (lf 132506990739664) (lf 101717107957911) (lf 101717107957911)) (node (lf 14228750536) (lf 1056893) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 11208302727) (lf 1663051) (lf 3522845) (lf 11208302727)) (node (lf 12282175639) (lf 729173) (lf 3506535) (lf 12282175639)) (node (lf 1450121) (lf 136905372803273) (lf 138551351017536) (lf 1450121)) (node (lf 136902151184537) (lf 68727329415253) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 11476770955) (lf 14832771277) (lf 3350935) (lf 11476770955)) (node (lf 3959660571) (lf 190221686226970) (lf 3506545) (lf 3959660571)) (node (lf 1450033) (lf 62129722712109) (lf 1450033) (lf 1450033)) (node (lf 68723839311925) (lf 13872528070710125199416) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 26939175854089) (lf 925777) (lf 3457357) (lf 26939175854089)) (node (lf 1237135) (lf 1585337443753328672) (lf 3416479) (lf 1237135)) (node (lf 133053390676114) (lf 925807) (lf 133053390676114) (lf 133053390676114)) (node (lf 96718788228421268288176160) (lf 14020102025498287898684) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 14161207443) (lf 7852499029) (lf 3539291) (lf 14161207443)) (node (lf 12953329809) (lf 127558852821190) (lf 1245208) (lf 12953329809)) (node (lf 101167352037526) (lf 132506722107568) (lf 101167352037526) (lf 101167352037526)) (node (lf 6912811079) (lf 1056881) (lf 6912811079) (lf 6912811079)))) (node (node (node (lf 13355901063) (lf 876619) (lf 3309861) (lf 13355901063)) (node (lf 819738705199775878) (lf 8120901657) (lf 3391851) (lf 819738705199775878)) (node (lf 1908873) (lf 13355938164705535475754) (lf 1908873) (lf 1908873)) (node (lf 34638710399003) (lf 13724936101522781667380) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 11476885643) (lf 5436432455) (lf 3522881) (lf 11476885643)) (node (lf 10537361547) (lf 761933) (lf 3506547) (lf 10537361547)) (node (lf 12953460881) (lf 13429734148749316948012) (lf 12953460881) (lf 12953460881)) (node (lf 106115557187741) (lf 136905641107641) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 6493974569610265067656) (lf 7583965201) (lf 3490127) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 63229100089443) (lf 3359103) (lf 35736342732825)) (node (lf 7852204085) (lf 1974385) (lf 7852204085) (lf 7852204085)) (node (lf 106115490054304) (lf 139104597409980) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 46731190542357) (lf 14295916693) (lf 3440993) (lf 46731190542357)) (node (lf 1368103) (lf 127008761233574) (lf 131951865233436) (lf 1368103)) (node (lf 66524279136281) (lf 1666395641519816754) (lf 66524279136281) (lf 66524279136281)) (node (lf 13423403142) (lf 3187075) (lf 13423403142) (lf 13423403142))))) (node (node (node (node (lf 1204363) (lf 99135754527527676485877768) (lf 3449251) (lf 1204363)) (node (lf 1677910035) (lf 16443416725) (lf 3162467) (lf 1677910035)) (node (lf 15503515783) (lf 66528037642313) (lf 1884262) (lf 15503515783)) (node (lf 106115288719513) (lf 134156727894226) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 900803498022609030) (lf 1679437) (lf 3211569) (lf 900803498022609030)) (node (lf 119309428072601) (lf 136903761928345) (lf 3309933) (lf 119309428072601)) (node (lf 129205167022219) (lf 129758144512202) (lf 129205167022219) (lf 129205167022219)) (node (lf 102816351084699) (lf 136355885498580) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 86321394720907) (lf 1504262754050588686) (lf 3260741) (lf 86321394720907)) (node (lf 33537319477275) (lf 8389369885) (lf 3424633) (lf 33537319477275)) (node (lf 11289668611578937106450) (lf 139104127639757) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 4362592315) (lf 136904768684216) (lf 4362592315) (lf 4362592315))) (node (node (lf 7674638256168252833928) (lf 696403) (lf 3490135) (lf 7674638256168252833928)) (node (lf 2214797329) (lf 15705358563) (lf 3506559) (lf 2214797329)) (node (lf 11437260579666835947542) (lf 111225898279995991730552880) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1679561) (lf 210015311740990) (lf 1679561) (lf 1679561)))) (node (node (node (lf 2617368583) (lf 14564335817) (lf 3375385) (lf 2617368583)) (node (lf 3691175955) (lf 188022394503190) (lf 3408231) (lf 3691175955)) (node (lf 1368201) (lf 16175145191) (lf 2031736) (lf 1368201)) (node (lf 136901614297241) (lf 2007157) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 5033287691) (lf 14027432139) (lf 3522875) (lf 5033287691)) (node (lf 7969822190145161576584) (lf 6241804315) (lf 3441009) (lf 7969822190145161576584)) (node (lf 4094042157) (lf 1941613) (lf 4094042157) (lf 4094042157)) (node (lf 102816283967642) (lf 66528306077753) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956875) (lf 663629) (lf 3457353) (lf 9731956875)) (node (lf 1319067) (lf 6241787937) (lf 3219847) (lf 1319067)) (node (lf 133603213598867) (lf 138554573168844) (lf 133603213598867) (lf 133603213598867)) (node (lf 1581121) (lf 14020102025498824900700) (lf 1581121) (lf 1581121))) (node (node (lf 3422773267) (lf 14228807826) (lf 3440987) (lf 3422773267)) (node (lf 12953329821) (lf 13208364209916567371846) (lf 1179664) (lf 12953329821)) (node (lf 100617327796375) (lf 132506990739632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630279) (lf 8658034801) (lf 1630279) (lf 1630279)))) (node (node (node (lf 10134610055) (lf 630859) (lf 3178789) (lf 10134610055)) (node (lf 100615582834823) (lf 729161) (lf 3211625) (lf 100615582834823)) (node (lf 1908913) (lf 16712081641) (lf 136355548954736) (lf 1908913)) (node (lf 16711622809) (lf 68727329415221) (lf 16711622809) (lf 16711622809))) (node (node (lf 10403045515) (lf 15906513101) (lf 3375425) (lf 10403045515)) (node (lf 3959644179) (lf 190221015138330) (lf 3359091) (lf 3959644179)) (node (lf 62126769446957) (lf 68726792478797) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723839311901) (lf 13872528070710125068344) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 26940249612303) (lf 663569) (lf 3359055) (lf 26940249612303)) (node (lf 87971266216078) (lf 1585337443753263136) (lf 3441021) (lf 87971266216078)) (node (lf 4094074931) (lf 7449960551) (lf 4094074931) (lf 4094074931)) (node (lf 96718788228421268019740704) (lf 139104664527069) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 12013756563) (lf 14564368595) (lf 3318163) (lf 12013756563)) (node (lf 88521223381137) (lf 127558852821158) (lf 131951596797976) (lf 88521223381137)) (node (lf 100617260679318) (lf 1085497268139327664) (lf 100617260679318) (lf 100617260679318)) (node (lf 843847) (lf 8657969217) (lf 843847) (lf 843847)))) (node (node (node (lf 13356032135) (lf 614411) (lf 3326245) (lf 13356032135)) (node (lf 48929945346069) (lf 8120901717) (lf 3457387) (lf 48929945346069)) (node (lf 1400875) (lf 13355938164705535279146) (lf 1400875) (lf 1400875)) (node (lf 32439015923739) (lf 139104933028083) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 13624369291) (lf 7449747531) (lf 3547567) (lf 13624369291)) (node (lf 12550643867) (lf 1024093) (lf 3277173) (lf 12550643867)) (node (lf 16174817457) (lf 13429788191944845393964) (lf 16174817457) (lf 16174817457)) (node (lf 139101174472891) (lf 136904835801273) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7674566190327676371080) (lf 132505178579089) (lf 3359063) (lf 7674566190327676371080)) (node (lf 2214830105) (lf 194620672491619) (lf 3383707) (lf 2214830105)) (node (lf 1499191) (lf 62129722695729) (lf 1499191) (lf 1499191)) (node (lf 106115489988768) (lf 139104597278908) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 117108525703317) (lf 14832836821) (lf 3473761) (lf 117108525703317)) (node (lf 56628540137479) (lf 1908841) (lf 138548935098396) (lf 56628540137479)) (node (lf 66524816023605) (lf 1666395641519685682) (lf 66524816023605) (lf 66524816023605)) (node (lf 1646665) (lf 3227907) (lf 1646665) (lf 1646665))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e627781390a09 0x146612a83550489 0x142a28dc20f03d9 0x123228ec50706a6) (w 0x102c21e451f89be 0x148626484c6887b 0x132425744398872 0xb9417a4523898e)) (q (w 0x149e0e485008a4b 0x131c294c4c908f9 0x14b618083b28a57 0x14be20684dd07cd) (w 0x1372298c4df08f1 0xf9c23c853389be 0xbbc28f84c28a6b 0x14de1a983010a5a))) (q (q (w 0x3ec22484770839 0x3ac16c453983ca 0x14f620484928a77 0x5dc29fc10d02e5) (w 0x14ce29984c28a83 0x137c255454387ce 0x111426084a48a8b 0x5ca2a3c1e5067e)) (q (w 0xb0427e45498296 0x152e27383e689fb 0x140a2a6c08502e5 0xa6416c454f838e) (w 0xec41b3455181b2 0x11e425581d705b2 0x53c00443b1886e 0x10a62668428829f)))) (q (q (q (w 0x15161b185450919 0x11ea2a9c34306d9 0x7522aac4d309aa 0x120c24041d5838e) (w 0x1566259845a8aaf 0x11aa22ec48308b9 0x157623c855b89be 0xeda2afc4e307cd)) (q (w 0x132423144398872 0x158e26f845e8ac3 0x158c23c45658986 0x15a626a84d28acf) (w 0x7922b5c1170785 0x30c0a7456d8882 0x3ec202841e8adf 0x107e08883c6880b))) (q (q (w 0x15c60d5803d0351 0x15ce06180c10011 0x115a2bac2e50651 0x15e623c857789be) (w 0x1184236c4d508d9 0xe7c1e0457b8566 0x141c186850a8afb 0x160626484588aff)) (q (w 0x160e27d81b70a21 0x139a2c2c30105e1 0xfc428b45878906 0x5240b9451787ea) (w 0x84c1ba40938126 0x10242584589841e 0x12c614c850e8813 0x12ea24dc4df0935))))) (q (q (q (q (w 0x137c25b44bb8992 0x162e197836e896f 0x135a2c6c4c30771 0x101e26383d3080e) (w 0xeda26bc4cd07f5 0x135425c458f8546 0x12e426a848e8b23 0x225cc38105e6)) (q (w 0x221fdc3fd07f6 0x12b21fec09b0132 0x5ec28245938ad2 0x3bc0ee417b8a02) (w 0x102e205842e8b2b 0x163a217c39107a5 0xec196459782fa 0xd0c19445998072))) (q (q (w 0x16761a183da8b37 0x127224fc4b3093d 0x6140ed449d89aa 0x1686197836c8b3f) (w 0xf7a2d1c28507c1 0x4e428545a5837e 0x16a62b184aa8b4f 0x12422d5c33106c9)) (q (w 0x45c1b945ad8992 0xea41e045af86da 0x16ce26a84608b63 0x16d61e0811b0789) (w 0xf522dbc4af06cd 0x18a206c40d09a2 0x11022dcc04f027a 0x11060f2800109ae)))) (q (q (q (w 0x135e0ef811303b9 0x6ba2ddc14b02ed 0xa041ed45bd8296 0xfb41fc85148b7f) (w 0x170610581fc8a2b 0x12d22e1c25d05b1 0xf7c28845c58906 0x17260a5838c8b8f)) (q (w 0x14ce1f38533076d 0x138229ac53505a9 0x172e1f382b108da 0x11022e6c3ed057e) (w 0xbea2e7c217043e 0x74a2e8c2110412 0xf9a21cc3f30872 0xe021fbc52707ee))) (q (q (w 0x11aa0cfc321033e 0xdba206c2b1081a 0x15e416845d3827e 0xa3c2b382d88bab) (w 0x176608983c68baf 0x176e13682670881 0xee409a82ff06e9 0xad20ebc18303ae)) (q (w 0x157416a45dd857e 0x171424045df8566 0x17860a583888b8b 0x178e181825b06c5) (w 0x6b41ba83d9069d 0xe3408281510216 0x82413782f7070e 0xca40fe81e9041a)))))) (q (q (q (q (q (w 0x44417e45e585ca 0x17a617285e785ea 0x17a22f5c0d903a5 0xcb4111803f0bca) (w 0x5422f2c00705ca 0xb942f2838d024e 0x5141c545e9800e 0x137c20780a28bdb)) (q (w 0xa3c06b845f01b2 0x9c0be808d009e 0x140400384f5013a 0x3c406b40278042) (w 0x15e4122440f809e 0x9427745ef85b2 0x12c41ad85ef04ae 0x17c628381f7075a))) (q (q (w 0x3ac08a81e10a09 0x17c406c802509de 0x141c25881f7004e 0xf9a013c3ad0bd2) (w 0x46401345f189ca 0xc9402c8042804f 0xe1c06b84ef06ea 0x12c12682570a16)) (q (w 0x91428c838f05fe 0x11642cb83b90496 0x118c26f84c90986 0xa74046828f08be) (w 0x13d40be809d03ee 0x17a4283835b000e 0xdac13040438a02 0x2a202cc05d00be)))) (q (q (q (w 0x141427d819100fe 0x17bc06c80eb01c2 0x17620784ef04ae 0x13ec28280e305a9) (w 0x14440238143057e 0x13bc1a1805900ca 0x146412682570a16 0x132423c8459048a)) (q (w 0xa3c22f846309be 0x17404280d101aa 0x9c02181f70962 0x17a4283835b03d6) (w 0x6c40d64027875a 0x72c15f83d50a06 0x5141a181670a22 0xe1c1c5850b064a))) (q (q (w 0x165c1dc838f0602 0x120c26184d10856 0xa3c22f846709be 0x5f40fb829d011a) (w 0x17a4283832f09ea 0xd0c28840438a02 0x120c25a85e280bb 0x81c1ba84510a16)) (q (w 0xc14129811d022a 0x24420785cf04c6 0x9c40f58085011e 0x8601081f706b6) (w 0x15440f080eb0a09 0x95c08c81150bae 0x137c23c802509de 0xcbc010828f08be))))) (q (q (q (q (w 0x7dc02180270a02 0xeb425885e90a0e 0x17e0a185048043 0x934071850b00ca) (w 0xbbc16882d50602 0xb6c1608479092a 0xcb427d84df0906 0xd4023845f08ce)) (q (w 0x13c0428059051e 0x7dc1ad80f1081e 0xb64029824880ff 0x113423c8459040e) (w 0x123424884df0992 0x11dc24482e305de 0x42e78401060a 0x7dc1ad808f0122))) (q (q (w 0xafc288405384ae 0x77416881c3013b 0x141427d84790322 0x36407580e109be) (w 0x14c14785d708be 0x8403f84ef04ae 0x9c02181f70962 0x7ac18c8379075a)) (q (w 0x141c280802904e2 0x64c28240218bd2 0x5e40b381c9004f 0x125417782ff0786) (w 0xa3c23384830856 0x13d2021c1450a02 0x7dc02182a5011a 0xe2c16d85b50526)))) (q (q (q (w 0xd6c28083a1070e 0x17428540438a0e 0x1761f783e900a7 0x1fe231852905a9) (w 0x10c287805d0041 0x4641e140218bd2 0xfb402940e3823a 0x9402c411d87ea)) (q (w 0xe2c2b78150804b 0xb0429a41678742 0x2f428184fb0396 0x9427742618ae6) (w 0x13d405e84fb01c2 0xdc019808d004b 0x2f427d440f81b2 0x72c1f3442b81be))) (q (q (w 0x120c27385730a06 0x984207828f08ce 0x7ac0fb81670962 0xd6c0108501000e) (w 0x143a130c5e90a0e 0x84130805d02ce 0x49c2de4021800e 0x98618782f682cf)) (q (w 0xe8c1a7840f820a 0x11360f582e5070e 0x142a228c13d03c1 0x11e41a182d904aa) (w 0x137415f84df0a22 0x176a294c3e70a6a 0xa2c15e82530116 0x119416a82d9051e))))))) (q (q (q (q (q (q (w 0x124c26f84b308f2 0xf0c17f82ef091a 0x14a42a785050312 0x16229ac1f706b6) (w 0x13bc27d804f008e 0x14d406c80e701be 0xa4c15284f501c6 0xe841c382db0b6a)) (q (w 0x59c283802903d6 0x35a071c021089a 0xbba2a8c04f01ea 0x122417185cf060a) (w 0x21c000840108ee 0x15be0fb835b0116 0x13d402580f301ad 0x125422b856f0492))) (q (q (w 0x120423c848309be 0x13bc12b82d90bde 0xd6c01480850aa2 0x27416a456f83ee) (w 0x137c28584790686 0xa3c2eb845f04aa 0x14a42a785050ade 0x2760fb835b0632)) (q (w 0xde428782710962 0x165e12b84ee8adf 0x35c025804f0492 0x118c22d828f010a) (w 0x138c27284c90966 0x17a608581748bc7 0x13d40c385f383c2 0x3642a884ef01ce)))) (q (q (q (w 0x46402d81e08aa3 0x13ec02380590b72 0x13d407380df09de 0x14142a8809501aa) (w 0xd6c2f183e70a9e 0x11e06c850703ee 0xbba02cc1eb0962 0x15ba02dc48905c6)) (q (w 0x141c0b380e300b2 0x14d202cc021089a 0xa4c15284f50856 0xe841c585b50296) (w 0x35622685070052 0xad400983050b9d 0x11ac17982ef051e 0x120c26f849508be))) (q (q (w 0x177c240847904da 0x2f427d82c105aa 0x7dc1ad80b10962 0xcb416d82710a1e) (w 0x2f62268507007a 0xdc019842b0049 0xb6c06a80bd01b2 0x7ac02c803d065a)) (q (w 0xa3a010c11d0042 0x7dc25883b702c6 0x1314270846107ce 0x6c41e884d309aa) (w 0xd6c2808151035a 0x11c04e40258a1e 0x141c13881eb0962 0x940b3850f00ba))))) (q (q (q (q (w 0xe8c287851100ba 0xe34283838f0742 0xfc19185e5070e 0xde400380210082) (w 0x161c2334021865e 0x7dc1ad828f07ce 0xa940e584f5011a 0x16d428385030526)) (q (w 0xe1c1c582e5029e 0x6ba012c0210742 0xce0a7838d064a 0x92412582530b9d) (w 0x21404880d70096 0x12cc231845b051e 0xf9c27184e50992 0x12c429480d90396))) (q (q (w 0x7dc1ad81cb04e2 0x2403480330a06 0x13841f340338a0e 0x140c26a81cb006f) (w 0xafc1e7857309a6 0xe3c1d1851106b6 0x141c01980770716 0x940108009065e)) (q (w 0xcb40a78128804b 0x42c1ba4033871a 0x142c17f824d02e2 0x14b41d982d102f2) (w 0x1354262847b076e 0x141c15f83cf09a6 0xe8c288850f0962 0x5341c5838f0742)))) (q (q (q (w 0xb9408e80250a02 0x84004832f0066 0x8601081eb044a 0xb0428881c109f5) (w 0xafc2e38025857e 0xda407a80648067 0x142c2778019002a 0x95412b81750786)) (q (w 0x14142f78189049a 0x14a429a854f043e 0xc1fe81f706b6 0x14140c48450807b) (w 0x36407380e909de 0xb6c1c5814b007a 0xa9427a8043070e 0x841d085b50526))) (q (q (w 0x214055403d8a0e 0x62c0ba403f89ea 0xae401940438206 0x11e1ad85288067) (w 0xf9c26984d509c1 0xe8c28882bf079e 0x40c2dd4059871e 0x1de22581e480d3)) (q (w 0x10841228435049e 0x9b418281010b9e 0x116c14582ef05e6 0x132425984630922) (w 0xe1c27184e505b6 0xd6c138805907ce 0x2ac27a405983ee 0xa3c0bc80a101b2)))))) (q (q (q (q (q (w 0x11ec23083b705aa 0xf3c26984d5098a 0xe8c1438511057e 0x5d204ec38f0502) (w 0x2ae17980fd030a 0xb6415f825500a5 0xb3c15a405385aa 0x35c2e780b1048a)) (q (w 0x13bc1dc8051060a 0xd6c00580e70142 0x10c27a40a181b2 0xa3c13680530142) (w 0x119423884590516 0x12cc26484790986 0x1234249849109be 0x2741c382db0156))) (q (q (w 0x1a402c854f0a0a 0xc138832f07fa 0x14040fb835b0016 0x134c2d9828e8017) (w 0xafc04e83cf010a 0x10e1c783a30a22 0x144011814100c9 0x95c27a850b09de)) (q (w 0xb44046824d04aa 0x120c2338481051e 0xd6c023854b01b2 0x594147402383ee) (w 0x137c24a845f05e6 0x11e24084790906 0x144032811903c1 0x95c28584ef0286)))) (q (q (q (w 0xb4406c824d04aa 0x724282804700a6 0x7dc02180330046 0xb6c0a8832f06b6) (w 0xcbc02183870716 0x2c0af81f7000a 0x8401e850f0962 0x41c13040058a0e)) (q (w 0xb941c383a3069e 0x474002400b83d6 0xbba002c0210016 0x14c4168400b8a8a) (w 0x954005402189ba 0x119a011c35b0602 0x49c0a7403d8906 0x544003812880a3))) (q (q (w 0x196126824480b3 0xc04296852306c5 0x1a6283850b0a3a 0x1a204ec43f0859) (w 0xb42034c50b04aa 0x1412050c3630b8a 0x4fc0ed40ab8a4e 0x3561f68510817b)) (q (w 0xb4417f8293078d 0x13ba071c25506c6 0x15c06c813500c6 0x740ba40578096) (w 0x6341e34101803e 0x47612a8364820f 0x64c0d281db026a 0xfdc0e585050a06))))) (q (q (q (q (w 0x135427084ad07ce 0xe3c1e783ab09a6 0x14441f58387065a 0xfdc013414d8a02) (w 0xbfc24183c309ce 0xa4c16880a10902 0x9e28e850b0b6a 0x143c18084b10141)) (q (w 0xe1412a802702a3 0x141c28583eb029a 0x9e28882bf0a3a 0x135423d84ad01c5) (w 0xeac1e7818d09a6 0x14441f58387071e 0xa4c17f80a081c7 0x5442da818d0786))) (q (q (w 0x9c071838504aa 0x142c1f58233065e 0xafc1a2851d0a0e 0x140f683470a22) (w 0x64c0338138804f 0x4d428783c70232 0x36414982ff0602 0xb5c168836306ca)) (q (w 0x135423d84ad04aa 0xe2c1c783cf09a6 0x8dc19782bf004e 0x141c28583eb0476) (w 0xd1c28883450a3a 0x14b2013c00503da 0xbfc00540e38a86 0x41402880588017)))) (q (q (q (w 0xc4c17a82f7003e 0xe1c1c6832d0756 0x8cc1a3802705ca 0xb42002c00503da) (w 0x157416b40278526 0xd8c2d4828a80a3 0x1661fa825503ee 0x2c406380cb09f5)) (q (w 0xf5415980d90362 0x11e4268846f00a6 0x117c23184df0992 0x922029c1f70516) (w 0x116416c836500ae 0x137c26484790956 0x954145845f08c6 0xf1c171800a80af))) (q (q (w 0x112423b81970912 0xa6c14a84f503ca 0x15c14984b1052e 0x8dc11d825503ee) (w 0xcbc18c8379044e 0x1474283800504ca 0x162005c50b07ea 0x16d428784b10602)) (q (w 0x2c0f6827704f6 0x141c0028265065e 0xbba005c51d0a16 0x9dc2da40578602) (w 0xd140f6827b00b3 0x14a063c0050016 0xcbc15f80c70962 0x144413c827d04ca)))))))) (q (q (q (q (q (q (q (w 0x2c1a281ed0686 0x143a029c507000a 0x9ec029805d0b6a 0x2c1a281ed04ee) (w 0x4341e3400b800a 0xbda029c31305ee 0x1640f640c7820a 0x13ba02cc347073e)) (q (w 0xb5412e80d900ce 0x134c26a847b05a2 0x792033c2bf079e 0xb94029414d888a) (w 0x43c085806682a3 0xc4c11b823b05ee 0xcbc1c7827b03da 0x164288800b05ca))) (q (q (w 0x9541684067800a 0x9bc0f5834e82bf 0xb94033838900f2 0x1402c850b0016) (w 0x19c149805280cf 0x7f2033c00b05ca 0x58e17a82f7003e 0xd5412a82ff06c5)) (q (w 0x117c26f84ab02c6 0x99419784b10516 0x179c0f7850b000a 0x19e00582e500ce) (w 0x58a0b3c30d0781 0x19c130c2e5061e 0x16406a400b8016 0x14005805d0a1e)))) (q (q (q (w 0x2e1cf83da800b 0x13ba02cc54f0a09 0x23c148405d81d6 0xbcc07f85db0b9e) (w 0x112423b848905c6 0xa5c14a821f03ca 0x124422d82d10a32 0x1324259847908c6)) (q (w 0x137427184e509be 0x782033c25503ee 0x3fe1e380d5822e 0x16a13cc19501e6) (w 0x1004181805b88ee 0x9b400680010bb6 0x924145828f043e 0x125422b845f0a32))) (q (q (w 0x120423c848309be 0x9f612a81f705a2 0x63c04a841f02e9 0x140403383f6859f) (w 0x13d413c8505059e 0xafc13e82930536 0x19e28e850b0a0e 0x7b4113831906f2)) (q (w 0xb42167c50b07ea 0x9f2181c28f0ace 0x2c2da82b90526 0xfd41678511073e) (w 0x141c002831906f2 0x147428581ed044e 0xc8e22481e4859f 0x1074177847703e6))))) (q (q (q (q (w 0xe6c1c380fb05b6 0x1254296838f0732 0xcec24084830996 0xc041f780a105a2) (w 0xeac1c3436984aa 0x132409885b68757 0x1a425184c7067e 0x121c1c784cd0766)) (q (w 0xde416d82e3070e 0xc041f7851d0632 0x1a628582550a0e 0x11e416882b907b5) (w 0x14dc246838f09be 0xc041f7851d05de 0xfde28582550a0e 0x151a034c1f700d2))) (q (q (w 0x14ac1d944218262 0x141c15f83688857 0x1442216c50f044e 0x141c258842d00d2) (w 0x143c28e850b044e 0x1a600281ed059e 0xf9a167c30b05dd 0xc5c1b640218042)) (q (w 0x10b600582350617 0x1116123857905ad 0x79417f805b0891 0x934129826706da) (w 0x118c24882d10516 0x138c26f84c908f2 0x16e0fb835b09ba 0xe1c28083bb02e9)))) (q (q (q (w 0xb6c07e808502ca 0x117c17782f1051e 0x11e424184df092a 0x5d20b2c2ff0902) (w 0x176407e82ab032e 0x11c24a850105e6 0x59416d848306de 0xb4419380850902)) (q (w 0xc2c126822f0606 0xc641bc805b07ce 0x144415f83ed044e 0xd6c00281ed085a) (w 0x63c2a4404783ee 0x16e293854f012a 0xf9c02d82790a09 0xb3c24984b309ca))) (q (q (w 0x11dc244849905c6 0xa5427a81e50892 0x11c14982970536 0xde41f6835b03ee) (w 0xd7411385070632 0x1a42168511075a 0x173a023c00503da 0x4c13cc26d04ce)) (q (w 0xbcc122828b060a 0x125422b845f05de 0x120423c848309be 0xfc41ad82d10606) (w 0x15340bd42cf83ee 0x3ac21c85d702f2 0xe140d885050a9e 0xf840e081c3071e)))))) (q (q (q (q (q (w 0xb0428884fb07b6 0x12c40fb82cf057e 0xc9c27782db07e2 0x934117823504be) (w 0x14023850f0b5e 0x11e03481ed0a0e 0x1462034c48308e5 0x7dc12a82170baa)) (q (w 0x142c2da829300ce 0xafc1d0850706f2 0xf04126802680cf 0x124417782ff06da) (w 0x138c26f84c908f2 0x5041b7402789ba 0x93413182d102ca 0x14120b2c1f70616))) (q (q (w 0xf1427a819500b6 0xf9c0b282930536 0xe1c16d81f7004e 0xc6403382bf0a0e) (w 0x11c1d081eb000a 0x16d2013c50706b6 0x16e288800b04fe 0x11c1d08005004e)) (q (w 0xe841f6805a804f 0x9e0238005004e 0x16e285851d01c5 0xd6c15f833904f9) (w 0x16e02d850680cf 0x149a050c3390141 0x892071c54f0296 0xca419381658082)))) (q (q (q (w 0xbfc26283b2844b 0x504269837109aa 0x129c19e813307a6 0x794277844908ee) (w 0x934129824f04ae 0x19c16d850b059e 0x19e15f8319044a 0xc041b482550141)) (q (w 0x8c1e685368143 0x1242011c1f70142 0xfdc28840a18b02 0xb6c1f8850b0046) (w 0x141c0fb835b070e 0xc161ed85108047 0xb3c185c2b9057e 0x8c167c5af049a))) (q (q (w 0xb6c28785070962 0x8e0028027070e 0x7ac1bc80670085 0x14441c783f104e2) (w 0x12c428381f70746 0x14023850f0046 0x7dc1224023804e 0x10e0d28128804f)) (q (w 0x58c25882ff0765 0x7ac0b240478a1e 0x1417283270aea 0xc4c0b140678046) (w 0x10402183e10756 0x7b41188575071a 0x14172832700ce 0x6c0b840238046))))) (q (q (q (q (w 0x68c281404382e6 0x596038808280cf 0x14b20d1c1cf0b4d 0xfd42e1433d87de) (w 0xdc61f983b086d3 0x21d0c4010001 0xffc00043ad8806 0xec620b80fa8003)) (q (w 0x3ea1e6c41901f5 0x107407d43ef8836 0xfce21981cc81f7 0x7920e6c4310399) (w 0x111c0f243f78886 0x81e227820683cb 0x8b21ffc4550459 0x13a41f3422d88a6))) (q (q (w 0x8b626a822c87cf 0xffa103c4b3040d 0x10fc20843ff8966 0x100e21f84148803) (w 0x108a208c4cd090d 0x13340e64415899a 0xf3626783cc839b 0x21fbc4cf07ed)) (q (w 0x13041f740018982 0x536260814c87df 0xe820f2c4a903c9 0x11dc19143a188ee) (w 0xeb621a83ac8647 0x9e1ab821d004d 0x72c28281890a01 0x106610e85ca882f)))) (q (q (q (w 0xa3220dc12b035d 0x176a20ec3b70aca 0x9ec1c644238056 0x2dc092427b8712) (w 0xc8c2b6842507f6 0x7e40f8812d0456 0xc8415882b7005a 0x1a412382450636)) (q (w 0x17c42a58559093e 0x1102212c21d06b2 0x122a216c1f903e2 0x164c1e84431875a) (w 0x9941c543d186ca 0x10ce0df83e08717 0x54a20ec08d0839 0x10d60d681a90182))) (q (q (w 0x1036198821d0819 0x105e281854f082d 0xa3221cc1c107bd 0xac15b443f811a) (w 0x5f420e4443848e 0x6dc20383b6883b 0xdea0dbc3910586 0xd0c1124407871e)) (q (w 0x10c621882de888f 0xa2c18d849f08c9 0x9ac10e81f705ba 0x112e1c885108893) (w 0x113619d83390a71 0xc12227c33106c5 0xdb2182c38f0722 0x11bc29083b305fe))))))) (q (q (q (q (q (q (w 0xe9c1ed44518562 0xc2c002834a88a7 0x8422ac1ed0746 0x142c12a83550a1a) (w 0x7e401685da88af 0x10941908519048e 0xdc24e8255043a 0x10961aa854b08ba)) (q (w 0x109428482e5008d 0xaec191848905c2 0x155c1d982d1060e 0x143c2af854b0a42) (w 0xbb412a83550a1a 0x89c285850f00b6 0x12c123405b88ae 0x4d40d1821d00c6))) (q (q (w 0x70c1b285090a0a 0xcbc11d8347046e 0xb0418583df09f6 0x155c25582d10572) (w 0xd542a5852f08ba 0xc9a031c50b04aa 0xe3c031423b8462 0x75202dc45700b6)) (q (w 0xdb409a825f00ba 0x140c282805d86de 0x13ec0d880250386 0xd2415c82c107c2) (w 0xb44126836c83ab 0xf9c21e834903aa 0x14241ac854b0aae 0xb840fa828a83ab)))) (q (q (q (w 0x3ec20882650646 0xb6c0bf83b1070e 0xc7c18d85050242 0x13ec19785030386) (w 0xb04185803307be 0x48628682b9057a 0x125c17382ed0611 0x93c13283f7070e)) (q (w 0x48416882b10406 0x7540f682710746 0x12742ab83b305fe 0x14cc2b0852108da) (w 0x8742af80370a96 0xd74286850906b2 0x9409483288243 0xae418583e10706))) (q (q (w 0x854117845082ff 0xe0c167850683ab 0x1428782db05ca 0x5fc0ea42038046) (w 0x80c11283270446 0x484002802304ca 0x10b2090c50d0a1e 0x9940d0828b016e)) (q (w 0xb6c13d8387028a 0xc7c18d81ed0246 0xcbc1a485030362 0x9d4185803307be) (w 0xd641c782b9057a 0x4b41a04033843a 0xb6c25283210636 0x94c1278387029a))))) (q (q (q (q (w 0xac4168826504ce 0x11b424e85570066 0xdc2a5840b0ac2 0xd6410e83e70abe) (w 0xce1c7835d0a22 0x80c2ce823b0449 0xe3c0198509000a 0x2de28685110242)) (q (w 0x10ec27785570a75 0x1761b6805d04be 0x1414187836d049a 0x6c401281c30a06) (w 0x13ec15c834907c2 0xc3c1b641218582 0x48e1a483db046a 0x16e28880b700b5))) (q (q (w 0x4b615c802507c1 0x894193822f0b5d 0x5140b9817a829b 0x14cc1bf81c302f2) (w 0x21425d830507c2 0xd542af8561051a 0x1ac1d6417f8a16 0xc7c15b80310343)) (q (w 0x110c1d641d5843a 0xb7c1c0806d0b9e 0x12240bf832f03aa 0xb04191807709f6) (w 0x7e415c82bd0576 0xa3416881f703e2 0x127422e85570516 0x152c2b084bb08da)))) (q (q (q (w 0xd5412a855f006e 0x1da0bfc26b0a16 0x7c40fc82bd03aa 0x1274145828d0562) (w 0x157c01b856108da 0x14241388359043a 0xcbc1a4834303da 0x60c01f828c8407)) (q (w 0x157c299856102f2 0xdb40a08262807f 0x141c0a0c30f06de 0x70c282803f06b6) (w 0xf8427d828703d6 0xb041858453060a 0x9ac10183790572 0xd6420c403f8a1e))) (q (q (w 0xac411e82d08447 0x158423685570516 0x8be2af80370a96 0x11ec145824105a1) (w 0x8f6237846d0ac2 0x90c16885670515 0x8bc11e82b1047e 0x9ac0bf803f045f)) (q (w 0x7ac0a0403f8a1e 0xd5412a80208283 0xfe01f85108043 0x16a11ec26b045d) (w 0x994158403f807e 0xc9c10a82b080b7 0x8c1728265047f 0x142c13085088483)))))) (q (q (q (q (q (w 0xd6c1aa83590a0e 0xfe258803e8487 0x97e28582930041 0x5fe287829302fd) (w 0x143422a81eb0551 0x5fe288825f02fe 0x142412fc26b0445 0x16fa130c5110686)) (q (w 0x9d6154827184fe 0xe1a130c51104c2 0xdc24e831b05b6 0xe8c13b82cf843a) (w 0x141a4850903da 0x14341218275065e 0xfc0bf851104c2 0x80e13582028487))) (q (q (w 0xde4101827108a5 0xa4c05b42038526 0x5fc12182b90406 0xada01fc511007e) (w 0xc0416f40b7833e 0x55c0ac837d076a 0xce4191848901f6 0xa7c1e783d30676)) (q (w 0x12ec29085690542 0xe442af80370042 0xcc41e7415786aa 0xafc1c8815702ff) (w 0x55e1aa80370ad2 0xb7c1c9826b06f5 0x4dc191848901f6 0xd8c1b28301060e)))) (q (q (q (w 0x10242af84bb04aa 0xaec15e83550be2 0x143c0ab803e826f 0x141409c8370833f) (w 0x13ec27a80f901ee 0xb5c16c82c10546 0x12c401040f981b2 0x14140e181de8273)) (q (w 0xcbc1b28137026a 0x17c4204837908a6 0x155c07c819f03d2 0xd5412a852f0a96) (w 0x4e416084fb0572 0x4de28781570a22 0xa3415b802b0341 0x1464123801104d6))) (q (q (w 0x1dc2588137043a 0x7fc09c82bd0576 0x1a42ab80f9033e 0x152c297845d007a) (w 0x46287835504aa 0x13ec0e1814303bd 0x39c06f850509de 0x8f207cc0d901d2)) (q (w 0x75c02f41378962 0x754284405f86e6 0x114a0a1c32f0686 0x17c27a415783d2) (w 0x93412b84ef01ee 0x55c01f80d905b2 0x7e40f880770286 0x1274135828d0516))))) (q (q (q (q (w 0x1a42ab843d0a42 0xf9c2af8037007a 0xae428783790a96 0xb0427d82bb057a) (w 0x142c09b82bf0a22 0x50201fc4b10022 0x14241a1845303d2 0xfc1ad83590a0e)) (q (w 0x4dc15c82bf0a22 0x461bc80110a16 0x89201fc2e50449 0x8241b6405f83ce) (w 0x8441b740f7841a 0x17c120413786e6 0xb941d5405f85ca 0xad4015824a8283))) (q (q (w 0xbcc00985cf07f6 0x15b424482e3051e 0x155c168824f0646 0x15842d6846d08ba) (w 0x9b42af80370a96 0xd6c0fb822f04ce 0x5040abc5070287 0xd0c00281e903fe)) (q (w 0x142c008850d0632 0x12c411782650272 0xa3c006824a8273 0x93c2ed819f83f2) (w 0xc7c168803104a6 0x127422e8557056a 0xdc2a5856108da 0x14241ac821d0abe)))) (q (q (q (w 0x12c4117832f0272 0x50c17285068273 0x8c0f381ff044a 0x8bc132850d0632) (w 0xc840fb82e08287 0xac01881a18496 0x15b4244819f07f6 0xb44129824f0646)) (q (w 0x127422e8557056a 0xdc2a5856108da 0x14241ac821d0abe 0x9b413381390286) (w 0x4e62588011045e 0xc9a0a1c5250a11 0x5741ce41d585ca 0x41417d415d8772))) (q (q (w 0x5760ae83b283af 0x80e14582ad0a31 0x141c17084250285 0x7dc19184890a1a) (w 0x79425f815d05fe 0x117410181ef03e2 0x157c2a585610a42 0xaec15f82bd06aa)) (q (w 0x7fc01980468287 0xb6c17084890646 0xd0c284821d0636 0x144415d82bd065e) (w 0x142c283850d057e 0x4409c84b10286 0x12742af85210a1e 0x3dc0eb4033806e))))))))) (q (q (q (q (q (q (q (q (w 0x14cc0f6830f02f6 0xc2c0e1838f0746 0x13ec15c803307c2 0x144428681210582) (w 0x50c2858507057e 0x143c00881390962 0x142417284468067 0x141c090803306b2)) (q (w 0x12c40a1850b0a1a 0xafc288850f0022 0xc7c28440338272 0x19a023c32f0686) (w 0x11c1f0812d0362 0x92c12985db005a 0xab4157819f048a 0x158424e845d0516))) (q (q (w 0x157c01b854b0816 0xcc1ad81f707ce 0xae428781430a16 0x4e415f8511057a) (w 0xeb2008c4b10022 0x924122802f001a 0xb60e18594801b 0xd8c1b3822b0841)) (q (w 0xce2aa82d4805f 0x7a4011404787a6 0xe440bf40678282 0x140f3834e81ef) (w 0x83417b413983aa 0x6fc0d6414185fa 0x75411882248287 0x84c2a9415d85ca)))) (q (q (q (w 0x85402d417b841e 0xa2a02dc13900ce 0x994145406783ee 0x75e292850682ff) (w 0x796128833906c5 0xb420f3c14b02e1 0x58a104c2c5052a 0x7b2106c2f50416)) (q (w 0x146a108c2a7054a 0x16c2112c27f046a 0xdba115c1e9062a 0xd0c18682318bb2) (w 0x9060cb83c6846b 0xa5c27a802f05fe 0xb5c16c82730536 0x44c09b42438796))) (q (q (w 0x142c1868240826f 0x9061ad83550a0e 0xa42122c14902ed 0x142c0fc8255001a) (w 0xe3c03781670b9e 0xbb416f837b0702 0xc8c244807704d6 0xbfc178406f842e)) (q (w 0x173c1c780130782 0xa44197806b079e 0x141c17481f7064e 0x12ec10a82b300de) (w 0x117401e80690b5a 0x152c2af85cd09a2 0xa6c27a82410a5e 0x9ac11e8297052a))))) (q (q (q (q (w 0xafc18c850d0022 0xb7c20341678a22 0xc8c17f84890782 0xb3410181f1005e) (w 0xc6415e82bb0486 0xd5413582ed0796 0xbe11a850b04aa 0xac414b829500dd)) (q (w 0x12ec017823d0566 0x12ac22e803d00d2 0x14bc2a5855f08f2 0x9ac11a850b06aa) (w 0x59c18c850d0022 0xdfc1c785b4805f 0xa5c03b800d00da 0x7dc14582910596))) (q (q (w 0xaec15e835b04d6 0xd0c18b823080db 0x1174036801080df 0x157c25d854b007a) (w 0xbc283835b0a1a 0x142c17f855280db 0x4c126825505e2 0x85c03b85cf001a)) (q (w 0xa4414b829500d6 0x7dc11e82b30562 0x1a401e845d04d6 0x14342af85ad0a96) (w 0xbc283806d06b6 0xd542bf400d82ce 0x234280401386b6 0x97c286402f89ea)))) (q (q (q (w 0x144415f806b8a12 0x9ac05b406d801a 0xc6c197812d0a06 0x1274029850705ba) (w 0x157c01b80690976 0xd64175850d0a96 0x1b40068509043a 0x34035406d8022)) (q (w 0x8f4286400d80da 0x1ae15f800d0526 0x142a036c3130021 0x2de12682550aa6) (w 0x5d40b3c01d0b81 0x340c6810505f6 0x832118c01100da 0x2c406b423585d6))) (q (q (w 0xadc06c804b010a 0x1a416c8247051a 0x152c23c845d007a 0x17428242418a5e) (w 0x6c40e181ed0a06 0xd0c1f08271025a 0x13ec15c829302f6 0x23c2e7405d8582)) (q (w 0x80c14681f903e2 0x152c120845d007a 0xaec02e850b06aa 0x143405b826b047a) (w 0x1ac288800d0526 0x8d4118850100da 0x19a02ec00d00da 0x152c01e806b84d6)))))) (q (q (q (q (q (w 0xa4c02e850706b6 0x832006c00d0a1a 0x574005405d85ca 0x6aa002c311000a) (w 0x93c211400b8296 0x67c2ee824b04a6 0x1a40fb821d05a2 0x142423c845d007a)) (q (w 0x8c297854b0a0e 0x441098013061a 0x994010850b001a 0x2de14982bf045e) (w 0x8c02e81ff02ad 0x99400683790632 0x682096c293045e 0xc8c018802b0912))) (q (q (w 0x1774129824f0bb6 0x1a424e82d1033e 0xdc23c845d007a 0xd6410e852f0a96) (w 0x99c05b812d0a12 0x341bc82bf045e 0x95422740318526 0x7dc0bf8386806f)) (q (w 0x144205bc50705ce 0x14f417740318062 0xa2c1c4846505b6 0x9dc13781f700f2) (w 0x14011850704ca 0xe7c14982ff0426 0x117401e8202800b 0x7dc149854b025a)))) (q (q (q (w 0xc4002805d0a0e 0x142a03cc00d0022 0x4b403c82b90b3a 0xc4008839f000a) (w 0x1742834005801a 0x44002835b0026 0x48c2854005801a 0x441cf82930042)) (q (w 0x141203cc00d0062 0x64c03181b10bd6 0x1e415c812107be 0xa4c03683c302f2) (w 0x340188011073e 0x14241ac852f086e 0x16841674063800a 0x84132824d0a16))) (q (q (w 0xe7c149822305a2 0x11e400680310022 0x1428483590a5e 0x3e40e9407980da) (w 0x6c41a584f50a0a 0xc2c1ef81970326 0xf0c0bc80790572 0x441cf806d00c6)) (q (w 0x14bc21b800d0062 0x2dc002850906b2 0xe7c149854b007a 0xd6400680310022) (w 0x1682002c0050a12 0x134416883cf049a 0x17a018c2bf08f2 0xdc1b18509065e))))) (q (q (q (q (w 0x142c255806904aa 0x4c186852f0a96 0xafc006801105fe 0x3640f1850480c7) (w 0xd9c16b813503a2 0x8fa036c1b104aa 0x1e601182650706 0x2de00682bf026e)) (q (w 0xa5c14a82170645 0x1224132828b0562 0xde418c82e3070e 0x3c22040f985b6) (w 0x9b4129824f0056 0x9c2ee824b04ce 0x117415f821d0446 0x3e0fb854b00d2))) (q (q (w 0x142a015c31500f1 0xf4c197802b00da 0x3e41c783bb079e 0xbbc178800f0a12) (w 0xf403485ad03ee 0x141c23c84ab09a2 0x18c297854b0abe 0x4400682ff0026)) (q (w 0xf04008400f857e 0x6d42264013800a 0xa6c27a81950a0a 0x9540108209052e) (w 0x441e380b70a16 0xcbc1e98479000a 0x3c009838f079e 0x1a415f852f09a2)))) (q (q (q (w 0xa2403240218a96 0xf3c197803106da 0xcc428582bf09a2 0x84284821d0446) (w 0x1174009838f079e 0xafc297854b09a2 0x544284400f801e 0x3c1ad83590a0e)) (q (w 0x14440028011001a 0x7bc0fb81d6801f 0x3c1cf85b48027 0x16008800d000a) (w 0x13d2006c0ef09f5 0xa6c21f400f81ce 0x862e283648023 0x8a015c0e109dd))) (q (q (w 0x174a018c2a904ee 0x42c17d4063861e 0xc1c21582d880cb 0xf425e406984b6) (w 0x1e60f5834a80db 0xa2a05bc26b0519 0x9ac20e40f984d6 0xa7428741218722)) (q (w 0xc5c09f83748247 0xfc428783f90a0a 0xf0a096c3f50a16 0xd240f681930502) (w 0x141410783170ba6 0x142c1f8850f07f2 0x4b41f6851107ea 0xf241ec81da826f))))))) (q (q (q (q (q (q (w 0xc5c2e9836b0326 0xfe4282812d026e 0xfd428583f10a1e 0x1282096c3ed0a22) (w 0x64c1e3413788ba 0x16096800482a3 0x92410380550275 0x11341e681f3084e)) (q (w 0xd9c0988395072e 0xf8c1f2840906c6 0x73c1898507000a 0xb1c1e984790aee) (w 0x11ec2b480ef09f6 0xd9c09a81db0362 0x36416c847f0812 0xf941f1825501aa))) (q (q (w 0x141a02ac00505fe 0x143402f813184fa 0x79423c855b00aa 0xd8c19780370a12) (w 0x102407784fb058e 0x95406c82d908fe 0x35417f83e507c6 0x142c0028293077e)) (q (w 0xc428640378a22 0xf4c19883910a12 0xb5423d856907aa 0x6c407784fb058e) (w 0x46c0f081db01b2 0x141f1850f022e 0x84c14985110a16 0xa041d44037806e)))) (q (q (q (w 0xda202fc3c300ab 0x552010c25d0042 0x3560b881750132 0x13ec0aac2c7008d) (w 0x141f180d901de 0x39c2eb41578362 0x21404a84f50026 0xf8c0e5850102ea)) (q (w 0xb1c070804682bb 0xf941f183d0808f 0x22411083a082f7 0x29405185ef00f6) (w 0xf941f182050402 0x864022822c80f7 0x4c203dc07b00ee 0xa4c1f2808980ba))) (q (q (w 0xf8c1e783390632 0x15a41d48379071e 0x13ec16382d508f6 0xf8c0ee80d90b2a) (w 0xa4c288850b000a 0x140a051c3c30502 0x11c27d815d037a 0x42c09e84ef04ba)) (q (w 0x6c40ab83a903c2 0x142c00283e30146 0xa041c782930a22 0xcc1e740a38786) (w 0x165406c84fb058e 0x144400283e303ba 0xce1e1838f0526 0x974052c13d09dd))))) (q (q (q (q (w 0x78409a817b0263 0xcc401981b102ae 0xf0c1c780a30a12 0xa4c288850b000a) (w 0x5a42f6850c8067 0x4407e826504d6 0x141c04e856305f6 0x7bc0fb848508f2)) (q (w 0x23412a830305a2 0x65428084f5057e 0xcc0bc83bd0312 0x1444285800507c6) (w 0x292019c0370526 0x141f283e30042 0x140204ec0d9026a 0x140c0e5810b01aa))) (q (q (w 0x3c01040a3837a 0x14040ba84ef012a 0x140c0e5810b027a 0x141f283e3037a) (w 0x5840a3400f826a 0xb7c1bd837d04d2 0x10141d8848b0852 0x6e40d98147889a)) (q (w 0x14841e9833d076e 0x11ec23e84b70ad2 0x13ec16382d508f2 0xf8c1c8806901de) (w 0xcec19880d9000a 0xe6412d844c80d3 0xc0419e83670736 0x1024290805d0a0e)))) (q (q (q (w 0xb1c16a847f08fa 0x1a428680ef09f6 0x36404e83310a12 0xf8c0ed81dd026a) (w 0xa4c285800507ca 0x136c2ab815e80bb 0xe4427d82c707a6 0x141f1850d0146)) (q (w 0x9540ae409d8362 0x42c09e850909de 0x6f400785030662 0x11c052400f800a) (w 0x11e0d8800507c6 0x8401881ff0899 0xe6409e84ef01c2 0xf941f180470736))) (q (q (w 0x143c04e8135000a 0x102408e40318526 0x142419883d509b2 0x3c27d82c70062) (w 0xf941f18135013a 0x6c42878293000a 0xce40448508801f 0x11ec2b483d50662)) (q (w 0xe44163850d05aa 0x364077815709f6 0x1740d8800f03c2 0x142c00283e507c6) (w 0x77a007c50f0526 0x61428040318226 0x6f428180478396 0xc7410d812480bb)))))) (q (q (q (q (q (w 0xe64226811c8113 0xee41db83070736 0x11fc23e84090a42 0x27600283e507c6) (w 0x28e00283e302bd 0x2741ea835f0771 0x11ec23e85690a42 0xb1c08ec0a3014b)) (q (w 0xf8c0d8805d09f6 0x142202ec179000a 0x85409c83f300f6 0x1dc09d804507fe) (w 0xf3420280fb084e 0xf541b0812f0366 0x141c286844d013a 0xc1c1c8839b0732))) (q (q (w 0x14841dc83b70602 0x11ec23e84010ad2 0xb1c051848508fe 0x29c27a80ef09f6) (w 0x5e402e803101b2 0xdc019850f001e 0x1444285800507c6 0x1132007c293039e)) (q (w 0x51a019c39b0732 0x6ec0dc81b3060e 0xf3c1db83b3067a 0xf8c1c883d301ee) (w 0x11ec2b48479096e 0xf3a01bc47d0a42 0x141f1839100d2 0x4e4044850880bb)))) (q (q (q (w 0x4ec02283ff042a 0x96c183836680d3 0x143c01983e507c6 0xf4c1ea838f078a) (w 0x11fc23d84090ad2 0x6c40f0813507c6 0xf8c0af800503ba 0x3fc258407b800a)) (q (w 0x1ee28582bf00f6 0x9741b382ff078d 0x11fc20480f509de 0xf941f180d905aa) (w 0x22600281db026a 0xc04286805b0a0d 0x1424044850f00ba 0x97401083670662))) (q (q (w 0x76c09a80f509de 0x11e42ad850b07ca 0x11ec2b4847f0812 0x36400283e305aa) (w 0x16e288800f00f6 0x734044c0b50565 0x8c1dc826502fa 0xcc1d881ff060e)) (q (w 0xe6c28680f309ea 0x14241e2850f00ba 0x13ec1c783310676 0x6c4077815707aa) (w 0x156c2b4852100b6 0xb5423c847b08fa 0x73c285800507c6 0x1444007807b01b2))))) (q (q (q (q (w 0x17614d84f480b7 0x3c03d805b01e6 0xb1c006405b8a22 0x144403d805b001b) (w 0x2740af400f801e 0x77c09a81930a1e 0x16e0bc800507c6 0x1ee00283e30149)) (q (w 0x6c40c9811d0a1d 0x5e400283e300b6 0x17202dc50b057e 0x16e02d84b1032a) (w 0x109c20a82e100d1 0xec4283848b00ee 0xd841cc8405079a 0x14341af8301060e))) (q (q (w 0xdc0dc83b9076e 0x126c290812f0366 0x11fc23e809d09f6 0xb5403d80ef08f2) (w 0x142c00283e507c6 0x3640bc81cf0a22 0x3c02d81930a1e 0x3c02d800d0a22)) (q (w 0x64c287400d8a22 0x3cc27a800d0546 0x36288800f00b6 0x6ba007c3510b55) (w 0xb042ef4037824e 0x3e4135857a80b7 0x1de2b1858c80d3 0x1ee16a855d0561)))) (q (q (q (w 0xb22039c0730011 0x2761ef83dd0472 0x5d40b8809b00e5 0xca4119832c80e7) (w 0xb0402882b48147 0x9ac2ef405187c6 0x29e06181ac814b 0x14207bc1910155)) (q (w 0x3da07dc21d04ae 0x87422240f78316 0x3fe1f283e304ae 0xbda08ec14103f9) (w 0x33c0d5412585ca 0xe942d183a6825f 0xafc16084fe8273 0x50612a82d88277))) (q (q (w 0x37c27a414787c6 0xf8c02d40df89f6 0x3ee07d850880b7 0x13ea0abc34306dd) (w 0x48207dc4ef01f6 0x2da090c29d07c6 0x4c181407f80fe 0x8dc1a6850d049a)) (q (w 0x44c2e9812106ea 0xafc0c9850f0236 0x2341f18511001a 0x4e07b84f50536) (w 0x2ac00981bf0061 0x4fc00640138a02 0x2ac0f081dd037e 0x64c0f040138026)))))))) (q (q (q (q (q (q (w 0x48611c834a8063 0xf7a0aec38f0715 0xf0a090c3dd0242 0xa0420f415f8222) (w 0x76a0afc15f0752 0x5a60c98161837e 0x13e20bdc189078d 0x7820bec2990536)) (q (w 0x4540f0417f830a 0x14040798095015e 0x66407b829300b2 0xe0208ac05d0396) (w 0x1b613580b700da 0x5f20c5c1f70bad 0x3a0c8c293078e 0xfa4217400f87d6))) (q (q (w 0x65e1f481b6832b 0x1402010c3f50041 0x9ac02d41a18396 0x1340fc824880b7) (w 0x9e415a404d87ca 0xf8c05a80a48367 0x5fc0d040a5822a 0x6d407a8596836b)) (q (w 0x1620dbc19900b2 0x3440f041b98332 0x14340ff80228377 0x85c10f82650bb6) (w 0xad42ef80a5009a 0xb042bb855b01f6 0x13bc27d8479016a 0x36407a80ef05b2)))) (q (q (q (w 0x8e08a83e301ae 0x6840dc80d102fd 0x2d416081b2814b 0x6dc052802282ff) (w 0xee428740238372 0x6e2052c1790312 0x8e01180cf036a 0x782023c0470371)) (q (w 0x6e4011804701a6 0x11e1f181548047 0xb640a3825709e1 0x1dc14740d387c6) (w 0x1de1f181f70602 0x2220a3c3e30315 0x4a20aac2c102fe 0x14342ba81d50082))) (q (q (w 0xec420882df06fa 0xf4c284819b02b2 0xbb40cc800f0676 0x4d41f28365065e) (w 0xad2007c3e30046 0x3ea020c33f0452 0x3d425280410632 0x7741f780d901de)) (q (w 0x6c40ce813302b2 0x1060e3850502f2 0x60403ec07d0a71 0x3cc27d84f50192) (w 0x1f207dc0d901de 0x25406484f502b6 0x42c277817501c2 0x7740e184fb027a))))) (q (q (q (q (w 0xac203ec17901f6 0x2e410e819f0bb6 0x1414199833500fa 0x121420181a1038e) (w 0x3c02085110ac6 0xc1c1d784b70ad2 0xf9423f840906ca 0x15dc2ad8023026a)) (q (w 0xf8c168847b08f2 0x7542864041822a 0x22415a826b042a 0x142401684fb016a) (w 0xebc00785110082 0x156c0e3850502f2 0x11ec2b48479096e 0x11fc2048365065e))) (q (q (w 0x4d41f2811505a2 0x13ba007c3e30046 0x8c0aa813d009a 0x15dc27d81c70a0a) (w 0x45416884790ab6 0x70c1ee404187c6 0xe3c01985110082 0x1414183800f076e)) (q (w 0xcbc23e8521038e 0xb4423f840906ca 0x8c09a83e5022a 0x41406a400f87c6) (w 0x105c1e1800d073e 0x14140cc800f0a1e 0xd7417f81a1038e 0xe141ed800c801f)))) (q (q (q (w 0x175c19781ef05f2 0x25427a80e70042 0x3540ba8171010a 0xf941f181850216) (w 0x4c41ae8135022a 0x8c0cc81c70a0a 0xae409e84ef0342 0x14140118131001e)) (q (w 0x142a007c2ff038e 0x1414011800f027e 0x4c41b3400f838e 0x8c09a83e507c6) (w 0xce00781c70a0a 0x68408a83e30149 0xaa020c1c70a0a 0x12d42ab82d9027a))) (q (q (w 0xf8c28581310066 0x71c2828023022a 0x71c2828023027e 0x1484020402b89f6) (w 0x34019802d095e 0xac00781c70a0a 0x1414011813f0a16 0x4fc011400f838e)) (q (w 0x176a015c1c70a0a 0xc0c11481fb03ea 0xb042ef802100a2 0x4541f283e304ba) (w 0x3c2838023026a 0xa427a80db016a 0x5d40398085012a 0x142c09e810b09de)))))) (w 0x8c0e385050056 0x7c4fb0342 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(2,62),(5,1094478076094898330),(6,16913400001),(7,101165539254331),(8,188021991727129),(9,102816552321087),(16,34156213174246631775928337),(18,12685107293),(19,183625623330896),(21,16173752379),(22,139101174431901),(23,12215058455),(24,136902151110816),(27,1058448728715903115),(30,3514711),(31,1094504467595583692),(33,101167352135815),(35,37783211903933668177215517),(38,1504246260234854407),(40,2951812352802717671450),(41,136904701657304),(42,138554908754137),(43,108203325476542386793103430),(44,12886425663),(45,4243147488357169471514),(46,1245273),(47,9298280542513307263160),(49,132506990731457),(50,127558852591793),(51,188023401283666),(52,517964540588638234),(53,188024206712920),(54,517967839123357718),(55,1139547611097555160),(57,101167352037514),(59,36574175471422335252627478),(60,131957302051029),(61,4722780862419378454560),(63,4722884447410233540630),(73,842274297670213779),(78,1139544860371943580),(80,2941263),(81,129207784546474),(83,103366643761291),(85,12886392895),(91,188024206589974),(94,132504104698040),(99,127558852821175),(105,12987588770972836552736),(111,10470228001),(113,133602675793983),(123,12416393279),(124,188024206590022),(127,3948017597576326029326),(128,109413756493959),(131,136904768684215),(142,1040455772092547206),(144,1139544862251368636),(145,16643727385),(146,1094503917638443174),(150,129),(151,103366643826849),(155,2974031),(156,1117027414004564156),(157,16912711773),(160,1585337445162614816),(161,1139516821147566234),(163,3800425639936069468182),(166,132506990764258),(167,1094477525801844870),(168,136904768684225),(171,1139543212648366256),(174,133602609111123),(175,1135044011536875687),(176,1139516821147680944),(177,127558852821192),(178,116560246309013),(179,14564253847),(180,1139547607875936432),(189,1121523865061171383),(190,16644243545),(200,127555698098265),(202,14020088512500852293692),(203,37783396492985339442823197),(208,12214329403),(209,131951059542065),(221,106115221553303),(243,1094477526137757862),(262,127558852821209),(264,136903761952921),(274,14832836817),(277,9298280542513911234761),(285,1062978719844114637),(290,842273746773524627),(316,45634766307334),(317,133605831123122),(436,1585329197147226129),(510,12282159242),(511,128452353245149422426865676),(513,3547421),(518,38690238422652148918140988),(519,132506655146167),(525,1053945129088532618),(536,3911169165215450349574),(537,1139540462862344379),(538,1089974476467519658),(540,1139544860908806301),(542,3547457),(547,1139543212648317132),(548,4243246592293017018456),(549,138546586230899),(566,3416411),(591,3481963),(600,2031705),(603,3383667),(604,284759458296147542561427701798),(619,12953551008),(638,131951865233501),(650,16913006721),(651,16644964481),(654,16108011631),(655,3383655),(671,100617260687510),(672,12282380438),(679,12482781247),(681,1139543212648366288),(683,3514721),(685,3383643),(688,3449175),(689,3383639),(691,2892119),(692,3416445),(693,136905573728433),(696,103366643826827),(699,3383631),(702,1139547611231748312),(705,138548934615101),(706,108203325476542386792874022),(708,132505715417264),(709,132506721845357),(711,13872528070710124806169),(712,3416435),(716,129207784038539),(717,1139543212648317098),(719,106115490046128),(722,1139544860908855483),(733,1094477526070509718),(734,1094477526070542490),(740,1094498968359362743),(744,127007620407462),(745,132506990739649),(749,373840555345526790),(751,4722780862419378110490),(752,1099011914909311159),(756,101167352127638),(761,869295895434494102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1875654,get4 s1875654 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1875654 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xac007802d0019 0x6840c281c70a0a 0xbf2007c1c70a0a 0xe7c2b54023823a) (w 0xae10e83208053 0x11a016c13f0b3d 0x6c0b940338546 0xf7200dc14b03ce)) (q (w 0x1e41d340418272 0x5d2023c1210082 0x5d200bc019002e 0x5741e94019820a) (w 0x17c0bd40798566 0xf0c02a83c680bf 0xdd41a4826280ab 0x3c281407d86de))) (q (q (w 0x174a052c0050113 0x162403e40b587b2 0x4fc05e80b50792 0x4fc01880f5062e) (w 0x2e61ab8448816b 0xf7205ac1930169 0x159c16940bd837e 0x356046829b016e)) (q (w 0x54206dc10302e9 0x9ec13740e18626 0x11b403c40e7871a 0xb741c040798ad2) (w 0x31e08d80c681f7 0x6aa08ac0ab0009 0x724002411d838a 0x52c08e41298a02)))) (q (q (q (w 0xcbc19385088263 0xf5410a821d05b6 0x12dc2b482b10702 0xb5c23c847b0ab6) (w 0x1434277826b04ae 0x514078813b0b06 0x3640678131023a 0x3b409485110a2a)) (q (w 0x95427841298a0a 0x3cc094413184ae 0x20e04180ac8253 0x2b60d485710255) (w 0x36e0c7809701b5 0x1f40f485890105 0x4ce00c82e88107 0x15dc28480270a0d))) (q (q (w 0x9e09880d308f2 0x2409380a30421 0xa4c153807d004e 0x42c08882e9078e) (w 0x5d404980db0032 0x2ac07b81730296 0x1f60358506804f 0x34c23c85630a1a)) (q (w 0x42c08880830962 0x52c0138019021e 0x344078817302ea 0x3dc055809301da) (w 0x29406c8129000a 0x2a41418164804f 0x10c0ba8015015e 0x43417b4015812e))))) (q (q (q (q (w 0x5400440438236 0x5604980bf0186 0x3fc28481330b31 0x13bc0d680eb004a) (w 0x5c004804f0072 0x52c00a80d70096 0x2ac04a809302e6 0x5600280a501ee)) (q (w 0x600084130175 0x5200bc1f705e5 0xb7425c4015804e 0x54282402783ee) (w 0x3cc04a85f2802b 0x4c0524083830e 0x14049c0f30027 0x54041c083002a))) (q (q (w 0x76c06885e8802b 0x20204bc18503ba 0x79c02f408180e2 0x17e0c2810b022e) (w 0x5d40b9814b02bd 0x61402f803101a2 0x17e04980aa8063 0x9a02bc35300ad)) (q (w 0xb04276402786b6 0x28e16e806c8127 0x912054c1490011 0x1fa057c1490a7e) (w 0x9ac07d40bb8582 0x36e0c1819681a7 0x41a075c44b0a19 0x53c20d40ed862e)))) (q (q (q (w 0xa6089802881e3 0x16ea01bc0c3006d 0x163a079c14b0a7e 0xf407c40fb8722) (w 0x14c03782ea81f3 0x1e2029c3170afa 0xc3c1ba406f8586 0x3fe00a82aa80f3)) (q (w 0xf84020822500a5 0xba418785530686 0x159c05b404185d6 0x135a029c29b05b2) (w 0x29a083c1c101de 0x26c05440a7824e 0x142405185068137 0xc5c02a40a38a1a))) (q (q (w 0x28a02ac16d0296 0x59c17d82e90b36 0x28a054c293010a 0x6940938041081e) (w 0xc5c07682930152 0x2140a5814500aa 0x25a020c09b02de 0xc60188055837e)) (q (w 0x141412a80e900a5 0x21427a850d0a16 0x104018812d012a 0x57c0ba40318296) (w 0x106018814b031a 0xb601680550019 0x13ec28780eb0065 0x1428884f501be)))))) (q (q (q (q (q (w 0x6c402a814b002a 0x154020802d037a 0x5c408581ba805b 0x2940c2802d02e6) (w 0xa6c046828e805b 0x10602f805c8067 0x2c405f805b09f5 0x1b2029c00f0a06)) (q (w 0x1560a280310246 0x16ea018c03102e9 0x5c200ec01f003a 0x94052401f8062) (w 0xc61fa8140804b 0x3ea036c3530b09 0xfac206409787d2 0xae1ac802a8137))) (q (q (w 0x532020c0410009 0x92a051c447068a 0x1b2054c02b026e 0x19a036c2490142) (w 0x202018c0310ace 0x19e06581ab050e 0x15e0fb82dd00ad 0xbea03cc13f00f1)) (q (w 0x740fe40818236 0x41404081e6803b 0xa601481688103 0x3ca050c11b02e9) (w 0x52c2e480e700ea 0x13d406d850e80eb 0x65428740cb89f6 0x142c2ad830d09a2)))) (q (q (q (w 0x874161809b0562 0xf2c28484fb0b06 0x37e061811c81b7 0x1640a585bb07fa) (w 0x37e0a580de81cf 0x37c00480c101e1 0x143417280e70212 0x37e05583cb00b2)) (q (w 0x1d602c80750a19 0x31e01180c70201 0x37e05580df00e9 0x32a063c0c705f9) (w 0x58c285822b02fa 0x142406d809b041a 0x13ec161826b06f2 0x47204dc3cb0b06))) (q (q (w 0x30601b80090182 0x31c084816b0136 0x37c282805901ee 0x404011409b8796) (w 0x26e04d810505fa 0x164084816b0181 0x31e0c6850e8183 0xe0425b84c3012e)) (q (w 0x13d40608177028a 0xb6c00c817901ee 0xde404d826b05d6 0xda060c0df0796) (w 0x2541fe84f500aa 0xb6c02c80c1010a 0x37c1bc809b05d6 0x87c00040558156))))) (q (q (q (q (w 0x1ec2ef80870116 0x1d2000c26b00fe 0x3a4000850d05ca 0x14141f1800f00ba) (w 0x3a416a408789ea 0xac250805d0aae 0x16f403a811f05b6 0x13d428283e306f2)) (q (w 0x142402c80bf002a 0xf8c02e807a8117 0x13d4282826b01d2 0x1424045850d043a) (w 0x1ee00a80c5010e 0xf8c007805d0001 0x1ec02a400189ea 0xa42007c2bf0156))) (q (q (w 0x100c2b080c9013e 0x1a4159847508de 0x49c1fe405584d6 0x1d42de80f305ce) (w 0x1a602c81150a1a 0x17416a856700d5 0x3c28383e300d2 0x5427a80dd0586)) (q (w 0x5a035c4fb0a0a 0xb6c03780fd091e 0x143403a80e30b76 0x3c28383e507c6) (w 0x2c4282858309f6 0x16403580c307fa 0x15200bc1150796 0x1ac058801703ee)))) (q (q (q (w 0xb0c00a84f501ba 0x14141e584fb0b06 0x200bc00f0a0e 0x1a427a82bf01d2) (w 0x5c06280bf002a 0x6282800f00b2 0xcbc19b803f0a11 0x176c113804507fe)) (q (w 0x141c13c80510166 0x3540fb81f10a1a 0x13ec02680330022 0x15dc2b1850109ea) (w 0x95c16b847908fe 0x3bc07a813b09de 0xf8c02f801301b2 0x6000802d0796))) (q (q (w 0x3e0c1829d00ed 0x8a00bc11700c9 0xb428240338006 0x2f41928434807f) (w 0xa417581bf005a 0x38410580fe808b 0x1141428169002e 0xf2200bc02905d2)) (q (w 0x5a4089811704fe 0x1160df8107013a 0x1c095823b0591 0x135c097828502a6) (w 0x41c02283d7086a 0xa40df802d002e 0x1040298004802f 0x8427b4041805a))))))) (q (q (q (q (q (q (w 0x104286404589d6 0xa40d584d701b2 0x13f406a404d837e 0x8427740518a26) (w 0x644098804500a2 0x33406c851d0a1a 0xd1c192804905ee 0x69c00380710256)) (q (w 0x4d409e804d02a6 0x5a408981170216 0x10cc197843509ae 0xb405a8029002e) (w 0x6fc26b4007837e 0x13dc0468512802f 0x95c01781468043 0xb428380f509de))) (q (q (w 0x5f400b800501b2 0xb42804029800e 0x4342e88262805f 0x1e403181db046e) (w 0xa407a81bf027e 0xda404982d4808b 0x155c16a84fd0093 0x6fc02081aa809b)) (q (w 0x13f403f404181b2 0x2cc21840218042 0xe04048808f09e6 0x9ac05b80110bbe) (w 0xdfa008c50d02fa 0xae42d2838f04d6 0x12423c85630022 0x11c18c802905da)))) (q (q (q (w 0x3d402684bd037e 0x145c2868021005e 0x364022800702fa 0x41c0208145005a) (w 0x45c09240078a1a 0xb9402181610216 0x4ac08580328023 0x33c021814302c2)) (q (w 0x440568121070a 0x11401481bf000e 0x762003c083002e 0x4b41dc4011825a) (w 0x861bc82e8802f 0x1432014c5bb0a19 0x1784286401b8036 0xce0f3850c805f))) (q (q (w 0x1fa020c12d0b1d 0x4b405d4047825a 0x1362de850c8093 0x1432005c00b0a19) (w 0x204286405181e6 0x7600e850c80ab 0x1202cc099015d 0x292000c5110002)) (q (w 0x18e08a8001000e 0x9427d80670871 0x34402380490572 0x12f2012c001010a) (w 0x5141c081ef01f2 0x46c2a082db05f6 0x9400c81050086 0x13d4074826b00a6))))) (q (q (q (q (w 0xfc002805d0a9e 0x2200cc01500c6 0x17c02240258206 0x401680a50026) (w 0x4c003800c8027 0x4140194007814a 0x143a006c0190112 0x9641ec83c300da)) (q (w 0x13c01d84ef0656 0x29c09383e50096 0x17401840138112 0x4c06b80d9002a) (w 0x1424093859b0a16 0x141c0fb826b004e 0x51404480c30042 0x4e000800d0a82))) (q (q (w 0x125401e805d051d 0xdc28482dd05e6 0x4c042809502de 0x7dc04483e50222) (w 0x9407e800d0a0e 0x56093859a8027 0x144400a80d30a11 0x158c2c884c3012e)) (q (w 0xa74285828f08c2 0x51427a800f0306 0x5c42878085012a 0x4c00f817500e6) (w 0x7dc04485050042 0x4e00680070a0e 0x6c00480c300d1 0x260068089000e)))) (q (q (q (w 0x36232849f0055 0x22402c80130011 0x4e06e805a8013 0x224004810d0051) (w 0x3dc00984f4802b 0x4e00385050012 0x4c00480f700b9 0x2c41fe84fb002a)) (q (w 0x4e04480bf0186 0x561f2821d0151 0xcbc00883770345 0x127c277831d01ca) (w 0x11a42328061087a 0x7bc00e828f0ba2 0x44c08d811900aa 0x2c16d80850362))) (q (q (w 0xf9400c802300a2 0x47c00981790a0a 0xc00480f709ea 0x2240938509006a) (w 0x147c02b4003800e 0x21400b80510986 0x1c282800f0602 0xa7400481790112)) (q (w 0x1f416e800c8017 0x36283808900a2 0xe3c01782dd0055 0x158c24f84c30082) (w 0x34042828f08ca 0xc28382e703ee 0x13d408f8179053a 0x49c284800901ee)))))) (q (q (q (q (w 0xe00480c70112 0x3428580a30a11 0x17428380210062 0x400c80d904d6) (w 0xc1fe805101ae 0x4c00480f70112 0xc0400b4003823e 0x55c2b1850b0986)) (q (w 0x240bc800100fa 0x46c28780018a0e 0x144004818d0226 0xb7400a400d8112) (w 0x144025811f0a12 0x224001803907fa 0xa74063400f83ee 0x13d4283800f001a))) (q (q (w 0xe41fe800901ee 0x64028400d8006 0x224001803907fa 0xa740004003801a) (w 0x2840c681130a1e 0x5b407b84f5009a 0x2240098003035e 0x162c05c40018012)) (q (w 0x143c14e800b0a16 0x134050818d0226 0x13d404480130006 0x1424283800901ee) (w 0x6bc04440018002 0x5b400c80008017 0x4c001804d0016 0x2408680890012)))) (w 0x280070156 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h48 h59 h61 h79 h84 h87 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4022 u23 23) u87 87) u103 103)
  have u43 := (R (R (R Z4023 u23 23) u87 87) u107 107)
  have u45 := (R (R (R Z4024 u23 23) u87 87) u109 109)
  have good : Claims4 f s1875654 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z1802 34),Z3325,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z2157 98),Z3762,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R Z938 u17 17) u20 20) u23 23),Z2652,(R (R Z4017 u23 23) u87 87),(R (R (R Z938 u17 17) u20 20) u23 23)⟩,⟨Z1410,(R (R Z2938 u59 59) u61 61),Z1410,Z1410⟩⟩,⟨⟨Z141,(R u39 Z1868 39),Z3506,Z141⟩,⟨Z571,(R u48 Z2240 48),Z3808,Z571⟩,⟨Z1032,(R Z2726 u61 61),Z1032,Z1032⟩,⟨(R Z1470 u61 61),Z2994,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1964 39),Z3632,(R u65 Z239 65)⟩,⟨(R u79 Z656 79),(R u48 (R u45 Z2333 45) 48),Z3854,(R u79 Z656 79)⟩,⟨(R u84 Z1227 84),(R Z2779 u50 50),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1536,(R (R Z3118 u123 123) u128 128),Z1536,Z1536⟩⟩,⟨⟨Z402,(R (R Z2058 u103 103) u112 112),Z3718,Z402⟩,⟨(R u48 Z792 48),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3882,(R u48 Z792 48)⟩,⟨Z1342,Z2878,Z1342,Z1342⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1826 98),Z3335,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z520,(R u43 Z2172 43),Z3773,Z520⟩,⟨Z963,(R (R Z2670 u20 20) u50 50),(R (R Z4029 u23 23) u87 87),Z963⟩,⟨Z1427,(R (R Z2960 u123 123) u125 125),Z1427,Z1427⟩⟩,⟨⟨Z194,(R u34 Z1911 34),Z3553,Z194⟩,⟨Z612,(R (R Z2270 u107 107) u112 112),Z3823,Z612⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R Z2748 u119 119) u125 125),(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3016 u90 90) u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R u39 Z1983 39) u47 47),Z3639,(R (R Z296 u66 66) u86 86)⟩,⟨Z694,(R (R Z2377 u109 109) u112 112),Z3861,Z694⟩,⟨Z1273,Z2793,Z1273,Z1273⟩,⟨(R u63 Z1560 63),(R Z3123 u128 128),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z406,Z2074,Z3724,Z406⟩,⟨(R u48 Z796 48),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3886,(R u48 Z796 48)⟩,⟨(R Z1365 u59 59),Z2898,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R u98 Z1736 98),(R u63 Z3265 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1837 98),Z3439,(R u1 Z101 1)⟩,⟨(R u43 Z532 43),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3787,(R u43 Z532 43)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2681,(R (R Z4033 u23 23) u87 87),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u84 Z1437 84),Z2966,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1936 98),Z3606,(R u1 Z211 1)⟩,⟨Z618,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3829,Z618⟩,⟨(R u18 Z1089 18),Z2755,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1500,Z3091,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z331 79),(R u39 Z2014 39),Z3658,(R u79 Z331 79)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u48 (R Z2456 u47 47) 48),Z3873,(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u63 Z2808 63),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1620,(R Z3199 u61 61),Z1620,Z1620⟩⟩,⟨⟨(R u65 Z440 65),Z2117,Z3738,(R u65 Z440 65)⟩,⟨(R u79 Z808 79),(R Z2619 u59 59),Z3914,(R u79 Z808 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2908 u119 119),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u43 (R u39 Z1751 39) 43),(R u63 (R u48 Z3270 48) 63),(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u39 Z1855 39),Z3489,(R u65 Z126 65)⟩,⟨(R u79 Z550 79),(R u48 (R u43 Z2229 43) 48),Z3799,(R u79 Z550 79)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2700,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1447,Z2977,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1948 98),Z3616,(R u65 Z232 65)⟩,⟨(R u45 Z638 45),Z2329,Z3835,(R u45 Z638 45)⟩,⟨Z1202,Z2767,Z1202,Z1202⟩,⟨Z1519,(R Z3096 u59 59),Z1519,Z1519⟩⟩,⟨⟨Z393,(R u39 Z2021 39),Z3683,Z393⟩,⟨Z777,(R u48 (R Z2460 u47 47) 48),Z3877,Z777⟩,⟨(R u18 Z1299 18),(R u63 (R u39 Z2820 39) 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1632,Z3221,Z1632,Z1632⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2148 98),Z3758,(R u65 Z452 65)⟩,⟨Z815,(R Z2644 u123 123),Z3938,Z815⟩,⟨Z1394,Z2912,Z1394,Z1394⟩,⟨(R u43 (R u39 Z1764 39) 43),(R u63 (R u48 Z3274 48) 63),(R u43 (R u39 Z1764 39) 43),(R u43 (R u39 Z1764 39) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1811 34),Z3327,(R u65 Z24 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z2158 98),Z3763,(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z951 84),Z2653,(R (R Z4018 u23 23) u87 87),(R u84 Z951 84)⟩,⟨Z1413,Z2946,Z1413,Z1413⟩⟩,⟨⟨Z172,Z1888,Z3517,Z172⟩,⟨Z590,(R u48 Z2242 48),Z3810,Z590⟩,⟨Z1043,Z2732,Z1043,Z1043⟩,⟨(R Z1471 u61 61),Z2997,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z244,(R u39 Z1970 39),Z3633,Z244⟩,⟨(R u79 Z658 79),(R u45 Z2339 45),Z3858,(R u79 Z658 79)⟩,⟨Z1228,Z2781,Z1228,Z1228⟩,⟨Z1542,(R (R Z3119 u123 123) u128 128),Z1542,Z1542⟩⟩,⟨⟨Z403,(R (R Z2059 u103 103) u112 112),Z3719,Z403⟩,⟨(R u48 Z793 48),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3883,(R u48 Z793 48)⟩,⟨Z1347,Z2880,Z1347,Z1347⟩,⟨(R Z1658 u128 128),(R u63 Z3236 63),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1827 98),Z3339,Z88⟩,⟨(R u43 Z521 43),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3774,(R u43 Z521 43)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2673 u20 20) u50 50),(R (R Z4030 u23 23) u87 87),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u84 Z1428 84),(R (R Z2961 u123 123) u125 125),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1922 34),Z3578,(R u1 Z205 1)⟩,⟨Z614,(R (R Z2271 u107 107) u112 112),Z3826,Z614⟩,⟨(R (R (R Z1072 u81 81) u86 86) u87 87),(R (R Z2750 u119 119) u125 125),(R (R (R Z1072 u81 81) u86 86) u87 87),(R (R (R Z1072 u81 81) u86 86) u87 87)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3017 u90 90) u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R (R u39 Z1984 39) u47 47),Z3641,Z300⟩,⟨Z720,(R u48 Z2446 48),Z3863,Z720⟩,⟨Z1274,(R (R Z2802 u86 86) u114 114),Z1274,Z1274⟩,⟨(R u63 Z1566 63),Z3177,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u1 Z417 1),(R u45 (R u43 Z2076 43) 45),Z3733,(R u1 Z417 1)⟩,⟨(R u48 Z797 48),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3895,(R u48 Z797 48)⟩,⟨Z1369,Z2901,Z1369,Z1369⟩,⟨(R u98 Z1739 98),(R u63 Z3266 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1839 98),Z3445,(R u1 Z102 1)⟩,⟨Z541,Z2223,Z3789,Z541⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u84 Z2682 84),Z4046,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u84 Z1438 84),Z2969,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1937 98),Z3608,(R u65 Z225 65)⟩,⟨(R u45 Z627 45),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3830,(R u45 Z627 45)⟩,⟨(R u18 Z1094 18),Z2756,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1510,(R Z3092 u59 59),Z1510,Z1510⟩⟩,⟨⟨Z358,(R u48 (R u39 Z2016 39) 48),Z3672,Z358⟩,⟨(R u111 (R u79 Z759 79) 111),(R u48 (R Z2457 u47 47) 48),Z3874,(R u111 (R u79 Z759 79) 111)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u63 Z2811 63),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1629,(R Z3200 u61 61),Z1629,Z1629⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z2128 34),Z3739,(R u65 Z446 65)⟩,⟨(R u79 Z809 79),(R Z2620 u59 59),Z3918,(R u79 Z809 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2909 u119 119) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u39 Z1752 39),(R u63 Z3271 63),(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1862,Z3491,(R u65 Z128 65)⟩,⟨(R u79 Z555 79),(R u48 (R u43 Z2230 43) 48),Z3801,(R u79 Z555 79)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2721 u61 61),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1448,Z2978,Z1448,Z1448⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1950 98),Z3618,(R u65 Z233 65)⟩,⟨(R Z639 u15 15),(R u48 (R u45 Z2330 45) 48),Z3837,(R Z639 u15 15)⟩,⟨(R (R Z1203 u20 20) u23 23),Z2768,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z1520,Z3112,Z1520,Z1520⟩⟩,⟨⟨Z398,(R u48 Z2028 48),Z3684,Z398⟩,⟨Z788,Z2488,Z3878,Z788⟩,⟨(R u18 Z1302 18),(R u63 (R u39 Z2823 39) 63),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z460,(R u98 Z2151 98),Z3759,Z460⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z2645 u119 119) u123 123),(R (R Z3943 u23 23) u87 87),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1401,(R (R Z2933 u59 59) u61 61),Z1401,Z1401⟩,⟨(R u43 Z1766 43),Z3317,(R u43 Z1766 43),(R u43 Z1766 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1815 34),Z3328,(R u65 Z25 65)⟩,⟨Z512,(R u98 Z2160 98),Z3764,Z512⟩,⟨(R u84 Z952 84),Z2655,(R (R Z4019 u23 23) u87 87),(R u84 Z952 84)⟩,⟨(R u84 Z1425 84),Z2947,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3524,(R u84 Z184 84)⟩,⟨Z591,Z2265,Z3813,Z591⟩,⟨(R (R Z1044 u17 17) u23 23),Z2733,(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨Z1478,(R (R Z3013 u90 90) u114 114),Z1478,Z1478⟩⟩,⟨⟨Z262,(R (R u39 Z1979 39) u47 47),Z3635,Z262⟩,⟨Z671,(R u48 Z2341 48),Z3859,Z671⟩,⟨Z1235,Z2782,Z1235,Z1235⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z3120 u123 123) u128 128),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨Z404,Z2064,Z3721,Z404⟩,⟨Z794,Z2525,Z3884,Z794⟩,⟨Z1358,Z2883,Z1358,Z1358⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3245 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1828 98),Z3341,(R u1 Z99 1)⟩,⟨(R u43 Z522 43),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3784,(R u43 Z522 43)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2678,(R (R Z4031 u23 23) u87 87),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u84 Z1429 84),(R (R Z2964 u123 123) u125 125),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u1 Z206 1),Z1929,Z3579,(R u1 Z206 1)⟩,⟨Z615,(R u45 Z2281 45),Z3827,Z615⟩,⟨(R u18 Z1083 18),(R (R Z2752 u119 119) u125 125),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3071,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z307 39),Z2011,Z3652,(R u39 Z307 39)⟩,⟨Z722,(R u48 Z2448 48),Z3866,Z722⟩,⟨Z1277,(R (R Z2804 u86 86) u114 114),Z1277,Z1277⟩,⟨(R (R Z1574 u15 15) u23 23),Z3194,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩⟩,⟨⟨(R u1 Z420 1),(R u45 (R u43 Z2077 43) 45),Z3735,(R u1 Z420 1)⟩,⟨(R u79 Z804 79),Z2594,Z3896,(R u79 Z804 79)⟩,⟨Z1370,(R (R Z2906 u119 119) u128 128),Z1370,Z1370⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u48 Z3267 48) 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1852,Z3458,(R u65 Z117 65)⟩,⟨(R u79 Z544 79),(R u48 (R u43 Z2224 43) 48),Z3791,(R u79 Z544 79)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2690,Z4078,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1439,Z2971,Z1439,Z1439⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1942 98),Z3613,(R u65 Z226 65)⟩,⟨(R u45 Z628 45),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3831,(R u45 Z628 45)⟩,⟨Z1182,Z2757,Z1182,Z1182⟩,⟨Z1513,(R Z3093 u59 59),Z1513,Z1513⟩⟩,⟨⟨Z359,(R u48 (R u39 Z2019 39) 48),Z3675,Z359⟩,⟨(R u111 (R u79 Z768 79) 111),(R u48 (R Z2458 u47 47) 48),Z3875,(R u111 (R u79 Z768 79) 111)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 (R u39 Z2814 39) 63),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1630,(R Z3201 u61 61),Z1630,Z1630⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z2134 34),Z3741,(R u65 Z447 65)⟩,⟨(R u79 Z811 79),(R (R Z2641 u119 119) u123 123),(R (R Z3922 u23 23) u87 87),(R u79 Z811 79)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u43 Z1754 43),(R u63 (R u48 Z3272 48) 63),(R u43 Z1754 43),(R u43 Z1754 43)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u45 (R u39 Z1866 39) 45),Z3495,(R u65 Z129 65)⟩,⟨(R Z562 u107 107),(R u43 Z2233 43),Z3803,(R Z562 u107 107)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2722 u61 61),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1450,(R Z2990 u50 50),Z1450,Z1450⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1959 39),Z3619,(R u65 Z237 65)⟩,⟨(R u79 Z646 79),(R u48 (R u45 Z2331 45) 48),Z3840,(R u79 Z646 79)⟩,⟨(R u84 Z1225 84),(R Z2776 u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1529,Z3113,Z1529,Z1529⟩⟩,⟨⟨Z400,(R u48 Z2031 48),Z3686,Z400⟩,⟨Z789,Z2499,Z3880,Z789⟩,⟨(R u18 Z1303 18),Z2859,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z472,(R u98 Z2152 98),Z3760,Z472⟩,⟨Z917,(R (R Z2646 u119 119) u123 123),Z3957,Z917⟩,⟨Z1404,(R (R Z2934 u59 59) u61 61),Z1404,Z1404⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3318,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1824,Z3333,(R u65 Z28 65)⟩,⟨(R u43 Z516 43),(R u98 Z2163 98),Z3765,(R u43 Z516 43)⟩,⟨(R u84 Z953 84),Z2664,(R (R Z4028 u23 23) u87 87),(R u84 Z953 84)⟩,⟨Z1426,(R (R Z2959 u123 123) u125 125),Z1426,Z1426⟩⟩,⟨⟨(R Z189 u66 66),Z1905,Z3546,(R Z189 u66 66)⟩,⟨Z610,Z2269,Z3816,Z610⟩,⟨Z1069,(R (R Z2747 u119 119) u125 125),Z1069,Z1069⟩,⟨Z1490,(R (R Z3015 u90 90) u114 114),Z1490,Z1490⟩⟩,⟨⟨Z275,(R (R u39 Z1982 39) u47 47),Z3637,Z275⟩,⟨Z674,(R u48 Z2345 48),Z3860,Z674⟩,⟨(R Z1256 u17 17),Z2787,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u63 Z1557 63),(R (R Z3122 u123 123) u128 128),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z405,(R u45 (R u43 Z2065 43) 45),Z3722,Z405⟩,⟨(R u48 Z795 48),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3885,(R u48 Z795 48)⟩,⟨(R Z1364 u59 59),Z2884,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1735 98),(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1836 98),Z3432,(R u1 Z100 1)⟩,⟨(R u43 Z528 43),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3786,(R u43 Z528 43)⟩,⟨(R u84 (R u82 Z999 82) 84),(R u84 Z2680 84),(R (R Z4032 u23 23) u87 87),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1430,Z2965,Z1430,Z1430⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1932 98),Z3596,(R u1 Z207 1)⟩,⟨Z616,(R u45 Z2283 45),Z3828,Z616⟩,⟨(R u18 Z1087 18),Z2753,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3086,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R u48 (R u39 Z2013 39) 48),Z3656,(R u79 Z328 79)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u48 Z2450 48),Z3868,(R u111 (R u79 Z754 79) 111)⟩,⟨Z1280,(R (R Z2805 u86 86) u114 114),Z1280,Z1280⟩,⟨Z1606,(R Z3198 u61 61),Z1606,Z1606⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3737,(R u1 Z423 1)⟩,⟨(R u79 Z806 79),(R Z2615 u59 59),(R (R Z3900 u23 23) u87 87),(R u79 Z806 79)⟩,⟨Z1381,(R (R Z2907 u119 119) u128 128),Z1381,Z1381⟩,⟨Z1746,(R u63 Z3269 63),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 (R u39 Z1854 39) 45),Z3488,(R u65 Z125 65)⟩,⟨Z546,(R u48 (R u43 Z2228 43) 48),Z3794,Z546⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u84 Z2691 84),Z4163,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u84 Z1440 84),Z2972,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1943 98),Z3614,(R u65 Z231 65)⟩,⟨(R u45 Z637 45),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3833,(R u45 Z637 45)⟩,⟨Z1197,Z2761,Z1197,Z1197⟩,⟨Z1516,(R Z3094 u59 59),Z1516,Z1516⟩⟩,⟨⟨Z361,(R u48 (R u39 Z2020 39) 48),Z3680,Z361⟩,⟨(R (R u79 Z771 79) u95 95),(R u48 (R Z2459 u47 47) 48),Z3876,(R (R u79 Z771 79) u95 95)⟩,⟨(R u18 Z1293 18),(R u63 Z2817 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1631,Z3220,Z1631,Z1631⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2145 98),Z3756,(R u65 Z449 65)⟩,⟨Z814,(R (R Z2642 u119 119) u123 123),Z3936,Z814⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2911 u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u43 (R u39 Z1763 39) 43),(R u63 Z3273 63),(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u45 (R u39 Z1867 39) 45),Z3496,(R u65 Z130 65)⟩,⟨Z569,(R u48 Z2235 48),Z3806,Z569⟩,⟨Z1023,(R Z2724 u61 61),Z1023,Z1023⟩,⟨Z1464,Z2992,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1961 39),Z3620,(R u65 Z238 65)⟩,⟨(R u79 Z647 79),(R u48 (R u45 Z2332 45) 48),Z3847,(R u79 Z647 79)⟩,⟨(R u84 Z1226 84),(R Z2778 u50 50),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1530,Z3117,Z1530,Z1530⟩⟩,⟨⟨Z401,Z2053,Z3716,Z401⟩,⟨(R u48 Z790 48),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3881,(R u48 Z790 48)⟩,⟨Z1341,Z2872,Z1341,Z1341⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z498,(R u98 Z2154 98),Z3761,Z498⟩,⟨Z937,Z2647,Z3960,Z937⟩,⟨Z1407,(R (R Z2935 u59 59) u61 61),Z1407,Z1407⟩,⟨Z1799,Z3321,Z1799,Z1799⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
