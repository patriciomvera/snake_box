import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524279136281) (lf 991347) (lf 141838208024582)) (node (lf 6493974569610265067656) (lf 1630279) (lf 3391803) (lf 6493974569610265067656)) (node (lf 121506840682651) (lf 16443449557) (lf 102264245534736) (lf 121506840682651)) (node (lf 1941693) (lf 13282196222757367775272) (lf 1941693) (lf 1941693))) (node (node (lf 13355901063) (lf 1414163272303001642) (lf 136905641107641) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 14027399305) (lf 3359055) (lf 7748434236364146507923)) (node (lf 4362346521) (lf 16711885013) (lf 102265050841116) (lf 4362346521)) (node (lf 35737416622121) (lf 129207784521898) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11476787339) (lf 68723570860061) (lf 3187075) (lf 11476787339)) (node (lf 1253401) (lf 8707854109071898132620) (lf 3490145) (lf 1253401)) (node (lf 127005338427527) (lf 761885) (lf 131953073193006) (lf 127005338427527)) (node (lf 132504104607889) (lf 1657386792527724592) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 3154239499) (lf 35738221944865) (lf 3178789) (lf 3154239499)) (node (lf 1269787) (lf 114912656949392) (lf 3342709) (lf 1269787)) (node (lf 15772016811) (lf 15705358563) (lf 131954281152576) (lf 15772016811)) (node (lf 3825655859) (lf 134156727894194) (lf 3825655859) (lf 3825655859)))) (node (node (node (lf 9799024774) (lf 66524816023593) (lf 942135) (lf 9799024774)) (node (lf 7674638256168252850312) (lf 126457260597382) (lf 3277117) (lf 7674638256168252850312)) (node (lf 8117288054694580748428) (lf 9003002018649834406036) (lf 138548129792016) (lf 8117288054694580748428)) (node (lf 25841409253391) (lf 136905372803273) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 84122371432583) (lf 103916399648939) (lf 136904768684216) (lf 84122371432583)) (node (lf 85772108734610) (lf 1663051) (lf 3162451) (lf 85772108734610)) (node (lf 106113677893777) (lf 16711884953) (lf 138548935098396) (lf 106113677893777)) (node (lf 35737416572945) (lf 1639378441399517260) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13624500363) (lf 12953559227) (lf 3293443) (lf 13624500363)) (node (lf 88520954929289) (lf 183623811121166) (lf 3342697) (lf 88520954929289)) (node (lf 126455515504774) (lf 139103053652125) (lf 128655075131446) (lf 126455515504774)) (node (lf 102816619585683) (lf 132506990739632) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 79174434898054) (lf 1441187618644951072) (lf 3162407) (lf 79174434898054)) (node (lf 3959644179) (lf 1522279351851835410) (lf 3375485) (lf 3959644179)) (node (lf 102816082649227) (lf 6913024071) (lf 128658296356966) (lf 102816082649227)) (node (lf 101717107957927) (lf 2007157) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 9597689991) (lf 136901614297241) (lf 8121131097) (lf 9597689991)) (node (lf 5570256915) (lf 7047159881) (lf 3473729) (lf 5570256915)) (node (lf 8117414157133615890572) (lf 1728711) (lf 102264782405656) (lf 8117414157133615890572)) (node (lf 1360112928808026126) (lf 136355549880520) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 1138699) (lf 103366643826842) (lf 1711436585126035516) (lf 1138699)) (node (lf 100615582834835) (lf 14027432139) (lf 3391835) (lf 100615582834835)) (node (lf 105563922071696) (lf 190221686292554) (lf 1572928) (lf 105563922071696)) (node (lf 11879702673) (lf 16980484331) (lf 11879702673) (lf 11879702673))) (node (node (lf 10537246859) (lf 16980091067) (lf 3514795) (lf 10537246859)) (node (lf 101715094446217) (lf 663625) (lf 3506539) (lf 101715094446217)) (node (lf 7046832169) (lf 138553297830044) (lf 105565599039546) (lf 7046832169)) (node (lf 102266796662930) (lf 1990771) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 82209907429036952849072136) (lf 106115489988768) (lf 3359023) (lf 82209907429036952849072136)) (node (lf 102814874558603) (lf 5973385299) (lf 3506557) (lf 102814874558603)) (node (lf 1450155) (lf 127008828350631) (lf 138553901154406) (lf 1450155)) (node (lf 101167352135830) (lf 139104933028083) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 10134610055) (lf 136351858475160) (lf 8120901689) (lf 10134610055)) (node (lf 12013723795) (lf 15638012103) (lf 3178821) (lf 12013723795)) (node (lf 35736342732817) (lf 1777753) (lf 136349643374616) (lf 35736342732817)) (node (lf 96768768688270) (lf 1630361895557480490) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 10403029131) (lf 35738222026805) (lf 139104597409980) (lf 10403029131)) (node (lf 12282175639) (lf 14832771277) (lf 3318163) (lf 12282175639)) (node (lf 1368103) (lf 190221015138330) (lf 1982578) (lf 1368103)) (node (lf 132503030849681) (lf 16175177933) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13758603405) (lf 139101174472861) (lf 3490065) (lf 13758603405)) (node (lf 7969822190145161576596) (lf 7583965201) (lf 3408241) (lf 7969822190145161576596)) (node (lf 1342104577880973322) (lf 193519952724000) (lf 136351925076026) (lf 1342104577880973322)) (node (lf 4094107701) (lf 134706483716275) (lf 4094107701) (lf 4094107701))) (node (node (lf 114909770817679) (lf 1679561) (lf 3162419) (lf 114909770817679)) (node (lf 102264984453258) (lf 14564368595) (lf 85771570872336) (lf 102264984453258)) (node (lf 1548465) (lf 127008761233574) (lf 138554572243056) (lf 1548465)) (node (lf 35737953558581) (lf 138555110105330) (lf 35737953558581) (lf 35737953558581))))) (node (node (node (node (lf 1138823) (lf 35737953542169) (lf 991335) (lf 1138823)) (node (lf 7674566190327676371080) (lf 1468229558448218118) (lf 3473723) (lf 7674566190327676371080)) (node (lf 121508719730843) (lf 16443482325) (lf 105562780467216) (lf 121508719730843)) (node (lf 1941645) (lf 136905372803303) (lf 1941645) (lf 1941645))) (node (node (lf 13356032135) (lf 1414163272303001626) (lf 136905574121688) (lf 13356032135)) (node (lf 10182981059645284720658) (lf 15638143177) (lf 3408207) (lf 10182981059645284720658)) (node (lf 4362346513) (lf 14564368537) (lf 128653330300956) (lf 4362346513)) (node (lf 35737416622097) (lf 1941613) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624270987) (lf 68723839311925) (lf 3195139) (lf 13624270987)) (node (lf 48932092846101) (lf 5436432399) (lf 3514795) (lf 48932092846101)) (node (lf 127005875298439) (lf 8389369885) (lf 102266795671606) (lf 127005875298439)) (node (lf 1080969475564880016) (lf 1657386792259289136) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 3154239495) (lf 1441187618913452080) (lf 3195173) (lf 3154239495)) (node (lf 1946378259) (lf 131955422757008) (lf 3252619) (lf 1946378259)) (node (lf 12550758539) (lf 16242229475) (lf 133053792796736) (lf 12550758539)) (node (lf 3825655847) (lf 134156727763122) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 4764803079) (lf 66524816023577) (lf 843831) (lf 4764803079)) (node (lf 7674638256168252833928) (lf 1646665) (lf 3350935) (lf 7674638256168252833928)) (node (lf 8117414157133615939732) (lf 1777875) (lf 85772107743256) (lf 8117414157133615939732)) (node (lf 1360113478899417126) (lf 136355549880550) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 110511187435657) (lf 103916399648923) (lf 2072701) (lf 110511187435657)) (node (lf 116558434312338) (lf 876619) (lf 3277139) (lf 116558434312338)) (node (lf 106113677861009) (lf 136903762026649) (lf 1425454) (lf 106113677861009)) (node (lf 62126769446953) (lf 139104396091627) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 7453250302387237781643) (lf 106115557187741) (lf 3326211) (lf 7453250302387237781643)) (node (lf 101715631349911) (lf 183623408467982) (lf 3359083) (lf 101715631349911)) (node (lf 126456052375686) (lf 138553297895628) (lf 131953610063926) (lf 126456052375686)) (node (lf 133603213631667) (lf 132506990543024) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 95667176464522) (lf 106115288670369) (lf 3309863) (lf 95667176464522)) (node (lf 3959644171) (lf 16309199059) (lf 3391869) (lf 3959644171)) (node (lf 129205167055019) (lf 128108608643271) (lf 131956831289446) (lf 129205167055019)) (node (lf 101717107957911) (lf 68727597867123) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 10134560903) (lf 136902151184537) (lf 8121131065) (lf 10134560903)) (node (lf 10403094675) (lf 5973286921) (lf 3506497) (lf 10403094675)) (node (lf 1318945) (lf 1728663) (lf 105563317338136) (lf 1318945)) (node (lf 97318524510351) (lf 1630362445917470794) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 1812062219) (lf 103366643761306) (lf 139104664527069) (lf 1812062219)) (node (lf 10268893331) (lf 14832738507) (lf 3473755) (lf 10268893331)) (node (lf 105563922038928) (lf 1558296054108602394) (lf 1884262) (lf 105563922038928)) (node (lf 16174686383) (lf 15906726093) (lf 16174686383) (lf 16174686383))) (node (node (lf 13758472331) (lf 139100906021021) (lf 3547567) (lf 13758472331)) (node (lf 101715631349897) (lf 925777) (lf 3342701) (lf 101715631349897)) (node (lf 3825541129) (lf 193520221225040) (lf 126456320278586) (lf 3825541129)) (node (lf 133053122240658) (lf 7852679251) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 88520417992845) (lf 106115221553312) (lf 3408175) (lf 88520417992845)) (node (lf 85772310036618) (lf 7852433491) (lf 3539325) (lf 85772310036618)) (node (lf 1548459) (lf 127558852821190) (lf 131957099724906) (lf 1548459)) (node (lf 101167352037526) (lf 136905641320661) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208351879) (lf 136352328261784) (lf 66528306077785) (lf 11208351879)) (node (lf 12013756563) (lf 13490512009) (lf 3162439) (lf 12013756563)) (node (lf 2214830097) (lf 5973286937) (lf 138548666662936) (lf 2214830097)) (node (lf 96768768655502) (lf 129758144512202) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476770955) (lf 35738222026781) (lf 139104597278908) (lf 11476770955)) (node (lf 12282159251) (lf 15906513101) (lf 3375457) (lf 12282159251)) (node (lf 10847144912192706764806) (lf 1810525) (lf 2031736) (lf 10847144912192706764806)) (node (lf 12953460881) (lf 16980484301) (lf 12953460881) (lf 12953460881))) (node (node (lf 1171471) (lf 16980091037) (lf 3277077) (lf 1171471)) (node (lf 7969822186296669536392) (lf 132505178579089) (lf 3457393) (lf 7969822186296669536392)) (node (lf 1342130966965346314) (lf 1859683) (lf 138550948364346) (lf 1342130966965346314)) (node (lf 3825639445) (lf 134706483585203) (lf 3825639445) (lf 3825639445))) (node (node (lf 114909770817677) (lf 1745097) (lf 3309875) (lf 114909770817677)) (node (lf 1286173) (lf 14832804051) (lf 1179664) (lf 1286173)) (node (lf 1450125) (lf 1908841) (lf 138555109113976) (lf 1450125)) (node (lf 35737953558569) (lf 136355885498580) (lf 35737953558569) (lf 35737953558569))))) (node (node (node (node (lf 1204359) (lf 66524816023605) (lf 991287) (lf 1204359)) (node (lf 7674638247921714299016) (lf 15503794375) (lf 3506491) (lf 7674638247921714299016)) (node (lf 121508719763613) (lf 14832803989) (lf 131951059927056) (lf 121508719763613)) (node (lf 1062952877965000844) (lf 132506789404873) (lf 1062952877965000844) (lf 1062952877965000844))) (node (node (lf 7305658333200028598407) (lf 1414163272302936090) (lf 136905574121656) (lf 7305658333200028598407)) (node (lf 86321931657363) (lf 15638012041) (lf 3490127) (lf 86321931657363)) (node (lf 88521223381137) (lf 16711885001) (lf 131951865233436) (lf 88521223381137)) (node (lf 62126769446959) (lf 68727060930667) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11476885643) (lf 68723839311901) (lf 3227907) (lf 11476885643)) (node (lf 84122774184073) (lf 183623811153990) (lf 3539297) (lf 84122774184073)) (node (lf 100067236438150) (lf 8389369885) (lf 105565330604086) (lf 100067236438150)) (node (lf 1466419) (lf 132506789224625) (lf 1466419) (lf 1466419))) (node (node (lf 96216999387275) (lf 1441187618913452064) (lf 3260709) (lf 96216999387275)) (node (lf 1946378251) (lf 131955422724240) (lf 3187075) (lf 1946378251)) (node (lf 15772115115) (lf 16242262243) (lf 136352327729216) (lf 15772115115)) (node (lf 3691405351) (lf 1099011914909499570) (lf 3691405351) (lf 3691405351)))) (node (node (node (lf 2617368583) (lf 106115288719513) (lf 2039929) (lf 2617368583)) (node (lf 5570207763) (lf 7047028807) (lf 3375425) (lf 5570207763)) (node (lf 8117414157133615939724) (lf 1777863) (lf 1245208) (lf 8117414157133615939724)) (node (lf 1360113478899417102) (lf 131957033582792) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 109960827576454) (lf 102816351084699) (lf 1711436585663037532) (lf 109960827576454)) (node (lf 116558702747794) (lf 13691871370) (lf 3178841) (lf 116558702747794)) (node (lf 88521156264080) (lf 136903761928345) (lf 1490998) (lf 88521156264080)) (node (lf 62126769446929) (lf 132507057873101) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 139101174472891) (lf 3350935) (lf 86321394720907)) (node (lf 119307817394327) (lf 1712209) (lf 3391851) (lf 119307817394327)) (node (lf 3825541159) (lf 121510263619740) (lf 136351656640566) (lf 3825541159)) (node (lf 133602945163411) (lf 132506722107568) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 95667176464518) (lf 106115490054320) (lf 3162411) (lf 95667176464518)) (node (lf 10404224881745549475850) (lf 16309182611) (lf 3416479) (lf 10404224881745549475850)) (node (lf 129204361715851) (lf 128108608643239) (lf 133056342933606) (lf 129204361715851)) (node (lf 100617327796375) (lf 68727597867061) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 11208302727) (lf 105565532897432) (lf 8121032793) (lf 11208302727)) (node (lf 12013707411) (lf 14027399367) (lf 3522881) (lf 12013707411)) (node (lf 35736342732825) (lf 1630359) (lf 128653061865496) (lf 35736342732825)) (node (lf 96218744414351) (lf 1630362445917470762) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 2885804043) (lf 102816283967642) (lf 139104664395965) (lf 2885804043)) (node (lf 100615582834823) (lf 15906480331) (lf 3490139) (lf 100615582834823)) (node (lf 434217) (lf 190221686292506) (lf 1917034) (lf 434217)) (node (lf 106114751783057) (lf 139104396091597) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10537279629) (lf 12953559197) (lf 3383707) (lf 10537279629)) (node (lf 119309428072601) (lf 663569) (lf 3285391) (lf 119309428072601)) (node (lf 1400875) (lf 193520221224992) (lf 128655343566906) (lf 1400875)) (node (lf 133053390676114) (lf 7718199347) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 88520417992841) (lf 630857) (lf 3506479) (lf 88520417992841)) (node (lf 102265051635858) (lf 7852466261) (lf 3383707) (lf 102265051635858)) (node (lf 1400973) (lf 127558852821158) (lf 136355146301546) (lf 1400973)) (node (lf 100617260679318) (lf 139104664576213) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355835527) (lf 1531963) (lf 136905641238745) (lf 13355835527)) (node (lf 14161240211) (lf 14564335817) (lf 3211591) (lf 14161240211)) (node (lf 4362346525) (lf 8120901657) (lf 1277980) (lf 4362346525)) (node (lf 96218677297294) (lf 129758144512170) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624254603) (lf 68723839311931) (lf 139104060407996) (lf 13624254603)) (node (lf 12282159239) (lf 15906611405) (lf 3408225) (lf 12282159239)) (node (lf 100617059360903) (lf 761933) (lf 2064508) (lf 100617059360903)) (node (lf 16174817457) (lf 1657386792527921232) (lf 16174817457) (lf 16174817457))) (node (node (lf 1140973575) (lf 1135012671898730652) (lf 3244315) (lf 1140973575)) (node (lf 7969822190145161576584) (lf 132505178546321) (lf 3482023) (lf 7969822190145161576584)) (node (lf 12550791339) (lf 194621209362531) (lf 126456722931776) (lf 12550791339)) (node (lf 7852204085) (lf 133605898215603) (lf 7852204085) (lf 7852204085))) (node (node (lf 97317584773257) (lf 1745101) (lf 3522871) (lf 97317584773257)) (node (lf 85837127663781805736280084) (lf 16443416787) (lf 95667175669776) (lf 85837127663781805736280084)) (node (lf 1941681) (lf 66528037642343) (lf 1941681) (lf 1941681)) (node (lf 35737953558553) (lf 138554908754132) (lf 35737953558553) (lf 35737953558553))))) (node (node (node (node (lf 1204363) (lf 35737953443865) (lf 942183) (lf 1204363)) (node (lf 7674638256168252850316) (lf 15503777927) (lf 3522875) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 16443416725) (lf 136349106503696) (lf 6936696433977169445004)) (node (lf 1433647) (lf 136904835915977) (lf 1433647) (lf 1433647))) (node (node (lf 9740205152083657170950) (lf 1414162721943142426) (lf 136905573990584) (lf 9740205152083657170950)) (node (lf 117108525703317) (lf 8560262142083443769480) (lf 3539279) (lf 117108525703317)) (node (lf 106113677893785) (lf 14564270233) (lf 136349911810076) (lf 106113677893785)) (node (lf 62125695688721) (lf 68726792478797) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624369291) (lf 11658900734477227950108) (lf 3260675) (lf 13624369291)) (node (lf 101715094462613) (lf 183623811153934) (lf 3342691) (lf 101715094462613)) (node (lf 126456052433063) (lf 139103053717661) (lf 126456051843126) (lf 126456052433063)) (node (lf 11289920813158069854226) (lf 132506990739664) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 96216999387271) (lf 1441187618913386528) (lf 3326245) (lf 96216999387271)) (node (lf 3959660571) (lf 1728595) (lf 3219847) (lf 3959660571)) (node (lf 15771984011) (lf 1892455) (lf 138551351017536) (lf 15771984011)) (node (lf 11437233557518980268054) (lf 133605831098546) (lf 11437233557518980268054) (lf 11437233557518980268054)))) (node (node (node (lf 4764852231) (lf 136902151184567) (lf 8121131113) (lf 4764852231)) (node (lf 3422773267) (lf 5973352521) (lf 3408193) (lf 3422773267)) (node (lf 8117414155484147122316) (lf 1777815) (lf 100065759117336) (lf 8117414155484147122316)) (node (lf 1360113478899384334) (lf 136355080093896) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 109961364447366) (lf 103366643826858) (lf 1711436585662906428) (lf 109961364447366)) (node (lf 30238247673863) (lf 15705137290) (lf 3359067) (lf 30238247673863)) (node (lf 105563922071704) (lf 1117012018828214424) (lf 1523770) (lf 105563922071704)) (node (lf 12953460911) (lf 16175177963) (lf 12953460911) (lf 12953460911))) (node (node (lf 9731940491) (lf 12685107357) (lf 3482023) (lf 9731940491)) (node (lf 101715631349909) (lf 663629) (lf 3457387) (lf 101715631349909)) (node (lf 3825606697) (lf 138553297895580) (lf 138550679928886) (lf 3825606697)) (node (lf 133603213598867) (lf 1085497268139327664) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 95667109314694) (lf 106115490054304) (lf 3326251) (lf 95667109314694)) (node (lf 102814874558611) (lf 133055135768722) (lf 3473789) (lf 102814874558611)) (node (lf 129205167022219) (lf 128108608413863) (lf 136354877866086) (lf 129205167022219)) (node (lf 101167352135846) (lf 13724918087124272185396) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355786375) (lf 136352328261814) (lf 8121032761) (lf 13355786375)) (node (lf 10403111059) (lf 14564270279) (lf 3547567) (lf 10403111059)) (node (lf 2214830105) (lf 118761350283414) (lf 131951596797976) (lf 2214830105)) (node (lf 96768768688294) (lf 1630362445917274154) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 2885902347) (lf 1548349) (lf 139104597410012) (lf 2885902347)) (node (lf 10268893319) (lf 13758980237) (lf 3539291) (lf 10268893319)) (node (lf 19596214312) (lf 190221686226970) (lf 1966192) (lf 19596214312)) (node (lf 132504104607919) (lf 16980517101) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 13758505101) (lf 16980123837) (lf 3211529) (lf 13758505101)) (node (lf 7969714099905612644488) (lf 7583965201) (lf 3375473) (lf 7969714099905612644488)) (node (lf 58827831894059) (lf 193520221159456) (lf 131953878499386) (lf 58827831894059)) (node (lf 3825639475) (lf 134706483716307) (lf 3825639475) (lf 3825639475))) (node (node (lf 114908697059465) (lf 178126521466952) (lf 3522863) (lf 114908697059465)) (node (lf 102265051635850) (lf 5973385237) (lf 83572547584016) (lf 102265051635850)) (node (lf 1941675) (lf 127558852591782) (lf 136355548954736) (lf 1941675)) (node (lf 1515577) (lf 139104933028053) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208417415) (lf 33539064422427) (lf 136905641238713) (lf 11208417415)) (node (lf 14161436819) (lf 15638077641) (lf 3342663) (lf 14161436819)) (node (lf 2214797329) (lf 12691900403601361141784) (lf 100066027552796) (lf 2214797329)) (node (lf 1450033) (lf 129758144315562) (lf 1450033) (lf 1450033))) (node (node (lf 10403045515) (lf 68723570860085) (lf 3162371) (lf 10403045515)) (node (lf 819738705199775878) (lf 14832738445) (lf 3473761) (lf 819738705199775878)) (node (lf 127005875364007) (lf 1024093) (lf 105564793733166) (lf 127005875364007)) (node (lf 16174686353) (lf 1657386792527921200) (lf 16174686353) (lf 16174686353))) (node (node (lf 3154255887) (lf 1581121) (lf 3522845) (lf 3154255887)) (node (lf 7969822190145161560200) (lf 131955422757064) (lf 3506545) (lf 7969822190145161560200)) (node (lf 11745452171) (lf 133606435250403) (lf 128655746220096) (lf 11745452171)) (node (lf 1499191) (lf 134156727894226) (lf 1499191) (lf 1499191))) (node (node (lf 114909770817673) (lf 14228750536) (lf 3359035) (lf 114909770817673)) (node (lf 88521223397525) (lf 14832836821) (lf 100065222246416) (lf 88521223397525)) (node (lf 1548429) (lf 66528037642281) (lf 1548429) (lf 1548429)) (node (lf 66524816023607) (lf 138555110105300) (lf 66524816023607) (lf 66524816023607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f60d381ad0a7d 0x15f427e81a50a05 0x15f616982c489fb 0x12322bfc29d04fd) (w 0xc7428b458189ea 0x114c24a45838aee 0x16161af8372892b 0x11c2193c32704fd)) (q (w 0x13d423f458789ea 0x11c62c0847088ff 0x15fa2c0c1f703e1 0x13d426b45898562) (w 0x1636160827e8b17 0x11622c7c09b07cd 0x5ac0ce44598986 0x164e2c384d68b23))) (q (q (w 0x151a2cac1a504d1 0x15ba2a3c403080a 0x151e2a3854d0816 0x14ac29781570319) (w 0x165e0e780088adf 0x71c23084e508f1 0x8f41314479826e 0x8c14281488b33)) (q (w 0x167614a82888b37 0xe7a2cfc1b30791 0xebc2d0c1990086 0x10e22d1c1610366) (w 0xf1a2d2c17302ee 0x4fc1ba45a78756 0x15742d5c3830b53 0x15942b0853f0a8a)))) (q (q (q (w 0x16b619484288abb 0x12f22d7c3f107c5 0xd5c2d8c4eb09da 0x16d626184c08b67) (w 0x16e61ab85b78926 0x130c25245bb84ce 0x123a2dec475094b 0x12ba2dfc4eb09da)) (q (w 0x170625d84af89ea 0x1202228c4510909 0x114425a45c389da 0x171625784e888a3) (w 0x4dc22d84d508c9 0x5e413940a38146 0x14d22e3c26f08b7 0x5f413845c982ae))) (q (q (w 0xc9a2e5c257087a 0x4fc0cb43278646 0x173e2db82668b9b 0x3d607b800701e9) (w 0x66207bc45308ed 0x6bc138447782be 0x7d22e9c2570ba3 0x13b427545d5827e)) (q (w 0x176619484268baf 0x14c22edc21307e2 0x101429d45bb8b76 0x113423345dd8a5a) (w 0xfc0ce444d826e 0x26c0f4800908cf 0x177e0ae8233045e 0x8ba2f0c3f1084d))))) (q (q (q (q (w 0x178e124826d02e2 0x17961188045045d 0x158a2f3c16b073d 0x15922b1c5650802) (w 0xf822f4c545080a 0xd7c1ce45eb87e2 0x17be27a84a08bdb 0x13b425845f18976)) (q (w 0x17ce0de82708963 0x6722fac13f06ed 0x8ec29445f7827e 0x119c11945f9847a) (w 0x96c087446782d2 0xa7c1c745fb8692 0x7c22fec3cb0792 0xf32058c0b10392))) (q (q (w 0x136a2ffc29d0546 0xe7c1b24601889e 0x6041cf4603808e 0x13d4265460582e6) (w 0x9040ab822489eb 0x18260d182688c0f 0x132a305c593077d 0x16fc132460d8b16)) (q (w 0x13d4274460f885e 0x184e30683968c23 0x423084e5087d 0x11c41334615826e) (w 0x10fc0004471831a 0x132c1cb443f8882 0x132e2eb84d88883 0x11ca220c4550881)))) (q (q (q (w 0x146222ac48109da 0xe620ffc1fd03fe 0x121a240c42f0c22 0xe8c218445388a6) (w 0x136623f84e8890f 0x146602280470741 0xf241e5829f05c1 0x10402183a08c23)) (q (w 0x12862c584a08c2f 0x113c248458b8786 0x1866181834c889f 0x133a227c44f09b5) (w 0x5e40cc44db89ba 0x55c1cb461b82e6 0x133627684cc8c3b 0xf1a30fc4530441))) (q (q (w 0x164c0c64621870a 0x188e181843c8b27 0x126624c84e50951 0x6942a081a30a09) (w 0xe9421844a9830e 0x80610085648a83 0x63a2b2c3a50781 0xbfc13f460b8c16)) (q (w 0xe3e1c783c68c4b 0x108a313c2fb04fd 0xe34211462987fa 0x18b621a83fe8c57) (w 0x7d2317c21904dd 0x72c11a46318396 0x18d612482328c67 0xd5231bc301086d)))))) (q (q (q (q (q (w 0x9f41a845cf8b9e 0xb641ac434f869e 0x137e26184de86a3 0xf9a31cc30307bd) (w 0x60421b463b8396 0x18fe12282648c7b 0xb4c16385f106a5 0x190e1d283928c83)) (q (w 0xa6e00b829b005d 0x9ba322c3830799 0x5f41e34647824e 0x13742594649879a) (w 0xaac1cc8331099e 0x13760af8008899f 0x17fc1e483b904fd 0x21c008802e8c97))) (q (q (w 0xcfc19b464d8116 0xcd42e083548c9f 0x130626f84c08ca3 0xf821dfc1ab077d) (w 0xdfc1df44df8396 0x194e1d883fe877f 0xd5232ac2d30779 0x5dc1d04657863a)) (q (w 0x196e14483168cb3 0x10c232ec24b0c8d 0x484132865f8b7e 0x5bc2cb4661847a) (w 0x131424a863e8cc7 0x11f624b847c8ccb 0xd4a333c2410445 0x10c2334c3bd0982)))) (q (q (q (w 0x10a2275c4ed09d6 0xf02276c37b0632 0x7c0a4466b85a6 0x10ea336c1ef03e2) (w 0x132c216463d8c7a 0x1054208866f877a 0x19ce1c883728ce3 0x10da33ac3830845)) (q (w 0xaa41cf467787e2 0xffc1ef467982aa 0x19f616d83ca8cf7 0xd5a33fc2b30c09) (w 0x9da340c2c70be2 0x130c25a42778932 0x12d605383088933 0xab2261c66506a9))) (q (q (w 0x19961ce839b0092 0x8c00481cd0289 0xe0c1e3468386ea 0x1a1e14082c88d0b) (w 0x7ba344c1fd04d1 0x109a345c1f1003e 0x254056468d841e 0x18b6181862c8d1f)) (q (w 0x22fdc0590bf5 0x112c00044498892 0x110e22180008897 0x2222c4450001) (w 0x118409b4001888e 0x11862318136888f 0x117a09bc465026d 0x139424d445f892e))))) (q (q (q (q (w 0x1196272846888c7 0x110a234c4e508d9 0x139c230444389ce 0x1116271844488c3) (w 0x4da000c4d50001 0x12e4224413789aa 0x11b6245846e8893 0x180a225c48b0895)) (q (w 0x50c0e8446f808a 0x125e25884a28917 0x74224dc0e70ccd 0xaf41e544a383d6) (w 0x8c402280f28973 0x8d40b9823089ab 0xe5a272c09d09c7 0xed41c7421f843e))) (q (q (w 0x180e17d863889cf 0x18e61f082fd07cd 0x39c21885c5066d 0x19d2333c2410686) (w 0x954138469187e6 0x197e32f82668d27 0xf8a34ac3ff07c5 0x7c234bc1c505ce)) (q (w 0xe0c32446998436 0x16060e285808d37 0xf341d1819f0cbd 0x2232fc383078e) (w 0xebc1e5469d850e 0x1a8600d80088d3f 0x126a351c3a50779 0xfdc31e46a588a6)))) (q (q (q (w 0x7dc1f484268d4f 0x1aae10686468d53 0xf2a356c25b0879 0x9dc17446af82f2) (w 0x1ac6007828284ef 0x127a359c5b506a5 0x9fa225c00f0896 0x10f435ac3470692)) (q (w 0x1ae60bc843c8d6f 0x12d61fa82eb0969 0x99231bc2ff0c6d 0x175c21646bb8242) (w 0x1afe18886728d7b 0x1b06142838506e5 0xf22361c28506e5 0xb12362c3cb053e))) (q (q (w 0xf32358c2c70d62 0x6fc1e546c78382 0x1b2e1af839a8d93 0xc04366c2eb07bd) (w 0x1b361fa86cc8d9f 0x1322368c1c104e5 0x16c41aa44c9889a 0x16dc1aa45b1885e)) (q (w 0x1a3c06d46d384ca 0x1b5e32c86ca8dab 0x1b661bc829906e9 0x199236dc24d0465) (w 0x1b761af86cb0566 0x169e14e82a30b4d 0x5bc36fc0f10465 0x139604f84e48dc3))))))) (q (q (q (q (q (q (w 0x1b8e12481650465 0xd5a372c1cb03dd 0x19641cd46e7868a 0x7dc1f484248cb3) (w 0x12542eb8265085e 0xb341ab84c5097a 0x9b232fc3830cbe 0x7041e546e9841e)) (q (w 0xdcc01181448dd7 0xe2413f402386ea 0xc94190827e8ddb 0x1b0e1c386c28ddf) (w 0x1bc6196832b04fd 0x15fa379c21304e5 0xf222bfc2ff0572 0x181421e46f582f2))) (q (q (w 0x84c21446f78762 0x1bee11e82648df3 0x10f237ec23d04cd 0x74a37fc3b104a2) (w 0x8bc380c2330136 0x9ec14f86288e07 0x1c161bd83728c53 0xc5a383c1c903e9)) (q (w 0x109c0f982fd06de 0x1c2610880b90852 0x10f2385c3b10d59 0x170419b470d8776) (w 0x1c4616683ca8e1f 0x1c4e0e58165045d 0x19a616983a50cd1 0xd8438ac30b07bd)))) (q (q (q (w 0x1c6611e865e8e2f 0x8c238dc5b509a1 0xb4c351471d8396 0x1c7e02a80808d47) (w 0x19dc21c82530699 0xedc21c472187e2 0x1c96124826c8e47 0x522393c1cb0cd9)) (q (w 0xec421c47298706 0x1cb61d786c88e57 0x1cbe21482110045 0xf02353c6a704fd) (w 0x9ec1a647318982 0x6ae0d5844c8e67 0x9ba0ebc1d708f1 0xacc3124735841e))) (q (q (w 0xbac1f983de8c4b 0x1ce60a486308e6f 0xeac2d3863704fd 0x189e15986268b4f) (w 0xef61de84c106b1 0x18de1b982a30ce5 0x8c239dc4c10785 0x1144112473d8b2e)) (q (w 0x1cfe0e281ee88a3 0x1d0621b857f0845 0x10e23a1c01f017d 0xc041fe474582fa) (w 0xb6439883508e8f 0x1cc639d835886a3 0x19ca3a4c0e70669 0x234051467386be))))) (q (q (q (q (w 0x53c06182f703b6 0x99413380fd066a 0x12ec24a845f095e 0x130a051c23b098a) (w 0x82c2a640c3868a 0xcfc2dc86fc85ef 0x15361af83a08987 0x1d2e18e820b0da5)) (q (w 0x90c13281dd085d 0xd5c2e0833283bb 0x8e410182648667 0x1c161ad87048407) (w 0x66a3a6c0670335 0x6623a7c36d078a 0x5c40ce47518366 0x170419847538336))) (q (q (w 0xad4156475586aa 0xb1a3abc3a1073a 0x1d6e1aa87598be2 0x8c2349c1bb0d25) (w 0x24c088475d839e 0xa94326475f821a 0x5f421e47618116 0x106c216476382f2)) (q (w 0x8cc04d822e8837 0x1d9e15e838e8ecb 0x1da6084817f0215 0x15023b5c11b0a39) (w 0x1366120860709b2 0x181e1cc860d0785 0x164e2b281570b25 0x223b6c2b105c1)))) (q (q (q (w 0x7441f3476f8132 0x163e176858e8ee3 0xf223b9c13f03e5 0x5141bc477582ee) (w 0x115622a82208eef 0xd323bcc28504fd 0x1dee21d8439057a 0x1a223bec1a70a01)) (q (w 0x11540c84689834a 0x6c00e83788eff 0x1e0e0d186fc8f03 0x62c11081390e7d) (w 0x52239fc0f708a6 0xfc426f478586de 0xe7415a83a08f0f 0x1e2e02f84fa8f13))) (q (q (w 0x15aa3c6c2d70785 0xef22b5c54b0816 0x1d641ac43bd85a6 0xebc1ce475985a6) (w 0x1e4639b827e8f1f 0x1e4e296840b0a65 0x60411980470559 0x5943c483a1073a)) (q (w 0xf7c04f81d10f2b 0x102c2a7479787c2 0xb4c16347998ae2 0x1e7608e851c8f37) (w 0x1e7e1ce81810465 0x125e19b8497058d 0x1a823d0c2ab0c81 0x1a860cc8197007e)))))) (q (q (q (q (q (w 0x5743d1c2330eca 0x10e418183fa8f4b 0x1ea60d986a08f4f 0x1eae1f0863907fd) (w 0x1a023d6c1e9042d 0x1bfa340c2d50556 0x1bfe12883b10f4e 0xe721fdc62307f5)) (q (w 0x1e9e0b086238762 0x14a21fcc3fb07f1 0x142a1fdc33f0682 0x1632285c527063a) (w 0x17bc163452985ca 0x1134263835c8f5f 0x1ece15582c48f63 0x7d23dac2ab058d))) (q (q (w 0xfc421c47b7827a 0xe9e1d3842c8f73 0x14d2243c5d7090d 0x5040cd47bb874a) (w 0x7c0cd47bd8f02 0x1ab428e47bf8032 0x1f0619f83410a7a 0xd323e1c7bf0edd)) (q (w 0x1f1618186b50572 0x6043e3c17d0f49 0x109c151838c8f93 0xe3421447cb884a) (w 0x1f2c1fe830104f6 0xb8c13c82e48603 0xb9613e82e085c7 0x1f360bb817d032d)))) (q (q (q (w 0x14ea3e7c2d306ad 0x101c20185390f72 0x1f4e1ec83628fa3 0x1b123eac3b7078d) (w 0x48c29883b7037a 0x76423184468faf 0x99c0a9800b0506 0x123403882c904d2)) (q (w 0x11d42c38459094a 0x1f54166878b031e 0x13ec09c828b070a 0x2c013415386ce) (w 0x1c41ac82c90526 0xe241e7400b85aa 0x100c3e8853b02f2 0x9e1db86210a66))) (q (q (w 0x14ec29c83f10e81 0x14c2038c403080e 0x6cc0de852b02a6 0xddc36287d7033e) (w 0xb7427d80710a66 0xedc013829f052a 0x10e43e2843c804f 0x7841ea847880e3)) (q (w 0x88c0a781db011a 0x114c328826501fa 0x1314051849508be 0xd0407383570b76) (w 0xf22046c531023a 0x23428e40a38706 0x94412d82570a5e 0xedc1668071046e))))) (q (q (q (q (w 0x3f61db86ae811b 0x1e2c3404153811a 0x14c41cf81190a6a 0x6f40b884fb0a56) (w 0xacc1e581bf0366 0xc0c35a827f0a3a 0x54c21c843d0676 0x9e01383b7011a)) (q (w 0x14b2046c4070a71 0x54e29c81198812 0x9fa0edc2ab066d 0xe0c299428385ba) (w 0x4ec09a81c68527 0x23c224846b08f6 0x6341108225001a 0x12342c3847f0316))) (q (q (w 0x89209ac15704c6 0x161c23f818d0066 0x55c1318135091a 0x604087851c826b) (w 0x14f41d186670306 0x1a740e685dc838f 0xbb400442638092 0x98c1f383d5850e)) (q (w 0x8a024c35f0092 0x71c29787c90396 0x180c1ce878f0722 0xd7c3c4827f0c72) (w 0xbac36683df060e 0xa1413f82ad008e 0xd7c15480490f12 0x71e0bb86ca8093)))) (q (q (q (w 0x1261af80490dad 0x62c3c5819f0109 0x73400441918322 0x147435284a684c7) (w 0x26c04a810f0afa 0x11260e282810012 0x1401081f303a1 0x1a0c1b7841f0892)) (q (w 0x5cc0b281610a5e 0xad415b86850a6e 0x71c15482b10566 0x1241f9827f0f12) (w 0xf54142835f07ce 0xf541ef40218a7a 0x17b2010c35f0042 0x71e1f883b10b4a))) (q (q (w 0xad61af831107bd 0xe1c36c81e90851 0xad41f9827f052e 0x71c01081670f12) (w 0x8a15ac35f0092 0x1e2413f83870f92 0xfcc0e88663073a 0x84003800306be)) (q (w 0x1e5c15a8049038e 0x1de2011c35f056a 0xd7c01186390f12 0x1240e3802102ce) (w 0x8e24580088043 0x3dc25b4049813e 0x1e0400a83310322 0xac417680090f82)))))))) (q (q (q (q (q (q (q (w 0xffc1c3827f0c4e 0xb9c02483e10c72 0xaa40b381550272 0x14ac0ba81770d96) (w 0xde4215816502c2 0x126010858506be 0x8c00281cd0eed 0xcec21e402386f2)) (q (w 0x71e17683e68323 0x5940b381610046 0x177215ac02106be 0xfc415a80090286) (w 0xf841f380490a7a 0x59c0b081650046 0x126010835f06f2 0x74215ac35f0c46))) (q (q (w 0x182a1eac13f0f92 0x21427d878b034e 0x16141bd80230c2e 0xe8c01083790272) (w 0x14ac1af8049073a 0x11260e585dc8047 0xffc1f083d50046 0xe4413d829f054a)) (q (w 0x14dc010858506f2 0xe7415a818302fa 0x1e42011c35f0092 0x842c28023070e) (w 0x1e3c1af80490f12 0x1e3a011c35f0092 0x19ca15ac35f0092 0x9fa1eac27b07e6)))) (q (q (q (w 0xec41ea867b070e 0x842c2809f07be 0xd7c0248789073a 0x194a011c2b50046) (w 0xf8431c827f070e 0x1241ce87890046 0x861af80210b0a 0x8e1a285b3085d)) (q (w 0x752024c29f0721 0x7c415ac3db013e 0x117e152808487ab 0x6bc231c25704d9) (w 0x11ee020819688d7 0x7cc0f7809903a9 0x11ac011853c8917 0x1b9a011c3e9046e))) (q (q (w 0x49c27d851d05b2 0x168216cc1130256 0x11ec0cd458582da 0xb1c33c853488f7) (w 0x1e2c16a856f031a 0xa4a2d0c52b09f6 0xa4e29685dd0816 0x16ee29980210a71)) (q (w 0x1dba305c4030802 0x1886118823302d2 0x188e109824b04dd 0x1946298812309f5) (w 0x1d42311c1270c45 0x2f43db465382c2 0x12d619184b48cc7 0x1b2339c3210e11))))) (q (q (q (q (w 0x12d2035c06b0006 0x4843a5406d868e 0x19e6122860e896b 0x1422340c5b506a9) (w 0xb5427c468385aa 0x1a760bb819689f3 0x522352c2b10559 0x1372357c1d5000a)) (q (w 0xe941ca44dd839a 0x1b2e02286a0872b 0x1b5e1ba86d90721 0xe0236cc0bb0011) (w 0xe0c21243818992 0x1b9e09e80088993 0x3ca384c2ab0731 0x5840cb4741812e))) (q (q (w 0x1dbe152802e8e97 0x7c23bcc0970461 0x72c3d547898172 0x1e4615587ae8f1f) (w 0x8ba3cbc3b70879 0x6bc39247af82ee 0x4de09b84888f6f 0x1d94119804701e5)) (q (w 0x150426585648913 0x1f0612782328997 0x8ba3e2c0bd03e5 0x2ec0f847c98396) (w 0x1b9400f81f08fa3 0xfe421c46e58396 0x5943e486fe8fab 0xa1c1bb46ff8492)))) (q (q (q (w 0xa7421447d786c2 0x72c1fe47d9853e 0x8d401f861a8fb7 0x5e423d47dd845e) (w 0x1f860e487d08fbf 0x25e11a809703e1 0x13ea3f1c17d0739 0x135c2b241a7834e)) (q (w 0x1f9e20185328fcb 0x14d23f4c2ab0a69 0x1d1c21447eb8042 0x85421347ed884a) (w 0x1fc627283e28fdf 0x1d6a3f9c15d0ec9 0x9b23adc05f0556 0x1d6a3fac257037a))) (q (q (w 0x155429085010682 0x1fde126822e8eb7 0xf223fcc24d0871 0x10e420f87fb837a) (w 0x1fd61db82570fea 0xb1a3fec0e70a39 0x1d6a2dec18d0b7a 0x1484280811b05aa)) (q (w 0x14060bc81968237 0x223adc1a504cd 0x200605987ff816e 0x1de15080770059) (w 0x12a625484fd0ac1 0x65a27ec1b504e1 0xf8a401c22f03d2 0x6ec13848058396)))))) (q (q (q (q (q (w 0x11462288336900f 0x4d2404c13f0f99 0x10142018239040a 0x5f404342398802) (w 0x82c35d480b8306 0x63c01a815a8d77 0x11540c540358316 0x50c05a81f282b7)) (q (w 0xfac1f687b0816b 0x634006813a87d7 0x106c1a9400d8316 0x106e0b487dc8277) (w 0x3622384650019 0x66222ac1ab093d 0x1064340446582da 0x10bc30784f1093f))) (q (q (w 0x104c20886d28f63 0xa3c13b46d38f62 0x1a4413f428f85e2 0x191416d82dd0de2) (w 0x10f436286b48f63 0xe8c0c847dd876e 0x18042da83c106ae 0x52a0c8c4910926)) (q (w 0xfc421d480d8036 0x9940f08222901f 0x1f3c262849508a6 0xdfe1bf86149023) (w 0x11fc0c581e50441 0x78c0ad41e58b0e 0x794246859903c2 0xaf413f415b847a)))) (q (q (q (w 0x10ba0f1c3cb0bfe 0x1a0426841e5867e 0x185604f81d08b33 0xf2a0f1c2ff03c5) (w 0x5f41cf48138372 0xee4376481582e2 0xa0a376c3cb079a 0x205e376828385b6)) (q (w 0x894110808f03ad 0x7bc23d87c2811f 0xf320ebc13f0ee6 0x10a216ec38505ba) (w 0xcb61088387065a 0x18721e6c4cd0731 0x17c0c644cd8556 0x36a30ec5670346))) (q (q (w 0x5a436f47c3802a 0x20660bb82328dbf 0xb34042481b8302 0x7ec0d48268903b) (w 0x4de09b82468353 0x109c06d83f30d1d 0x91e1d9839e83f7 0x28a1d9c3450a39)) (q (w 0x205a40fc18102f2 0x5941234821837e 0xb5416985049047 0x1c940b886348a0b) (w 0x41408082308c6b 0x5740d88198904b 0x117e3ec845e904f 0x143a3ecc0650331))))) (q (q (q (q (w 0x144a17bc1ff05ee 0x74a0ffc1ff0402 0x94c0778101101e 0x143e0bb843c8403) (w 0x10f2289c2510bc9 0xe2435a827f076a 0x20a6213842907ee 0x1c023d7c2510f5d)) (q (w 0x94440c470182ee 0x68c02f84709033 0x1e5e128879688e3 0x69416981910b29) (w 0x19ae0d2866a8323 0x16d41e184ed06b1 0x99c24884930c02 0x1f52276c1a505a6))) (q (q (w 0x1f5611881cb1032 0xcce19f82ab0665 0x15a240cc54f0a92 0x206420585710666) (w 0x5941c686ed059a 0xf5c117837902e2 0xb9c17e83fd07b6 0xb400a8017062e)) (q (w 0x109c2d680db054a 0x3bc07f87ff0652 0x44c098824f01e2 0x205c1c6401781c2) (w 0x7ec1f9802b00fa 0x494117876503a6 0x117c14440ff884e 0x14272806f062e)))) (q (q (q (w 0x1140b8817501e6 0x16b4194812501fe 0x19ac26087ce80df 0xf0c0d2853081ff) (w 0xb4c3e784bf0c02 0x1bc1c181fb8a6e 0x14ac2d6837b0226 0x36c04980ac80df)) (q (w 0x2b217ec27b0056 0x7ea049c093060e 0x60406d807f0796 0x14ac089806f02f2) (w 0x109c04985ad06f6 0x1f3a037c1250652 0x14dc199c2d30e76 0xe3422f84c1833e))) (q (q (w 0xfcc3bb882106f6 0x117e21381d307b2 0x14d425782ab0c9d 0xb341ab84bb0a7a) (w 0x117c2f28179010a 0xc54079804f007e 0x1bc05b80b30192 0xca409280e10226)) (q (w 0xf641d0406f8b5a 0x8bc3b2848903a6 0xe341b583168193 0x36c03f807d0796) (w 0x274059812505fa 0x604023839d01e6 0x24c0b280c90c0a 0x16b4213806f024a))))))) (q (q (q (q (q (q (w 0x5c09283fb0652 0xf0c19f8578802f 0x161c2da84d706ae 0x1414254818d08ea) (w 0xcfc284406f8a56 0x24c19f861c8127 0x17bc07b84bb06ae 0x1a1c18b409d894e)) (q (w 0xff41ed809d1002 0xf2c16682e104fa 0x5543c5806f0712 0x109c1bd83290a56) (w 0x58c0bb83290b5a 0x93c119823102e2 0x1be09880170226 0x1a3a04ec1a50665))) (q (q (w 0xc5422f40c9860e 0x1e406d80b70166 0x6fc1e5807f00f6 0xdec295811303f6) (w 0xca421380c90b5a 0x206c09283fb024a 0x5e00b806f09c6 0x13ec16a85b90c11)) (q (w 0x14f2037c52b0a62 0x44c037807f867e 0xd5a037c01703ee 0x12bc2da864f0586) (w 0x147431f848d0926 0x15e20e9c5310a7a 0x3ca161c525048a 0x1d94042c085007e)))) (q (q (q (w 0xb0c1e581770306 0xd5c11b819f059a 0x12ec132859504d2 0x5942a642fd891a) (w 0x102c29a85390a66 0x183c15482ab07a6 0x14743278335048a 0xbf4257853d0a5a)) (q (w 0xd5a17ec53101c2 0xbd42da831f05a2 0x10fc3078493095a 0x38c12280c30c7e) (w 0x1840e9853d0a3a 0x67c38841d380c6 0x165413483570586 0xb4624684bb04ca))) (q (q (w 0xbd63e785b70b29 0x27c00481630095 0xaa41408317004a 0x1ec03c82c70592) (w 0x28c1e58147059a 0xbd429b881b037e 0x10340e982d10bde 0x14ac17e84e31036)) (q (w 0x4941fd85310226 0x35406580d300de 0x5e060801703ee 0x14d416981a50995) (w 0x14e432f80210a6e 0x91420584090a66 0x1be29e852d0a3a 0x1ee2bd84050a9d))))) (q (q (q (q (w 0x914369409f867e 0x14f429d851d01a7 0x5e00b85dc828f 0x63c0ec814d026d) (w 0x125407b860904ce 0xb540d18357098a 0x7e409b41d389fe 0x125430481a904ce)) (q (w 0xb540d18357098a 0x10ac10e81d309f6 0x6a6298852b0f16 0x74e129850f0465) (w 0x10f40e982010f5d 0x3ec12981a90676 0x6a600b81130262 0x99c1048205026d))) (q (q (w 0x177209bc4950c12 0x1c043d741a98352 0xdec04e833b087a 0x6440fb85ad0bc2) (w 0xb6c1a6409d8652 0x6fc1fb81d38796 0x7e63cb8723076e 0x7e429b809d0a61)) (q (w 0x276092811304a2 0xedc3cb830303a5 0x101429341d38e46 0x74e0df81d283f3) (w 0x5c0d4809d0bb9 0x1f0c0a440178a56 0x7cc1948673014e 0xd5a04ec2110172)))) (q (q (q (w 0x2743ed41a98676 0x1e241948131084e 0xe32100c0170422 0xc5c2cd836f1052) (w 0x7cc04e825305de 0x2e42d681310396 0x2c410087890652 0xc5a100c0170422)) (q (w 0x524339836f05de 0x7cc06480db0052 0x2e42d681cb084e 0x80409287890652) (w 0x2c600b82110162 0x182c25d87910a69 0x13ec03f82d506ae 0x806295878b0a76))) (q (q (w 0x3c4102c0ef0011 0x4de0d1813685a3 0xaac16dc60b0a69 0xb5409b84a7058e) (w 0x3ec3c5821d09f6 0x80429d852b0856 0x14c409880b10226 0x51e1fd8146826f)) (q (w 0x9440c881d30a6d 0x74e0e5878903ee 0x14ec0e984010a71 0x2c42958113028e) (w 0x14c409b8125002e 0x2c60138536802f 0x1ca42144137834a 0x7c40f7868b019a)))))) (q (q (q (q (q (w 0x7dc0f940cd8422 0x51e0c782690272 0x36a0e9c40b0aa5 0x80606487290052) (w 0x14da0fcc1f90a3d 0x96c0fb86750322 0x102429c85e107e2 0x1e120c8c40b0a66)) (q (w 0xad40ea8317000a 0x16b421387890bc2 0x14b405c821103e6 0x130c29e83290322) (w 0x14bc29581a305aa 0x16d422b800a8323 0x11d42308459094a 0x99c0a381d90412))) (q (q (w 0xb6a005c1a30c12 0x2c24685870ade 0x14ec202852d0172 0x4c43c581a30322) (w 0x14ac08980c109f6 0x2044058400b802e 0x8ec3fe852d00de 0x14da058c51d0682)) (q (w 0x109c3c481f30402 0x2e410884ed0b5a 0x147411d83290162 0x88c24f84848163) (w 0x3060fb8789038a 0x11fc112860b0b91 0x17740608265091a 0x8ec1a080b10a76)))) (q (q (q (w 0x2c092851d0ffa 0x5c29581130a5e 0xe0c214400b8a62 0x2c60b18232802f) (w 0x306001800501e5 0x51e13285950585 0x41a0c8c1630f81 0x806127823302ea)) (q (w 0x826362876d0795 0xb0e001800501f1 0xa9433681ed01b9 0x109c1fb827f065a) (w 0xbbe10886f10852 0xbf612d83490e19 0xa220c8c0f10321 0xc7e15683170006))) (q (q (w 0xc5a196c2510e25 0x37415a80150f0a 0x16b43c4842703e6 0x96c3dc40dd8422) (w 0xca406e43d38762 0x96c3ee40dd8172 0x10ae1d886dc87fb 0x1e2221fc7db084d)) (q (w 0x84404e84270fb6 0x54394409d8652 0xbbe17e82ee88af 0x244222845d01d9) (w 0x3b615585228123 0x14dc1d282d30cdd 0xdec14983e9088b 0x116619485ad084e))))) (q (q (q (q (w 0xdec14986a30a6d 0x108c1eb872e88bb 0x24143831708ba 0x47428e80ef01e2) (w 0x12cc24a860104d2 0xaac070864f096e 0x102429c840b0a66 0x19aa077c3290a5a)) (q (w 0x28c29b83a50c26 0x8cc40d815502e2 0x180422e837688bf 0x2dc18a84b3028a) (w 0x117c07080ef0c9e 0x14cc155845903ee 0x14f42ee852d0816 0x1e7205bc52f00fe))) (q (q (w 0x14dc1c380ff0d6a 0x1c8c21183a30676 0xca41f887b9101e 0x10242ee85330a72) (w 0x14b429a80b70816 0x102c20485ba816f 0x2de29680b701df 0x109c06c80c90f11)) (q (w 0x2e41948211013a 0xd6c1e68472813b 0x1eac1e6c1390316 0x1f240e5863102aa) (w 0x27429d84010a72 0x117e15580b90a5e 0x1e240f982ef0191 0xca4108842701b2)))) (q (q (q (w 0x12c419b42ef8172 0x10f40c5833b08e6 0x8c43d7813901c2 0x1f240e5863102aa) (w 0xbbc29d84010a72 0x14bc29a82ab08be 0x182c29d445f8172 0x118224fc09d08c3)) (q (w 0x2dc22f849f05de 0x2de005852b0a5e 0x8ba177c3ad0cf9 0xeb61e481770e02) (w 0xeb42998691102d 0x1774149840b0652 0x69429b852d033e 0xf221d6c1a309f6))) (q (q (w 0x18c40bb87ab06da 0x14e429987c90396 0x14ec01384010806 0xeb405c8027013a) (w 0x67c0d2852f0a6e 0x2de005852b016e 0x4741a0825100dd 0x14bc2ee824f0a3a)) (q (w 0x1472037c0b70a56 0x14ec369811d049e 0x8dc04e853d00fe 0xeb63f3853a813b) (w 0x2dc00582510139 0x1ada037c52f00de 0x154041880b0056 0x2de3e987ca813b))))))))) (q (q (q (q (q (q (q (q (w 0x117e1ef861507c1 0xd6c1bd82d30c0d 0x19d422f84230a6e 0x13ea230c3f1026e) (w 0x6940d185370f62 0x118429e815b033e 0x14cc29c81570556 0x102c20483290a6a)) (q (w 0x87429685dd01de 0xf0c074837e82b7 0x161c2e184d7044e 0x71409c818b08e6) (w 0x55c05c878903e6 0x2041eb8744844f 0xa540158373062e 0x154193827f0092))) (q (q (w 0x147403682fd013a 0x7dc09a82370476 0x1843c58063044e 0x14dc16985bd00b6) (w 0x77c09b8239004e 0x55c20185330172 0x14e430585350556 0x1260ad853b0802)) (q (w 0x13a41cc83eb085d 0x186241847f09b6 0x1eac1f6835b0901 0x18411081c508f2) (w 0x8f40ab81df0342 0x1cfc279842e80c3 0x18409a81f70826 0x1fc11e845101d2)))) (q (q (q (w 0x55c15580490a7a 0x100420185350a72 0x77c06e853b0c16 0x14ac037821d02b6) (w 0x10b2005c5310016 0x76c29a40498b8a 0x18e12b826e80c3 0x1b605982ed062d)) (q (w 0x1772037c2570015 0x2760a9800b0bb6 0x36206ec1a70a6d 0x14d209ac3130616) (w 0x5e437941378f6a 0x1774005821304de 0x14d422c853c82a7 0x49c2ee821307f6))) (q (q (w 0x27604e800b02a6 0x18a0a9c24904dd 0x1b543c44063841a 0x834231415b8172) (w 0x2c0de809d0016 0x13140ab861e8343 0x10f208dc3590236 0x5f42da81a78352)) (q (w 0x7cc09c818f08ea 0x14143c581130172 0x14ac031812b0342 0x834037826d033e) (w 0x1b42031c00b013a 0x115c06d406f8256 0x1a3c05c832903e6 0xf2436282e104fa))))) (q (q (q (q (w 0x9b406681810796 0x8340378273024e 0x56a066c00b013a 0xb408d827d0632) (w 0x1b1405a82cd05c2 0x7140c085fd0796 0x44c29a80cd0f12 0x9cc1368237024e)) (q (w 0x2c04e820d00de 0x1dac27d40b58a56 0x2c0de80b4819b 0x83409585c6816b) (w 0x14da08dc00b013a 0x686297853d0b26 0x155a0d4c1570efd 0x71409c81a90efa))) (q (q (w 0x1e2c05c81f103e6 0x156c3f28556844f 0x4e40c781a90b0e 0x2e40f881f3038a) (w 0x6a63c58505044e 0x8dc136819f0341 0x14143c585350352 0x14ac03180b50236)) (q (w 0x2d6005809d041a 0x6f408dc20d0e49 0x6a605a800b013a 0x54e106812b02a5) (w 0x11d42da83fb06ad 0x2e40f98139031e 0x1e2c066811b033e 0x6a403181530a0a)))) (q (q (q (w 0x83429580b50cba 0x1812031c00b013a 0xf2a04ec3af0412 0x3bc29640b5890e) (w 0x156208dc06301df 0x18620a9c543080a 0x20520d4c4390566 0x92413681650912)) (q (w 0x5e404e42098cba 0x18c08d820d00de 0x17c416c406f8016 0x141429e8537058e) (w 0xaa4095878b0256 0x5e4139860504ae 0x46c295820d00de 0x14ba037c00b00c6))) (q (q (w 0x14f41ab84f90936 0x11cc23a85c30b6a 0x2761fd878b031e 0x5f440a81a90879) (w 0x7cc0e28139013a 0x18c29580b90f12 0x9bc09581130c8e 0x834037826d033e)) (q (w 0x18c104800b0236 0x2e005811b041a 0x1582031c249100d 0x1432037c5170242) (w 0x10142bb409d8242 0x6ec096411b8a96 0x826136826f0353 0x45e28681170a39)))))) (q (q (q (q (q (w 0x182113c00b0411 0x95c3ea86ff01c2 0x39c30580608473 0x12ec25782390a5e) (w 0x14ec18e834106aa 0x89a11cc50d041e 0x2c28e823904ae 0x61c0058117030e)) (q (w 0xa5609488068473 0xa541db81bd0c21 0x156216cc25905fa 0x40421e42fd863a) (w 0x9b4137817d0c6a 0x14140d3437f84b2 0x69e12c82d902fa 0xb54283831d09ed))) (q (q (w 0xfe21f6c35506ae 0xaac29984390fd6 0xd443ac84030746 0x1e2c27d80dd0a6e) (w 0x14ec14a82d9063a 0x143411c8259041e 0x168216cc1870016 0x131425d80f70bde)) (q (w 0x4a41bf817d034e 0x964136819f04de 0x69e0c3823905b2 0x47c13881bb09f5) (w 0x14340d382d98226 0x61c005823904b2 0x1e2c09b41a78a62 0x17bc29d82950c16)))) (q (q (q (w 0xa5427d41378976 0x24a09bc13705aa 0xd641aa82d5052a 0x15ea11cc1370127) (w 0xfb21a8c51b063a 0xd4419f8295026e 0x83c0c3800b0472 0x8e616d853a826f)) (q (w 0x12ec25787fd03b6 0xfec1aa82db8a5e 0x199c155823886ff 0xbf428842398a16) (w 0xb34375858285fb 0xfb41ab87cf0746 0x2c17e82db0472 0x61c0058351030e))) (q (q (w 0x83c09b837f07f6 0x8e616c850c826f 0x4de0c3800b026e 0xd641aa833f0d05) (w 0x61c0be85a085b3 0x17bc26280f7033e 0x1fc1ab42db8976 0xb6c17ec1bd0a0a)) (q (w 0x9b413781130252 0xecc3e742db826e 0x6a21bfc53d0a6e 0x4dc137826d05b6) (w 0x82209bc1870016 0xcfc1a842098252 0x82417e42db87da 0x9b413781870016))))) (q (q (q (q (w 0xb6616d82d88413 0x24e1aa809307f5 0x3043b2876f0109 0xf2c40d81770306) (w 0x160c0dd82cd0d8e 0xa541fd87cf06ae 0x61c00582d90126 0x216104820f026e)) (q (w 0x61c1378129044d 0x4e43e280088127 0x18d40c781c901e2 0x24c3c5812d0bc6) (w 0x9bc07b81870016 0x1c22049c26d033e 0x1e3c29a815506b6 0x100429c860b0f92))) (q (q (w 0x83c25d84f50a76 0x4dc04284c50126 0x2160c3800b0472 0xd5c16683cb06fd) (w 0x181429a409387f6 0x89419b81570552 0x114c257852f0ffa 0xfec04984c50976)) (q (w 0x8dc12a81790302 0x24e0428249010a 0x2c0498255022d 0x160a042c085030e) (w 0x24e1aa835705a6 0x47e27d811f0a19 0x2160d380850a61 0x41c08683050155)))) (q (q (q (w 0x63e1248712826f 0x43a0d3c0190c61 0x82612a826d02f6 0x43a112c2b90695) (w 0x1a4a113c25500a2 0x100c2ac42398252 0x100c2b6426f8aa6 0x97c04242958802)) (q (w 0xb6e12b872a85b3 0x122a17ec7fd0445 0x14ca1a8c66d0d5e 0xa84017437f811a) (w 0x17ca017c081010e 0x4403b42a184aa 0xece0c384a880ef 0x1fc21f6c0990ef1))) (q (q (w 0xa743144413839e 0x30e08e80c2853b 0xb9208ec2d5058d 0x39c26c42e584f6) (w 0x11660b8827088af 0x1b5a230c24d0f92 0x9542e84463827e 0x11e61b087aa88e7)) (q (w 0x12bc11186970e91 0x6bc136448188fe 0xb5c0d0448384aa 0x1e2c29a80dd09f6) (w 0x14741a1845681bb 0x68629b852f0a6a 0x19ea06ec0dd0a6d 0x17040ed43438c06))))))) (q (q (q (q (q (q (w 0x115e07383410f9e 0x1192243c1cd0fa1 0x274298446580ca 0x154409085108917) (w 0x129619f85b0893f 0x129e0b182510465 0x131420b84950b29 0x12a60d283590e62)) (q (w 0x10641e1844f0b29 0xf0a20ac1a5082a 0xf8a20bc269082e 0x494083441985d6) (w 0x12c63ce8530895b 0x4c406b44b7840a 0x1396273827e89b3 0x139e19f823d0da5))) (q (q (w 0x48e091812109ed 0x12de25880f1096d 0x88a276c6030695 0x124c24282650b02) (w 0x13de0ae819c89e7 0x11da27cc2450a41 0x7340e34477835e 0x56e108815a838f)) (q (w 0x110214cc2990511 0x854214444182aa 0x7fe0ff854489ff 0x16f20e9c1d30a85) (w 0xf2a283c2ab02ae 0x10142ba45098d3a 0x143e17282248a17 0xd2a285c50b0a91)))) (q (q (q (w 0x102c2b4451185ca 0x12bc0ed45178a92 0xaac3fe84508a37 0x150435984f08a3f) (w 0x14c411e853705a6 0x87c0ed45218a6a 0x87e27a84af0556 0x13ea28fc1570a3d)) (q (w 0x14c40ab823d08e2 0x9ec1a544718a6a 0x1944238452384f2 0x1496149864888e3) (w 0x6cc28445278a1e 0x6cc1e54545827e 0xd84301834b057a 0x11c4295850f0a8a))) (q (q (w 0x1a442ee44718a4e 0x149e29282b90696 0x180c1a582b90a49 0x139c29d452586c2) (w 0x222a2c69b09cf 0x1a44273454b803a 0x15162a282b90696 0xd2c15c82bd0d91)) (q (w 0x11c42a283610c06 0x19c13145458a62 0x4fc0cd847b03ea 0x2c0dc85270172) (w 0x149e2a284710916 0xaf41e581b90015 0xd84301834b0572 0x151423885270916))))) (q (q (q (q (w 0xd7c15e84ec88e3 0x2d425e44ed8dba 0xb542618357033e 0xcec287823d09f6) (w 0x240338652816b 0xbec18183e3039a 0x6e417784650696 0x109c0fb86fa85df)) (q (w 0xd2c2628303092a 0x1a7c16682b906ae 0x2d419d84e7037e 0xbbc07740b588e2) (w 0x1944238848b0016 0x12e205ac531016a 0x4a428842ef8572 0x4fc13882ef0a12))) (q (q (w 0x14ac0db834f04aa 0x11c61d685dd05b2 0x8921a1c35b0685 0xbba112c69b0d22) (w 0xd84301834b037a 0x11c605a8471044a 0x12e61a582b90ecd 0xd2c34f823905c9)) (q (w 0x2d41a781bd05de 0x26432d40b588e2 0x1bcc3b04471800a 0xae40e08129079e) (w 0x14f20e0c2bf057a 0x11c40e840b5816a 0xbec18183e30d1a 0xe941698670879f)))) (q (q (q (w 0xd4c29a85370a76 0x19a2238c4f10b6a 0x11c4216840f0822 0x14ec29b83a505a6) (w 0x103e05a833b0a6a 0x103c208c4ed0759 0x5441488380881f 0x135c2b283530d46)) (q (w 0xe9410f82d30976 0x8f411f85610abe 0x1a8c140870482a3 0x13d430087b30726) (w 0xb4c27484ef0bde 0x8fe1558541074a 0x13b40a885350a6e 0x103405a833b06ce))) (q (q (w 0x2642514151881e 0xe9402481da8523 0xe4c1b485328093 0x13a42f784f50f66) (w 0x14dc2a083a505a6 0x1e221b4c5350556 0x1f3c24583938422 0x19641ec80ef0a6e)) (q (w 0xd2c27882b30b6a 0xda41f48303085e 0xcec05a840f02a2 0x148c0a8840f0c56) (w 0x8f42984151816a 0xafc3b0415182a2 0xdac1ef43698572 0x183422e440d8846)))))) (q (q (q (q (q (w 0x14dc29a83a5099a 0x1932251c42308e3 0x37423881bb0df2 0x1fa419840dd843a) (w 0x133625d84af08e3 0x141418b835705ce 0x66c08f80690f7e 0xdb40d7823908f6)) (q (w 0x84c22f852b06d6 0x1a3421384230946 0x1eec29b44a3843a 0x12f42eb842d09cf) (w 0x44c094850506ae 0x11cc06e852a89df 0x37627782550e6a 0xc0c1a582b9057e))) (q (q (w 0x148c27684a307d2 0x54405a833b069e 0x1a3422f44a3881e 0x102c16c852c89e3) (w 0xfa406e450f8a66 0x120c33640dd8c56 0xe6c1ec80ef041e 0xaf415f82b301ba)) (q (w 0x18ac1e7827f0572 0xcec251834f0a46 0x103c0a880b5043a 0x78404740b58a7a) (w 0x5541cf408f8442 0x114c37d814f011e 0xd542e784c5092a 0xc6415982bd047a)))) (q (q (q (w 0x87c27540dd8676 0xe941a984bb097a 0x54628b856b05a6 0xcec29081b303c5) (w 0xcbc005857f0632 0x78605a82ff0a46 0x782093c12708e5 0xcbc00581270822)) (q (w 0x2d417f8523069e 0x88620e83de83c3 0xf1e34d83c706c2 0x8fa1e7c2ab0c85) (w 0x12ec29a84e7043e 0x87e29b82d306a6 0x9ca207c7730a55 0xfa429584ef035e))) (q (q (w 0x5441ef820f010a 0x97c1a7821f06c2 0xd2c15e83c70a42 0xc64185857f05fe) (w 0x54605a81e10676 0xf4424580dd0a61 0xd2c0a881e10652 0x11d206ec0b505fe)) (q (w 0x14ac3c5818d0d02 0x78c08f819f036e 0x63618c833b0382 0x3bc10780b703e1) (w 0xe7c0aa80dd031a 0xca40a884ed0736 0x15fc31282bd03c2 0xc3c1a785230696))))) (q (q (q (q (w 0x2d629e80b505fe 0x46c0fc84570a15 0x37611d8450816f 0x13ca0a8c4150951) (w 0x12d424c850d0172 0x14d42ee823b03b6 0x1ff428e85310a76 0x140421c418d8676)) (q (w 0x7d41ec88090b4a 0x2c05c813f08c6 0x6e60dc82dc8383 0x16620f0c1bf09f5) (w 0x55c2868399063a 0x17d41ad852b0016 0xaac14283850d82 0x14ec29a85dd0d6a))) (q (q (w 0x1154358421f8676 0x17bc3008203082e 0x12ec25f850d092a 0xb4c3e781c1098a) (w 0x14d429b85dd0556 0x87c1b385310a76 0xeb419d86b50516 0x17720c6c0b5031a)) (q (w 0xeb400581b90382 0x1944258848b0d6a 0xd320c6c0b5031a 0x1b741af82bd0d9a) (w 0x80e13c87328373 0xeb210fc2d30a6d 0x10ac0c6423b8372 0x220c6c3ad016a)))) (q (q (q (w 0x10cc22f42dd80ca 0xc4c14885ae870b 0x16940cb800a8523 0xbec3bd821502f2) (w 0x117c1b6836b062e 0xe6e20683168733 0xda428284cd06ad 0xbec1a6877b02f2)) (q (w 0x844097839b05ce 0x108c19d83830732 0x8742f0829107e2 0x5e417743698962) (w 0x18ac366834d0ef6 0xfc4101836906c2 0x1654227865486d3 0x14ac04285370916))) (q (q (w 0x10e43a281970746 0x7a4108825b0b4a 0xe1c1b083e108be 0x8741b486b50712) (w 0x108c1bd85e103ee 0xda605a818d07e2 0x18141598627063d 0x6e431583ab0f72)) (q (w 0xda41e983f10406 0x8740c685e10522 0x55c267431f816a 0xe660db83fc86d3) (w 0xf1e08984fd023d 0xd7c1c243d38126 0x2d410e85470dba 0x1f340388508870b)))))))) (q (q (q (q (q (q (q (w 0x180c1b0813f04ae 0x80c0db82ef069a 0x103616c852a87fb 0x1c21fec0b507fa) (w 0x6e41d5838f04ae 0x1c610180b507fa 0x24c25d84af00c1 0xcda0dcc7fd078e)) (q (w 0x12ec257848101da 0x8dc21a81170126 0x24e19d87fd0372 0x24c076c20d08d5) (w 0x6e6042852a8127 0x66a049c25f0126 0x8ec049438f835e 0x2d418f85dd00e2))) (q (q (w 0x17741cc840c80e3 0x24e05a831f00e2 0x3a43cd844b0d61 0x100c15587b301d6) (w 0xb4c29d853500c2 0x12bc29b86b50516 0xcec1e984bb0bde 0x1c412c85dd0d56)) (q (w 0x6e405a8093063e 0x1c62ee831f04be 0x118a11dc12909f9 0x6e60dc83ad06be) (w 0xc7c2ee825f00e2 0xa4418b40718126 0xe1c1b5827f05f6 0xb6c3dc8361057a)))) (q (q (q (w 0x178421184f104ae 0x87418f807107e2 0xf341bb4071816a 0xa8c14b86c1033e) (w 0xaac2bf86b503c6 0x14ac2a3850b02ae 0x3ac07484428127 0x1ac40ed800f093a)) (q (w 0x12ec2f784af0afa 0xaac169864106a6 0x151c285811b06ce 0x2c07685dc801f) (w 0xbfc05a8203065e 0x24a075c18d00e2 0x17fc0db852b010a 0x2d40c686b504be))) (q (q (w 0xeb2049c07101d6 0x3c042852b0bea 0xa2c15182970126 0xc6419d80eb0d6a) (w 0x2d40c6825f00e2 0x169c0dc8384801f 0x2d400780eb0692 0x3e0c6825f00e2)) (q (w 0x1ba049c30b07c5 0x1be1aa835305a6 0x1ff417e86970669 0x12ec25784c508a6) (w 0xd84342806e81d7 0xc6418583df01d6 0xd3415e82b90652 0xfc417f877b046e))))) (q (q (q (q (w 0xcec05a8071001e 0xfc417f877b04ae 0x1ad4038800f016a 0x1c40078325016a) (w 0x1dec33f834c80df 0x2d403783f105fe 0xc9435a8071001e 0x3e05a8071001e)) (q (w 0x14c428681150a39 0x4140ae823280df 0x1b7c39e40718202 0xcc02e8090816b) (w 0x12bc163833103b6 0xb541ab84bb0bde 0x3c29740338556 0x14d401984fa80bb))) (q (q (w 0x2460a0874c8067 0x3b6168824f0169 0x41634d857f0449 0x18c208ac59709c5) (w 0x8120c6c143017a 0x6de3e4871d008a 0x17740dcc18d049e 0x416082805d069e)) (q (w 0xd8430185230971 0x6cc1774225820a 0x4141b086030696 0x97e082852484b3) (w 0x137c393841f0c91 0x1741a582b904be 0xd84301822504b2 0xefc1f54105820a)))) (q (q (q (w 0x136c27483cf085a 0xcc425984af0c02 0x1a8a112c3a50556 0x16d426b84e90276) (w 0xb4c1d284d109ea 0x4ec1a183ce8277 0x155c2ac822505ce 0xcec2aa855b0aa2)) (q (w 0xe443eb422586ce 0x81405a42598282 0x93c12c80b58dbe 0x1afc33d4205844a) (w 0x46a102c2050c06 0x17a424582f705ea 0x18c212cc52b0016 0x6e412c425f8626))) (q (q (w 0x89429182050676 0x6e6007834f020a 0x1592102c2d30ae5 0x16d426b87cf04c2) (w 0x89616984d109ea 0x159401b851b09ad 0x131c23681ab02b2 0x894321839706ba)) (q (w 0x8fc1d282d30486 0x156c2a885570556 0xde0c383670aaa 0x50418b801909ed) (w 0x8ba0d5c0ed050e 0x6ac1ee824f02ba 0x90e32880328357 0x3ec0ae81850362)))))) (q (q (q (q (q (w 0x1bbc15e82bf049e 0xcec1e880370356 0xa1c0a083788357 0xdc0d580ed04b3) (w 0x41400783d10676 0x132a01bc34f0372 0xf3c0d282d3044a 0x156c2a885570a56)) (q (w 0x1a2428a40ed8aaa 0x1c242af85490ae6 0x12ec24a84f50357 0x5540898355098a) (w 0x240788233026e 0x812078c31906b6 0x4de16582c90556 0x90a102c4e701fd))) (q (q (w 0xcec08082438106 0x3c41cd426181f6 0x2fc1ee83d90076 0x1d7411882330012) (w 0x90a01dc1b705a2 0xd2c41282b9057e 0x854213830307b2 0x3ec18b80130032)) (q (w 0xd6c076818d050e 0x4e19d800b001e 0x2c00983d70fdd 0x3c1ad80ed031a) (w 0x5540d540138676 0x13d403080e10466 0x131425d8495095e 0x4c18c848b06aa)))) (q (q (q (w 0x2c295803b031a 0x6e401b835b01da 0xcec0078105069e 0xd3c1ad80ed049e) (w 0xdc19d800f020a 0x3fc005849e8027 0x15442ab852b074a 0x45201dc5550ab6)) (q (w 0x98427140ed85a2 0x5418b83db01e3 0x1e041bc87ef003e 0xcec01d8287031a) (w 0xae4005819101da 0xee19d803b057e 0xc2c186822106e5 0x4c301834b0076))) (q (q (w 0xd3c00781b9006e 0x2c408a4013820a 0x56201bc24b05a2 0xbb423680090062) (w 0x180c33d8259098e 0x190c1cb835b06ba 0x156415583a50276 0xcec2aa855b0aae)) (q (w 0xc60c3836707a2 0xa1c0a0839106ed 0xc6018824b016a 0xee29582d902a5) (w 0x4142918031006e 0xde1a78013001e 0x18bc08082190c69 0x92c01b818d0016))))) (q (q (q (q (w 0x3c29180310076 0xc60098105069e 0xcec08981290065 0x47c019403781f6) (w 0xcec01b82710376 0xce311824b01f6 0x3c00980310a5e 0x1e3c2a34013869e)) (q (w 0x3c009836104de 0xde0b480088063 0x38427484410465 0xe941558049085a) (w 0x145c2b5824f0077 0x1292024c62b07d2 0xfa401d82370916 0xc2c28b83df0ad6))) (q (q (w 0x1e6402483190652 0x3c29783610a46 0xd3c08280130062 0xdc11a403b8676) (w 0x72c33181b70206 0x5400d80f0806f 0xdc18987390c62 0xec0e581c70c76)) (q (w 0xae4007834f0a5e 0xd84301834b057e 0x40413840138026 0x14bc0198012806f) (w 0x4e018834f001e 0x3c00984ed04dd 0xaf415985e68063 0x4c27685468067)))) (q (q (q (w 0xbec18188048077 0x2c615988228093 0x3b602480b58696 0xc6018803b0026) (w 0x4c276800f03a5 0x4840fe82f48077 0x1c43d4820081e3 0xc1418183e3039e)) (q (w 0x5ac019834b05f6 0x1c618187ee8067 0x208c37740b5816a 0xcc00580b50c4a) (w 0x13b40e98523069e 0xce00780130062 0xd2c37783030c55 0xcc058c0b10a46))) (q (q (w 0x13b4018800f03a6 0x404150400f8026 0x3c01d80b10dc6 0x4c2768031069e) (w 0x4c076805c801f 0x19c413400f801e 0x93426a87f68027 0xce17683db0063)) (q (w 0x1dea01dc2ff00e1 0xee1f8803b04a2 0x5743dc817d0f45 0x17401d800b04a2) (w 0x2fa01dc00f0bba 0x18ac17d839b0182 0x1b6c3b282030ef6 0x1bbc2f0821302ee))))))) (q (q (q (q (q (q (w 0x1fd412687f9057a 0x17741f8805d0076 0x1e8c005403b801e 0x1bbc3a281770fde) (w 0x1c61a483f104a6 0x5dc3a280370db5 0xd1c129872100e2 0x17741f8803b0692)) (q (w 0x1f2201bc00f00ba 0x2201dc71d008a 0x2c289821b090e 0xbbc272818d0366) (w 0x1c615c80490396 0x1a62058c1cb0a25 0x2ec07940b58396 0x7040588115016a))) (q (q (w 0xec07940b5831a 0x71c26f862d0e3a 0xd3403880b506c2 0x174024800f0406) (w 0x2c10d403b806e 0x6dc33186e500e3 0x1740e5803b04a6 0xda01dc037001e)) (q (w 0xec02e800f065a 0xdc419783168077 0x71c383820d06c2 0xc401987e10176) (w 0x1240e5877b0406 0x20942304031849a 0x72c007803b0062 0x1740c7803700ba)))) (q (q (q (w 0x22018c0370076 0x2014176818d0162 0xcb41b0403387e2 0xc402e87870066) (w 0x1b62007c00f006e 0x119a018c1f50cc6 0x66429540338fbe 0x1bb201bc05b00be)) (q (w 0x254054403b837a 0x14ba024c30907ca 0x66202ec5350a3e 0xf0a02fc197101a) (w 0x91421740a98702 0x67c0eb852a8163 0x99c3ad826503ee 0x2fe1788276816b))) (q (q (w 0xd5a076c12f0101 0x62a07dc2cf067a 0x1bf41d440ff829a 0x3fc006410182ae) (w 0x35c2bf808a801b 0x40e00386ca81ff 0x209a082c0690c35 0x72404b411580ca)) (q (w 0xcc0f4841a812f 0x5e40bf808a8243 0x6cc3ba87508253 0x54e17b81fe829b) (w 0x1e920acc3b70d59 0xdb40cb418b8366 0xa4044418f878a 0xcfc1aa408980ce))))) (q (q (q (q (w 0x14dc22b85348357 0x1e8a0dbc51d0a5e 0x6e60ae8249035e 0xcda0e0c81f0315) (w 0x1d1c00b41d38682 0x39c0e940178992 0x74e1af875681cf 0x14f20ffc501045d)) (q (w 0x116c39a41a18342 0x9244014201841e 0x80e3db81af02ba 0x8ca110c5f106b1) (w 0x1d406c4231807e 0x10c352407581b6 0x78e2bf81e2846b 0x640eb81790c41))) (q (q (w 0xa8c21f4019807e 0x72c3f6838d04f6 0x65a126c1eb0487 0x6412682538366) (w 0x660b481ed03d6 0x13ea0e4c1c90011 0x9ca126c5370f1a 0x44c08f848b0376)) (q (w 0x99c2df81e484c3 0x14dc351853c83cb 0x2f40e442658a6a 0x7ac00b837e817b) (w 0x94a0e4c0270396 0x7b40ce426f82d2 0x620b4c0bd02d2 0x2f40b4803f094e)))) (q (q (q (w 0x2e413040198a56 0xe1c1bf416983d6 0x109c1fb83bb04fe 0x7ac0e5830f0852) (w 0x13040c24277887a 0xdec0b482330072 0x109c219833b0852 0x7ac0e48277061e)) (q (w 0x8b42534169817a 0x6120b4c0bd02d2 0xc541bc422d82c6 0x72c121836504ef) (w 0x5a40f581c903da 0x14dc10f866e8487 0xc3c21383e90a7a 0x14da145c3fb06f6))) (q (q (w 0xe8c1454291877a 0x1b841198047073e 0x5a43f6824302de 0x7240f580bd0396) (w 0x1244300824c82d3 0x19341d9808504ce 0x9240bc817f025e 0x1f6c13d827d05be)) (q (w 0xdec0058261094e 0x8ac11b84270852 0x72400c818702d2 0x6618781eb017a) (w 0x6205ec07f03f5 0x5a4114822b0f82 0x14f40d281e48033 0x8120b4c5370a62)))))) (q (q (w 0x14dc298853d00fe 0x44c04086508393 0x5bc28c879e8103 0xc027802e82df) (w 0x7cc00b8148805f 0x72c40f837e802f 0x106020803f0466 0x11bc0f2c37506fd)) (q (w 0x5e40be83c50466 0x8ac11641fb82c6 0x1db41dc80530096 0x7ec097802f05c2) (w 0x6440b18041053a 0x5c10881e9041e 0x5e0e580190006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,1425561),(6,747746613439941906456316862506),(7,1990877),(9,102816082436231),(11,5111783787105277279289573102698635),(12,1121499123834839191),(16,16309379303),(17,606648956894330758964533526557),(19,2072817),(23,6493974573458757107851),(24,824256600089084042),(25,102816082608267),(26,91284894117785883143168038),(27,96768431890447),(29,1121528812595183809),(36,4949509650462526626770342456295576),(46,8633913981794842542127),(47,1035927981665935530),(48,190231215833114),(49,106115422748817),(53,11678122127),(54,1094493469995638931),(55,105563586494497),(56,136352328261806),(58,65288783350142316842197135),(59,14026924169),(61,138555109589116),(63,2064477),(64,7084342435913606955041),(66,12281446447),(68,62870636662092568835793031),(70,1982567),(71,94904882967645613053001768),(72,1040428282691068039),(73,134156727820466),(75,842274297670353043),(78,10201079841),(79,138555109589085),(81,1121528814205984944),(84,7464223873909161107510431295340584),(88,14020088509750529499165),(90,96722588789153246367678496),(91,74962256307204768248848416),(94,9298239982620278906912),(95,4206258514807447158802),(96,10470252679),(97,562998336295469085),(100,134702188167317),(102,10470162465),(105,4612231004564196950045),(110,27808024262025794222792730),(115,190220478144541),(117,106696706686559472461512763),(118,475422173577717847109814812808),(119,1925302),(120,4169378527561896026137),(122,12483526811),(123,3547439),(125,23622950944),(126,139104395854013),(127,4482848325663525781442146834940040),(128,60486364449180741304786930597185806368),(129,96768768565387),(130,851276546505261190),(138,102816082436235),(139,10470228001),(140,1491059),(141,136355549462640),(142,183623408033806),(143,10201727009),(144,842274847426207883),(145,83572547919905),(147,106114617417881),(148,936852637080494216),(154,950360687183601812),(155,1504334232641126414),(157,13392899213994593443932),(163,792357796324418850233786949664),(166,132506721837198),(168,4464621016580431929376),(169,1116998272919207993),(172,139104395952285),(173,75263602219314245438480520),(180,76171181937631922747727904),(183,129207784398987),(197,132503769145519),(198,1094501715594895495),(199,72846377854976078946623658),(200,12550643851),(208,9298240005715526909999),(211,8965959893569615552647),(212,869292045667369112),(213,193522435817504),(219,1080992565912895520),(220,12953542831),(224,1121528813870080175),(227,133605830877331),(228,9298240005715928670240),(233,1094503917570834570),(235,1040432681274704047),(237,190222693007386),(238,114859759342597481028821024),(240,16174686224),(241,132505983983792),(242,133056478068902),(252,136351656935452),(255,842270998598598822),(256,136902151168160),(257,106115422937263),(260,8117436688325892325524),(271,1966161),(272,184174103887904),(274,109714630325011612931989565),(275,8117436673482283974795),(280,846779545692528779),(282,14027415695),(284,12953297041),(285,869298093920854161),(287,8522958774136822530108),(291,129206375235754),(297,132502896591014),(300,127008761045127),(303,1094490720478617766),(305,1094475326778589318),(306,1657463217445486696),(311,1085470326278897803),(315,127008760971415),(321,132505379938449),(327,4206258514807782735890),(328,1080923291176861728),(329,16175145142),(330,16242229369),(332,128108541304966),(333,13355909257),(346,134704335896755),(353,12483518599),(360,102814874558598),(366,788210208870621318),(369,16107839632),(370,14295900304),(375,132505983885488),(384,9298280542513844240568),(403,14564294809),(409,508963938671919136),(424,8929260061856649109678),(436,3948044635120364642351),(447,1982694),(455,106114617491598),(457,136901480038553),(458,13356005721448725102634),(467,14020088509751536353357),(470,2031846),(490,9039854957905986379926),(502,103366643605651),(508,1117027414004564156),(509,16912711773),(518,12953510062),(519,1040432681274490926),(521,134156727574675),(524,134156727787698),(525,102816284008587),(546,8855000169112861999196),(547,26038665256),(548,136355750830259),(550,27447951400),(553,3547451),(556,106115489947808),(558,1657452768191815787),(561,9150666051479267631279),(562,1058442681200550027),(563,846779546028261515),(564,3186987),(565,139101174431919),(568,190231215833170),(569,106114617442461),(571,106114617294987),(572,9298276039463570030770),(573,96768768655499),(574,3547447),(575,3383611),(577,106115221545117),(580,914334090999971996),(581,12886147105),(586,3547457),(587,414375151149465614),(588,3514715),(589,1414199006430904349),(592,3023183),(594,563013731001794592),(598,56825306493165181198278796),(599,3383643),(600,12886179873),(602,544986136809275417),(603,864793943195303969),(609,4612046342135665262624),(612,1121530463808970936),(620,534848131166699065170480726152),(622,8965941876972687024262),(623,1099011914909311159),(625,12550815898),(627,131957099831405),(634,3383659),(636,6862891425685662310458),(638,869298093920878737),(639,9187523502581048852632),(642,16107307089),(643,3947963552182848315406),(645,136355146809450),(647,15436619823),(652,129207784136843),(660,594282553597862061690189906060),(677,109411206029450),(686,559606930624056423382736355374),(689,136355683762240),(706,1062978716488294539),(708,119311240405195),(709,1508768004556062768),(710,71334740879533037279838348),(711,133605830647955),(712,1058448728514674830),(715,1094477525801844870),(718,126457864577158),(719,132506990739631),(721,132506923163787),(722,16980541611),(724,1044962122311065775),(725,9187564043226314105007),(726,136904768422041),(729,209463139762208),(730,3514721),(739,12953518240),(741,139102986444960),(742,1040432131049119914),(745,139101174358176),(746,1040432131183337622),(747,3416445),(748,136905573728409),(750,2031798),(751,6936818046562217615494),(752,1139547611231617208),(753,106115422945458),(754,103366643826827),(756,136352328237120),(757,1139547611231699122),(758,1094504467595583658),(759,3383631),(763,1040432130981970062),(764,1134992872366907451),(765,1139523416203935892),(766,1117025214578606256),(768,3481969),(770,15772238013),(773,1925241),(775,37783211921949166198521888),(779,129207784038539),(781,12685009038),(789,9187577558973267247304),(791,9150454358654328242328),(793,1094477526070542490),(795,9150666051479267909830),(796,133605831123122),(797,1094498968359362743),(798,16980541660),(799,11806479192865420607517),(801,13356005721448725102666),(802,1121528813870252208),(805,1085495068109471920),(808,12886081569),(811,1585333595462172697),(813,8486475166888049688710),(815,616566985867709920896671514656),(816,37782916774043986778587161),(817,100617260753031),(818,129758144512204),(819,563009332015751197),(822,1035929081647349934),(826,1121530463808970968),(827,1139547611231781084),(828,37783211921949165929889821),(829,9298276039463033012434),(839,116560246309013),(840,9187573055923462799573),(842,9298276039462093471922),(845,136905372786896),(846,130303940485286),(847,132506923434160),(848,792729753094414482),(849,1657393389933256808),(850,14027415690),(851,1139547609688015048),(852,136903694131257),(858,139103053611165),(860,139104060407985),(861,1441218405574606873),(862,1878069771875745884),(864,132506655146185),(865,136904701657289),(870,139104530219221),(871,133605831155925),(873,4612231004564197179424),(875,1117024664487215270),(879,846779546028187787),(883,824254950284607626),(884,1121502422705299632),(886,1121528812595183792),(887,16711885004),(890,132506990739645),(891,139103993299146),(892,1121523865061171353),(893,11806479192865622130720),(897,1089974476467519658),(900,199018786078762),(901,139103993299101),(903,194069976924186),(906,134156727894233),(907,1099011915446534361),(908,616566985867709920896671506464),(909,2974049),(910,1094478076094898330),(911,6493974576207536177288),(914,106115422945456),(915,8966153550553824026798),(918,132506923434129),(923,136905506963669),(928,85772310077578),(929,819746951604134034),(933,129204428857510),(935,72846377854976078946623630),(936,132502896590990),(937,11745411214),(938,414379549733240864),(939,129207784259722),(943,8117414157133615882380),(945,16980345009),(948,990879889489084564),(951,128103306305670),(952,8966135548799832473746),(953,1040432681274695830),(961,96718677547955175890878481),(965,9664061455),(966,1657386792259026961),(969,1884342),(970,15772434619),(976,508965587939688462),(978,103366643810479),(979,139103993348271),(982,1116998273120755879),(983,139104127246514),(985,183625623142470),(987,106115422945455),(990,1040455770549117063),(995,130304745889967),(996,1094478076094898346),(998,15906234534),(999,193521630543904),(1004,792729753094332555),(1008,102816686727315),(1009,129207784317098),(1013,16309346410),(1014,1135044011537268920),(1017,103366643802259),(1021,132506990739649),(1022,10469466139),(1026,1099011913835569335),(1028,130307631538351),(1031,1139547611231649980),(1033,1085497266528444561),(1034,15772238001),(1038,6493907013966452818001),(1039,136905372786877),(1040,136905372631185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x72c00b869b06fd 0x4fc0e5837e802f 0xc0200bc01704de 0x72c0198121027e) (w 0xdec05e852a8083 0x12e0e587ed0962 0x804392800b0351 0x1040c881e90096)) (q (w 0x4a4118404b802e 0xb34282804f0106 0x51c24985b506ae 0x1dbc042812f07f6) (w 0x64403781630006 0x13e0a380848007 0x7dc1b2800303c9 0x13e037804e8007))) (q (q (w 0xb2c162881d0f15 0x5e430282a90086 0x3b43c5405382fe 0x20c10f82c88107) (w 0x122401f8039102a 0x6440b180530466 0x2f2029c29b0502 0x17bc029837706f6)) (q (w 0x5bc1b1804f091a 0x83c037852b0006 0x12c0f981f70422 0x72c00b80410322) (w 0x80c20640038032 0x10f400783f8802f 0x89a020c2570872 0xf8431c84330156)))) (q (q (q (w 0xd840038103052a 0x174c0d7812d0762 0x6bc0bb819900d2 0xd840e382948097) (w 0x66402580650012 0x5dc10681e9027a 0x6bc3e688090762 0x10629d804108d6)) (q (w 0x83413981b50199 0x44c23981170226 0x11e2027c52b0097 0x66409f81e902c2) (w 0x4fc14a81af071e 0x14ec30d838f04da 0x882029c1af0082 0x143416682c7063a))) (q (q (w 0x14d410683cb0556 0xeb430581d71012 0x5541ca4083835e 0x14d40cb835b0276) (w 0x14dc305813f08c6 0x14ec041853d075a 0x14c02d81af0082 0x14ac027804100fe)) (q (w 0xf2c10f4041830e 0x3ac046404f859a 0x14cc02783570046 0x60411b8483035e) (w 0x11ac29e852f068a 0x65c09f84830a3a 0x83c37481730096 0x103402081af002e))))) (q (q (q (q (w 0x175420d8740802f 0x132419582148047 0x10641083f30d22 0x7ca025c2d70591) (w 0x6c0d340198032 0x14e0b98632809f 0x20e298809d02d1 0x7ba029c0530e39)) (q (w 0xca40ad40198032 0x27619f823e811b 0x10ea06fc13101bd 0xc540f940ed84a2) (w 0x6bc30d82708243 0x4be0328476825b 0x123429e878309f5 0x384297822308fe))) (q (q (w 0x19b40e281330212 0x5c042800b0246 0xa0c13f82ef0a56 0x8dc1f9800b0156) (w 0x6040bc83cb02fe 0x19b41a881cd04ba 0x1622091c017103e 0x1c541b0839f0642)) (q (w 0xbe01f802e8277 0x5e41e581730275 0x109c40f83510302 0xdfa091c3890246) (w 0x48e091881f0e4e 0x48e09181810de9 0xd442f081e30ced 0x207c0bc812304a2)))) (q (q (q (w 0xe7c38b41238302 0x10740b9881f0b12 0x6040bc83cb0792 0xf8c03282628277) (w 0xf2c09d82f905ca 0x6040bc83c9083a 0x5cc3a88197027a 0x1a209dc1790246)) (q (w 0x7b41f341478506 0xfcc0a3415b862e 0xf520b1c13d084e 0xd84213815b0626) (w 0x4ec2ce81630b46 0x1d440cb813d103e 0x60409183cb02e6 0x106c004413b82f2))) (q (q (w 0x4f409d81cb012e 0x48c0bc8173032e 0x48e0998768812f 0x14c427d81a30a0d) (w 0x17209dc78b0a6a 0x2141fd852f0bf2 0xaac1a080dc82b7 0x147429787fd02ae)) (q (w 0x37629580850a6a 0x5c0b1c4b1036d 0x14ac40984fa82d3 0x17416682d50746) (w 0xaac12084970cce 0x14f428e852f0ffa 0x14ea02ec3fb0a6a 0xedc33b416f8cae)))))) (q (q (q (q (q (w 0x12bc25d816f034f 0xaac10e80e7036e 0x39e28e83410a6a 0x1f3c0b781a70a6d) (w 0x19dc0c0880e82df 0x17740aa8632834f 0xaac0d4c39701c2 0x843f58061036e)) (q (w 0xd04148837d0a66 0x14ec27a84af0a3a 0x5c29641b58a6e 0x8dc35d84050a62) (w 0x6a429741e3887a 0x14d407380610556 0x78c1d181b50756 0x13d40d3853b063a))) (q (q (w 0x131425d8495095e 0x39e28e834102de 0x177400b80d30a61 0x14ba069c3410a76) (w 0x109c075830b100a 0x30c25281f707d2 0x14c412283410356 0x2c2061c51d002e)) (q (w 0x12542eb863f0d52 0x122075c4c5097a 0x1261b082eb07e6 0x197c27d872d1042) (w 0xd5c29b82cd05aa 0x30c18c80eb0f9e 0xd0400b8531048a 0x3c073853d01a6)))) (q (q (q (w 0x30e286851d022e 0xfa429b82930845 0x7f4075860f0f9e 0xea075c52d048a) (w 0x6f4322869f0092 0x1f3c1ab8537059a 0xd0406180eb0a62 0x3c073853d01a6)) (q (w 0xee286851d022e 0x108c05f83e9074d 0x184238845d01c6 0x18042eb80ef0a6a) (w 0x12ec25f84bd095e 0xf4418c831b0076 0x39c29e80d30682 0x143428e8117001e))) (q (q (w 0x1fec298403b8186 0x10b405883a309ce 0x4e405781e68093 0x71425583770002) (w 0xf8c174830d03ee 0xfa41798423084a 0x38c07282e70092 0x175c0ed845d08e2)) (q (w 0x14cc23e84af0c02 0x12ec25f84bd0a6a 0x6ac077840b098a 0x34c061852d0076) (w 0x45c1a080e70a7a 0x3c1e8850d0a3a 0xee09f83788003 0x6cc1e586a5073d))))) (q (q (q (q (w 0x1261d781610b46 0x2be30b87e30331 0x43c058c00b0001 0x1d5c30b85190332) (w 0x60c0be818102ee 0xbac1ef8307001e 0x198205fc27d0cca 0x1fc29d852f0416)) (q (w 0x1ba061c50d0a7a 0x119a037c1130216 0x1cdc1d640d38296 0x11ec0d986d681c7) (w 0x1cdc0e3813f0012 0x396071800b04b2 0x1d4c034821700e9 0x1b4c2fc84f881cf))) (q (q (w 0xfec29d85e900f6 0x3640168113024a 0x26407387ad01b6 0x9640728771000e) (w 0x18e4367827b0016 0xbac1ef83070e6e 0x43a072c0e30d9a 0x19e411b81f900aa)) (q (w 0x122c2f4807b0c1e 0x7e2073c09f02a6 0x1da42f4807b0cf2 0x163c04f80e70266) (w 0x1cdc007877102a6 0xbac1ef830707d2 0x27e072848b0d9a 0x3e407a80390221)))) (q (q (q (w 0x9dc10d87728073 0x1b4c29d40e7827e 0x14f4042852f047a 0x1cdc073848b0a56) (w 0x27c07280e30d9a 0x204fc6cd00fe 0x82400040e58472 0xc1c39b800f0432)) (q (w 0x5c3b8858f07be 0x4da073c2eb013e 0x14f421784e90bde 0x60403b805b0796) (w 0x13f406b812d046e 0x2dc2a140778256 0xdbc0bb83c9080a 0x1a429d838f0332))) (q (q (w 0xa0400b8077019a 0x49c1fd800b035e 0x26418b80e70016 0x5c3b88005000e) (w 0x1cdc36686cf013e 0xf7c18383e90c72 0x1de07180bf05d6 0x18e403b87370891)) (q (w 0x45c125862e80ef 0x204fc1130916 0x10f205bc5970322 0xc5a05fc2510f8e) (w 0x9fc1ed82850c6e 0xc5a06bc00f0c7a 0x1362071c3df083a 0x32408a80e7805a))))))) (q (q (q (q (q (q (w 0x1be42cb83150322 0xca4361800b06e6 0x32401680de81d7 0x2c3db8191022a) (w 0xf7c075841f0012 0x2dc19486c3039e 0x45434780e6805b 0xc4c2cb81b90322)) (q (w 0x1dc3618329005a 0x19ea016c0b70016 0x4c43d68135017e 0xcc08a81b90d1e) (w 0x2c03b800f0322 0xb601680b70b2e 0x1774149880f04c9 0x12bc198403386f6))) (q (q (w 0x203c26b82e700fe 0xaac2ee803301c6 0x401087eb049e 0x2c1b98379003e) (w 0x72c0168259050e 0x17ac29e401f801e 0x12cc300845d0bba 0x3843f582ab0672)) (q (w 0xb9c188837309c6 0x1ebc21e402d87ce 0x7c4016403384a2 0xdcc01983ff083e) (w 0xf9c1f083130622 0x7e03b800f003e 0x14bc29e84c30a61 0x14f403f8444805b)))) (q (q (q (w 0x17ac1bd83e90fd6 0xc441b9838307c2 0x1c40f840b787ce 0xc4c2ee80170baa) (w 0x30a038c3e7016e 0x14ac042800b0746 0x6140df80bc816f 0x44402281130266)) (q (w 0xdec00780b7021e 0x14400b852b0016 0xbc3b440b78162 0x1432017c113023e) (w 0x8dc03f853b096a 0x2141858427016e 0x7a400480770156 0x2c15a852b0286))) (q (q (w 0xbb40e88379027e 0x7c038831106e6 0x7c00782b50c7a 0x7b406b40b780e2) (w 0x2f61db83bb0dae 0x5cc0bc85cd0161 0xfc405e843d04b6 0x107c09040bd801e)) (q (w 0x10a205fc37506f2 0xdca061c30d06de 0x7a406180c981c6 0x2fe1ef80bf03da) (w 0x1dc05f80bd07fd 0x2f605b83df00e2 0xf7c1f880270dad 0x51c30d40bf816e))))) (q (q (q (q (w 0xed421e814501fa 0x58a06fc6c104fe 0x17ec1dd843d04ae 0x37c0a287a701ae) (w 0x1dc00783f1017e 0x163c003800507be 0x2f43b88099012a 0x2fe038801f016e)) (q (w 0x61206bc2550001 0x1ce034819500e6 0x5d406fc10f0001 0x1ce00780730332) (w 0x9c4039818301bd 0x3c10a81af01ae 0x4940824073828a 0x58c02c8769021e))) (q (q (w 0x51400780730df2 0x35e0b081d280e7 0x35c03983b90b3d 0xc340a2836f0186) (w 0x1e4084800080e7 0x1a402b80750582 0xabc00787cd0ea6 0x1d608981c880af)) (q (w 0x68402c81090412 0x8400780570a56 0x1cc1ba8383083e 0x1b0c13f80c9061a) (w 0x25404c80bf0cf6 0x1dc400280070b1e 0x1c405b83df017a 0x17a00fc077003e)))) (q (q (q (w 0x3e406f402182c2 0x3c0b9816702ea 0x71c3ca800b0156 0x37a02bc07701de) (w 0xe7428c803d0302 0x2ac02b87570742 0x71c03b800f0016 0x2bc3ab403d81de)) (q (w 0x1ba01ec03d02c2 0x18ea01cc1130072 0xbc0e4405784be 0x1da2037c009005f) (w 0x1bc161807180ea 0x2ac00b803d001e 0x66a037c1c700ee 0x1bc295847b0a96))) (q (q (w 0x10841088163062e 0xf403b83df0cf6 0x7cc02b8017038e 0x19c091816880df) (w 0x11ec0cd800901f2 0x22a039c017001e 0x1ac06e805500ea 0x9600b852b004a)) (q (w 0x240b48017005d 0x2ac039852b004a 0x18ac10882a5053e 0x7c03b800f0846) (w 0xc2c0f981c7007a 0x15c03782b50622 0xa9c2c6402583ea 0x19c0ba801105c6)))))) (q (q (q (q (q (w 0x65c34e82af0012 0xe2c005847b0336 0xc2c18880250436 0x7c03b800f00de) (w 0x7cc0e38017007a 0x17f434e800a8023 0x43c02e40258436 0x3e402d817302ea)) (q (w 0xbe23d819b032e 0x3c099876902b5 0x4ec297406b802e 0x14ac41086ed059a) (w 0x9410880ab005e 0x7c03b800f0022 0x15c00b81c7007a 0x44406e401183e6))) (q (q (w 0x5ec0bc81bf0266 0x2ac00b800f0366 0x14aa012c1b30016 0x1be00b802f8392) (w 0x6c4099811102d1 0x3c055803900de 0x940bc817b002e 0xfe01f80f880df)) (q (w 0x6c432885050059 0x94037800b00e7 0xf403b8011033e 0x4602b81c7002e) (w 0x4cc0ce8821005d 0x44407c8045007e 0x9600b8039021e 0x14409980f90ed1)))) (q (q (q (w 0x20c295403980aa 0x25c0bc8173032e 0x3c01c8025046e 0x2ac02b8017007a) (w 0x7ac1ef83e9038e 0x1dc189867b07ce 0x2e400080110172 0xc4c1f340118022)) (q (w 0xf6c32d402583da 0xe4c19485ad054a 0x1dc1ff8211011a 0x2c09e8025003e) (w 0x57c3ec40458022 0x36406d813100fa 0xf7c00481e90616 0x2c09e804507c2))) (q (q (w 0x5c03b80ad0002 0x1160088025038e 0xf840f485d90759 0xc5a028c011003e) (w 0xca42d683db0532 0x1441ff82110726 0x7c03b800b027a 0x186a028c011004a)) (q (w 0x15e0888769007e 0x664087815f01f1 0xb7401c81b10c36 0xe409e80570266) (w 0x20840384057802e 0x14ac0a482c300d6 0xf400f800f00ae 0x2ac0228011002e))))) (q (q (q (q (w 0x1ae0e3807700a2 0x5e40c085fd0391 0x14ac0a482c3021e 0x122c00b803900ae) (w 0x11402880ab00d6 0xf400f8077001e 0xe60088017038e 0x14ac04083c90391)) (q (w 0x540bb817102ea 0x243e4813d009e 0x5600b8191049e 0x3cc060841b0291) (w 0xffc0f8841f002a 0xe426f81cb00a6 0x1dc0e38011004a 0xaba008c03d003e))) (q (q (w 0x19c16e40158086 0x65c0b9826c804b 0xe60058213035e 0x16002800700d1) (w 0x46008801f0f25 0x12c201ec00b023d 0xeb2022c113021a 0x3c00f8011034e)) (q (w 0x3cc06080d28023 0x2ac0998110803f 0x2741128642809f 0x1ec285833f0556) (w 0xd5a028c5e90236 0x14e155807f0e1e 0x6c428285350ca2 0x18ac194804e80af)))) (q (q (q (w 0x11c156827904fa 0x15c1af8815003e 0x6e40c581b102f6 0x3b40e581cf0f4a) (w 0x384007801107b2 0x13a00fc4490466 0xe3415b84890e5a 0xc8419282470562)) (q (w 0x85421384250dde 0x72c0e7835f0a1e 0x7c295800b0892 0x15e007801107b2) (w 0x47c28280530fd5 0x14c07281c880a7 0x44c031848a80d7 0x192a029c05300d6))) (q (q (w 0xe0c1908215037a 0xd8402986750992 0x7c005852b00ae 0x72c11980e10892) (w 0x3c00883d901da 0x1c2438d8356803f 0x27c03d850b067e 0x14e05183cb059a)) (q (w 0x14dc384871b0f9d 0x47a02bc7eb00fe 0x15c089848b00c6 0x5c41b0800b00a6) (w 0x5540b2815d02ee 0x3b40e5835b003e 0x7e007801107b2 0xb04193842300a1)))))))) (q (q (q (q (q (q (q (w 0xdb4004811505c6 0x186c0cb80150036 0x73c1ad80010016 0x5fc0bc82290396) (w 0x3c1ec80ed0302 0xd8400f8249049e 0x63c05840158022 0xd8400a83cb0792)) (q (w 0x93c0c081790452 0x2c200ac011003e 0x5e400a835f0042 0x440e5801f049e) (w 0xc5c1948000802b 0xf8c14483ff003f 0x1d04176827904fa 0x3040238009055a))) (q (q (w 0xd7c117824f0c0a 0x138c007803302ca 0x7a023c011002a 0x5e4176819706e2) (w 0x106c11780090e82 0x11c1b080b102ba 0x4400a84e30182 0x5c432584fe803f)) (q (w 0x70411782e50016 0x207c1c1869b0082 0x8bc0ae802e80a7 0xcc029801f049e) (w 0x11c1b0800f002a 0x1084049401f8022 0xe1c11c8528805f 0xf8c21180f305d6)))) (q (q (q (w 0xd84271800f0826 0x5d40bb85e5055e 0x178c0178249045e 0xddc1f687428067) (w 0xb440004053862e 0xf5c20f8053050e 0x5c4051802f0066 0x924005822f02ee)) (q (w 0x138c00f81b90bc6 0x440238361002a 0x92422c822e803f 0x1944009800a805f) (w 0x44c01784b70916 0x7c2ee401389c6 0x2c2009c0150026 0x4c0c682d10046))) (q (q (w 0x11c1b0801509c6 0xdb421440138022 0x5619480390426 0x7e18583230d29) (w 0x5c00080150bb9 0xda00ac01106c2 0x13d408e870902aa 0xb541ab84bb0bde)) (q (w 0x1fac03f84fb0556 0x5412a823b0047 0x440d7835b06c2 0x861af8020802b) (w 0x5c00881af002a 0xbe0ab8708802b 0xd5c07d80e9051d 0x1fc03081ab06d2))))) (q (q (q (q (w 0x134424c85b50a7a 0xf442978535005e 0x5c3c9402f86b6 0x54295802f06be) (w 0xf200ac0130022 0xce089823908e6 0x1941b8806d0011 0x186c02f81970036)) (q (w 0x5c109800b003e 0x6ec13881730b8e 0x540898033019a 0x5401980010022) (w 0x1fac3d08536802b 0xdc41e483170632 0x17c0cb805b06da 0x604000800b025a))) (q (q (w 0x3340dd827102e6 0xf74089803307f6 0x4c0e880990022 0x18200dc015002e) (w 0x6bc01084850932 0x14743fe800b0936 0xfec29e852f0002 0x71400b80130022)) (q (w 0xe7c0174037802a 0x1640cc82ad0a56 0x1413581750306 0x8e4085810f0412) (w 0x25400d803704aa 0x540e880070136 0x5c0098011001e 0xa140658316802b)))) (q (q (q (w 0x9b413f821901aa 0x5f41eb83f506c2 0x10ec40783b10776 0x5412b85cb087a) (w 0x56008800f002e 0x65c1b683c9036d 0x96c0b981810962 0x43c0db401b86c2)) (q (w 0x11417182a7018a 0x2cc00486a100ca 0xdb41b88141062e 0xfd4193827f0332) (w 0x5dc0c187cd07ae 0x10f421d83b70776 0x4c00580150036 0x1d8c007801106c2))) (q (q (w 0x6cc039401b801e 0x40c004402f833e 0x49402a875f021a 0x6dc02085dc806f) (w 0xd6c0118091006e 0xda01cc02f06c2 0xe432884b10122 0x6c1b0800f005e)) (q (w 0x4400980150016 0x31c3508768806f 0xf5c18b80b30196 0x3c19485ad0846) (w 0xf24028800b0022 0x9740cb836d06e2 0xbc01b81730302 0x441ad83610036)))))) (q (q (q (q (q (w 0x3bc00580150026 0xde01183608037 0x47c1ad802f0042 0x47c1ad80368073) (w 0x13c1838418806f 0x1743af811103a2 0xdc0bd81790386 0x14ac3c5879306be)) (q (w 0x4c008800f0072 0xde00a801b0266 0x14c428681fd0cc1 0x14b429e807f0a5e) (w 0x5400983a30073 0x1e43af403d8036 0x1d3c23d81730012 0xf2c02a836d031e))) (q (q (w 0xd84048805d0792 0x139c01c40478362 0xf402380398a7a 0x6c00a8013001e) (w 0x4401b81b10042 0xdb40a68038807b 0x5401e805b0336 0x841b080130036)) (q (w 0x8600880370362 0x3c429b80410f25 0x1fc298850d0bba 0xdc010852b0a5a) (w 0x177200dc0150036 0x6e007801b034e 0x860eb88090d71 0x87c29b81510a55)))) (q (q (q (w 0x14ec1d681590042 0x86c24585310002 0x1d52000c00f034e 0xe7c1f782a905e6) (w 0x23c226815509c2 0x840a7802c8043 0xfa41d184270632 0x774217843103ee)) (q (w 0x125422985d70df6 0x8f41ab84c5097a 0x14ec29785310a7a 0xb5439684fa8043) (w 0x12d401082cd043e 0x14bc298850d047a 0xf441b0853d00fe 0x14ea010c0010916))) (q (q (w 0x27425a85370e32 0x14c428687eb047a 0x122c29e807f0a5e 0x8a000c0010042) (w 0x5d40b98067008a 0xbc23d81970012 0xf640e6803f086e 0x202409f85d50ea6)) (q (w 0x2e4005835b001e 0x7c13d865a8043 0x7341f1839307fe 0x401080b905da) (w 0x4400980150036 0x8e0d88464803f 0x14c429b81ad09f5 0x1243288505005a))))) (q (q (q (q (w 0x4005802106c2 0x4400980150036 0x8c3738196805b 0x5840e6802d0362) (w 0x4005802106c2 0x4c008801b002a 0x24011802c805f 0x2c0178663003e)) (q (w 0x6c000802106c2 0x7e0088013002a 0x28406880cf0251 0x161411a800900d2) (w 0x7c433181790c36 0xf641eb80f5087a 0x18f437b870b0762 0x2e40108361003e))) (q (q (w 0x5400d80010016 0x6008800f0026 0x3e03380290e3d 0x4605182bb0c89) (w 0x1e32009c0010a71 0x4fc12940158942 0x7e09f81fe8037 0xddc163837b0b15)) (q (w 0xaa4281801d05ae 0x5e440a81b10bbe 0x65c0cf859100b6 0x5ac00d8561027e) (w 0x642b1401b802e 0x5c09f81cb0036 0x65a00dc16b003e 0x17dc021813f102a)))) (q (q (q (w 0x762ea80bb0012 0x4fc00e816d0061 0x1ef426e401d8cc6 0x17b200fc13f032e) (w 0xd7c00f817102fa 0x140ea401f803a 0x7c00e85f70362 0x4fc3a581710036)) (q (w 0xb2a002c0170a7e 0xa04002855f0556 0x6e00b853f0076 0x10e426b86a30acd) (w 0x107c2ae801b0bde 0x1a740b985630802 0x77c02d819303ae 0x14e42af813f06ce))) (q (q (w 0x141b285a906f6 0x4fc3a980170a7e 0x12a00dc0170a7e 0x6c42b08503002a) (w 0x65c02d819f0366 0xdec140801b0bee 0x4fc1b285a90076 0x400b80050a7e)) (q (w 0x1601981168003 0x1c0a00ac3d106c9 0xf443f6401b87a2 0x1d7c07c810c803b) (w 0x60428000803f 0x362010c4010025 0x14b419480b90422 0x44c20084090a76))))))) (q (q (q (q (q (w 0x12c424580a70026 0x22402680088047 0x12c42458113010e 0x14b2012c651004a) (w 0x10f403f40298062 0x78410f402d8676 0x9c00e402f85aa 0x62401a401d8706)) (q (w 0xa3408082c90f66 0x134c23480a904ea 0x1434103844d088e 0x7640c3800d0016) (w 0xc3c20783c104ce 0x14dc199837b0852 0x1004299853b003a 0x3dc24a8013080e))) (q (q (w 0x180425d85ef098a 0x14c40ef8357097e 0x2006c1f7002e 0x14cc006801d84d2) (w 0x131424a84070232 0x67c009802f06ae 0x5e40be802c805f 0x96c28e402f805e)) (q (w 0x1f3c1d18341005a 0x124c30085b50782 0x1b0c35340318922 0xcec1d883bb002a) (w 0x9a411b800d005a 0x14cc29d803104ce 0x87c08c84070802 0x3600980270a6e)))) (q (q (q (w 0x14c4016c0170231 0x36009800d0063 0xdd2018c0310025 0x5842d28015083e) (w 0x14ec2e6813f03ae 0x101c08c84010a66 0x4c29b81a50a56 0x9c017800d0062)) (q (w 0x14cc2d5853a801b 0x12400a84070802 0x16cc21640158026 0x19d41d182cd07d2) (w 0x101c29980a30c8a 0x100429d88210642 0x5429581a309f6 0x14f403f802f0026))) (q (q (w 0x5600b8531001a 0x8dc11e87a50a5d 0x101c24a8533016a 0x6943e7852b098a) (w 0x5c29880150a6e 0x14f403f802f0026 0x1bbc33a4015801a 0x5408c40118022)) (q (w 0x1af424740158026 0x28c13483e90746 0x46429980010022 0x1fc0178013080e) (w 0x7dc00a800d0a7a 0x125400e85328023 0x1f3c26284070232 0x540fb80110a6e))))) (q (q (q (q (w 0x3403f84010a76 0xc2f240118026 0x99c0a18009046e 0x14bc24a87e10032) (w 0x541ab84c3098a 0x1fc29e84010a76 0x14cc0008011001a 0x60098119080e)) (q (w 0x41668645043d 0x100429d84070a66 0x1942000c013005e 0x2a001c1b1035e) (w 0x6c4007400d8fe6 0x44c25886510012 0x116400d40098016 0x4c0898009002e))) (q (q (w 0x332006c00d0002 0x3436f84b100c6 0x3600580010226 0xe089800304e1) (w 0x2c00181b10ca1 0x100429d400f8002 0x194402a84b08023 0x56000800b0006)) (q (w 0xac35a80230695 0x29400780b301fe 0x3400a801f0ca2 0xc25880090226) (w 0xa200bc0010016 0x61404381950812 0x26c00b82bd0572 0x29400a84ad003e)))) (q (q (q (w 0x12c408980130012 0x3400580030ca2 0x9fa006c00f0002 0x11415c802b014e) (w 0x40c0128081020e 0x34003804d00ca 0xc2588651001e 0xe00580010226)) (q (w 0x19400181730331 0x6c400580010ca2 0x1e00580010ca2 0x332006c3290021) (w 0x40038255025e 0x362001c0030016 0x2405980a5001a 0xb425880030226))) (q (w 0x462001c0010026 0xc010853b0422 0x1424540038026 0x30002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h84 h86 h95 h107 h111 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1404,(R u63 (R u59 Z3019 59) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z400,Z1746,Z3591,Z400⟩,⟨Z701,(R u98 Z2157 98),Z3902,Z701⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2671 u50 50),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1469 u31 31) u61 61),Z3113,(R u65 Z129 65)⟩,⟨Z455,(R u98 Z1838 98),Z3680,Z455⟩,⟨(R u48 Z796 48),(R u107 Z2252 107),Z3945,(R u48 Z796 48)⟩,⟨Z1187,(R (R Z2752 u119 119) u125 125),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z232 65),Z1510,Z3318,(R u65 Z232 65)⟩,⟨Z565,Z1955,Z3762,Z565⟩,⟨Z962,(R u48 (R u45 Z2333 45) 48),Z4030,Z962⟩,⟨Z1228,(R (R Z2883 u55 55) u64 64),Z1228,Z1228⟩⟩,⟨⟨(R u39 Z316 39),Z1620,Z3488,(R u39 Z316 39)⟩,⟨Z618,(R (R Z2059 u103 103) u112 112),Z3849,Z618⟩,⟨(R u86 Z1053 86),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4075,(R u86 Z1053 86)⟩,⟨(R u59 Z1345 59),(R (R Z2960 u123 123) u125 125),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1412,(R u63 (R u59 Z3031 59) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z404,(R (R Z1795 u97 97) u103 103),Z3602,Z404⟩,⟨Z719,Z2166,Z3917,Z719⟩,⟨Z1141,Z2690,Z1141,Z1141⟩⟩,⟨⟨Z172,Z1478,(R (R Z3122 u123 123) u128 128),Z172⟩,⟨(R (R Z506 u66 66) u90 90),Z1852,Z3697,(R (R Z506 u66 66) u90 90)⟩,⟨Z817,(R u107 Z2259 107),Z3960,Z817⟩,⟨Z1199,(R (R Z2778 u22 22) u50 50),Z1199,Z1199⟩⟩,⟨⟨(R u65 Z239 65),(R u86 Z1528 86),Z3325,(R u65 Z239 65)⟩,⟨Z596,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3800,Z596⟩,⟨(R (R Z966 u81 81) u84 84),Z2375,Z4045,(R (R Z966 u81 81) u84 84)⟩,⟨Z1273,(R (R Z2907 u119 119) u128 128),Z1273,Z1273⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1631 u31 31) u64 64),Z3498,(R (R Z348 u79 79) u103 103)⟩,⟨(R u45 Z637 45),(R (R Z2088 u33 33) u43 43),Z3873,(R u45 Z637 45)⟩,⟨Z1063,(R u59 Z2608 59),Z4153,Z1063⟩,⟨Z1369,Z2965,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1430,(R u59 Z3074 59),(R u65 Z115 65)⟩,⟨(R u1 Z424 1),(R u34 Z1813 34),Z3617,(R u1 Z424 1)⟩,⟨Z723,(R u111 (R u107 Z2207 107) 111),Z3924,Z723⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2699 u84 84) u114 114),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z194,(R (R Z1496 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),Z194⟩,⟨Z541,(R u98 Z1932 98),Z3735,Z541⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R Z3966 u15 15) u79 79),(R (R Z827 u79 79) u112 112)⟩,⟨(R u86 Z1211 86),(R u86 Z2788 86),(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1535 86),Z3337,(R u86 Z281 86)⟩,⟨Z605,(R u48 (R u39 Z2016 39) 48),Z3808,Z605⟩,⟨(R u18 Z983 18),(R (R Z2379 u109 109) u112 112),Z4050,(R u18 Z983 18)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2912,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z378,(R (R Z1656 u95 95) u128 128),Z3536,Z378⟩,⟨Z652,(R u34 Z2119 34),Z3878,Z652⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2636,Z4157,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2992,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1444 u84 84) u90 90),(R u59 Z3081 59),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),(R u98 Z1828 98),Z3632,(R u65 Z446 65)⟩,⟨Z791,Z2223,Z3938,Z791⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1501,(R (R Z3225 u125 125) u128 128),(R u65 Z225 65)⟩,⟨(R u107 Z548 107),(R u98 Z1942 98),Z3756,(R u107 Z548 107)⟩,⟨Z917,(R (R (R u45 Z2302 45) u47 47) u61 61),(R (R Z3978 u15 15) u79 79),Z917⟩,⟨Z1218,(R u86 Z2795 86),Z1218,Z1218⟩⟩,⟨⟨(R u86 Z293 86),Z1542,Z3397,(R u86 Z293 86)⟩,⟨Z614,(R u48 Z2031 48),Z3827,Z614⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4063,(R (R Z1044 u17 17) u22 22)⟩,⟨(R u18 Z1299 18),Z2947,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z388,(R u98 Z1735 98),Z3553,Z388⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2145 98),Z3896,(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2646 u119 119) u123 123),Z4164,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1395,(R (R Z3013 u90 90) u114 114),Z1395,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1406,(R u63 (R u59 Z3023 59) 63),(R u65 Z24 65)⟩,⟨Z401,(R (R Z1770 u33 33) u43 43),Z3594,Z401⟩,⟨Z707,(R u98 Z2160 98),Z3903,Z707⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2678,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1470 u31 31) u61 61),(R (R Z3118 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R Z483 u2 2),(R u98 Z1839 98),Z3682,(R Z483 u2 2)⟩,⟨(R u48 Z797 48),(R u107 Z2253 107),Z3956,(R u48 Z797 48)⟩,⟨Z1190,Z2753,Z1190,Z1190⟩⟩,⟨⟨(R u65 Z233 65),Z1513,Z3319,(R u65 Z233 65)⟩,⟨Z581,(R u39 Z1962 39),Z3763,Z581⟩,⟨Z963,(R u45 Z2339 45),Z4034,Z963⟩,⟨(R Z1233 u84 84),(R (R Z2884 u55 55) u64 64),(R Z1233 u84 84),(R Z1233 u84 84)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1628 u31 31) u64 64),Z3489,(R u39 Z319 39)⟩,⟨(R u45 Z625 45),(R (R Z2061 u103 103) u112 112),Z3854,(R u45 Z625 45)⟩,⟨(R u86 Z1057 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4076,(R u86 Z1057 86)⟩,⟨(R u59 Z1350 59),(R (R Z2961 u123 123) u125 125),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1413,(R u63 (R u59 Z3036 59) 63),(R u1 Z92 1)⟩,⟨Z405,Z1799,Z3613,Z405⟩,⟨Z720,(R u111 (R u107 Z2197 107) 111),Z3918,Z720⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2695 u84 84) u114 114),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z185,Z1479,Z3177,Z185⟩,⟨(R (R Z509 u66 66) u90 90),(R u45 (R u39 Z1866 39) 45),Z3703,(R (R Z509 u66 66) u90 90)⟩,⟨Z820,Z2265,(R (R Z3963 u15 15) u79 79),Z820⟩,⟨Z1200,Z2781,Z1200,Z1200⟩⟩,⟨⟨Z244,Z1529,Z3327,Z244⟩,⟨Z597,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3801,Z597⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2376 u109 109) u112 112),Z4046,(R (R Z967 u81 81) u84 84)⟩,⟨Z1274,(R (R Z2909 u119 119) u128 128),Z1274,Z1274⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1649,Z3505,(R (R Z350 u79 79) u103 103)⟩,⟨(R u45 Z638 45),(R u107 Z2093 107),Z3874,(R u45 Z638 45)⟩,⟨Z1064,Z2623,Z4154,Z1064⟩,⟨Z1370,Z2966,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1439,(R u59 Z3075 59),(R u65 Z116 65)⟩,⟨(R u65 Z437 65),(R u34 Z1814 34),Z3618,(R u65 Z437 65)⟩,⟨Z777,(R u111 (R u107 Z2209 107) 111),Z3925,Z777⟩,⟨Z1158,(R (R Z2721 u55 55) u61 61),Z1158,Z1158⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1497 u95 95) u125 125),Z3220,(R u1 Z205 1)⟩,⟨(R u107 Z542 107),(R u98 Z1936 98),Z3738,(R u107 Z542 107)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R u45 Z2298 45) u47 47),(R (R Z3975 u15 15) u79 79),(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1212 86),(R u86 Z2789 86),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1536,Z3339,(R u86 Z283 86)⟩,⟨Z608,(R u48 (R u39 Z2019 39) 48),Z3817,Z608⟩,⟨(R u18 Z984 18),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4059,(R u18 Z984 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u59 Z2915 59),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z381,(R (R Z1657 u95 95) u128 128),Z3538,Z381⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z2125 34),Z3879,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2641 u119 119) u123 123),Z4158,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2994,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1446 u84 84) u90 90),Z3085,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R u98 Z1829 98),Z3642,(R u65 Z449 65)⟩,⟨(R u48 Z792 48),(R u48 Z2241 48),Z3939,(R u48 Z792 48)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1503,(R (R Z3226 u125 125) u128 128),(R u65 Z226 65)⟩,⟨(R u107 Z554 107),(R u98 Z1943 98),Z3758,(R u107 Z554 107)⟩,⟨(R Z941 u17 17),Z2329,(R (R Z3979 u15 15) u79 79),(R Z941 u17 17)⟩,⟨(R u86 Z1222 86),(R u86 Z2799 86),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨Z300,(R u86 Z1546 86),Z3417,Z300⟩,⟨Z615,Z2053,Z3829,Z615⟩,⟨(R (R Z1048 u17 17) u22 22),Z2488,Z4064,(R (R Z1048 u17 17) u22 22)⟩,⟨(R u18 Z1302 18),Z2948,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z394,(R u98 Z1736 98),Z3560,Z394⟩,⟨Z671,(R u98 Z2148 98),(R (R Z3897 u15 15) u79 79),Z671⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2647,Z4167,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1399,(R (R Z3015 u90 90) u114 114),Z1399,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1407,(R u63 (R u59 Z3025 59) 63),(R u65 Z25 65)⟩,⟨Z402,(R u107 Z1780 107),Z3595,Z402⟩,⟨Z713,(R u98 Z2161 98),Z3914,Z713⟩,⟨(R u86 Z1126 86),Z2679,(R u86 Z1126 86),(R u86 Z1126 86)⟩⟩,⟨⟨Z139,(R (R Z1471 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),Z139⟩,⟨Z486,(R u98 Z1841 98),Z3686,Z486⟩,⟨Z814,(R u107 Z2257 107),Z3957,Z814⟩,⟨Z1191,Z2755,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z237 65),Z1516,Z3321,(R u65 Z237 65)⟩,⟨Z593,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3764,Z593⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2345 48),Z4035,(R (R Z964 u81 81) u84 84)⟩,⟨Z1235,Z2904,Z1235,Z1235⟩⟩,⟨⟨Z329,(R (R Z1629 u31 31) u64 64),Z3493,Z329⟩,⟨(R u45 Z627 45),(R (R Z2062 u103 103) u112 112),Z3866,(R u45 Z627 45)⟩,⟨(R u86 Z1058 86),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4077,(R u86 Z1058 86)⟩,⟨(R u59 Z1356 59),(R Z2962 u123 123),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1426,Z3071,(R u1 Z100 1)⟩,⟨(R u1 Z415 1),(R u34 Z1802 34),Z3614,(R u1 Z415 1)⟩,⟨Z721,(R u111 (R u107 Z2201 107) 111),(R (R Z3919 u15 15) u79 79),Z721⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2696 u84 84) u114 114),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1490,(R (R Z3198 u61 61) u64 64),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3725,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z825 u79 79) u112 112),Z2269,(R (R Z3964 u15 15) u79 79),(R (R Z825 u79 79) u112 112)⟩,⟨Z1202,Z2782,Z1202,Z1202⟩⟩,⟨⟨Z275,Z1530,Z3328,Z275⟩,⟨Z598,Z2011,Z3803,Z598⟩,⟨(R u18 Z972 18),(R (R Z2377 u109 109) u112 112),Z4048,(R u18 Z972 18)⟩,⟨Z1277,(R (R Z2910 u119 119) u128 128),Z1277,Z1277⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1654 u95 95) u128 128),Z3517,(R (R Z351 u79 79) u103 103)⟩,⟨(R Z639 u15 15),(R u107 Z2106 107),Z3875,(R Z639 u15 15)⟩,⟨Z1065,Z2624,Z4155,Z1065⟩,⟨Z1381,Z2978,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1441 u84 84) u90 90),(R u59 Z3079 59),(R u65 Z117 65)⟩,⟨(R u65 Z440 65),(R u98 Z1826 98),Z3619,(R u65 Z440 65)⟩,⟨Z789,(R u111 (R u107 Z2214 107) 111),Z3935,Z789⟩,⟨Z1167,(R (R Z2722 u55 55) u61 61),Z1167,Z1167⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1499 u95 95) u125 125),Z3222,(R u1 Z206 1)⟩,⟨Z546,(R u98 Z1937 98),Z3739,Z546⟩,⟨(R u18 Z891 18),(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R Z3976 u15 15) u79 79),(R u18 Z891 18)⟩,⟨Z1216,Z2793,Z1216,Z1216⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1540 86),Z3341,(R u86 Z287 86)⟩,⟨Z610,(R u48 (R u39 Z2020 39) 48),Z3823,Z610⟩,⟨Z1023,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4060,Z1023⟩,⟨(R (R Z1286 u81 81) u90 90),(R u59 Z2928 59),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z384,(R u34 Z1719 34),Z3542,Z384⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z2131 34),Z3881,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2642 u119 119) u123 123),Z4160,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2997,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1447,Z3111,(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R u98 Z1836 98),Z3644,(R u65 Z450 65)⟩,⟨(R u48 Z793 48),(R u48 Z2242 48),(R (R Z3940 u15 15) u79 79),(R u48 Z793 48)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1504,(R (R Z3227 u125 125) u128 128),(R u65 Z227 65)⟩,⟨(R u107 Z558 107),(R u98 Z1948 98),Z3759,(R u107 Z558 107)⟩,⟨Z960,(R u48 (R u45 Z2331 45) 48),(R (R Z3980 u15 15) u79 79),Z960⟩,⟨(R u86 Z1223 86),(R (R Z2880 u55 55) u64 64),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1549 u90 90),Z3445,(R u39 Z307 39)⟩,⟨Z616,Z2056,Z3830,Z616⟩,⟨(R u86 Z1051 86),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4073,(R u86 Z1051 86)⟩,⟨(R u18 Z1303 18),Z2958,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z396,(R u98 Z1739 98),Z3579,Z396⟩,⟨Z694,(R u98 Z2151 98),Z3900,Z694⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2652,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1400,(R (R Z3016 u90 90) u114 114),Z1400,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1411,(R u63 (R u59 Z3029 59) 63),(R u65 Z28 65)⟩,⟨Z403,(R u107 Z1792 107),Z3596,Z403⟩,⟨Z718,(R u98 Z2163 98),Z3916,Z718⟩,⟨Z1129,Z2681,Z1129,Z1129⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1473 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R Z165 u2 2)⟩,⟨Z498,Z1850,Z3688,Z498⟩,⟨Z815,(R u107 Z2258 107),Z3959,Z815⟩,⟨Z1192,Z2761,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z238 65),(R Z1525 u22 22),Z3323,(R u65 Z238 65)⟩,⟨Z594,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3774,Z594⟩,⟨(R (R Z965 u81 81) u84 84),Z2374,Z4044,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1259 u17 17),(R (R Z2906 u119 119) u128 128),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z332,(R (R Z1630 u31 31) u64 64),Z3496,Z332⟩,⟨(R u45 Z628 45),Z2064,Z3868,(R u45 Z628 45)⟩,⟨(R u86 Z1059 86),Z2594,Z4078,(R u86 Z1059 86)⟩,⟨(R Z1362 u31 31),(R (R Z2964 u123 123) u125 125),(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1427,(R u59 Z3073 59),(R u1 Z101 1)⟩,⟨(R u1 Z423 1),(R u34 Z1810 34),Z3615,(R u1 Z423 1)⟩,⟨Z722,(R u111 (R u107 Z2203 107) 111),Z3923,Z722⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2697 u84 84) u114 114),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R (R Z191 u66 66) u84 84)⟩,⟨Z520,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3733,Z520⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2275 u112 112),(R (R Z3965 u15 15) u79 79),(R (R Z826 u79 79) u112 112)⟩,⟨(R u86 Z1210 86),(R u86 Z2783 86),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨(R u86 Z276 86),(R u86 Z1534 86),Z3335,(R u86 Z276 86)⟩,⟨Z603,(R u48 (R u39 Z2013 39) 48),Z3806,Z603⟩,⟨(R u18 Z981 18),(R (R Z2378 u109 109) u112 112),Z4049,(R u18 Z981 18)⟩,⟨Z1280,(R Z2911 u128 128),Z1280,Z1280⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1655 u95 95) u128 128),Z3525,(R (R Z352 u79 79) u103 103)⟩,⟨Z650,(R (R Z2115 u97 97) u109 109),Z3877,Z650⟩,⟨Z1069,Z2630,Z4156,Z1069⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2989 u50 50),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1442 u84 84) u90 90),(R u59 Z3080 59),(R u65 Z118 65)⟩,⟨(R u65 Z443 65),(R u98 Z1827 98),Z3620,(R u65 Z443 65)⟩,⟨(R u48 Z790 48),(R (R u107 Z2220 107) u123 123),Z3936,(R u48 Z790 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),Z1500,(R (R Z3224 u125 125) u128 128),(R u1 Z211 1)⟩,⟨(R u107 Z547 107),(R u98 Z1938 98),Z3741,(R u107 Z547 107)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R Z3977 u15 15) u79 79),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1217,(R u86 Z2794 86),Z1217,Z1217⟩⟩,⟨⟨(R u86 Z289 86),(R u86 Z1541 86),Z3352,(R u86 Z289 86)⟩,⟨Z613,(R u39 Z2021 39),Z3826,Z613⟩,⟨Z1038,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4061,Z1038⟩,⟨(R u18 Z1290 18),Z2946,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z386,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3543,Z386⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z2132 34),Z3895,(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2645 u119 119) u123 123),Z4163,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1394,Z3003,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1455,Z3112,(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),Z3651,(R u65 Z452 65)⟩,⟨(R u48 Z795 48),(R Z2247 u43 43),Z3944,(R u48 Z795 48)⟩,⟨Z1182,(R (R Z2750 u119 119) u125 125),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1507,Z3317,(R u65 Z231 65)⟩,⟨(R Z559 u79 79),(R u98 Z1949 98),Z3761,(R Z559 u79 79)⟩,⟨Z961,(R u48 (R u45 Z2332 45) 48),Z4019,Z961⟩,⟨(R u86 Z1224 86),(R (R Z2881 u55 55) u64 64),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨(R u39 Z310 39),Z1606,Z3458,(R u39 Z310 39)⟩,⟨Z617,(R (R Z2058 u103 103) u112 112),Z3831,Z617⟩,⟨(R u86 Z1052 86),Z2525,Z4074,(R u86 Z1052 86)⟩,⟨Z1341,(R (R Z2959 u123 123) u125 125),Z1341,Z1341⟩⟩,⟨⟨Z397,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3589,Z397⟩,⟨Z698,(R u98 Z2154 98),Z3901,Z698⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2665,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1401,(R (R Z3017 u90 90) u114 114),Z1401,Z1401⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
