import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2576914 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133602945179827) (lf 4501428942933745877066) (lf 136349911810076)) (node (lf 2951695242168969052168) (lf 12685041819) (lf 15906726059) (lf 15436636262)) (node (lf 1270030489893355530) (lf 127007083520135) (lf 136905641320661) (lf 1270030489893355530)) (node (lf 15637815465) (lf 132505178579089) (lf 778303) (lf 15637815465))) (node (node (lf 10134610055) (lf 12685058197) (lf 14832836817) (lf 15704809578)) (node (lf 14161207443) (lf 12685058205) (lf 1135037413930401964) (lf 138552290541646)) (node (lf 990895282651873428) (lf 14564270217) (lf 7986896983) (lf 990895282651873428)) (node (lf 15906218155) (lf 1089988771796639938) (lf 3178821) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 101167352037526) (lf 531481937547378758) (lf 133052584837166)) (node (lf 10268893331) (lf 4722659250934311747616) (lf 508966138500743216) (lf 16107044965)) (node (lf 1368227) (lf 14832771277) (lf 136905574121656) (lf 1368227)) (node (lf 97318524477583) (lf 4353854988144777773126) (lf 128652524994576) (lf 97318524477583))) (node (node (lf 918828891648401546) (lf 136901614297257) (lf 136905372803303) (lf 12885450816)) (node (lf 1253401) (lf 11953940565911115726914) (lf 4501537041969656250418) (lf 138555109113976)) (node (lf 127005875314855) (lf 14027448463) (lf 139104664527037) (lf 127005875314855)) (node (lf 106114751783081) (lf 66526426767385) (lf 131951596797976) (lf 106114751783081)))) (node (node (node (lf 1597575) (lf 16308953267) (lf 1810525) (lf 12214255651)) (node (lf 114910844559497) (lf 12617924778) (lf 1941613) (lf 16107724912)) (node (lf 10537361555) (lf 7896134315035445444742) (lf 139104933028053) (lf 10537361555)) (node (lf 1400875) (lf 16174948497) (lf 8658067521) (lf 1400875))) (node (node (lf 13355901063) (lf 1499191) (lf 1769680) (lf 16644333688)) (node (lf 7748434236364146507923) (lf 16980091037) (lf 1974479) (lf 131955757547606)) (node (lf 10335993998) (lf 50033081294923) (lf 7986667575) (lf 10335993998)) (node (lf 12684992653) (lf 1744981) (lf 3187075) (lf 12684992653))) (node (node (lf 10403045515) (lf 35737953558553) (lf 15638257891) (lf 12214362166)) (node (lf 14429659287) (lf 106115557171377) (lf 16175177905) (lf 133056342933606)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 8389615723) (lf 10773348927599370633250)) (node (lf 11745452199) (lf 119311441748167) (lf 138548129792016) (lf 11745452199))) (node (node (lf 43433863553039) (lf 136901614280857) (lf 136905372803241) (lf 12885639232)) (node (lf 101715094462613) (lf 1679561) (lf 133605898215603) (lf 101715094462613)) (node (lf 127005875298439) (lf 936862535504150670) (lf 139104597409980) (lf 127005875298439)) (node (lf 132504104607917) (lf 14564384969) (lf 10940022812) (lf 132504104607917)))) (node (node (node (lf 1335443) (lf 1482805) (lf 14832803997) (lf 1597603)) (node (lf 936845489248256136) (lf 11946770586) (lf 139104396091627) (lf 16913031292)) (node (lf 1286173) (lf 14027399367) (lf 1117027414004367540) (lf 1286173)) (node (lf 11611234443) (lf 47834460741651) (lf 3162371) (lf 11611234443))) (node (node (lf 84122371432583) (lf 4353710854812276670486) (lf 133606435250403) (lf 13087653934)) (node (lf 99516339626131) (lf 139101174472877) (lf 1925295) (lf 827482)) (node (lf 1228942) (lf 113813212455051) (lf 4722911483303528562744) (lf 1228942)) (node (lf 1433647) (lf 16443416787) (lf 95667175669776) (lf 1433647))) (node (node (lf 13624369291) (lf 66524816023577) (lf 15504007335) (lf 12214550582)) (node (lf 12282159251) (lf 12953551024) (lf 132507057856721) (lf 133056611369066)) (node (lf 1417385) (lf 423382350740144198) (lf 8255266907) (lf 1417385)) (node (lf 1450033) (lf 118761685926086) (lf 100065759117336) (lf 1450033))) (node (node (lf 13892722831) (lf 136901614182553) (lf 1117024664621220008) (lf 133053792796736)) (node (lf 119309428007061) (lf 1630279) (lf 1099011914909499570) (lf 119309428007061)) (node (lf 8486322024707295297670) (lf 44535523123217) (lf 1056887) (lf 8486322024707295297670)) (node (lf 132503030800529) (lf 119311441666201) (lf 13087506460) (lf 132503030800529)))) (node (node (node (lf 9597689991) (lf 16443154611) (lf 1135028616360984732) (lf 737315)) (node (lf 10403094675) (lf 12953559221) (lf 139104396091597) (lf 128656685744206)) (node (lf 121508719730843) (lf 14564335817) (lf 8121147495) (lf 121508719730843)) (node (lf 15771984011) (lf 63228026183699) (lf 3326241) (lf 15771984011))) (node (node (lf 110512261177481) (lf 100617327796375) (lf 860261) (lf 11677769774)) (node (lf 954862087519248530) (lf 4362592303) (lf 1080992568866095278) (lf 16241279066)) (node (lf 35736342732817) (lf 1053955576127045770) (lf 136905641238713) (lf 35736342732817)) (node (lf 279249018239107086) (lf 16443482325) (lf 113259361976336) (lf 279249018239107086))) (node (node (lf 95117487743115) (lf 106115288719529) (lf 66528037642343) (lf 131953610063926)) (node (lf 14429642887) (lf 1630403) (lf 1990771) (lf 136355548954736)) (node (lf 1368103) (lf 114912858300615) (lf 4722929499901061333052) (lf 1368103)) (node (lf 62125695688721) (lf 118761685827734) (lf 117657945423896) (lf 62125695688721))) (node (node (lf 13892706439) (lf 9150418326558640242840) (lf 549498535348551722) (lf 14362001475)) (node (lf 972878684850667668) (lf 118211393167559) (lf 68727597867123) (lf 972878684850667668)) (node (lf 12416524455) (lf 16174948559) (lf 1007711) (lf 12416524455)) (node (lf 8855301943827497320592) (lf 16711885001) (lf 126454307012636) (lf 8855301943827497320592))))) (node (node (node (node (lf 1138823) (lf 12148170899) (lf 4501428942933745877018) (lf 138548935098396)) (node (lf 97316511015053) (lf 12684976283) (lf 130307900334251) (lf 15704342595)) (node (lf 10537361555) (lf 127008023109831) (lf 136905641320629) (lf 10537361555)) (node (lf 12416524425) (lf 16174948553) (lf 576527830432333886) (lf 12416524425))) (node (node (lf 11208351879) (lf 16443220149) (lf 14765719760) (lf 16107044899)) (node (lf 12013756563) (lf 16980091061) (lf 1135039063399170220) (lf 14362034262)) (node (lf 990895282651873420) (lf 15638012041) (lf 7986896951) (lf 990895282651873420)) (node (lf 12685025453) (lf 963886882651390098) (lf 3342661) (lf 12685025453))) (node (node (lf 9597722763) (lf 100617260679318) (lf 531481937547378726) (lf 136351119769646)) (node (lf 118207768879251) (lf 4722659250934311682080) (lf 576522881958805552) (lf 16912449637)) (node (lf 1400995) (lf 15906513101) (lf 136905573990584) (lf 1400995)) (node (lf 11879702695) (lf 4353854988144777773078) (lf 131951059927056) (lf 11879702695))) (node (node (lf 918828892453707914) (lf 136901614297241) (lf 136904835915977) (lf 13087801408)) (node (lf 31337759285257) (lf 1646787) (lf 134706483716307) (lf 31337759285257)) (node (lf 100617059360903) (lf 13893198023) (lf 139104664395965) (lf 100617059360903)) (node (lf 106114751783057) (lf 14564384981) (lf 133051108442136) (lf 106114751783057)))) (node (node (node (lf 1204363) (lf 133602945163411) (lf 68725718605853) (lf 12215148598)) (node (lf 792713258540826760) (lf 12617924762) (lf 68727060930667) (lf 16241942642)) (node (lf 10537361547) (lf 8486430125394151096454) (lf 139104933028021) (lf 10537361547)) (node (lf 58827026571307) (lf 8855378520966094717072) (lf 8658034801) (lf 58827026571307))) (node (node (lf 13356032135) (lf 4353710855362368127014) (lf 14765719760) (lf 16912769148)) (node (lf 15944596496403) (lf 106115557138589) (lf 1974447) (lf 133055269191766)) (node (lf 10335993998) (lf 58829979639883) (lf 2039929) (lf 10335993998)) (node (lf 15906349229) (lf 4280059004650550607892) (lf 83572547584016) (lf 15906349229))) (node (node (lf 11476787339) (lf 66524816023607) (lf 128108608643271) (lf 13087719478)) (node (lf 100615582834823) (lf 106115490054320) (lf 16175145169) (lf 136354877866086)) (node (lf 1384611) (lf 15906480269) (lf 8389615707) (lf 1384611)) (node (lf 11745452175) (lf 119311441748119) (lf 85772107743256) (lf 11745452175))) (node (node (lf 9731956875) (lf 106115288604825) (lf 136904835670185) (lf 126456722931776)) (node (lf 119307280507029) (lf 1745097) (lf 134156727894226) (lf 119307280507029)) (node (lf 6715398561535624495238) (lf 1712209) (lf 139104597278908) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 16711885015) (lf 95667980976156) (lf 132503030833297)))) (node (node (node (lf 1597587) (lf 12416622771) (lf 16980353229) (lf 13825761358)) (node (lf 936845489248239752) (lf 1548349) (lf 132507057873101) (lf 117661569302606)) (node (lf 3394471143134332141580) (lf 14564270279) (lf 1135041812513849524) (lf 3394471143134332141580)) (node (lf 15772000427) (lf 63228026200147) (lf 3227907) (lf 15772000427))) (node (node (lf 92919001325703) (lf 101717107957927) (lf 1053968771877191842) (lf 113261375242286)) (node (lf 117108525703317) (lf 139101174472861) (lf 1892559) (lf 15435874394)) (node (lf 10335993998) (lf 1053955576194228418) (lf 4722911483303528431672) (lf 10335993998)) (node (lf 279249568330498086) (lf 14832836821) (lf 100065222246416) (lf 279249568330498086))) (node (node (lf 13624500363) (lf 106115288719541) (lf 15503777959) (lf 12214640694)) (node (lf 14429642899) (lf 12953518256) (lf 132507057660081) (lf 136355146301546)) (node (lf 1482921) (lf 423382350740144142) (lf 2072701) (lf 1482921)) (node (lf 62125695688745) (lf 972895731106496662) (lf 105563317338136) (lf 62125695688745))) (node (node (lf 11745222795) (lf 7084382990303170461848) (lf 1925227) (lf 136352327729216)) (node (lf 119309428007049) (lf 56630151028807) (lf 1099011914909499570) (lf 119309428007049)) (node (lf 1384489) (lf 62127843434513) (lf 1056863) (lf 1384489)) (node (lf 132504104607889) (lf 136903762043033) (lf 113260167282716) (lf 132504104607889)))) (node (node (node (lf 10134560903) (lf 12685090997) (lf 6376087639) (lf 1335386)) (node (lf 14161191059) (lf 12953559213) (lf 139104396091565) (lf 131955220676686)) (node (lf 121508719730837) (lf 15638077641) (lf 8121147479) (lf 121508719730837)) (node (lf 8633859947400709554314) (lf 133605092925651) (lf 3178789) (lf 8633859947400709554314))) (node (node (lf 110512261243017) (lf 828762948696850582) (lf 893029) (lf 126455514972206)) (node (lf 954862087519273109) (lf 4228309039) (lf 1974385) (lf 16643981402)) (node (lf 35736342700049) (lf 1679437) (lf 136905641107641) (lf 35736342700049)) (node (lf 97318524510375) (lf 14832803989) (lf 117657408552976) (lf 97318524510375))) (node (node (lf 95118293049483) (lf 106115288719513) (lf 66528037642313) (lf 133053121708086)) (node (lf 14429905047) (lf 1663171) (lf 4501537042520553046098) (lf 138554572243056)) (node (lf 56628540203047) (lf 14027448523) (lf 4722929499901061201980) (lf 56628540203047)) (node (lf 62126769446953) (lf 118211594469526) (lf 10201284632) (lf 62126769446953))) (node (node (lf 13892968591) (lf 9150449853405433495704) (lf 549498535348355114) (lf 14362894422)) (node (lf 972878684850667656) (lf 113812943986823) (lf 68727597867093) (lf 972878684850667656)) (node (lf 15637749927) (lf 14027448465) (lf 1007679) (lf 15637749927)) (node (lf 8855301943827497287824) (lf 14564270233) (lf 128653330300956) (lf 8855301943827497287824))))) (node (node (node (node (lf 1204359) (lf 16308936883) (lf 4501428942933745811482) (lf 11677319203)) (node (lf 97316511015049) (lf 12013887643) (lf 15772442795) (lf 15705071722)) (node (lf 10537361547) (lf 118211393151111) (lf 139104664576213) (lf 10537361547)) (node (lf 15637881001) (lf 14027399313) (lf 8658067577) (lf 15637881001))) (node (node (lf 13355835527) (lf 16443154581) (lf 1802456) (lf 16107462768)) (node (lf 14161240211) (lf 12684992669) (lf 1974507) (lf 126458199326806)) (node (lf 990895282651824268) (lf 8560262142083443769480) (lf 7986798679) (lf 990895282651824268)) (node (lf 11879686285) (lf 1089987672217763986) (lf 3342697) (lf 11879686285))) (node (node (lf 10403029131) (lf 1515577) (lf 531481937547149350) (lf 138550143057966)) (node (lf 10268893319) (lf 4722659250934043246624) (lf 576522881690370096) (lf 128658296356966)) (node (lf 1466531) (lf 14027432077) (lf 136904768684216) (lf 1466531)) (node (lf 11879702671) (lf 4353854988144777674774) (lf 133050571571216) (lf 11879702671))) (node (node (lf 1171471) (lf 106115288703129) (lf 136904835915945) (lf 113262583201856)) (node (lf 3246879176145877778452) (lf 1679555) (lf 134706483716275) (lf 3246879176145877778452)) (node (lf 127005875364007) (lf 13893197967) (lf 139104127525053) (lf 127005875364007)) (node (lf 132504104607919) (lf 136903762043093) (lf 136349643374616) (lf 132504104607919)))) (node (node (node (lf 1335435) (lf 16308920467) (lf 68725718556701) (lf 12885426211)) (node (lf 936828446616682632) (lf 12617859226) (lf 68727060930637) (lf 16644595832)) (node (lf 1269907) (lf 8486466154191170060422) (lf 136905641074869) (lf 1269907)) (node (lf 58827026554891) (lf 1728595) (lf 8658034753) (lf 58827026554891))) (node (node (lf 13745036271623) (lf 4353710855362368126998) (lf 1859683) (lf 100067235512366)) (node (lf 46731190542357) (lf 139101174472885) (lf 1925351) (lf 136353804124246)) (node (lf 1261718) (lf 50033081278475) (lf 66528306077753) (lf 1261718)) (node (lf 15906218125) (lf 14564368595) (lf 85771570872336) (lf 15906218125))) (node (node (lf 13624270987) (lf 66524279136281) (lf 15638257863) (lf 113261912113206)) (node (lf 118207768879239) (lf 106115490054320) (lf 16175145137) (lf 138553901154406)) (node (lf 1417379) (lf 1695823) (lf 8255332459) (lf 1417379)) (node (lf 11745419407) (lf 119311441649815) (lf 10939990040) (lf 11745419407))) (node (node (lf 9731956871) (lf 136902151184553) (lf 1080992019110232232) (lf 128655746220096)) (node (lf 101715094462601) (lf 1745101) (lf 134156727894194) (lf 101715094462601)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 139104060407996) (lf 8486285992611741450374)) (node (lf 106114751733905) (lf 14564384921) (lf 100066027552796) (lf 106114751733905)))) (node (node (node (lf 873787397950750854) (lf 12685058227) (lf 14832738461) (lf 14362001443)) (node (lf 3422773267) (lf 68723839311901) (lf 139104127639757) (lf 13825163342)) (node (lf 103914386186389) (lf 15638012103) (lf 1135043461982617780) (lf 103914386186389)) (node (lf 11745452171) (lf 63228026216531) (lf 3350935) (lf 11745452171))) (node (node (lf 110511187370119) (lf 101717107957911) (lf 1089997568896155810) (lf 117659421818926)) (node (lf 954848893111279762) (lf 9298023808193998979228) (lf 1892527) (lf 15704342618)) (node (lf 18143888220177) (lf 927853687049044106) (lf 4722911483302723125304) (lf 18143888220177)) (node (lf 279249568330498062) (lf 16443449557) (lf 105562780467216) (lf 279249568330498062))) (node (node (lf 15944059559947) (lf 101717107974297) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 118209782145171) (lf 614467) (lf 132506789224625) (lf 138554169589866)) (node (lf 1482925) (lf 423382350740111374) (lf 70926889492573) (lf 1482925)) (node (lf 35737416622097) (lf 118761685926038) (lf 13087473688) (lf 35737416622097))) (node (node (lf 13892706443) (lf 9150449853405433594024) (lf 59930564976683) (lf 138551351017536)) (node (lf 828746454143238280) (lf 56630687948871) (lf 133605831098546) (lf 828746454143238280)) (node (lf 7046897705) (lf 14027448525) (lf 1056831) (lf 7046897705)) (node (lf 7084346957107568115856) (lf 16711885013) (lf 117658213859356) (lf 7084346957107568115856)))) (node (node (node (lf 11208302727) (lf 12416622741) (lf 6376087631) (lf 15436374118)) (node (lf 10403111059) (lf 12953559197) (lf 139104127393965) (lf 133054732320846)) (node (lf 846763051944411276) (lf 14027399305) (lf 8121147447) (lf 846763051944411276)) (node (lf 11879686315) (lf 118211795902611) (lf 3326245) (lf 11879686315))) (node (node (lf 756688309946753158) (lf 101167352135846) (lf 1892455) (lf 128654538260526)) (node (lf 1237015) (lf 1581121) (lf 576522881959002192) (lf 16912449626)) (node (lf 1297071879269580816) (lf 14027432139) (lf 136904835801273) (lf 1297071879269580816)) (node (lf 97318524510351) (lf 16443416725) (lf 9664413712) (lf 97318524510351))) (node (node (lf 95118293082253) (lf 136902151184567) (lf 66528037642281) (lf 136351656640566)) (node (lf 118209782145159) (lf 1728707) (lf 4501537042520553046066) (lf 136355683172466)) (node (lf 100617059377319) (lf 14027448519) (lf 4722929499900524331068) (lf 100617059377319)) (node (lf 62126769446929) (lf 1777753) (lf 126454038577176) (lf 62126769446929))) (node (node (lf 7600842263877932630150) (lf 9150449853405299277976) (lf 549497984988561450) (lf 737347)) (node (lf 972878684850651272) (lf 127008023060679) (lf 68727597867061) (lf 972878684850651272)) (node (lf 12416589993) (lf 16174948557) (lf 974943) (lf 12416589993)) (node (lf 1466419) (lf 16711884953) (lf 131951865233436) (lf 1466419))))) (node (node (node (node (lf 1335431) (lf 12282388627) (lf 4501428942383386017818) (lf 11678277678)) (node (lf 114908697059465) (lf 103366039781530) (lf 1062978719843958954) (lf 16107044931)) (node (lf 1286299) (lf 127008023044231) (lf 139104664576181) (lf 1286299)) (node (lf 15637749897) (lf 132505178546321) (lf 8658067569) (lf 15637749897))) (node (node (lf 11208417415) (lf 9002857885867424759956) (lf 1802448) (lf 16241680498)) (node (lf 14161436819) (lf 16980091053) (lf 1974503) (lf 128657222615126)) (node (lf 10403111055) (lf 1663051) (lf 7986798647) (lf 10403111055)) (node (lf 15906250925) (lf 1089988771729391762) (lf 3252619) (lf 15906250925))) (node (node (lf 13624254603) (lf 31339772813337) (lf 531481387455791142) (lf 105565330604086)) (node (lf 12282175639) (lf 4722659249834531618848) (lf 16175177937) (lf 131956831289446)) (node (lf 1859747) (lf 15906611405) (lf 8389615731) (lf 1859747)) (node (lf 96218744414351) (lf 4353854987594686316566) (lf 136349106503696) (lf 96218744414351))) (node (node (lf 43431850270727) (lf 136902151184565) (lf 136905372803273) (lf 117660629778496)) (node (lf 3246879176145877778440) (lf 1745091) (lf 134706483585203) (lf 3246879176145877778440)) (node (lf 127005338427527) (lf 13893165199) (lf 139104597410012) (lf 127005338427527)) (node (lf 106114751766673) (lf 119311441764505) (lf 138548666662936) (lf 106114751766673)))) (node (node (node (lf 1597579) (lf 8929043885775664726162) (lf 16980353237) (lf 12886237248)) (node (lf 936845489248256140) (lf 103366039781530) (lf 68727060930605) (lf 16912449603)) (node (lf 1269899) (lf 1646665) (lf 1135043461982863540) (lf 1269899)) (node (lf 11745468587) (lf 50033618231379) (lf 8657969217) (lf 11745468587))) (node (node (lf 40133852274697) (lf 4353710855362368028694) (lf 63229100089443) (lf 105564793733166)) (node (lf 86321931657363) (lf 106115557073053) (lf 1925327) (lf 138552827412566)) (node (lf 1261710) (lf 129206509478091) (lf 4722911483303528562776) (lf 1261710)) (node (lf 8707709976289488486540) (lf 14832804051) (lf 10939924496) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 66524816023593) (lf 15504007367) (lf 117659958689846)) (node (lf 118209782161559) (lf 12953551032) (lf 16174948529) (lf 131957099724906)) (node (lf 1482915) (lf 44535523139655) (lf 8255332443) (lf 1482915)) (node (lf 792729753094504590) (lf 118211661586583) (lf 95667712540696) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 136902151184537) (lf 1117020816129196200) (lf 131954281152576)) (node (lf 119309428007063) (lf 116561924391106) (lf 134156727763122) (lf 119309428007063)) (node (lf 8486322021408760414342) (lf 62127843434569) (lf 1056891) (lf 8486322021408760414342)) (node (lf 132504104607913) (lf 136903762043081) (lf 105563585773596) (lf 132504104607913)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 16980353181) (lf 14362632278)) (node (lf 10134659219) (lf 68723570745373) (lf 139104127639725) (lf 126457662455886)) (node (lf 121506572230805) (lf 13490512009) (lf 8121147507) (lf 121506572230805)) (node (lf 15772016811) (lf 50033618214931) (lf 3244315) (lf 15772016811))) (node (node (lf 92919001391241) (lf 101717107859607) (lf 1089999767919411362) (lf 11677679662)) (node (lf 954862087250813074) (lf 4362592311) (lf 1695919) (lf 16107044954)) (node (lf 35736342732825) (lf 1053954476615417994) (lf 136905641238745) (lf 35736342732825)) (node (lf 279249568330465294) (lf 14564368533) (lf 13087408144) (lf 279249568330465294))) (node (node (lf 24740957921293) (lf 136901614297269) (lf 1908841) (lf 128655075131446)) (node (lf 12282159239) (lf 680003) (lf 1085497268139327664) (lf 133057014022256)) (node (lf 98967590600866) (lf 423381800648753166) (lf 4722929499901061333084) (lf 98967590600866)) (node (lf 62126769446959) (lf 972895731106496662) (lf 113259898847256) (lf 62126769446959))) (node (node (lf 11745222791) (lf 9150449853405433594008) (lf 549498535348551754) (lf 13826023502)) (node (lf 972861642219094152) (lf 56630151012359) (lf 2007157) (lf 972861642219094152)) (node (lf 11879653543) (lf 14027448521) (lf 1007735) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 14564368537) (lf 10469720092) (lf 8855234388183685070992)))) (node (node (node (lf 13355786375) (lf 16443187381) (lf 6376054863) (lf 15704342563)) (node (lf 12013723795) (lf 16980123837) (lf 1080994218401956012) (lf 136353267253326)) (node (lf 990878240020267148) (lf 15638143177) (lf 7986896999) (lf 990878240020267148)) (node (lf 12684992683) (lf 133605092909203) (lf 3350935) (lf 12684992683))) (node (node (lf 900812294115631238) (lf 101167352135830) (lf 57731273252903) (lf 131953073193006)) (node (lf 47832447000599) (lf 4722659250934311747632) (lf 576522881959002160) (lf 15704342629)) (node (lf 352291) (lf 14832738507) (lf 136905574121688) (lf 352291)) (node (lf 11879702699) (lf 1761367) (lf 126453501706256) (lf 11879702699))) (node (node (lf 918820095555379338) (lf 101717107875993) (lf 108807751456828358694338600) (lf 138550679928886)) (node (lf 7896026202252887867526) (lf 1859779) (lf 4501537042520552914994) (lf 138554706460786)) (node (lf 100616656707719) (lf 114912858267791) (lf 139104664527069) (lf 100616656707719)) (node (lf 106114751783085) (lf 66526426882073) (lf 128653061865496) (lf 106114751783085))) (node (node (lf 1187857) (lf 12685041835) (lf 15906726115) (lf 1597530)) (node (lf 1269787) (lf 118210990497927) (lf 139104933028083) (lf 1269787)) (node (lf 11879653513) (lf 14027432081) (lf 974911) (lf 11879653513)) (node (lf 12282405043) (lf 9150562459341049888920) (lf 133051376877596) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8e0ec81dd0c5d 0x1b8c2d881d70b69 0x1b9618c82ee8dc7 0x1312373c5190881) (w 0x75416246e98dc6 0x1bb60ee82c48dd7 0xbba377c0ff0515 0x146429746f187e2)) (q (w 0xadc31646f388b2 0x5e411f46f58572 0xadc125822a8def 0x1bee19e86e48df3) (w 0xa2237ec15b0365 0x75c16246ff8412 0x1c0e06683d88e03 0x1c1628c851b0d49))) (q (q (w 0x1c1436585250d59 0x190c28d86348e0b 0x146c294865c8e0f 0x1ab428e864e8e13) (w 0x147432a47098e12 0x149c365470b8a32 0x1962385c70b0cba 0x1ba2386c6c702c2)) (q (w 0x83400a46e988b2 0x36c099470f828a 0x1c4e10f85148e23 0x74e0e9845d097d) (w 0x1c56188831907b1 0x146438bc4590889 0x1c6e22c85348e33 0x1bba38ec5190b0a)))) (q (q (q (w 0x6842b446ef8526 0x9940ab471f833e 0x1c8e1fe80fc8e43 0x10a2392c3fb0851) (w 0x324098472786f2 0x1cae064812c8e53 0x4b406380c90c9d 0x19ec30b80148e5b)) (q (w 0xfb406480f68e5f 0x1cce03980148e63 0x1cd6316864b0c16 0x18ac34887330c89) (w 0x3241f880f68e67 0x1cde0f782d287e3 0x5239cc3830851 0x42c30dc67f0c36))) (q (q (w 0x106c357473b8212 0x1a4400a473d8d7a 0x183c00a473f8c56 0x16542d147418cc6) (w 0xbba3a1c59d05c2 0x10a4209840f06ee 0xdd42134745884a 0xfdc17784130e8f)) (q (w 0xbba3a4c74507f6 0xb423a5c413081e 0x1d36158856d034e 0x1bc2390c26b0e41) (w 0x107c35143e787ce 0x1d434a46f1883a 0x914117474f8c36 0x199425b862e8ea3))))) (q (q (q (q (w 0x1d561ba82ee8ea7 0x106c32847578cca 0x147432647598c9e 0x14a4323475b8d3e) (w 0x182c00a475d8cce 0x31c07a475f8c96 0x77c168476184b6 0x1ab23b2c2b10ec7)) (q (w 0x1d9e333864f0496 0x90a3b4c5290cbd 0x5ec0ab476b82ca 0x1dbe131823e8edb) (w 0x43c3b8c075025d 0x19343a4865e8ee7 0x18ac39047758c96 0x55a3bbc29b053e))) (q (q (w 0x1de6315864503be 0x523bdc10f0029 0x192c305864d0ee6 0x1dfe2a3855a8efb) (w 0x1de63bc81e10c89 0xa223c0c61702ad 0x1c863908143028a 0x1de2315c62b02ad)) (q (w 0x1c223c1c65f0576 0x16723c2c3ed07fa 0x4ba2cac1490b2a 0x43c317859d80e6) (w 0x1e1e32387410576 0x4343c4c0c10259 0x150a3c3c7870f17 0x1e2c3a0478d89fe)))) (q (q (q (w 0x185c33d877a8f1f 0x1514281876c8ef7 0xa2a3b6c1410a86 0x12c1484791853e) (w 0x1e5614f82ce8f27 0x192c305878b0029 0x1e5e03a87408c17 0x1e6603a80730c65)) (q (w 0x1e6e0a081450485 0x1e76087810d0c35 0x1e7e08780730265 0xf6a3cbc7970cc9) (w 0x18ba3d0c2d905ba 0xadc3af47a38576 0x1e96087810d0e82 0x1e9e087810d0029))) (q (q (w 0x19ca3d4c07b0265 0x19c23d5c6470a3a 0x523d6c6670a42 0x4b411f80490146) (w 0xb323d7c0db0262 0x13fc27647b183ca 0x16242c286728f67 0xbbc1be84228f6b)) (q (w 0x151428484670e96 0xe5420147b78a86 0x1eee2c686ac8f73 0x1b6a391c26f0e45) (w 0x14fa3dec6a106f2 0x163c33947bf89fe 0xdf421347c18b16 0x19bc177874b0f87)))))) (q (q (q (q (q (w 0x1a923e2c6630cea 0x55a3e3c6a908c2 0x150c2a282230302 0xcfc21347c98346) (w 0x1f360f482d08f97 0x51411e47cf8562 0xb4c1fe87c90282 0x2e23e4c25b059e)) (q (w 0x1f4611083bb0236 0x1f423e9c2d90619 0x3ec21287d5812e 0x45405c47d781fa) (w 0xedc11081158132 0x31c3b087d7025a 0x1aca3b0c25b059e 0x19c23ebc6c9072a))) (q (q (w 0x19123ecc669072a 0x523edc5eb052a 0x523eec6070c62 0x1f863d087df8f36) (w 0x2641dd81170171 0x19dc3098014822f 0x1f8e0a0816c8c27 0x1f96292851f0d55)) (q (w 0x1f9e14c81ff0511 0x14ca3f4c207047d 0x2fc11747eb89f2 0x1fbe14a82c08fdb) (w 0x9de13d815304ed 0x9ee0a8815504f1 0x9d23f8c3df0a65 0xa2a3f9c15102aa)))) (q (q (q (w 0x56c35947f5840e 0x122c2ab47f78ca2 0x1fee0fe84dc8ff3 0x130a3fec1d10369) (w 0x34c00a47ff83b2 0x86c145480181b2 0x5f43c048038426 0xa440cf819a900b)) (q (w 0x16a42c848078516 0x524000859b0b23 0x16a60c5818d0b37 0x20263ce806d0b79) (w 0x6d2405c3b70171 0x34400a480d83aa 0x7f4118480f81ae 0x204e245855c9023))) (q (q (w 0x8ba40ac36b0985 0x9241174817849a 0x206e0fe822c9033 0x179240ec2930581) (w 0x8ba40fc2490496 0x56c0dc422f82b6 0x10d60a384349043 0xb12411c0790261)) (q (w 0xa4c2b548258496 0x92c346482789ee 0x122426148298cc6 0x20b6025812e9057) (w 0x1442417c1d90369 0x56c0db4831876a 0x159c11185109067 0x96416648358ada))))) (q (q (q (q (w 0x134e269849e906f 0x8aa41cc4890ad9 0xa4c161422b83fa 0x20f61dc856c9077) (w 0x8b241fc4f70a65 0x13e43504841817e 0x21161bc84229087 0x211e03c807b0fb9)) (q (w 0xa44403c143100d 0x212e19080929093 0x21362c085730dd9 0x170a427c29f0ad5) (w 0x14d2428c63f03aa 0x75c428485387be 0x1b8c42848558362 0x15f42b9871a90a3))) (q (q (w 0x199c20d866890af 0x216e126867290b3 0x217625b84b302e1 0xf5417c83e305dd) (w 0xd8c1ed485f87b6 0x4cc0288015014a 0x36c307866306ca 0x1074334486190b2)) (q (w 0x2184432c66510c7 0xfa417c83d890c3 0x108c1ac83d890cf 0x217c17783ad075e) (w 0x1bec213435990ce 0xeb41f482ef067e 0x216401583d907b6 0x21863318861004e)))) (q (q (q (w 0xd341b487150ead 0xeb401188610cc6 0x216401583d907b6 0x130a430c865004e) (w 0xd9c09948698916 0x36c431866507b6 0x1bdc3f1486b90b2 0x1e5c03d80a30def)) (q (w 0x21ac09880db0cca 0x199443083db0606 0x21ae42c80db10c6 0x21ac05287970261) (w 0x216406d886310c2 0x5e4259816c90db 0x1e5c03d80a7047e 0x36c435886d0266))) (q (q (w 0x199443088590c1e 0xddc3ab416d90c6 0x14c23abc6650cc6 0xac1ed486188b2) (w 0xecc177486b804e 0x21be25b817090db 0x21c6011802b06d1 0x1e5e33280790f2d)) (q (w 0x2174013802b07b1 0xf8c334841d0cca 0x21ce0b688590c1e 0x1d5c259887110dd) (w 0x21cc0b6860f0cca 0x1c64339486f90c6 0x12ac0bc866f0a8a 0x5c40b78313062a))))))) (q (q (q (q (q (q (w 0x114c1b1866b0616 0x5b40ac860f0cc6 0x5c601582f110de 0x183c431885d0cc9) (w 0x93442b436382da 0x21be2e9867310bb 0x19bc1ee83ed07d6 0x12cc25483d90cd6)) (q (w 0x5c40b6864710b2 0x5b64328363004e 0x10920b8c3b505dd 0xf6c3334363876a) (w 0xcbe197886490e3 0x21ce1f183e905dd 0x21d602886630669 0x19a420d83590ccd))) (q (q (w 0xcbe331832f10ea 0x91412682410c8d 0x144331833886b3 0x21d618283da8673) (w 0x12a433588570cdd 0x174c33983590966 0x108c1ee83ed07d6 0x106c19f833d0cce)) (q (w 0xcbc19c8669066e 0xcbe028816d0cc6 0xce62c0857d102d 0x4ca40bc3f905dd) (w 0x9f2197c365065e 0xcbc432436582a2 0x219643983d8865f 0x191a43bc36906ea)))) (q (q (q (w 0xf741f683eb10de 0x12a421182430cde 0xe743ab84b30cd6 0x21dc3cb816d014e) (w 0x198c197841b0cce 0xf6c334841d0cca 0xcbe334841b0cce 0x1c721cec3af05dd)) (q (w 0x174c339867506b2 0x21cc1f683eb0826 0x12a41ec866f07ba 0x198c33284b30cd6) (w 0x2164431832f02da 0x151410f851282db 0x13e4298432f8a7e 0x10741b3866486b3))) (q (q (w 0x5b6098816d0cd2 0x7e60fd815103f1 0x12fa0fdc0690369 0x56c19c486388b2) (w 0x21cc19883688673 0x20043328429079a 0x10743cb860f0cc6 0xcc60b6866901a6)) (q (w 0x14fc2a1818508d9 0x19ac19c86730c1f 0xf441d887530966 0x174c06d8647017a) (w 0xf8c1bb816d0192 0x199419883790eae 0x15120b6c669083a 0x21be0be88018302))))) (q (q (q (q (w 0x5b243cc1d10989 0x1074332833106ba 0x10b423b416d8cd2 0x5b60b688588663) (w 0x1d5242cc48b0979 0x122c3ff475586ee 0x175419c868c8fff 0x36c06483eb0c96)) (q (w 0x1e841e88681017a 0x12dc3ee82d90966 0x4c33f841b0cf6 0x1cba43dc009001e) (w 0x1f8a43ec61b0836 0x1bdc121487f82f2 0x220e09680a31103 0x173400a488581a2))) (q (q (w 0xce430e45cd8baa 0x21ee16e887a910f 0xd743aa83af07a1 0x18a41f58429084a) (w 0x1d7c43d8015110e 0x12cc25b87dd0b9a 0x2f430d841d0c26 0x221e06980c901b6)) (q (w 0x22261bb83750739 0xf3c1e58369084a 0xd761ae83d0879f 0x1d541b4488b8852) (w 0xf3c44583cd07c6 0x3c03a812f00a2 0x20fe41f84ee879f 0x2236169821b05a1)))) (q (q (q (w 0x223e0a9815503ee 0x2246007800d0f4d 0x934449c81b0521 0x15f432685d70d3e) (w 0x224a44ac04b0b02 0x1aec12685810afa 0x225420e86510bb6 0x2f4448812f0096)) (q (w 0xf3c1f580c901b6 0x16442d04891910e 0xb42c8c2e10002 0x39c05680ab005e) (w 0x4ba055c13501ca 0x129c1c5806b0f4e 0xf4418883410616 0x344488429084a))) (q (q (w 0x2b644383cf001e 0x39625a84b10865 0x158c073c2230a29 0x87c0be8156879f) (w 0xf3c16882cf04f6 0x16c157811c8b43 0x106405b8157020a 0x151427f850304da)) (q (w 0x1aea02dc00d0a7e 0x13b2448c69f083a 0x9e40fb821301ca 0xb44167817d04f6) (w 0xa7c14e84189127 0x16c2d08893112b 0xbbc1c2831b0706 0x10941d78341074a)))))) (q (q (q (q (q (w 0x3c05683cb0852 0x3240698887001a 0xebc212405b81b6 0xbbc443c3d5015b) (w 0x5244bc7a110e6 0x9e4052814b8296 0xb4c16883db0436 0xfb425a81c50616)) (q (w 0xd041bf842500fa 0x1e841b08715112e 0x107430943618092 0x12408688978c36) (w 0x226602d8131025a 0x18a430e885d0c49 0x29400a85cd0ebe 0x12cc254836707b6))) (q (q (w 0x10a41ee83ed1132 0x4b402487a106c2 0x1f8a1b0c05b0262 0xf6c1218453039a) (w 0x1ebc05280a304b2 0x1243d087e10f36 0x225a229c131025a 0xf641ea8367014a)) (q (w 0x124229836107d6 0x16e02d8131025a 0xb44167817d04f1 0x114e1c182ee86c3) (w 0x90a3cdc06b025d 0x107432647af8412 0x10742ed485d8ca2 0x10b427648998bae)))) (q (q (q (w 0x1ad443486bc9137 0x76442b86b3095a 0x15cc31b85bd0d6e 0x21a434c489d849a) (w 0x76442b8697095a 0x16e434d86330d42 0x93414f889d083a 0x223c3d7836110ba)) (q (w 0x15cc213836b06fa 0xe941f5889107ba 0xf6c44c8873075a 0x2403b802300da) (w 0x941ec83ed000a 0x16c06c813100f2 0x12b44098698913f 0x1a6c35088570d2e))) (q (q (w 0x228612685790ae6 0x16f435b83731139 0x224c14988a1083a 0x224e11488991122) (w 0x13b4140820506c1 0x224c25284a70866 0x168620482290b42 0x1d2c2d087af10b9)) (q (w 0xfb41f483a5113e 0xf641ee83ad07d6 0x8c036802507b6 0x4c4096807900ee) (w 0x14003800901b2 0xd04212405b80b6 0xbb41ff85a18852 0x106c349489385d2))))) (q (q (q (q (w 0x21f244ec6f10d2a 0x227e44e807500f2 0xddc214831306d1 0xed424f85669143) (w 0x21ec3d348a385de 0x227430b889f025e 0xfd4356461780b6 0x21ec1b487550672)) (q (w 0xd6c3e547a7913a 0x11b21adc4af066e 0x14fc2a181851142 0x109419c83b90d5a) (w 0xd6c1b487a70eaa 0x35c06287590bb2 0x1a9430b80030052 0x12a425b84b30c6a))) (q (q (w 0x4c405e889d10f6 0x16f230bc05b113e 0xdac1bd873d0ffe 0x18dc2b984290e8a) (w 0x1ad425486b7096e 0x12bc43d86170836 0x13123d3c05b113a 0x1aec0ec87cb88b2)) (q (w 0x1d541bd83f50b7a 0x12dc31b857306d6 0x106c35984a90d6e 0x227443d84b30c2e) (w 0xda23d3c7a700b6 0x186c02888a1061a 0xa41ad8368861b 0x106c3d3830d0006)))) (q (q (q (w 0x227c09781310c2e 0x16c44e887b0966 0x6da30bc10d061b 0x1c42de87a783b2) (w 0x56c30b812f00ca 0x160431b86b70d66 0x1444287590952 0x227425b830d0966)) (q (w 0x1e9c2dd461780b6 0x4bc03280710fff 0x56c25486a90b02 0x185c20d86350d4a) (w 0x12cc00288850eb2 0x16c44e84b7061a 0x4c202dc30d021a 0x1092186c12f013a))) (q (q (w 0xa4230bc4270df6 0xa6c14646fb8412 0x5263a18148913f 0x1d0e16981a3059d) (w 0x1092450c3730985 0x15b2452c4270632 0xed42b348a78526 0xdf426382ef1153)) (q (w 0x18cc20f86349157 0x22be27f8566915b 0xb12458c31b0851 0x1aca459c5810ae6) (w 0x18da45ac6a50836 0x176a45bc6350836 0x157245cc5d90836 0x15e42b9848b0816)))))))) (q (q (q (q (q (q (q (w 0x1aa420d86b69177 0x158c11182b4917b 0xe601c82ee917f 0x4c2460c3130611) (w 0xf9c38148c380ea 0x23161dc84ea8e07 0x231e2bd856f0581 0x232629f81850a85)) (q (w 0x13d2465c56b0c89 0xdfc21348cd8412 0x234628b8582919f 0x234e194832d0b21) (w 0xf5246ac43109d5 0x16243f748d787d6 0x86427385108fdf 0x236e2c682c091b3))) (q (q (w 0x160a46ec3470941 0x122c23b48df8b1e 0xc5c02048e18a92 0xe3c2c8401f803e) (w 0xfdc1774591872e 0xfd440b48e387f6 0x114e1be8452902f 0xa22472c32b08f9)) (q (w 0x102473c2190446 0x23a6049808f0032 0x160a475c30307b5 0x23be31d88ed8a32) (w 0x18da478c20909d9 0x2fc1e248f38a96 0xdac1a848f58b9e 0x18fc248864491ef)))) (q (q (q (w 0x1bea47cc58b0b0a 0x7b416948fb8332 0x23fe15982ce91fb 0xb82480c2f50789) (w 0x1bcc31f42e18b46 0x18fc22c86e68b47 0x1d409946f38c76 0x24162a585829207)) (q (w 0x14d2483c4d10a7d 0x11fc2754909849a 0x24361dc84249217 0x242e485890f876a) (w 0x18ea488c42d0881 0xbd41a845a38b46 0x245614f862e9227 0xf5248bc36b0979))) (q (q (w 0x18ca48cc3d10052 0x2476379891b85ea 0xb4a48fc2450a61 0x102c2024921830a) (w 0x24961ee84249247 0x249e48c830b07a1 0x183a494c5250b05 0xfac211492b87d6)) (q (w 0x24be1a18426925b 0x18c41778931868e 0x9c3f1490b9216 0x24d611e823f1267) (w 0x8f411f81531265 0x24de1d8860e9267 0x108a49cc2f50781 0xbbc49dc3470686))))) (q (q (q (q (w 0xf0249ec39b07d6 0xd1c1a1842307ba 0x12bc4568635071a 0xbbc40b8936927f) (w 0x12bc48d893e926f 0x24f449b86350a4a 0x246e31d86311216 0xec41d789070845)) (q (w 0x246c24982ef102e 0x18b2249c90b0c62 0xc9c20049079212 0xeb41d784229237) (w 0x242c498863105de 0x122431f8459122e 0x18ec249864311f2 0x96411e4493894a))) (q (q (w 0x242e050823e91f3 0x245e281820109d9 0x14fa249c4ad0925 0xec429f493188c2) (w 0x24fe07f8402927b 0x160a4a0c25d0481 0x12bc49349438a4e 0x8fa4a2c63107d6)) (q (w 0x1d2c45749478a76 0x252631885870c8a 0x23d24a5c0ff0809 0xd0421488f587fa) (w 0x10924a6c2f50a4a 0xbd4292894d11ea 0x23d41ee85a091eb 0x18b431a82ef0c76)))) (q (q (q (w 0x18c425788ad0c66 0x5ec23648f5928a 0x109a4a2c54502f7 0x203c11f494d86d6) (w 0x13bc148853b021e 0x203e4668209090a 0xd0431886070852 0x181c4078424929f)) (q (w 0x23d4177894f0c62 0x86428a480f8c62 0x190a47ac4eb09ea 0x154c47a842d0de6) (w 0xf6c06d8906929f 0x14642c5894f05e2 0x18ec31f864308b2 0x249c1ee83ed0b9e))) (q (q (w 0x241e4078631095e 0x18cc373c2f50dcd 0x18fc3218459095e 0x154c47a842d0c76) (w 0x241e4838635101e 0x14ba4a7c1370581 0x254622c85190b16 0x159c27b89250c86)) (q (w 0x124c48386450e96 0x18fc40786310c76 0x241e1f58926901f 0x183a407c4a5101d) (w 0xbb43188817094a 0x1102492c80f0a02 0x243c407495385ea 0x203e1f1880e92ab)))))) (q (q (q (q (q (w 0x2472379c2f50de5 0x10b431d84af094a 0x190c407863509d6 0x1b9a407c955124a) (w 0x249c31f863508b2 0x18c425784a50c66 0x10b449286430c76 0x1b9e407895509d6)) (q (w 0x1bd2407c3e3124d 0x36c37a491d8412 0x25562078566924b 0x161432289578a0a) (w 0x256e1d9842892b3 0x1bd448a495d884e 0x41c14e828a922b 0x25863a5856692bf))) (q (q (w 0x1b9a4b1c30307a1 0x1bcc31a46e7895a 0x18cc31d839b0de7 0x1294373842d095e) (w 0x1294379863a92cb 0x18da379c4af0c66 0x18dc20e812d127e 0xf2c49fc4af0c66)) (q (w 0xd04204838d0852 0xbbc31b854b0de6 0x138c4b0864512ca 0x1b9c21686310926) (w 0x4b4024813092cb 0x17ac205893e92cf 0x90c37a862f12be 0x18dc2a581310046)))) (q (q (q (w 0xe343038631002a 0x138c4b0864509d2 0xf2c1cf86310926 0x146421285830dce) (w 0x18cc20e89650c76 0x18dc2a586f3095e 0x138c4b086450b0e 0x129431f86310926)) (q (w 0x259a303c6e7085a 0x1bcc30384250796 0x181e4b286e7085a 0x18d445685251271) (w 0x190c307892b07ba 0x1b9c1c684e30c0e 0x129425786330c76 0x2b61d680ac8c0f))) (q (q (w 0xd0421446f38dce 0x284052812c915b 0x1b9c31886f30746 0x24fe07f82908de7) (w 0x185a4b2c25111b5 0x181c2498487067e 0x1b9c379839b05de 0xa1409646178c62)) (q (w 0xe6c17785a10796 0x22b417749698c62 0x18c437386f30736 0x25ae2d18642915b) (w 0x22b44b6c3dd07d6 0x12944b484ed09ee 0x185c37386f30c0e 0x25be12482c4915b))))) (q (q (q (q (w 0x13b427b896d0849 0x1bcc30b88ad12d2 0x181e30384a50dce 0x185e4a4858b0c85) (w 0x124c252863f0c0e 0x181e12e85428927 0x10ca21ac2df0869 0x5040b54433828e)) (q (w 0xe8e16e83a282d7 0xc2221bc147086d 0x514107430985b2 0xe9616e83a4841f) (w 0xcd20cdc1430335 0xb741d0433585b6 0xe9e16e83a68743 0xc2a0b7c14102dd))) (q (q (w 0xb6c19b430b85b2 0xcce16d8332866f 0x211a373c2bd10a1 0x51c07246f380ea) (w 0x211e16c88c081cb 0x117a1e7c3b9079d 0x162c0e9445f8872 0x1dde3bb872083a7)) (q (w 0x217a428c4110849 0x4fc2d4485f8f42 0xb5616a88d28b53 0x1002455c4211155) (w 0xb5c2c848ad8a96 0x1646294858285af 0x62d385930001 0x522c9c59f0b31)))) (q (q (q (w 0x53c00a41418282 0x51e0a38014829f 0x520a1c1430029 0x53400a4145828a) (w 0x166630e8014829b 0x522cfc6270029 0x17a400a45a78c4a 0x187631480148bd3)) (q (w 0x52310c6210029 0x1c0ab40158b5e 0x360068156800f 0x55a008c01102ad) (w 0xb7c21941578c22 0x18461d888d88b5f 0x134a0a3c2df028d 0x1a042cc44d38686))) (q (q (w 0x167e345859e8b33 0x17a22d3c6890b4d 0x1a3430e45e98be2 0x188634286208c3b) (w 0x1be200ac5b70029 0xa7c39046258a3a 0xd6e16d835a8c4f 0x22aa314c58b0dd1)) (q (w 0x23b432146e98706 0x124e25684928df3 0x18cc390c32b1225 0x10cc48784ea9157) (w 0x1912460c4930c62 0x12f4244848b12c2 0x124c31e863108b2 0x12a431f89370c86))))))) (q (q (q (q (q (q (w 0x124c31e87210c66 0xbbc1cd86350762 0x18fa469c63b0c62 0x23664ac858b098e) (w 0x24dc487c4cb0a7d 0xdac46988d90c86 0xeb41d888b70846 0xbbc46083af0736)) (q (w 0x22aa460c6370c62 0x13aa455c36b06f2 0x234e24986310866 0xd8246cc0a709d9) (w 0x18bc10282090502 0xfb4276891d025a 0x23641d185a10796 0x244e17686310866))) (q (q (w 0x234a49bc0230485 0x244e24988c11226 0x252600680070289 0x13ac46cc8d90745) (w 0x244c4b4c3eb12b3 0x124c31884330b42 0x21da489c8c105da 0x18cc46186f306b6)) (q (w 0x23b431b8631083a 0x15442d083c90796 0xe8c249863d0c6e 0x160a43bc2ed014e) (w 0x21dc27648ed8aa2 0x230424986310866 0x190c469863b1226 0x25b6195840090ef)))) (q (q (q (w 0x10242a884a90c66 0x18ca4b8c37d0846 0xe344b8841d0952 0x124c31e88c10c1e) (w 0x18d445b892892e3 0x234c4b8892987d6 0x18dc2a8863b10ee 0x21de48984930c7a)) (q (w 0x191431f849912c1 0x234e31885850b16 0x2362489c5a11181 0x234c321891307d6) (w 0x18c4219887709d6 0x21de24988c105da 0x234e1be83750971 0x10cc47a8413084e))) (q (q (w 0x124c46082ed0c62 0x4b401080de91b3 0x8341408971825e 0x14ec31782cf0412) (w 0x168448e83eb07fa 0x25cc494891292e7 0x18ec318843309ea 0x18f431b85511182)) (q (w 0x236643b88d90926 0x554494c04f0335 0xf3c28a828b0512 0x21fc12149738e96) (w 0x14050888090ff 0x109c318897292eb 0x2c052884892e7 0x25cc1f583a312ef))))) (q (q (q (q (w 0xbb424988d31226 0x21dc46c84e71182 0x2366377840291a7 0x191431f84130f85) (w 0x1f0e32185850b16 0x7bc4a449139182 0x14dc29d84d70e86 0xdf431883470b42)) (q (w 0x10cc27a820d084e 0xdf428184930c62 0x162431f862f1182 0x244c27f86450b0e) (w 0x25ce19584069227 0x24b419584090801 0x25dc25483a30c66 0x18f431b855105da))) (q (q (w 0x161c31f837d071a 0x139c3e184ff0c8a 0x21dc46985731226 0x18fa3e1c8c10926) (w 0x21de1a1837d0c2e 0x230614e81070241 0x13d2462c3af1189 0x2382469c4ed0762)) (q (w 0x129c319863f0656 0x191431b863d0966 0x258c3194913885a 0x103c48988c492f3) (w 0x25ee3a688a29227 0x23844bec4a70c7d 0x11dc24489550c8a 0x25fe1958551085a)))) (q (q (q (w 0x25fa4c0c2f106a1 0x244c31e863706c6 0x124c3e1863105de 0x260e259863292ff) (w 0x13aa4bfc7c312fe 0xbbc489897f06c6 0xd8e24987c30c62 0x244c1b183ad0849)) (q (w 0x124c3e1863105de 0x15ac0d5849e86c7 0x18da4bfc9551227 0xa2a4c2c633083a) (w 0x23843224987820e 0x23824c4c63f0c7a 0x1c1c2c1498b885a 0x263e2808930931b))) (q (q (w 0x4140978043023d 0x35c06881469323 0x265615782d09327 0xe8a4cbc5a106c5) (w 0x262c47a49998142 0x10b427b84ea9317 0xe3424588e10aae 0x238619585510802)) (q (w 0xe344c5499b8812 0x266c31f498b8802 0x18f43e184b30c66 0x10b44c4499b8926) (w 0xffc3c583a311ea 0x154c1b182ed0926 0x18f4470863e9313 0x1f0c25986330816)))))) (q (q (q (q (q (w 0x88405b48e18926 0x4b408f8123012e 0xff44cfc107133b 0x26241f6899e9343) (w 0x17ac21383451342 0x18cc195899b11c2 0xbb43e1863d0966 0x2386249899706c6)) (q (w 0x66a4c4c415119d 0xa4414d899b8096 0x15724d0c12f0516 0x4dc16149a3852a) (w 0x269e14a82c2934b 0x238647084a70f85 0x3400880070fb9 0x26ae1c684ee9353))) (q (q (w 0x1eba198c4890661 0x4c44b3807d02d2 0xd0c2b68915018e 0x12cc209842706fe) (w 0xbb41ff8996935b 0x265e3e18363135a 0x265c497c92f115d 0x26324cbc3630826)) (q (w 0x265c249863d0aa2 0x104c49788e10c8a 0x124e1b188e10c8a 0x5a41ed84e70485) (w 0x4c44b3807d060e 0x25842b6891501b6 0x104c318837f0686 0x104c21387c30966)))) (q (q (q (w 0x1b8c09d82c2922b 0xfb42e7829f0c5e 0x15b431f82930b42 0xdfc1a1837d0b62) (w 0x191424989150826 0x104c213836311c2 0x124e1b188e10c8a 0x8fa44dc1fd1135)) (q (w 0x15b2470c20b01a2 0xa4c46d4915853e 0x82440386fa925f 0x124e2498636900f) (w 0x260e31b841d1305 0x124a4c6c30707b5 0x263a249c7c31306 0xde4213498387ea))) (q (q (w 0xd1c30b897c932f 0x109c24983630f86 0xd8e249836310ee 0x247c169808901f9) (w 0x136a249c3df0b9e 0x13e428b8617885e 0xe2c24985a28f87 0x18fc22c8517095e)) (q (w 0xe543e1863d0c76 0x124e31d84f90a9e 0x124c31a888b124d 0x19141d783bb0766) (w 0x18c41778637081e 0x156a249c3630c82 0x1024249862f0fb6 0x13e431b854f0822))))) (q (q (q (q (w 0x103c32283630c82 0xb42249c63105de 0x21de0e887c38526 0x18d425288ab0c79) (w 0x107431d8631124e 0xb5248fc3790c66 0xecc48f43998732 0x18dc3218493075e)) (q (w 0xbba249c63105de 0x124e249863112b6 0x12b448fc7f90c79 0x25f6256863c92b7) (w 0x191427c854f12b5 0xd8c32086430812 0xbbc20786370c7e 0x25e24d6c4930c62))) (q (q (w 0x25e631b88b7083a 0x124e24984a71359 0x26b61dc83b30c1d 0x26be249863105de) (w 0x18cc456c32b1159 0xe5425684b30c7a 0x18d422683d09363 0x26cc4d886449367)) (q (w 0xecc20489af0a7e 0x18dc1dc83af081e 0xd8c320863105de 0x25e449549af8926) (w 0xebc1d989af116e 0x124c31882ef0772 0x26be217895292f3 0x1294254863d0c66)))) (q (q (q (w 0x12a448349b18a3e 0x14fc22b89b10c6a 0x18ec1d783630c82 0xee41d989791262) (w 0x124e249863105de 0x25e6133826d1351 0x1f724d8c1fd09bd 0x15aa4d9c0d701a2)) (q (w 0x124c21249b58552 0x26e606d83d8936f 0x256a4ddc5171271 0x26f62a784f90816) (w 0x19144de88c10bd5 0x26ec31d84ad12f6 0xedc1ee863f0c66 0x26fe1ca863105de))) (q (q (w 0x25ec32284f90b45 0x19044df84af0966 0x18d41ee849306c6 0x168e31882ef07c6) (w 0x18ca4bdc5170a65 0x12b4257863b1376 0x15ac2b381ab1146 0x9444bd84f90c8a)) (q (w 0xf7424985a30c5e 0xe541fb85cf076a 0x18c417783e30c6a 0x1faa2d1c3630c82) (w 0x153c46848a38a2e 0x26dc2d1864292f7 0x26fe128871a8b47 0x22ac31d49c18c76))))))))) (q (q (q (q (q (q (q (q (w 0x109c25284a70c7a 0xbbc4db83e30c6a 0x168e2d184930c62 0x209e16088270a65) (w 0x18ea455c3951271 0x1b40984939895a 0x271627c89509387 0xb1223bc42f08ed)) (q (w 0x168c31b49c7848a 0x272624585588b47 0x168c21283e3116d 0x124e249863105de) (w 0x5222d1c32b06a1 0xb4a246c48f091a 0x123e122852d10f2 0xb4c16781a303ed))) (q (q (w 0x14bc24785348a5b 0x156414982ce891f 0x272e09d82c48ab3 0x7a44e6c29b05a1) (w 0x124c1fa89b6939f 0x24f2249c63105de 0x271c2a1493d8996 0x244e4898566936f)) (q (w 0xa5445d49d18a12 0x274e1fa84249177 0x25d24eac5a10925 0x275e1d28975814e) (w 0x190a4ecc54f0b05 0xd8c4edc64112f6 0x277e4a8863a93bb 0x256e27c854f12b6)))) (q (q (q (w 0x18fc27c84ad13bd 0x12e24efc6410c86 0xf7431f89df137a 0x10542f586430c82) (w 0x27862a7840093bf 0x12c10782990519 0x34c31787dd1342 0x4bc06c892501b6)) (q (w 0x18d420280ff025a 0x18f419589e1072a 0x18cc20489df094a 0xb3a4efc6410a9e) (w 0x3ac08f49e384b6 0x101c07f811f825a 0x17ac256863d0656 0x256c4dd840b0c76))) (q (q (w 0x153c31a8893072a 0x18fc1a283dd0c86 0x18ea4adc42706fa 0xdf431f89c5137a) (w 0x48c04c80b69377 0x267c2f549bd824a 0xd144ad83ed1376 0x18dc31989df084e)) (q (w 0xbb4321864107ba 0x256e4ea83630926 0x104c21383431069 0xbb41b1895b0c8a) (w 0x5fc0fb495b8926 0x96c16782d30346 0x941ed49bb8ec2 0x277e4b6863c938b))))) (q (q (q (q (w 0x256e31b895b13b9 0x124431e832b08ed 0x3241ea44778912 0x11de2a7847693bb) (w 0x22a24f2c38d0801 0xe92454c8350766 0x279e1ec83d10142 0xb424f4c38d0805)) (q (w 0x3241ec49eb83e6 0x14141cd84ea93db 0x27c628384ec93df 0x3744c642018402) (w 0x16562ca85a4931b 0x1fe22d2c2fd07a1 0x5a412149f389f2 0x27de27b895093eb))) (q (q (w 0x27e614882a70335 0xb024fdc29f0519 0x1c4c49949fd848a 0xc1c1ec49338a2a) (w 0x280610a820e93ff 0x28161488a03851a 0x13b2503c70f0521 0xa32504c507040a)) (q (w 0x109a505c1990216 0x29c4bb4a0d88a6 0xa2c0ce892892ef 0x93c0ed82be941f) (w 0x156c27e84fb091a 0x1f5407e41db8aba 0x1092127c2cf01f6 0x279a3eaca0d07c6)))) (q (q (q (w 0x1ce2508c2eb0622 0x279a4adc95b07d2 0x20d2509c2eb05fa 0x276431b4a158932) (w 0x190c3208517142f 0x18ec05e89009433 0x101407f84a7025a 0x1c1c31e85510656)) (q (w 0x256c25283dd0c6a 0x18dc204834d0e72 0x256e50c8363114a 0x23b431e84ad11dd) (w 0x8f2477c6370c86 0x21e41684a1b8412 0x18ec22c8629112a 0xba41b58385095a))) (q (q (w 0x18fc1b188a505d6 0x21e64e0863e8c53 0x225416782450a69 0x18ec22c88790c5e) (w 0xf741fd85cf095a 0x154431e86290852 0xbac174864311de 0x28641b188a50c6e)) (q (w 0x26e2314c95b0c7e 0x18ec31683e905fa 0x18a428c851d0e0e 0x18a650c83630c86) (w 0x3ec07e80970171 0x21e615389a88e0f 0xb12477c32b06a5 0x7cc169495b8dce)))))) (q (q (q (q (q (w 0x286606c89fe9383 0x18ec50ec51f0b05 0x288617f83d8943f 0xbba511c4990acd) (w 0x27fa512c3ef07ca 0x9bc1694a2781ba 0x28ae1dc832e9453 0x1b92516c4611262)) (q (w 0xcba372c3b30682 0xcba517c2eb08ce 0x8dc0b54a3188c6 0xf6422a802702f2) (w 0x125c153856c9467 0xa34051820e946b 0x12b421a4a378512 0x24e628f89389473))) (q (q (w 0xbac51dc31b065d 0x287650e8640947b 0x144a51fc2070485 0x285c3204a418446) (w 0x291613085449487 0x6740fa4a4788ca 0x276629089d883eb 0x292617582ed0925)) (q (w 0x19042a789390b05 0xdac4c049398c6e 0x292e24e856c9303 0x29243148a3113a9) (w 0xbd44f3863493ab 0x115c1974a3185e2 0x147c2178a310882 0x18f432089d50c76)))) (q (q (q (w 0x275652486291272 0x18d4496898113cd 0x118c3a58a430a42 0x18f419586410c62) (w 0x275452486371272 0x23dc49649818c52 0x284c519874b05e2 0x151452185210c6a)) (q (w 0x18c421b86411302 0x18dc49c863d0656 0x153c50f89d50c52 0xe6247bc6410c6e) (w 0xa442343938726 0x24e628f88aa8733 0x26061f589d90c69 0x18dc32088f70c52))) (q (q (w 0x251e4a384ec91ef 0x275610481930511 0x15aa4ecc9e509d5 0x6940924a1f8356) (w 0x290e204855c9463 0x13ba526c2090515 0x15a2527c503040a 0x86c43c4a518936)) (q (w 0x18d44dc862c90f3 0x22c24dcc5250a4e 0x23dc314836307f2 0x295614d82cc94a7) (w 0x26e252bc2091269 0xd8c256863b07f2 0x296618884289373 0x23dc1b183f91372))))) (q (q (q (q (w 0x13dc322891f0c52 0xd8c1fc8a530a7e 0x23cc2c1862911ee 0x250c31648f38c8a) (w 0x1ce431f491f846a 0x23dc1b183f911e6 0xfe421248f38c52 0x23dc1b184090c52)) (q (w 0x22c429f48f391e6 0x23dc1b183f909fe 0x4ba314c8f30c52 0x60423648f380e2) (w 0x250e1ca83c091ef 0x183a286c50d0a85 0x15a24dcc2eb0a12 0x27441774a53892e))) (q (q (w 0x296e18d853e93a3 0x20d252ec2230515 0x279a41ac2ef092a 0x1dfa52fc2eb05f2) (w 0xa7c144477f89f2 0x298e12e82ce94c3 0x1dda532c33f10d9 0xa7c16782d103ce)) (q (w 0xe7c06a83d494cf 0xe6c28084ea94d3 0x29b60f789a894d7 0xa42537c39f07a9) (w 0x118c29f4a71841a 0x29d6042803e94e7 0x258a53bc3ad0749 0x29e618183d90142)))) (q (q (q (w 0x29ee052809d11d5 0x285253ec4f709bd 0x5dc0b54a1585da 0x13dc27f896a94ff) (w 0x2a06176849e92d7 0x27b2541c3950785 0x34409643e787ce 0x148452f863493db)) (q (w 0x14844a14a5f89b2 0x12cc50e863a9287 0x18cc257863d0a92 0x10a250ec6450c52) (w 0x1d5450e836307f2 0x18a431986311492 0x1524259863b0df2 0x18a431984af0c7a))) (q (q (w 0x1d2c41a4a1d8c8a 0x19044c089da906b 0x1d2c50a49818c6e 0x1d2c52f8a1693b7) (w 0x1d544c084230c82 0x18a431986311492 0x157c29f4981943a 0x10cc4b58958942f)) (q (w 0xf741f484af0966 0x292431486330c62 0x25ae4c08363143a 0x2564276891f10cd) (w 0x287452484ff0a86 0x18ec4b5898106c6 0x154431884b30866 0x18a431984af0c7a))))))) (q (q (q (q (q (q (w 0x18ec2a886f90c6e 0x18cc25784b30c7a 0x18cc25486370c52 0x142c2a146298c52) (w 0x22ae45586408df3 0x1d2a48fc3b905dd 0x25ae214842707f2 0x159a4c0c5070ad5)) (q (w 0x1424498863b08ee 0x18c4229840f0c66 0x11de1c183630c82 0xfac1b188ab0c69) (w 0x190c2b883dd07f2 0x129c31d84290b0a 0x22ae31485870c7e 0x22ac322863112d5))) (q (q (w 0x297e1ca89e0943b 0x7a45364a858656 0x2564283855f09ae 0xc7c31a8a850c82) (w 0x1024207874b07d2 0x129431e8433084e 0x162c317863f094e 0x18c450e86430b1a)) (q (w 0x18cc31488ab0c8a 0x14fa455c4290c6e 0x114c26583f5121a 0x161c2c2863f0c86) (w 0x2452265c6290c62 0x190c31788170686 0x1ba431f858b0b1e 0x191431486310dca)))) (q (q (q (w 0x13fc52d490d8996 0x24342124a1d86c6 0x246c2434a6d9156 0xe542b784ad086a) (w 0x6744ef86370c82 0x158c4bc839505a2 0x14fc2a286350abe 0x10243a5831b1422)) (q (w 0x18bc50e864114da 0x18c423b863f0b1e 0x243426586450ade 0x18dc31986291156) (w 0x114c207842488ef 0x190c2c5863f1237 0x132c322890d08ee 0x11de31486311156))) (q (q (w 0x161c265c4a90c7d 0x22ae314864508ee 0xfe440b874b0e8d 0x22ac23b86310e8f) (w 0x190c2c584ca921b 0x1d1423b8629121a 0x11de31888ab08ee 0x1512265c375102d)) (q (w 0x69c2b4462984da 0xb3c1dc8a409157 0x87c2b4490d8a86 0x28761da851293bf) (w 0x88c2a04a6d8a82 0x2a1e0638130950b 0x4c2544c5750efd 0x13ec2464a8b80e2))))) (q (q (q (q (w 0xa6c4bc4a8d89fa 0x9c0508140951f 0x2a4e18283d89523 0x195a54ac54b0ca1) (w 0x6541464a978aa2 0x2a6e081875e9533 0xf6254ec1890369 0x94432e4a9f87da)) (q (w 0x2a8e0cb82909543 0x1232552c2950cbd 0x2a6a22ec45b08ba 0x664148448d820a) (w 0x204e2a488129537 0xbba553c1d70585 0x1d7a554c4150822 0x15b2555c011001a))) (q (q (w 0x2a942f64aad881e 0x29fa552c4150826 0x23aa0e0c0230382 0x1c55548eb873e) (w 0xed41d684ea94ff 0x2abe1d683a29557 0x4ba558c56d0cbd 0xa43e94ab3820e)) (q (w 0xeb44cc4ab58626 0x2ade2b5865e9333 0x2ada55cc2050511 0x1d7a55bc4090816) (w 0x109a55dc10f021a 0x9ac1694abd86f6 0xb3a560c1ed157f 0x79c4ca4ac384ca)))) (q (q (q (w 0x2b16106828a932b 0x7a563c2ab059d 0x7e046808f02fe 0x2b2615782ab14fd) (w 0x24c0c3832311d1 0x68c0d3856c830f 0x81428184ec9597 0x13244ef8a7e959b)) (q (w 0xa7c16882cf03de 0x24a414449df939e 0x7bc53f82131342 0x273c25282d1059e) (w 0x19441958922959f 0x19342bd89a101fe 0x197c25286570952 0x2b3c14e85ed13be))) (q (q (w 0x2b462bf85329247 0x102c56884f713b1 0x27c10786510656 0x9144918281025a) (w 0x17b453f81ef05a6 0x197c567829d0532 0x277c32686570866 0x12a425284a7139e)) (q (w 0x1952491c57b0c96 0x204c32b84ad0e36 0xae432389230cb2 0x19742c0857f0362) (w 0x195c40986589247 0x248c31684b10956 0xa6c14c8a7e9247 0xa34051828893b3)))))) (q (q (q (q (q (w 0x2a0e2908a8293bf 0x1012567c4ad0cad 0x2b563268ad38656 0x2b5e132826b14fd) (w 0x14fa56cc159036d 0x7742624a2b9456 0xf4454883d895b7 0x27c010814495bb)) (q (w 0x2b8612482c095bf 0x68c571c2150569 0x2b9e124822c95cb 0xf62574c2390521) (w 0x27c0a24aeb94ee 0x2bbe217844695db 0xf54578c3130615 0x6545024af387b6))) (q (q (w 0x15f42c08ae695eb 0x2bde0b2824095cf 0x2be62c0857312dd 0x20662be85811031) (w 0x2bee06c80d30c35 0xc1443a83ad07b1 0x213609d884c95fb 0x22ce0ea813b1165)) (q (w 0x128a57fc3731055 0x5f41674b01868e 0x34c0964b0383ee 0x176406985cc960b) (w 0x2c260eb896e960f 0x2952585c15b0889 0xc541ec4b0d83d2 0x1a40db4b0f863e)))) (q (q (q (w 0x2c4e2b18a409623 0xf6c1ea802515e1 0x2c5e0eb81b4962b 0x1cba58cc2450e01) (w 0xa2a58dc0d701a2 0x2c06f49f993f2 0xf7c4a84b1d8006 0x8f406b8aec963f)) (q (w 0x4ec57c4b218482 0x2c8e208875495f3 0x2c9606080c50c35 0x3e405987550851) (w 0x109a059cb250cfe 0xfdc4718755082a 0x269a059c67f0166 0x1af405985f70272))) (q (q (w 0x15cc57c85db0e92 0x106c33f889d0b02 0x2c9e59281308167 0x2fc40c4b2980e2) (w 0x2cc2de8b291172 0x22f2059c41b113a 0x227405981d70952 0x2cc02d86688167)) (q (w 0x26409640b38836 0x56c25988b49033 0xb0a059c89d0166 0x28c0964b2b83aa) (w 0x1fa606887e8965b 0x186c03c80270261 0x2cc3288b210fd2 0x2ce20d867f113a))))) (q (q (q (q (w 0x21f23a3c7470e89 0x21fa597c0d701a2 0x4b405180b30362 0x1e420d86f10e9e) (w 0x1bc644e8b2f0262 0x21fe35c84f90d79 0x1bc644e84b30de1 0x4c409680790f39)) (q (w 0x2be445c4b31913a 0x106c0ea8b31164a 0x2be60b686f10eb2 0xcfc1a4801f06d1) (w 0x10a42138277102e 0x16f4038837b1652 0x106c33f889d15f2 0x7e02d86f10166))) (q (q (w 0x2ce21284cb084d 0x4ba13bc3150fa5 0x7c03a80030f3a 0x1f4a00fc89d0836) (w 0x41409746f18626 0x7c25b88b68fa7 0x16043f7401f913a 0x15c2cd4af98492)) (q (w 0x10bc26e405580aa 0x137627f88f080af 0x15a419f827f090d 0x25622cdc4950ace) (w 0x13ac2cd82dd144a 0x166e55584ff09da 0x252424b82a70ad1 0x166c2a188c90426)))) (q (q (q (w 0x13b427582dd014e 0xdcc56d459b89fe 0xbd41aa4adb8b1e 0x2cc61b984c49653) (w 0x1e8e37a87a30c8d 0x4b24b4caab12d1 0x14a43514aab820e 0x163c36d4b338ca2)) (q (w 0x2cde0288334966b 0xa3408780d90289 0x3241394b398356 0x2c3c59c81af0536) (w 0x64c25284ad0c1e 0x23242a182131292 0x13b427582dd014e 0xa3259cc9690a7e))) (q (q (w 0x69c0d18487166e 0x11c19a4b378326 0x2cdc59c81ad090e 0x12b430782e9095e) (w 0x84c4a48193094a 0xb7405388c90a86 0x25644b484ed09d6 0x1294256860f05d6)) (q (w 0x1c2cf404792d2 0x77c0034969801a 0x77c4a44b3783c2 0x24fc2024b3983c2) (w 0x1c0a185e90816 0x16042bd800d1292 0xb443bb829d02ae 0x9ac008826b04ca)))))))) (q (q (q (q (q (q (q (w 0x1c30d493f84ca 0x4449f8b3b801a 0x4c249fc26b04ca 0x2cfe0628b3d80ee) (w 0x5be0e784b502dd 0x2d062c0857b0809 0x2d025a1c32b159d 0x343104b458656)) (q (w 0x1cc0b74b47967e 0xcac3ce4b49832a 0x50c0a286130522 0x2d1c59f81571692) (w 0x26a400884b1096e 0x273453f893f0576 0x24fe135826504b6 0x276414d82bb1351))) (q (q (w 0x4a40de89de939b 0xa1a094c0c1021a 0x4bc0de8073028a 0x2d1e0948157167e) (w 0x43c0a181450511 0x55c0948b47167e 0xb24135826503be 0xfec07b4129927e)) (q (w 0x4c41b180b90032 0xa2410780c51492 0xa3408781070fba 0x26a40ce89df0aea) (w 0x12b43e58654968f 0x2d262ba832b0cae 0x2ac6204840b1561 0xdcc15d8b491681)))) (q (q (q (w 0x31455888230c9a 0x41c55d86510bda 0x19642d9828d01fe 0x6740d389cf03ce) (w 0x2d1c15d8ad70cba 0x24fc0e882c90252 0x9ac137826504b6 0x24fe087828c8253)) (q (w 0xe925a3c39509bd 0xdcc4344b49875e 0xa5420588129697 0x15a41dc8510969b) (w 0x204a5a8c56d169f 0x443a04b538aea 0x63c0ca800716ab 0x15fc2ba886096af))) (q (q (w 0x1c0068b5496b3 0x2d2e2ba8b4a96ab 0x1c4e27688d30e25 0x1dc3a04b5b8ce2) (w 0x2d7e06387ae96bb 0x15fc2bd87fb0485 0x19c421784f9018e 0x1fee339866b16be)) (q (w 0x1f8c5afc0230261 0x13e45ac866f0956 0x1fec11987130ce2 0x154c122825f018e) (w 0x19cc23985af0cd6 0x2cfc3c347fb8252 0x1fee09487fb0f46 0x2cfc0b780730f1d))))) (q (q (q (q (w 0x1e8c5aa819f0346 0x86c3fd826304e2 0x2cfc3a047fb8252 0x1e8c4ef828d021e) (w 0x2d863d18b5716b3 0x2d8e060810d0265 0x50a5b2c32b0cd1 0x6540e58b63167e)) (q (w 0x1e8c3fd866316b2 0x11641ac4b598252 0x12ac389866f0ce2 0x154c122857f0aea) (w 0x19cc23985af0cd6 0x1dc0a743598252 0x13e402b4b6780e6 0x1cc5ae4b698ce2))) (q (q (w 0x2dae063824296bb 0x19c25b4c7af16d1 0x15fc2bd87af09be 0x15fc2bd8b6896db) (w 0x31c3398b6b03fa 0x4a43358b5904c6 0x154c119871296b3 0x4a427c86710a56)) (q (w 0x9d4109871296d3 0x154c27c867116d2 0x5e423985af0252 0xd625b4c52b16b2) (w 0x4a43d182750426 0xd662958b5902f2 0x111e2bf82f5088d 0x136e2bf857b09b5)))) (q (q (q (w 0x21ac578caf113b9 0x199c26d838d07b6 0x564335842f088e 0x2bc41ed4447869a) (w 0x14ac2238b5a89b7 0x2d641ac8233018e 0x4a423985af16d2 0x1ec3f144478aa6)) (q (w 0x111c33281311046 0x2d641ac8179018e 0x9a45b043598252 0x5e41ac867304c6) (w 0xd6609487fb16b2 0x111e086810f0e81 0xa2a13ac80304e9 0x8cc5aa8291033e))) (q (q (w 0x5e4094827504aa 0x1e8c0b3878684eb 0x1fee0b484468f0f 0x1fec3d18167088d) (w 0x4a43c3835882cf 0x1e1c13182748f0f 0x59e1ac812902ce 0x9d633483950ccd)) (q (w 0x129c2388b6d161e 0x13e412181fd08aa 0x1e1e33987af0ce2 0x943fdc4470259) (w 0x97c3d784370f0e 0x59c239866304c6 0x2d720b3c12906b2 0x4a40b387a30f16)))))) (q (q (q (q (q (w 0x1e1e25a87a282cf 0x31c0608b5d0f45 0x1e1a0b3c12902ce 0xd640b38131018e) (w 0x111c14841678252 0x21c21acc2330046 0x19a4012838d072a 0x1ebc338844716da)) (q (w 0x2a22438c24303fa 0xa4c3348af18816 0x21c414682a50bde 0x19cc3d7867109f2) (w 0x64c098835904c6 0x9545aa81670cda 0xd6609487a304be 0x21c633582f50ccd))) (q (q (w 0x59c33684b106b1 0x12c433643598252 0x31c25887a2961f 0x4a40b3866d06b2) (w 0xd6610d828882cf 0xa9c24b8b4f1469 0xa9c1448209169f 0x98c12f8b550326)) (q (w 0x19d425887a304aa 0xd5a5acc12902ce 0x2d6e17a85810656 0x28da5b0c20f0511) (w 0xebc1d14b69854e 0x1e8a5b6c4ef16d7 0x2dbe1038b630396 0x68441ec83d0a21)))) (q (q (q (w 0x97c5aa8b718e3e 0xa2c5b7820f04c6 0x4a40b38675051a 0x27745a3866696df) (w 0x15ec27b86111062 0x18460fe86710afe 0xbbc471803501ed 0x15a408b849d081e)) (q (w 0x97c5aa86110ad6 0x19d4331820f04c6 0x4a4062866902ce 0xd1c255849e806b) (w 0x1c7c2b585690336 0x127c255819a8c23 0xbb41dc856d0342 0x2d5c3d14b738c22))) (q (q (w 0x2dcc288826304e2 0x43401a82890c22 0x19d45b78447021e 0xd65ac812902ce) (w 0xa2c144810f0c21 0x19d401a8213043e 0xd65ac812902ce 0x111c1418077039d)) (q (w 0x199c390866896af 0x29c2da84db06e6 0x83c03b806f0182 0x19b42c08291039e) (w 0x6c43a984b716b2 0x12ac33784b50cd6 0x5e412f87a316ae 0x19d41538b5502fa))))) (q (q (q (q (w 0x4a401a821b02ce 0x4cc062874089b7 0x2dbe0e5819516c6 0x5e43d18b5709b6) (w 0xa9c5aa817d04be 0x59c33a80350436 0x12c09940358252 0x2dbc3d180c7100e)) (q (w 0x1e8c5ae812e82cf 0x4a40b38a710df6 0x1eba0b3c03516b2 0x31459f87a316be) (w 0x4a401a8167088e 0x4a650f8566806b 0x59e148819312ed 0x4ba26dc0770265))) (q (q (w 0x31c06280c10e6a 0xd415b82b9025a 0xd661098358900f 0x25de0be8179039d) (w 0xadc37a8b3f1575 0x143a37ac807006a 0x2a1c37a450f907a 0x287e0868806907b)) (q (w 0x15ac31084091689 0x228c34882a7169e 0x144407b868b07ba 0x41c01f88cd0172) (w 0xb8c16e82e70f3a 0x51c0a6861d0c26 0x1cc037807b143e 0x9142ba883d00ee)))) (q (q (q (w 0x98c12a880701fe 0x20f637a80c704be 0x191443c849d0ad1 0x3dc1ee88e31146) (w 0x91452480b90a22 0x287e32086430c62 0x287a4c6c98d1629 0x15d400c80230f5e)) (q (w 0x98c063825f04aa 0x43408787dd0dea 0xd415c8807020e 0x1bd40638131107a) (w 0x287e03b87e0907b 0xae44d480c71679 0x2d5e0a08242968b 0x440878b450fbd))) (q (q (w 0x201c01a883d02ae 0x1bd4063825f04aa 0x50c5af8242806b 0x1e84027810d050a) (w 0x3942764255818e 0x16042bd84028fbf 0x20f61b98354900f 0x2d1625a84b715e5)) (q (w 0x4925acc1031609 0x2d7e20a8427068a 0x5ba5b7c39f15e5 0xa0c1684b7392ee) (w 0x2c125bbcb7316eb 0x1cc00a4b05821a 0x195a5bcc07700de 0x1f825bdc66d056e))))))) (q (q (q (q (q (q (w 0xadc55d4b7d81b6 0x2dfe08687e10e82 0x1a5c0c1630485 0x1cd25c1c26704da) (w 0x6c403b8b5d056e 0x4bc06c87a48e6b 0x1e9658287350262 0x287e06d8a1f0261)) (q (w 0x72c09781bf16e9 0x6545828a1f0f4a 0x2e16576828896eb 0x77c5c2835902ad) (w 0x36c087816f0592 0x4c4097897701b2 0x102c39f4b8596ea 0x714168829f1682))) (q (q (w 0x12c43108b878656 0x3fc083879d0bd2 0x1cc03b807b0c26 0x23d25c4cb05170a) (w 0xb74173815704da 0xa4414d8aed041e 0x4b44fd8803051a 0x1cc0a38a1f1712)) (q (w 0x2c145ba8b8500ee 0x36c4b38a1e96eb 0x287e5828b750f4a 0x26a25bac0a70521) (w 0xf625c2cb550572 0x4343f0802b07d6 0xd64148827d021e 0x36c01a81790466)))) (q (q (q (w 0x1f825c4ca1f0f46 0x2e2e06d806b00da 0x26325c6c2810259 0x1f8403c802515d6) (w 0x28fc3d7812d021e 0x287c3d180db1712 0x287c3d180db0262 0x12c01287e0931b)) (q (w 0x1f8443582429713 0x2e24388810f050a 0x21ae58280db07b6 0x81c0b388031709) (w 0x43451f81790f46 0x1e8c4c6886b01b6 0x1ebc1d24167943e 0x1f841ec8023075a))) (q (q (w 0x36c099804b1712 0x287c3d1898d10d6 0x12142764b8982ce 0x9f40aa821f0336) (w 0x64c2d74b8f806a 0x2e3c12b8947170a 0xac1ec83ad074a 0x1f84121816902f2)) (q (w 0x59c5c4810f050a 0x1e8c06d898d10d6 0xaec4bc4167943e 0x9b4133825d14fe) (w 0x251e107828a90d7 0x13a402384550971 0x14ec29e83a50512 0x941ed83d9075a))))) (q (q (q (q (w 0x36441181310382 0xaec3ee41c1960a 0xa3408781c11576 0x273c58282d1033a) (w 0x287c435829b04ba 0x200c4a341c182ce 0x18dc15d8650928f 0x1f7415d875e931b)) (q (w 0x5a424285ae9713 0x8243d782890e26 0x210e421869c971f 0x2e462e484f90b89) (w 0x15a2299c3dd0a65 0x9e40fb821f0992 0xeb41d287af04f6 0x9401183db07b2))) (q (q (w 0x2c1406c813100da 0x2df45c44b9382fa 0x4bc025828c972b 0x12940fb4b97821e) (w 0x2e660be819d0336 0xb445cb8b931729 0x59c50f8035053e 0x29da5c9cb050382)) (q (w 0xd841ed83d9171e 0x7040b3803506b2 0x4c40128b93160a 0x2e641684b8f81b2) (w 0xc0b38a1f171e 0x2e3e06c813100da 0x2e6625284a70b5d 0x248a5cdc3e906c5)))) (q (q (q (w 0x248e2f6865f0816 0x26341d28b9b0576 0xf6412183dd075a 0xa4c122857507b6) (w 0x190c5788640973b 0x2e72578c5eb0c8a 0x8c0838b8f0502 0x364098812d004a)) (q (w 0x2e4c58281c1143e 0x2e762d08418971f 0x113c4934b9f884a 0xebc4628ba187a2) (w 0x3c2128b9f05d6 0x4bc5cb829d00ea 0x2e8e5828b95021e 0xa4c12285751245))) (q (q (w 0x248c15d8b9a9247 0x83c4c68ba307ba 0x2e5c4018291053a 0x12c5c981c102ce) (w 0x43c09680db025e 0x2c1450f8b8f172a 0x706109828682cf 0x13cc32082bb0cb5)) (q (w 0x18fa5c7c38d072a 0x18d25c9c6590576 0x19025cac64f0576 0x2e541c6839509de) (w 0x102c4654ba3931a 0x17ac5d188070812 0x12145c748cb931a 0xaec2f68ab7100e)))))) (q (q (q (q (w 0x2c745ca819b1196 0x232e4c6810701fe 0xa225c7c395100d 0x84c10f88031196) (w 0x232e0b3803502aa 0x41c2f5840b100d 0xa1a5d1c64501fe 0xa2a5d2c12f15be)) (q (w 0x2e7a56fc12f15be 0x9e4524836307f2 0xd42ba82d102fa 0x13fc4554ba78f46) (w 0xb440be82791352 0x2e9e3d18035174e 0xb440be819d1351 0x41c5d3820f0512))) (q (q (w 0x2c743d18adf013a 0x18c401a88cb02ce 0x2eae27f85689753 0x2e7c22482eb0c1d) (w 0x1a41aa4bad8a7e 0x2ebe2c082f506e6 0xda427585010ea9 0x1934257835b0b5e)) (q (w 0xaec3258655175e 0x195c5a5864c9763 0x2ece15d84ad0966 0x2ecc403838d1761) (w 0x83c5588bab0cbe 0x2e4c3d182d103a2 0x49c04e80ff131a 0x41c2f68abb0052)))) (q (w 0x16cc5d282890576 0x273c0ce81a703ce 0xb440be827914fe 0x232c5d482bb0c96) (w 0xd458e8b950f46 0x8cb82ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(15,14362075223),(26,12416393279),(28,7822338328240803946633),(35,9187577560622870315190),(42,16616688715103144019930474951534026758),(43,36876591452328371157786674),(45,1581151),(85,136127569817955574348880391086603411529738),(86,1745107),(89,136903963304130),(114,15235301551),(115,1135043461982617789),(138,954867036932235413),(139,121508115734677),(143,8117544759873340907660),(148,139104597278893),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,2028448957264014187371642338213922),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(171,107214464712872),(179,14429921343),(181,819750800968704134),(182,12885680192),(183,55012618834602977764950150),(184,1103501219409232066),(189,1080992019110232231),(195,8597119583838369095820),(205,1053937981860438154),(224,846778446919319706),(233,544997684566941737),(237,11693407061300033432589942695273096705749320957986),(250,7084346957107501006992),(252,1080969475564880016),(253,2914864813214439653393),(256,1139544311555612853),(263,1089971177462849682),(277,6604465837232668205094),(279,35667111987164711735386134),(295,8154433764214355206280),(298,968374536675483801),(314,963875881091752000),(315,1049465171377447046),(317,1116994424628682904),(362,2028466290842674116885172300431366),(363,2028466291749516060052333485178886),(368,15052993570294320398402),(388,963883583378350214),(389,1035941177416278150),(390,1204366),(407,9298280542513307254996),(408,1067477914444718154),(409,128656686547147),(410,113263389532298),(411,128656552321162),(412,36573806500493921026777110),(428,12416622762),(429,13893197962),(430,972895731106586831),(432,9150454358654328406168),(433,133604085973038),(434,9150449853405299318936),(457,2332724719933924086383570313297926),(460,977398780709626007),(462,995411529817456834),(464,133055269994707),(465,117661972979858),(466,133055135768722),(467,133055269986450),(487,136355885326525),(499,968386083359834265),(504,968384431072116872),(537,128658297348290),(538,16242229475),(539,133056612294850),(547,105563519238208),(553,132505379938498),(558,20771641885508748347590385332159676450),(559,13282196222757367775272),(571,95663820357678),(582,819741454247182390),(583,477883545255028006967780769872),(585,918844286824349742),(613,1121515618254315714),(617,1067481768574460076),(621,96217603424391),(622,1139547611231699127),(646,1121515068766748853),(647,9150688575525389566132),(662,8855306451275415355536),(665,8006463455270622101560),(684,58337459774754462762958956),(712,4722915973707069898807),(713,3350817),(714,13318999609771288756258),(716,1035908187906162790),(717,1139547611231772898),(718,11745312907),(719,1089951383434608754),(720,1769677),(721,3948026620171965292614),(722,1040450275608510665),(723,1080944184179867760),(724,2170465435547780508135207559380998),(727,15705358563),(742,684627416971264024),(756,702641815480746012),(771,1121530462130938039),(773,819739254083076150),(775,9187577558973267247304),(776,9335151508261589835914),(777,927821796849270862),(779,36876591452328371157786706),(781,80273610948698),(782,1116972981198831736),(784,1053922586415644778),(786,544971292731129894),(787,1139516821013364889),(788,1121523865061171369),(789,1135006073687965820),(881,864786795631353905),(882,121510599205058),(883,1080959577744744497),(884,1139543211440218306),(885,38688024583651682209234961),(886,38689795484596856347164689),(887,11945877531),(888,1035947225669755014),(889,113809252540462),(890,101717040635967),(891,69519986937908557633470598),(892,1139547609419415733),(893,133602945089690),(894,3800308532600855978026),(895,133603280740522),(896,38689795484596856347287584),(897,7933018794883762299015),(898,136354878636151),(899,65289816507438526236926088),(900,136353804632183),(901,136354878374007),(902,8855198355534348337206),(903,1094481374092542086),(904,118209782169742),(905,9298276039463032791218),(906,118211527385238),(907,4464643552723060965414),(908,544997684231585830),(909,38690090871220856651710520),(910,4612231016111619637304),(911,139104596893867),(912,32342566127358913182040143),(913,1121502420356202632),(914,13960290457),(915,16175005903),(916,14429659278),(917,14429667481),(918,84672663699510),(919,963850593868234838),(920,118207768854664),(921,9297816617319285096494),(922,7084369475653715746879),(923,132504104665257),(924,16175005897),(925,86322065752154),(926,138552827412575),(927,1134987379708313724),(928,864771402066083904),(929,12953518253),(930,139102718124226),(931,139104932716738),(932,139102114037913),(933,139103053611202),(934,139102986444973),(935,657604169670803534),(936,6825826766117115576342),(937,105558351282222),(938,116562259992770),(939,954878032853188672),(940,117659958763574),(941,1117005969500332110),(942,963875885588340800),(943,819735405792378934),(944,106115154256008),(945,106115489980589),(946,139101174358189),(947,9150548936445525671993),(948,1135007169977966679),(949,1040432131183337622),(950,9187573042176412975271),(951,1121496924475826326),(952,13892796555),(953,1695883),(954,819739253143093302),(955,869296444452053116),(956,9298028306845622304814),(957,963855542207430742),(958,819735405523484726),(959,4722929499351238279228),(960,963869287847886934),(961,76169447898688190000627775),(962,119309226680439),(963,127006479401023),(964,10336018579),(965,1253523),(966,1139547611231617208),(967,864775250356781120),(968,139101174382746),(969,97866870808715),(970,16980123832),(971,864771402401169472),(972,78624410157102),(973,10335953035),(974,10402971738),(975,11745280139),(976,14430003350),(977,105565331505215),(978,968379485216170047),(979,4169243409676329164814),(980,113811198787734),(981,1116998272918937664),(982,1089988770453708864),(983,133602945056918),(984,1085473625686343855),(985,1139547611231699122),(986,136352327803005),(987,9335174030109896622264),(988,36876480672772091640733722),(989,1117010363989803073),(990,1135022013384884302),(991,1139547611231748312),(992,136352327802993),(993,12953452605),(994,7822320312739762667584),(995,9187528005075795230806),(996,136902151168153),(997,4722911480553876881456),(998,132504104698029),(999,139104395731117),(1000,121508719665298),(1001,10537255051),(1002,132505916858562),(1003,1089997560506671187),(1004,1089976668779077696),(1005,9297942725251046023214),(1006,783706608773414958),(1007,1099011912761753775),(1008,7932924192900087103622),(1009,1035923583082487942),(1010,133055269232743),(1011,106115154485418),(1012,12349530259),(1013,38690238458686994794610744),(1014,35666521691354353029660697),(1015,4611978786491785805853),(1016,38690090871222504845148185),(1017,1116998273120780461),(1018,103366375194771),(1019,1035927975893524519),(1020,38690238463189494776291420),(1021,105563183693888),(1022,797171222059499534),(1023,529881862313000388621442007054),(1024,1121515066820534441),(1025,12416622746),(1026,7896039728446677811286),(1027,414381199000592410),(1028,85221748457488),(1029,977380085656101010),(1030,2398355978600480645134),(1031,69521167687175055829696706),(1032,6604465837232600956950),(1033,4722929494952654897212),(1034,941322698448797744),(1035,136903761952962),(1036,10067550355),(1037,6604465837232668205078),(1038,6973445756352803045408),(1039,1116976274834137143),(1040,3800308532600788828174),(1041,13892763783),(1042,38690090632502035633012768),(1043,42041297813759992265004813484311380000),(1044,1116999922856960055),(1045,1067423488014942256),(1046,11476877451),(1047,4169243409676597600270),(1048,1117027414004408500),(1049,3800308532600855977998),(1050,76473708765686171906408642),(1051,869298094457880745),(1052,139102986403949),(1053,6973445756352802979872),(1054,4169387542458738548750),(1055,601702334265841999153923293240),(1056,35666521691354353029759001),(1057,9298248997517256466510),(1058,132505916866767),(1059,977398780709625990),(1060,1053940181017772170),(1061,8006823787225169404044),(1062,4169392038360845066257),(1063,139104597278913),(1064,14497259677),(1065,38690090871215907775381529),(1066,1080943079768596527),(1067,4464621029226829250616),(1068,4722929494952654995536),(1069,9150449786876590481433),(1070,113261912252470),(1071,968389382498779286),(1072,38690090871222506590363704),(1073,4722911480554212614192),(1074,968386083359834262),(1075,118211393167510),(1076,4722929494952654798896),(1077,9187347845151943131199),(1078,995414828352340162),(1079,136903694622889),(1080,8486466149785069477952),(1081,119311441690818),(1082,968389382498336903),(1083,12952510513),(1084,9334903783343110029358),(1085,13893132383),(1086,963850593868234847),(1087,1135040155125456986),(1088,8486326530506415587462),(1089,8486326528305781694598),(1090,1035928531287302278),(1091,118761685950614),(1092,995411530153058498),(1093,118761685926095),(1094,12953493680),(1095,1080970025589129360),(1096,136353267253343),(1097,136353804820632),(1098,995412079573213373),(1099,927821796849270879),(1100,113259898986520),(1101,134156726853683),(1102,14362984543),(1103,106114483306650),(1104,4722875449006467973137),(1105,4722929499351238246456),(1106,1802441),(1107,139104060407869),(1108,9335169527061367455961),(1109,1139544858761240749),(1110,37782879889577884168896591),(1111,1139547611231781084),(1112,15638134985),(1113,3505174138770073788433),(1114,126458199326815),(1115,117659421892654),(1116,117657945497624),(1117,37783101309055213106634781),(1118,131955757547615),(1119,9039899997201130422428),(1120,120959232352404),(1121,13892763787),(1122,133605831188693),(1123,553978492321464352),(1124,136905573990569),(1125,6936809037713091256383),(1126,133605831098551),(1127,14765629585),(1128,4722915988552356184126),(1129,133605831123122),(1130,1099011915513651410),(1131,136903627784342),(1132,53801700401793932020301885),(1133,4464404833902378024992),(1134,1135037413930541228),(1135,4501537040869876047934),(1136,133603012305043),(1137,119310703411353),(1138,4501487493027436552234),(1139,16443154602),(1140,62871522110316104501043340),(1141,8966158069548157419667),(1142,4722897966455855996990),(1143,3948026620171965292558),(1144,134156727894199),(1145,13892796561),(1146,9298276039463033012434),(1147,1080992019110232241),(1148,869295345343209638),(1149,1094503914349478027),(1150,106115221495953),(1151,139101174431901),(1152,35667112131297494145032214),(1153,113809789468811),(1154,4722929497700561543230),(1155,75264118741673954950840514),(1156,38690090871215907842482201),(1157,950360688727310483),(1158,76171514204262965718819000),(1159,1121530463808848081),(1160,1022381993579307078),(1161,9335151511563212128460),(1162,139104060408001),(1163,1121529913046130869),(1164,118761685926023),(1165,1139543211373109442),(1166,1094473127419191359),(1167,1103503418432487618),(1168,128106058088617),(1169,41875712372803809995083436234180649014),(1170,968369587530244159),(1171,69521204589670402503540930),(1172,1053937981860438171),(1173,9187577558973267239112),(1174,136903963369680),(1175,6973414231155411451936),(1176,1121530463808970968),(1177,623996742240588306150480822446),(1178,8486331036855090659496),(1179,824256598411174023),(1180,34760417766588171598618703),(1181,15906570445),(1182,9187564034979104710865),(1183,12617859211),(1184,1121502422369616022),(1185,4243174525351855054918),(1186,75264487744112721684529319),(1187,8929070910122409279634),(1188,7158147446950067503250),(1189,5719040153687721467978),(1190,1802321),(1191,38688024583653881836445721),(1192,544999334170386520),(1193,4353900032388126924879),(1194,139104597410005),(1195,139104530301141),(1196,1099011914909532372),(1197,594263812443374558039622746144),(1198,1745104),(1199,12953469085),(1200,1139544861982654658),(1201,1040450275608510671),(1202,4464404833902377828377),(1203,1228939),(1204,8929034874177625145458),(1205,139104932724930),(1206,36876185524866912287866959),(1207,38688024583651132520529945),(1208,963870386151424146),(1209,36876185524866361928048666),(1210,1035943925054292115),(1211,833262149740863630),(1212,9187347845151943131182),(1213,4722911481652784619582),(1214,127005270818862),(1215,76473561182725833756418252),(1216,1139544311153000629),(1217,1121529914053157077),(1218,113261375381550),(1219,12617924765),(1220,13758603409),(1221,2810231495502444639113936191836694553425567818),(1222,100067235807295),(1223,9187573055923462799573),(1224,120956816359563),(1225,124806851911818),(1226,106114483200145),(1227,16175038671),(1228,119311374639255),(1229,1053937981860438159),(1230,8117522241875204046988),(1231,990908476791390348),(1232,1053948427623579802),(1233,38690238463185095320150045),(1234,38688024583653881299574809),(1235,38690238206454624839532573),(1236,810743601982406702),(1237,134156727500883),(1238,9187559539076595622088),(1239,35667554911710855496917071),(1240,6604483882421530288210),(1241,824254399454986286),(1242,139104597278877),(1243,616567892008685805612539707424),(1244,9335174029561080512725),(1245,8855306450725659418768),(1246,66498742345067553988214924),(1247,316949224417041257690812653593),(1248,132504104665233),(1249,10067517575),(1250,968389378673074311),(1251,6825871803763126566944),(1252,38690238463189494776291388),(1253,38688024583651682276286481),(1254,58337644485419819796332607),(1255,16174817453),(1256,626472924366164548418442690754),(1257,16711909589),(1258,1094503914685259949),(1259,8929260076152112210094),(1260,869298644146520118),(1261,76473708765689469971529922),(1262,118761685926041),(1263,12617859219),(1264,4243174525901812154442),(1265,106115490046105),(1266,7785075489943191248970),(1267,1089989871509602502),(1268,7785075489943191248922),(1269,132504104698001),(1270,12282183827),(1271,1139544311555875029),(1272,1139544311555596466),(1273,316950433490470860305430569052),(1274,1040432131183132807),(1275,1103448436743397464),(1276,9335106441478050889866),(1277,139101174317210),(1278,6825871803763126665248),(1279,1040450275608019079),(1280,1089975025887764626),(1281,8929043885225304866962),(1282,1089971176791556242),(1283,8965991411619376218246),(1284,139104530219189),(1285,129205234016395),(1286,132505916833986),(1287,8633923001094430376107),(1288,1089989871509577929),(1289,1089998117913944265),(1290,9335169527061703000269),(1291,9335174027911947329752),(1292,127008090284167),(1293,133603012305062),(1294,1135041812513890484),(1295,118209916559423),(1296,972895730502123655),(1297,1139544862318362829),(1298,1121515618656944322),(1299,1040450275608289415),(1300,136902151110809),(1301,9298280542513307295960),(1302,76171514204273961841959128),(1303,9298280542513911234761),(1304,8117414166480538542228),(1305,574474002033400409435051335854),(1306,139103993299117),(1307,1089974476131958954),(1308,16242270435),(1309,76171514204260216671445193),(1310,9298280542512233455817),(1311,100616455241875),(1312,1135041812513849533),(1313,8154037410059590139964),(1314,1121523865061089449),(1315,1121523315305275561),(1316,117109666349102),(1317,1139531665762648237),(1318,133603280740506),(1319,136905506832565),(1320,1139544862318100653),(1321,1139544861915447469),(1322,106115221553325),(1323,8966153548904489402536),(1324,14497161415),(1325,1121530462131069129),(1326,134702322565274),(1327,4243174525901812195402),(1328,139101174382762),(1329,136902151209143),(1330,995414828285231298),(1331,1139516818865660028),(1332,1094493471136735379),(1333,1121529913046393045),(1334,76171514204269013099806900),(1335,1094493471136465043),(1336,133602072543379),(1337,1121530463137759433),(1338,7379494858986439647366),(1339,133055471313042),(1340,1040450275608486035),(1341,1040449725315375251),(1342,9039454100151123722290),(1343,819754099772031030),(1344,1080994218402029740),(1345,4243174525351855054870),(1346,1121523863249158325),(1347,12282175630),(1348,4612231017210392862780),(1349,13892763793),(1350,20771641895413477735266988153133924386),(1351,9187347847351704600622),(1352,950366185211486346),(1353,972895730904776839),(1354,100063947743286),(1355,1053942376617959478),(1356,103365838323851),(1357,129204562903179),(1358,770149624362426382),(1359,118210788794518),(1360,9150404751430072582169),(1361,129204563075226),(1362,8154384218563153469494),(1363,38689795484596856615723040),(1364,121509458231453),(1365,1286294),(1366,139104060350652),(1367,119311374639250),(1369,1286286),(1370,1035947225669755031),(1371,73751411791970360027955229),(1372,133603280724138),(1373,100065961099318),(1374,14765645969),(1375,106114684625049),(1376,106114214731921),(1377,106115490029721),(1378,133603280502931),(1379,106115221594269),(1380,7121294492848293650486),(1381,139102986313901),(1382,136905506963637),(1383,127005807689782),(1384,4722911482202137550904),(1385,36876185524866912287842330),(1386,4178627025402729510620109333774362),(1387,7121276478450052571190),(1388,752135225852944398),(1389,508963937799643153),(1390,7969961822627082592394),(1391,873801692138889354),(1392,38688024583653881769361433),(1393,9298023808193931870364),(1394,9298023808193931911324),(1395,3505174138220519301142),(1396,824252201505603735),(1397,8929192521607073153170),(1398,873796744135131270),(1399,4353949574183386660902),(1400,5111781311526138751685347160588334),(1401,8486470663288824971398),(1402,8929043883025207804043),(1403,1040432681274695830),(1404,37782437037095381020942361),(1405,118207634554970),(1406,968391031765778567),(1407,8744333213818339852305),(1408,1135039063399309484),(1409,72542670466864250772357264),(1410,1761427),(1411,5608490317826732245016),(1412,316946804609817446647224074265),(1413,4353900032386247614511),(1414,132504104665261),(1415,105564861186112),(1416,2914864813214439620625),(1417,1103514964445528253),(1418,8486470663288824971407),(1419,4169256928722152669198),(1420,55917542032601965157277728),(1421,963870935705796694),(1422,963870386017198219),(1423,4464634545523806363673),(1424,873799495061913738),(1425,995410430507106461),(1426,84122774093914),(1427,84122170114138),(1428,3800452665383265624078),(1429,38688024583653881232490513),(1430,12013715603),(1431,963870935705796703),(1432,4722875446807444717585),(1433,117659958960218),(1434,1135039056150757441),(1435,869293696008708231),(1436,58640023505268317957251218),(1437,810742502202163290),(1438,11745280135),(1439,11745304711),(1440,414381198463721498),(1441,8523215467219075555382),(1442,968389380350853254),(1443,36876591452328370083913778),(1444,133055739748498),(1445,37783101309046415134425105),(1446,38690238422652148850892829),(1447,9335169527061300019373),(1448,9335169527061367193780),(1449,4612194984015327387708),(1450,864790096045736000),(1451,58639654561363699512197254),(1452,14429692051),(1453,32342566113845914739662862),(1454,864787345521631296),(1455,112712559599764),(1456,8929070908473007751314),(1457,10268860558),(1458,864749957629435968),(1459,873797845257437327),(1460,9335142472474495918250),(1461,121510397894802),(1462,9003105604190109843602),(1463,73450730012249808406995078),(1464,76473708765660331235451051),(1465,55919534564749182701256838),(1466,116009886498963),(1467,477900774698721535292756574342),(1468,96217066496016),(1469,1053947878135644223),(1470,968374534997622918),(1471,64986847052151037484908607),(1472,824256600088952967),(1473,1121502422503882887),(1474,7084360467906450227263),(1475,2152260133576361439442611850636021154508415002),(1476,6715398549439050203199),(1477,968374534997680271),(1478,12685041814),(1479,4243165518152533008410),(1480,9298248963432396005392),(1481,1080963977804906559),(1482,963870387493060671),(1483,1540235),(1484,1974499),(1485,1094494020892475438),(1486,1135028616629485724),(1487,138552962351260),(1488,68614510224959430622511298),(1489,76168746800767264455385134),(1491,4929091055061661798765574647963694),(1493,1139547611231781052),(1494,76171514213280611072409756),(1495,34155954825249060871856145),(1497,571983308886833112453963178001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576914,get4 s2576914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16040f4883d0cb1 0x16041b88354907b 0xca416b83c086e3 0xf7c1b88b41065a) (w 0x2e0c10f865d156e 0x15fc17a883d000e 0x182401a85d10b02 0xdc60be80170ca6)) (q (w 0x9ec0d38bab0cbd 0x129c32c81f71766 0x5f40e8862d006a 0x6745b0483d8b66) (w 0x100a558cb8304ce 0x2ac413c821f156e 0x195441e865b072a 0x1e8c2c0857b06e2))) (q (q (w 0x3fc01a8167172a 0x41c2f68abb021a 0x19342d9817d0ca2 0x4c4411806500da) (w 0x2aec3d188cb05a2 0xe5c02a811286e3 0x18243248135100e 0x18a02ac0170ca6)) (q (w 0x1b40458091068a 0x2b4427e80550b66 0x60c205865d07be 0x276432f8b8302e6) (w 0xa4c164829f0536 0x41c2f6865106e2 0x15d407f810f1576 0x59c5ca82450f46)))) (q (q (q (w 0x248a02ac0350ba2 0x19741ef829f053a 0x4b4465829b10d6 0xd42e887a300aa) (w 0x1564c68167172a 0x7dc2b484910335 0x2e9c0aa821f06b2 0xb44098817d00da)) (q (w 0x229420c88951196 0x1f74083836305d2 0x29243d1810d021e 0x44e02a82bb0aea) (w 0x2e540898b8f0c81 0x263415d80ff02ce 0x87c418437180aa 0x15ac212811312f2))) (q (q (w 0x102c322829f0e9a 0x26342f583710812 0x15415d87a3020e 0x268424284f28227) (w 0x2bc45688a7109ee 0x2bb432180a107be 0x2a3c14e829f01be 0x2c7446580210526)) (q (w 0x1e8c2ba812d025e 0x18c40b38b95048a 0xd402a82bb0b9e 0x15415d86370226) (w 0x44e5cb8ade80ab 0xdc63d182991399 0x1e8c0f684af00f9 0x44c4d082d306e2))))) (q (q (q (q (w 0x4c57680550f46 0x13ce097812d1712 0x20f60968021025d 0x197427283eb1759) (w 0x13142448459090e 0x12b432a85750986 0x2d2c32b8373172a 0x12b432a8baf1726)) (q (w 0x2d2c32b8291041e 0x2c31685b30c9a 0x1340258b93053a 0x7bc0f6812f00ea) (w 0xa6414f878306e2 0x1e8c02a82d303a2 0x37a435c83d09e6 0x83c1b18b9b07f6))) (q (q (w 0xaec5248b9f0522 0x15d4097804b10d6 0xa7441e84f30016 0xb3c3d18299053e) (w 0x13ce09680550f46 0xb5c5ca84ad1629 0xcb43298609071a 0x15ec201864d0652)) (q (w 0x7445a586570b02 0x16cc5a087a305a6 0x20f6098864d1726 0xbcc435c4ad0ca9) (w 0xdcc32b883d06aa 0x16cc326840b1696 0xb4c0e885810bda 0x4c40328b930f46)))) (q (q (q (w 0xdcc017808085e7 0x19045cd8b94907b 0x181431c839305ae 0x20f42018329065a) (w 0x2d0407a85cf026a 0x102c52480b9173e 0xaec2f585b10c66 0x4c4411806505e6)) (q (w 0x26342c0857b0aea 0xb4c3c181d1002e 0x2d02179cb930f46 0x102c1cb838f05aa) (w 0x18e430285eb1746 0x5c4c6810701fe 0x13cc087810d1712 0xca416b840285ab))) (q (q (w 0x17b42058b41065a 0xb5415d86090ca6 0x1e0c00b85810af6 0x263417980d9172a) (w 0xb4c0bf81ef03da 0x1e8c14f829906e2 0x2e2402a80ff020e 0x5e279810f021a)) (q (w 0x16ca16ac0690b65 0x18ca16bc5b10576 0x20f2194c64d0576 0x1a42f685d1026a) (w 0xe54320438f8576 0xe3c1c9cba306c6 0x2e4c0e88017061e 0xbcc06c8b95018a)))))) (q (q (q (q (q (w 0xa640bf81ef131a 0x2e2407f8107053e 0xb5c279810f021a 0xdc402a82d303da) (w 0xe4c4c640178f46 0x106445242d789e6 0x15d416b8a4905d2 0x10ca16bc4f3020e)) (q (w 0x196c25784f50966 0x24403838d072a 0x102c00b83290502 0x2e5416b82bb0bda) (w 0x7b407f82f301b2 0x43c0868b8902fe 0x1e0c083837103de 0xa6414f805505a6))) (q (q (w 0x5e279898d0f46 0xcc07d880b01e9 0x5c16742d7818a 0x73a00bc7a300aa) (w 0xb3a02ac2d10506 0x6fc1ac42f38532 0x15459b8299059e 0x4c42e98055804e)) (q (w 0x5c03b812f167e 0xd1c24f4329856e 0x15ac2b4819706e3 0xe4e10f8359071f) (w 0x17421cbc2a30511 0xca600b8329167e 0x182a219cabb025d 0x174400b843300e6)))) (q (q (q (w 0x43c09744338652 0x18160f0815689e7 0x102c2588b530c41 0xa4c14f82990ef2) (w 0xb3c0f285a70362 0x1d04169812f0f3a 0x17a4305c01709e6 0x18e637a8b6309e6)) (q (w 0xa640ab81450521 0x77c0f081bd059e 0x201e169878380e6 0x18845a587950e65) (w 0x7440f285a70962 0x1cd45bc861305a6 0x1ec03986f50362 0x18e631c878b002e))) (q (q (w 0x4414c8203050d 0x80e0de81df03c2 0x434399c1cb0521 0x202c576812c9017) (w 0x5c03985cd021a 0x10cc15b86390baa 0x13cc2e6483d8652 0xca421982b70c72)) (q (w 0xca641e830d107a 0x1cc2e6820305a1 0x41c14e812f00ee 0x5c2e882b70ba6) (w 0x10ce3c582038652 0x1cd43c1829d0595 0x5c08380770866 0x80e10186f50652))))) (q (q (q (q (w 0x474090834900c1 0xca41018ab28867 0x5c39a8ab28407 0xb440de828c8653) (w 0x41c194829d025e 0x287c40341bd802e 0x5c03b812d01be 0xca6097820301c2)) (q (w 0x13ce33582b70ca9 0x18e62f682b70bdd 0x5c1948735025d 0x15ec25b8ad48653) (w 0x19442588b7b0b02 0x13ca37ac01701fe 0x12dc25a864d0e42 0x1bd4204842706d6))) (q (q (w 0x193c32884b116f6 0x1bd600b87a50b02 0x1024213836b0e41 0x13cc19584050b02) (w 0x16042bd84b50ea6 0x1e9433386690362 0x5c07f86f5056e 0x1bd42588b7a8deb)) (q (w 0xb3a37ac329002e 0x1d4e14c873586b2 0x4c23c1c4f71355 0x188402ac07700aa) (w 0xca408780170962 0x15400b47a58dea 0x37a02ac6f50652 0x714098860b02ce)))) (q (q (q (w 0xaf410180e1002e 0x6f402a85e90dea 0x184a101c329021e 0x186c07f807b170e) (w 0x2ddc3054807821e 0x1542f48203100e 0x43c37a82bd0f4a 0x15600b81bd0652)) (q (w 0x6f632882b70cd1 0x152101c30d00a9 0x5e00b82031016 0x80e17482eb0831) (w 0x5c194c09f0259 0x229200bc055021a 0x9b416940558406 0x2b1405284ee8c17))) (q (q (w 0x15a41b8856a8deb 0xb3a3d2c21f06e3 0xbba1c9c2990726 0x5ea403c37f070a) (w 0x5ee2a08543063e 0x144c1da82eb1289 0x75c431480b82f6 0x22562728434907b)) (q (w 0x135a465c29f0599 0x1d2c2b6492388ce 0x135c253846e928b 0x142c151856892f3) (w 0x268613688ca931b 0x13824d5c4530845 0xe1c17749cd872a 0x287e28f8440870f))))))) (q (q (q (q (q (q (w 0xe944f380050615 0x21662c3885894e3 0x614547c31f08e1 0x118c1774ab18a7a) (w 0x2b462c389c8956f 0x8f256ac25d14a9 0xf7c2e84adf84ba 0xc6c2384af18cba)) (q (w 0x17341ef861c9683 0x2d4e12e85449697 0xb4a5b0c1411641 0x2dee0f08b7784b2) (w 0x247a5c3c0d1147d 0x10a42d084250636 0x2e262a18545123f 0x2e3e17582ed0715))) (q (q (w 0x8f25c9c32b0da9 0x1f843974b9b8432 0x2e9618e803e9747 0x2e9e17488e30e71) (w 0x1c44087810d1745 0x9bc1674ba981b6 0x340088620975b 0x2ebe13682671706)) (q (w 0x25ca5d8c2f515dd 0x1a125d9c5810af6 0x1a2c1ca8bb30962 0x12dc33b8abb119a) (w 0x51c39782b705ba 0x4342238b7f0282 0x2dfe07f810f0f3a 0xa2c146819515d9)))) (q (q (q (w 0x193c15b8666976b 0x2ee614e82ce976f 0x29fa41cc8390985 0x29fa5ddc1ef03d2) (w 0x1d525dec1e703da 0x10a25dfc42707c6 0x201c0fb4bc190e6 0x3143af4bc388a6)) (q (w 0xb7c21b4bc58182 0x39616f80e4886f 0x134a00fc3bf003d 0xb7454844d3834e) (w 0x26661e589989523 0x2d22589c3b91625 0x36c58d4b49814a 0x2b5e12d8ad69637))) (q (q (w 0x2f12532c2db14c9 0x161c4344bc5818e 0x2526008894890d3 0x204a3bfc5850efd) (w 0x106c54148138b0e 0x2f1e06289c29507 0x1c825c0c0dd1701 0xc645084721883a)) (q (w 0x24e620e89389423 0x20f25a7c155169d 0x24381483d8b16 0x228e2c288a28e07) (w 0x2c224f9c54d13e5 0xae458b4b09856e 0xe4e0aa83929793 0x234216bc15305ad))))) (q (q (q (q (w 0x16242ad4bcb8b0a 0x2f3e20d8406979b 0x11f25e8c41b0801 0x10e422e447d8aa2) (w 0x10ee21d8a8c88bb 0x25ba546c2b90369 0x16344df496f856e 0x2d362c78b4c937f)) (q (w 0x1c025e9c41f1201 0x162c2474bd58572 0x25260ab8948891f 0x1bd24a1c41b1285) (w 0x162c4f946f5841a 0x2bd60058af493e7 0xb5a584c58f1611 0x151c5e542d7800a))) (q (q (w 0x23b620e88ec9797 0x2bba4dfc519137d 0x106c52f4bd78a3e 0x2f562c78bd494bf) (w 0x295224fc1a1093d 0x14419b4bd984f6 0x234c28a84ec866f 0x271601089c48a2b)) (q (w 0x1dfa5edc2951799 0x40c2194bdd8816 0x2c600582ab0162 0xb32219c4b70c99) (w 0x85411f4bdf84a6 0x96412989a897c3 0x1a8417a86cc97c7 0x2f9e18583d897cb)))) (q (q (q (w 0x27b25f4c0210481 0x5940bd4beb8206 0x2fbe05284f497db 0x2fc6068820b0485) (w 0x50a5f9c1cd0261 0x15d438d4bf581a2 0x1dc2d34bf78afe 0x24025fcc13112ce)) (q (w 0x109a480c5810afe 0x11643704bfb94ca 0x1cc3e94bfd8d9a 0xebc1c5842297ff) (w 0x204a600c2eb05da 0x31c0964c038816 0x19e0338080980b 0xb3a22fc59508bd))) (q (q (w 0x1144276459597c6 0x30262308540980f 0x302e59081630281 0x4c2606c395179d) (w 0x86411f4c0f80de 0x116436e4c118a82 0x442cc4c138d92 0x7840ef8b37001a)) (q (w 0x30563358253166f 0x1c00680110c39 0x77c129825d182f 0x2c6c3d04c1982fa) (w 0x1a9260dc0090e5e 0x13e43574c1d8f96 0x59c11f4c1f8d56 0x308e12982ce9843)))))) (q (q (q (q (q (w 0x18a612c32b08f5 0x8cc144434b8696 0x2b560f48ad4984f 0xa2a614c09d0515) (w 0x5543f38c2b9252 0x7bc41b4c2d8532 0x30be1048712906f 0x30c628a81610b5d)) (q (w 0x30ce24d850f14a1 0x240261ac41510e5 0xdcc434490187be 0x295c0bb8a1a986f) (w 0x1cfc27c89689873 0x1c00680110c3a 0x309e61381ce9877 0x1c0068011028d))) (q (q (w 0x30fe0ff8948987b 0x34620c0110281 0x77c52a4c4382ae 0x311e1d88512988b) (w 0x31262e283730d39 0x1b5a270c42f09c1 0xb32625c6db09f2 0x6ee14c87e70376)) (q (w 0xb323f3c4b50ca9 0x193a626c26d03c2 0x15fc1e34af195e2 0xa544094c4f8b02) (w 0x30fc152828c98a3 0x7fc1434c538522 0x28e42434c558542 0x315e14988129473)))) (q (q (q (w 0x82450d8027047d 0x57c61f823e98b3 0x5543d24027804e 0x1e84189886c8f4b) (w 0x2d3a62dc3d507b6 0x2d3e14d81930dfe 0x144262ec1dd186d 0x2a061b88b511502)) (q (w 0x15125f4c02317d1 0x144a62fc31b0632 0xa42289c20903fe 0x69c5a84c61813a) (w 0x35411f4c639502 0x319e0b2823c98cb 0x8fc1208161187d 0x100c3c1855a98d3))) (q (q (w 0x31ae5368b528f07 0x28742a24c6d88d2 0x5fc1274c6f8a82 0x1fb2638c2d3084a) (w 0x98461e47ed849a 0xa8c1454c7384ae 0x297652e88f098eb 0x177c2e9848b1345)) (q (w 0x12a4257805b0bc2 0x22e443984150b96 0x161420485d51132 0xfac21449a38af2) (w 0x10a263cc8b918ef 0x268e63c85e51346 0x175445c83e90e89 0x17544d185e70e96))))) (q (q (q (q (w 0xebc44588b89347 0x17544d187550dca 0x36458349a39132 0x35c2e64c79877e) (w 0x16140ed4c7b81a2 0x3400885cc83b7 0x1c3104c7d800e 0x50a63fc011001a)) (q (w 0x55c640c011000e 0x90c11f821b02f2 0x96461e85149907 0x1c3094c8584ba) (w 0x1932643c011001a 0x26ba644c69702b6 0x13fc2a049af8a3e 0x32360f7860a9917))) (q (q (w 0x323e29f84210acd 0x135c647850908a5 0x14e42338960991f 0xac41648157191e) (w 0x323e3ca826d04ce 0x14ec16884cf0851 0x323e3ca8c8f0ad2 0x14fc284855f1355)) (q (w 0x126c0ab8499102e 0x1e54133826d191e 0x13443a5842a9923 0x55c40b8c9108ce) (w 0x99c647849b0932 0x15a2215c79504da 0xe7448c4c8f853e 0x1a434e439d8012)))) (q (q (q (w 0x324e29386c89923 0x32560ad85270889 0x494090804500c1 0x195c477864c80c3) (w 0x325e00680148243 0x3400880070b31 0x326e15682ce9933 0xafa4b4c01112d1)) (q (w 0x13dc44d4c9d83ae 0x110e29886250886 0x4b244dc15b0fd9 0x3340a14c9f8042) (w 0x119431440c38186 0x32860688c0a819b 0x328e29185290d55 0xfa5c4c3fd1711))) (q (q (w 0x1b12043c31d010e 0xd541a982f50656 0x2154371866e994b 0x163c2c686d890ab) (w 0x32a60f182d0994f 0xb7c16e82e711e9 0xa6c0c886fe9957 0x32be10484ee995b)) (q (w 0x66a658c3b507fd 0xb42659c0e5090a 0x5541b24cb583ce 0xbec1ad836886cb) (w 0x1cba17dc75500f2 0x4b21adcb3f020a 0x32de08381138226 0x23ca65cc06f1565)))))))) (q (q (q (q (q (q (q (w 0x4243974cbb820e 0x32fe0818788997b 0x149c65184310d49 0x330e037812e9983) (w 0x2162662c54b0d45 0x1e6a22dc45b06de 0x8c3d74cc7820a 0x332e14e8cb69993)) (q (w 0xd92666c1c70261 0xff42a14ccf806a 0x334e1bd842899a3 0x33562128411100d) (w 0x26244718cd78852 0x176465f85f499b3 0x16ec397813b0272 0x32fe037807700e6))) (q (q (w 0x336e27a88d30745 0x4e42ec835b0be9 0x4c4097809d0276 0x794168409d997e) (w 0x32fe157878086b7 0x32fa66ec4ab0d51 0x99c2a14cbf8556 0x102c3514cdf8a06)) (q (w 0x338e403842899c3 0x2cb2672c37511c5 0x274c5064b2d813e 0x4961db812493a7) (w 0x109421383f7100d 0x33a627f856a99cf 0x1e02675c21f0ad5 0x129c3544ced8562)))) (q (q (q (w 0x61e0c384d699df 0x1e04678c267059d 0x33d605e875099e7 0x1d5467bc8170851) (w 0x2c4267cc411082a 0x33e40594cfb82b6 0x10a420a881699fb 0xdac4344cff884e)) (q (w 0x340e25686a69a03 0x33b2682c4310b35 0xe242134ced855a 0x342625686a49a0f) (w 0x1d2a685c1e90d51 0x1092686c96b0636 0x9bc6684d0f8e96 0x12b421b845499a3))) (q (q (w 0xe061c083869a23 0x7ae0f881eb0f01 0x5ee0bd82191015 0x7c610f821b0ad1) (w 0x23da1c3c5170d55 0x23de3c68c8b063e 0x8f2689c50b06e1 0x335268ac2150436)) (q (w 0x345e4c48cff102e 0x109c1bf88170849 0x34641c2874a9a33 0x1a45464d1b92d6) (w 0x10442298cfe9a3b 0x34861c287249a3f 0x180a691c1390be9 0x1ad2692c5ff09f2))))) (q (q (q (q (w 0x1ae2693c5490a96 0x148436e4d298a8e 0x7f43124d2b8a36 0x34be0ea88249a5b) (w 0x44003800d16ad 0xad25abcc3f02ae 0x34c61458291033e 0x34a23c1c54b0f05)) (q (w 0x151c3684d298a96 0x13a40234d338a92 0x29f42a14d3589ce 0x153c35e4a7d87ba) (w 0x118432c4d378dbe 0x67444f4d398caa 0x34a469b4a5594aa 0x2d1e2908b469a53))) (q (q (w 0x195269bcb130a85 0x231a69dc5290a4a 0x2a842e84d3d8492 0x216c2e94aa1903e) (w 0x11842a2481f903e 0x174c15c85ce90b7 0x55c0068c809a7f 0x350627f89589903)) (q (w 0x1b42406c1891019 0x1c026a1c54f0aa2 0xbd45eb4d458496 0x153434e4bd782b6) (w 0x30ac1444d478d32 0x1a542a886989857 0x34760ea8d1c9a93 0x352e2e3824b0b65)))) (q (q (q (w 0x353633280690b69 0x353e3ee82b90e81 0x18cc32089390c75 0xef405c4d518c6e) (w 0xa5436d40998132 0xa543bf43bd8bfa 0x2c2e17a8b0a9aa7 0x336a6aac1611435)) (q (w 0x153435c4d57828e 0x24d26a1cd430d6a 0x42c65e4d59987e 0xb0438083bc997b) (w 0x3461f8c748e03 0x2a360c48a8c9ab7 0x325e0038011192d 0x357630082950dc1))) (q (q (w 0x1a726afc5090a85 0xa9c4ea4d618a2e 0x35162c68d449ac7 0x189222ec45d0989) (w 0x165c0804d6582b6 0xe1c35640018002 0x5a40a341019a56 0x140c2a143878b5e)) (q (w 0x1524367426984d2 0x154436a45978db6 0x3da693cd270d7a 0x1ada695c3b30776) (w 0x19426b3c6cf0aa2 0x8141454a97952e 0x3c00985989ad3 0x1b6c2a586b69ad7)))))) (q (q (q (q (q (w 0x1a64245869a9adb 0x1da63b486ae9adf 0x34ec35285270c9d 0x1c00885e89a77) (w 0x14843644d71801a 0xb0a3f2c7e50d4a 0x43c0a04d738572 0x1c00885a69aeb)) (q (w 0x19f40a44d77801a 0x52230cc6b10c32 0x52631186c10d0e 0x322a311c33f0ad9) (w 0x1484270467d88d2 0x35e62a886688d63 0x15023d5c7ab0b05 0x153c3344d7b8a06))) (q (q (w 0x35fe54186689afb 0x32024e6c42f1399 0x148c2cf4d81833a 0x29fc003800d0022) (w 0x148c28f86549b07 0x3614649865a9b0b 0x1aac2a686a69927 0x36261588c329b0f)) (q (w 0x336a6c5c54d0da9 0x160a6c6c9490022 0x23b435d4d8f8e16 0x1aec28e86509b23) (w 0x55415683709b27 0x1b4c2a886ba9b2b 0x1b142a886b29b2f 0x366e4a48cda9b33)))) (q (q (q (w 0x1b826cec22309d9 0x7da6cfc65f0a3a 0x1b126d0c15302aa 0x364c2c14da38a3e) (w 0x369e2a585bc9b4b 0x17226d4c54b0d65 0x33143574da79b4e 0x5542838370998b)) (q (w 0x36b654a865e9b57 0x1b626d7c29b1969 0x17726d8c6590a3a 0x178a6d9c5d10a4e) (w 0x305a6dac5db0a9e 0xb3c0f381ed04a6 0x30f46cd4db785a2 0x4459d4d9b8022))) (q (q (w 0x36e617a86c69677 0x1be2569c55115a5 0x320453046f984ae 0x32d26decc3f1b77) (w 0x7cc6bb4dbf8562 0x286c6354dc183ce 0x9640a981770302 0x1cde12c873698d7)) (q (w 0x370e34a80690b79 0x1e9e35b85bd0f4e 0xa326e2cbcb12d1 0x35bc2ae4dc7820e) (w 0x307c2ad4dc98d42 0x2da60fc6af0d5a 0x2de08e81230776 0x1eca091c1e70595))))) (q (q (q (q (w 0x5546c44dcb9292 0x373614d89d49b13 0x1b7a6e7c0210f5d 0x160c699cd331b16) (w 0xf6c0158af29b17 0x25246424dd18482 0x30c447c4dd384a6 0x94c6424c3182a6)) (q (w 0x30bc22885ae990b 0x82411f87af04ba 0x375e4cc88cc9bab 0x37163158dc5182d) (w 0x376628b85190d91 0x171a6edc51f0db9 0x377e2e28ddd8a2e 0x378636d8bcb0dad))) (q (q (w 0x378e12e8ad51ab1 0x37666ec8ddb0d95 0x1b626edc1ff1859 0x54c6364de19bc2) (w 0x145c36c4c6d84b2 0x1a7a6f3c6d71bcb 0x147c3634d619ac2 0x147c34e4de98dae)) (q (w 0xc0c1ec4deb8d2e 0x55c0038c408607 0x22ac1b84c41801a 0x294e1588a529157) (w 0x143e15884970a1e 0x25d412c8c590285 0x8044668c8105ba 0x13c25c8dcd090a)))) (q (q (q (w 0xa7c37f82090516 0x440a08ade8403 0xa41e688469bdb 0x37c60d381f69bdf) (w 0x130a468c8d10dbd 0x7b46b8445d88ba 0x376c22885149be7 0x37d625682091436)) (q (w 0x50428a8cad1879 0x286c6558c31185a 0x1aba616c209095a 0xa6c0914df78a8e) (w 0xa6414d8df28247 0x35626f9c2cf05a6 0x204c35b4b0d961a 0x2d840b48b209bf3))) (q (q (w 0x37f606b89c29bf7 0x37fe5c580db0261 0x28c61578a3105a1 0x12403e8a7b0fc1) (w 0x143f18b8694f7 0x32ac0a68dd29c03 0x1f26e9c25904ba 0xabc3e64e03809a)) (q (w 0x4b453d81308f9b 0x1a434f4a7b81b6 0x32442e24e058b8e 0xcde19f83369923) (w 0x21a0d6c1ad0695 0x89404c40878032 0x89606d8c208133 0x31e21a5c1b110a9))))))) (q (q (q (q (q (q (w 0x31c63d48558192 0x31e62948cc09843 0x306a63dc1ed1b81 0xefc5d44c1b801e) (w 0x107e20f8b289753 0x168a3d2c21b0f49 0x10ac6c445a3883a 0x143e0aa850e9653)) (q (w 0x3042472c55111c9 0x27c6144c1184ae 0x2c60aa80b09853 0x1fc25d3c2e3174d) (w 0x9ac63847f18a36 0x29760ff8a5c98e3 0x1baa431c58b10c5 0x10ac63646eb8572))) (q (q (w 0x25fe207897e98db 0x2f825fcc4ab17f1 0x10e422f4be18436 0x117e0aa8c328873) (w 0x1fb2600c3ad1801 0x67c64147ed8a3a 0x320e15c8d2e9867 0x3512419c2bb1065)) (q (w 0x14944a94cc18576 0x34be15c82be92a7 0x209220dc41b1949 0x146429a4825856e) (w 0x1ac62a686b0994b 0x117217dc2eb05f5 0x4c60d445d8b0a 0x2b4e20e8ad29837)))) (q (q (q (w 0x28f24bfc50512fd 0x16346414a3d8632 0x2c2e2928b0a9907 0x20920ddc2530375) (w 0xc17d48258b1a 0x2fd606b8bf485f7 0x1b643548c4b0fe1 0x6744cd4d458bc2)) (q (w 0xa7409782cb051a 0x23ec6184d89820e 0x30b45b08a57021e 0x238462c82091956) (w 0xb440d281f694af 0x41c14e8beb016e 0x30b612d825304b2 0x2bae4e2802515d5))) (q (q (w 0x36ea6e0c1a11901 0x36845ef4dbb9292 0x146c2e34bdf855a 0x6740cd4e078b76) (w 0x2dde0f68b769c13 0x1f8264dc2531935 0x4c402487e917d2 0x307a705c0db025a)) (q (w 0x76461b4c1f8816 0x383e034841e9c1b 0x218a708c2dd09d5 0x1fa46fd48638916) (w 0x385612982f29c27 0x1d43a78b4b1505 0x28e270bc4b9069a 0x4bc70b84af1c06))))) (q (q (q (q (w 0x9fc14080bd01ae 0x380e3f4823d0482 0x380a70bc8630bbd 0x1b42701c4a30362) (w 0x25741c58813095e 0x1b5c35c82ef0816 0x224c701868b0bfe 0x123a701c0550526)) (q (w 0xf7c4ae8e1986d6 0x179c36d8bfd05de 0x15470186910dc2 0x14b414d829d02ee) (w 0x6c408082cf05a6 0x385c2ee4e039126 0x4046a287eb07be 0x122c40a895c8fd7))) (q (q (w 0x1a3436c86d305de 0x224c16881d10fd6 0x380c6168055048a 0x2a245e547eb8362) (w 0x35c460b8b3b0816 0xcd240ac2930536 0x2a262578a39172e 0x7dc0ce8df10fd6)) (q (w 0x964449881505a2 0x6c47018c2d04a6 0x1b6c5fe88528fd7 0x14d240ac6e10bce) (w 0x1b7436b83df1826 0x91440a87eb0bc6 0x17d23f5c1011c06 0xb3c5dc8293183e)))) (q (q (q (w 0x205635186af1a52 0xbbc257838b12b9 0x1a9c40a8c2d00aa 0x1a9435481d910c6) (w 0x1abc33d86ad0b76 0x1fae0d888930fd6 0x31a422a80d70611 0xa6c0b0818100aa)) (q (w 0xb4c29684b31b12 0xc262568437059e 0x14b6214895d07fd 0x15429684b30715) (w 0x224c3f58309185a 0x14b2184c1b11376 0xcd23f5c8930716 0x2cea40aca39095e))) (q (q (w 0x25a43158c1717ba 0xa7414c8df310a7 0x48e09182cf0526 0x30ec60b87f10f01) (w 0x1fc6122825318fa 0xc246d78b770246 0x4c404282d28247 0x216063825b0ec2)) (q (w 0x35c2091c3090246 0xa4c14e829910a6 0xfa184c7f1059e 0x1d840988019010a) (w 0x21639b80c7174e 0x21439b89cf0611 0x1fc6024807c8613 0x512091c3090245)))))) (q (q (q (q (q (w 0x227c14489df0216 0x14d45e58bfc8613 0x1044092842490a7 0xa6c14c8c16824b) (w 0x26ee4718428913f 0x10945dcc3f71419 0x1c0068dec983f 0xa6463581571292)) (q (w 0x31ae16981578346 0x48c6c4c25d14c6 0x37b617a86b28247 0x4b26f9c3c51506) (w 0x48a3f8c1310fe2 0x30fc5304e038f2a 0x2d4463184971b82 0x380c12c82d11b83))) (q (q (w 0x48c14f81231936 0x1cdc3e78dbc9c07 0x380e0918e031936 0x48c701829f14c5) (w 0x1bfc0ce8c848247 0xdcc20f4e038412 0xb4470182ce9c2f 0x30e270dc1231c07)) (q (w 0x48c0d882c91bea 0xa6c6424e1d9c36 0x212c4744e1f8412 0x387c169484b8852) (w 0x23a670d81231c3a 0x386e35383df0bbd 0x387647482590f29 0x1bfc168819d1b79)))) (q (q (q (w 0x3874710cc9b053e 0x18da091c12311d2 0x190432285eb17ba 0x2f76103814491d3) (w 0x18ec2e784f9163d 0x18fc32186450c6a 0x214c6094b1f8c82 0x13e42f348538a6a)) (q (w 0x18ac4e48d769c3b 0xa6c4e4cc7f1876 0x30ee69982930532 0x388e14c829b1351) (w 0x2c7a61dc4b11875 0xf7c38e4b1f8246 0x1de463e8d770f02 0x9141298c19182a))) (q (q (w 0x77c0f082bd059e 0x2c7c0f08c3b182b 0x10244f94b1f8246 0x190c3228493114a) (w 0x12d431e86410c7e 0x48c4498b1f095a 0x48c47486428927 0x23a612d82cf0526)) (q (w 0x2cdc258886318fd 0xa640f08d7703a2 0x78444f84b50346 0xb3c14c877911d2) (w 0x96e091849304b6 0x94c4d481e71859 0x12d460a449382fa 0xa7416789e30926))))) (q (q (q (q (w 0x2f8a12dc12304b6 0xb4c14d82591876 0x96e091825b05a2 0x124e2148ba501f9) (w 0x1652429c8531bc1 0x165639b84ab1c46 0x48e091825b139e 0x96e7018e1f14ad)) (q (w 0x218e28a81bb1435 0x82412d80e5185e 0xabe157876284b7 0x24d2091c25b0245) (w 0x82461784ab1862 0x48a12dc4a50b5e 0xe7421247639c16 0xf7402a814d0b42))) (q (q (w 0x4b442981f7021e 0x36c60d81671bfe 0x9146ec83bf1c02 0x5321cec2590246) (w 0x30dc087869f00f2 0x380406d8131025a 0x305c6db85c70d1a 0xe7437086d90da6)) (q (w 0x1d8c12982590592 0x2aca1cec12303a2 0x9646168e011716 0x48c1ce829d059e) (w 0xa6c12c89c8873b 0x223416882d30526 0x1b6a1cec39d1a66 0x272636b88e98a8e)))) (q (q (q (w 0x2c544f1cc010749 0x36c0988b051716 0xe7425789f38246 0x16bc6ed8514873b) (w 0x321452b4b158412 0xe741048b151b9a 0x58c0398ba8873b 0x59c10382411816)) (q (w 0xefc60d80db044a 0x4c403d89f294af 0x27ce1ce812301b6 0x27cc617820910c5) (w 0xe761ce84b10b5e 0x145461e8cad1ba5 0x376c6fa80dd01aa 0x82425a8dd51862))) (q (q (w 0x30dc3684863895a 0x362c28b8ddf1ac2 0xa6c6e249f383a2 0x378446889f305a2) (w 0x59c699825904a6 0xe7425684b30ec6 0x36bc6e248d18246 0x94c091816711a2)) (q (w 0x221a3b1c76304b2 0xdfc3d0880710e6 0x48c4318762910f 0x16941774763873a) (w 0x1b4c70685c68b4b 0x1a7c32186d9095a 0x36dc5bb889e91a3 0xe7437084b311a2))))))))) (q (q (q (q (q (q (q (q (w 0xe761ce84b50ec6 0x382c12981671b89 0xe740918737139e 0x1d8e46288f48247) (w 0x129c1ce825b0245 0x9646e04123873a 0xa7c1688e15059e 0x544710425b8246)) (q (w 0xa2c02784af0336 0x96c10486ff0402 0x2c3212dc123053e 0x20dc22f8dbd04a6) (w 0x96c41b8e21053e 0x318a12dc123053e 0x12c414f82d11c2a 0x36f21cec12304b6))) (q (q (w 0x27c40e4818f11f2 0x12c410486ff0b5e 0xa7c12d84ab073a 0x96471041c98246) (w 0xa7c16882cf18c6 0xe76256825b9936 0x72425381230392 0x20de1038c648393)) (q (w 0x3202468c1671c15 0x116465248f9831e 0x2c361288bd493e7 0x23ec2d78a5d0a29) (w 0x1bdc3d74a5d8412 0x43c52e46f78412 0x81c06a8880963f 0x19bc15c863e966f)))) (q (q (q (w 0x51c6178b60974b 0x16bc66d4be39956 0x306608788fb182b 0x30b614682a71ab5) (w 0x30b661681911ab5 0xa42618c2a9196d 0x81c0a14c3b951a 0x336a632c28d0516)) (q (w 0x153c34a4c858412 0x41c2f44ca58d3a 0x356e0878cad821a 0x19926c5c39b09dd) (w 0x25ce336866912e6 0x1c426dbc6fb1bb1 0x43c30e4dbd80e6 0xbd434e4dc1821a))) (q (q (w 0xbac1d68be69b8b 0x37143644be7874a 0x2bca6e2ca83078a 0x25d427a4be797ce) (w 0x2a646324dcd8416 0x27e60a289f89533 0x242a18bc3170615 0x29745f1490b814e)) (q (w 0x2f8e438866494bb 0x1b4a5f7c0a317dd 0x2cbc4114dd3894a 0x4c2597c89d0006) (w 0x30bc62c4dd5804a 0x2cbc06e8130985f 0x1acc20e86969bbf 0x2bf41d288749bc3))))) (q (q (q (q (w 0x145754875800a 0xba424a896095d7 0x1adc20e869a95fb 0x3746648dde9beb) (w 0x2bac0984ddf965e 0x2cbe59780dd1bbe 0x21fa6efc41d0b79 0xa42421c843083a)) (q (w 0x344642487f832a 0x380644e84af0b5e 0x380459784b70ded 0x14146c54e01913a) (w 0xf8c4cc88f49b17 0x36c7004e0387d6 0x3886280892a9c3f 0xdd43aa839b10bd))) (q (q (w 0x82c1cf84f490bf 0x82c4618ba28417 0x380470f801f165e 0x388e25785ae8417) (w 0x94442b420b8416 0xfac1f688911132 0x38046fa8de107ba 0x215e105805b02da)) (q (w 0x215c1ec4de18852 0x38046f087150616 0x82e1058b2f1c3e 0xf4242bc4b712e9) (w 0x9f26f0c2dd05b2 0x5145b08243018e 0x2d860a7814b0282 0x2212700ca3d0715)))) (q (q (q (w 0x1cbc597813100f6 0x7c3b98b1b165e 0xd9c05187109c3f 0x215c25b83db1102) (w 0x2cbc3f080db165e 0x2ea21b3ce1f01b6 0x2cbc70f836700ea 0x90c0e6871086cf)) (q (w 0x2f9c0538975014a 0xd9c44e80db15e6 0x228a105cb2f0416 0xd9c44e485784a2) (w 0x387e18a830a9147 0x389635e841d0d41 0x12ac4ba8967112d 0x2cbc06d8af30416))) (q (q (w 0x227425983671146 0xd9e6ef85b88417 0x2ea4104810f0f25 0x12458287e08f27) (w 0x36c597812d0262 0x12444b420b8416 0x10742fb48a3814a 0x37fc53d4b2f8be6)) (q (w 0x183c1d8835c9753 0xfa434682ee86bb 0xa546b94ddf87d6 0x38a61f58de09c4f) (w 0x14c2715c2f90e95 0x38b622c857d0ae6 0x240078013112d 0x38c609c85aa9c5f)))))) (q (q (q (q (q (w 0x1fba4e1c0d91385 0x9343f7c581026e 0x38d6105885c9c67 0x1ad271bc05b02d9) (w 0x35bc245841d883a 0x1fbc5974d6f9bea 0x16c0b68873082a 0x934717874b1c4a)) (q (w 0x38d41f689a31122 0x107434c47ef884e 0x1fbe3f78428883b 0x227271ac8131be9) (w 0x4ec2d647ef8fde 0x53c28a4e39826e 0x230c1b48079028a 0x380c47a839f0792))) (q (q (w 0xf2665584b30b5e 0x32ac1e4833f10e5 0x1d2c3f7842912ba 0x1b1a1e4c7ef10f6) (w 0x109a461c6591aca 0x2d3435c43c98792 0x349427c8c4b0da2 0xef471685f89897)) (q (w 0x15e46258bcd052a 0x2f52625c409179b 0x180c36d8645026e 0x268c1058aa11896) (w 0x12a45548e37096e 0x10a421383ed0966 0xf261e487ef10f6 0x1804625c8bb1c6d)))) (q (q (q (w 0x109c2548aa90db2 0xf2435d86e10da6 0x109a1e4c7ef10f6 0x1fbc43d8d258e96) (w 0x34c53743c98792 0x1adc2058bcc94df 0x172a5e6c5fd0db6 0x12bc3f74e2d9c62)) (q (w 0x17245ed85ac9c63 0xf225c8c5791722 0x1d9c38e43c99c62 0x12cc02d88bd116a) (w 0x10a41ee87ef0952 0xf2400f86ad0416 0x1c74692873c8e3b 0xf261e4801f0cf6))) (q (q (w 0x10a238ec0c51045 0xf2444e87ef87d2 0x1fbe3f783c897b7 0x4b44b3810d10f9) (w 0x22dc19c80bd05f6 0x1d6435688b9116a 0x12cc25b87250fde 0xb8c105801f17b6)) (q (w 0x2e442e343398792 0x1fbe0d280628793 0x5243ec8c30c7d 0xa4c57048b58276) (w 0x16cc56d8658916f 0x22ec0b648c38c9a 0x2274254805b117a 0x1cf42fa801f0d46))))) (q (q (q (q (w 0x19ec353874719f2 0x109c1f5801f113a 0x227239ec3390852 0xce421483eb095e) (w 0x129c71a43398e7a 0x2cbc1d78295124e 0x1d2c55482ef1c4a 0x10842048e2f113a)) (q (w 0x16c0b683390682 0xf9c42688988e7b 0xe141888df506ce 0x5b4125873d0706) (w 0x38bc20e889d00b6 0xce41a0820b10ba 0x35bc25e441d9122 0x14fc49884571bea))) (q (q (w 0x38941d783b9120e 0xdac2b9874b05de 0xce41a084211c5e 0x155a39ec89d083a) (w 0x13dc27f8e251ade 0xe0c508831b0a7e 0x1024210841d0e7a 0x227419c85790ae6)) (q (w 0x38bc3ea889c883b 0x82c719885c8af3 0x270c66388968e7b 0x2274537873d165e) (w 0x2174126884d06ce 0xd9c40383e30416 0x38bc44e8339109a 0x38dc105885d049a)))) (q (q (q (w 0x10742bc8df51122 0x22641f684248af3 0x389444e85790e7b 0x14cc2124579883a) (w 0x21742be8573049a 0x2bac45145338416 0x3244ee8729025a 0x210c299889907da)) (q (w 0x1074448889d0af2 0x251409d892e8a67 0x21cc403834306ce 0x16c0b6842507c6) (w 0x38bc44e83390b02 0x2244105885d049a 0x227439e8533083a 0x36444b4533883a))) (q (q (w 0x241a2bcc89d01a6 0x15f61f5898f0736 0x227429983eb0849 0x10744524533883a) (w 0x2b9c32c441d8a66 0x2f427881fd109a 0x1d5442f83af0772 0xce443d83790416)) (q (w 0x38455084b30b5e 0x2be42d644f18416 0x16cc2e48aa91c72 0xce41bb837b0416) (w 0x107471b84f110f6 0xde45e686d889e3 0xf22299c339083a 0x2a8471c85330dda))))))) (q (q (q (q (q (q (w 0xdec10585810ae6 0x38dc0708339083a 0xddc27884b31552 0x107419c840910f6) (w 0x2a7c1af81308793 0xce41e489a30192 0xce42108745083a 0x10921afc41d10f6)) (q (w 0x21ec19c837510e6 0x21421afc35f083a 0x2d3445c85f511c6 0x7c33d86a3109a) (w 0x244c1da87448793 0x92c1e486af081e 0x1a9c105875906ea 0xdec2dd8379117a))) (q (q (w 0x7c33d841d0eaa 0xd7c3568e370672 0x43c2d3435f803e 0x2aa421243c9821a) (w 0x77409c82c489e3 0x160643987448a67 0xebc1dc89631255 0x12cc20e45ad87d6)) (q (w 0x1d541bc837706ba 0x10741af83eb10f6 0x2aa4059435d8672 0x4c2059c33906ee) (w 0x17d2186c30d01be 0xd7c33d80b31896 0xce420e8379117a 0x7c1ae86a30d4e)))) (q (q (q (w 0x1abc3a589d08167 0xd7c1ae867b0166 0x10741ba837906ee 0xf4200fc339003e) (w 0x1a2417740b38622 0xd7e062813086bb 0x34ba20ec10f0f35 0x12bc00f473d8526)) (q (w 0x210e03c81328eb3 0xc2a426c0d91045 0x2a7c38a84ad1baa 0x2274064801f0672) (w 0x3ec10e80b890a3 0x22cc1b3485f81ee 0x5b41248339110e 0x12c44c2889900b6))) (q (q (w 0x7c105885d113a 0x43c3cd83668673 0xce42bc896f0276 0x5b46fa898503ae) (w 0x15cc02d84a50962 0x2264105885d003e 0x38b200fc75910a2 0x147432b405b9c72)) (q (w 0x82e00f858282db 0x1b6a19cc81f0c8d 0xcca1b3c58b0b0a 0x37e435a4573867e) (w 0x9401083d88af3 0x214655082c08eb3 0x21762c285870db1 0x25b243dc51d11d9))))) (q (q (q (q (w 0x1d641854891803e 0xc2e06d871107b2 0x204a44bc2ab19e1 0x4dc2f9489990ee) (w 0xfb41f48aa90bae 0x4dc2fb489d8cca 0x5b436948a38bb6 0x21a20b6c01f0392)) (q (w 0x36457648999132 0x22e639c8aa89167 0x82a45dc57d173d 0x27941ea48bd8a4e) (w 0x24be2348a449227 0x19aa456c01f1159 0x16924b3c6730a32 0xe14214498593ca))) (q (q (w 0x105455b853e931f 0x296c67f49a38822 0x12d451949e59256 0x149c3264a458a8a) (w 0x16243374a5b8d2e 0x112c2754a9f8b0e 0x149c32c444b8a7e 0x20043054ab78d8e)) (q (w 0x149c2d9480184da 0xee422583d095cf 0x12b436a444b875e 0x1b8257ccd9f11da) (w 0x14643634b2f86ce 0x184c4f489c49723 0xe344e249e9803e 0x7c56984030c42)))) (q (q (q (w 0x1a400a49c593d2 0x2f36034883293d3 0x2f6e20784530851 0xf9a625c01f0805) (w 0x1a7a1f3c7250622 0x19a2692c6650b1a 0x19ba6b7c6bb0b1a 0x1c0a3e0c7c1194e)) (q (w 0x7c3d54ca785fe 0x2e465c886d89bab 0x16f2510c0dd1441 0x343429f4df58272) (w 0x162c34d4d0d89fe 0x162c3674df98d3e 0x162c35b4e258da6 0x22ac1684e2d8d76))) (q (q (w 0x1b2c2c586c69c5f 0x162c1b985c69c63 0x38d61f4874a9c67 0x32aa71bc1ed0c15) (w 0x1e8c6c74e299c52 0x19d271dc01f1b1f 0x1ed63da86e10b1a 0x24ce47882091265)) (q (w 0x16bc2558e3b9c76 0x38f669387b5094e 0x38f41d784a7124d 0x24cc6c74e3d8406) (w 0xecc25385af0956 0x7c69387b51c7a 0x1ed442887aa9b1f 0x33046ae4851803e)))))) (q (q (q (q (q (w 0x16d21dec3bd154a 0x252c0894aa5986e 0xef4332866d0656 0x10243d188510526) (w 0x36c4fa43bd803e 0x21461048b051752 0xd8c20c8d27077a 0xef66c78203096a)) (q (w 0x4e42e6841d0b55 0x1e6c71c494b826e 0x252c2e585e9021e 0x179c45685de93eb) (w 0x4c41c6806d1c72 0x27d418380d907b6 0x1ed43d54ba9960a 0x2ea65d487ab803e))) (q (q (w 0x364098806d00b5 0x2ea24facb0513ea 0xef444e88510f46 0x102469384b5173e) (w 0x214615b8582877b 0x4b409880ff1389 0x349c5cf8e030f3e 0x227625c88f5073e)) (q (w 0x10246c783bd0b5e 0x18846288446877b 0x43c1e48cad0e7e 0x1e2c394812d0eb2) (w 0x10241de83ed0192 0xf8c5d043bd9b1e 0x80c1de83af118a 0x203e1d7880e877b)))) (q (q (q (w 0x160a4e2c3390e35 0x1ed45d0c70b002e 0x33245b04ba9803e 0x2ea406d8b1f0262) (w 0x2c7e1de84ad160a 0x2e7c1f68b0d0bcd 0x152c6b686e10cea 0x12c41b184a5163e)) (q (w 0x80c1de84ad101e 0x16d46ff89c4963f 0x17bc4b3866b026a 0x27d4339866f0ba6) (w 0x2c145cf83dd07da 0x12944078b1f0f6a 0xef610183bd095a 0x4b24b3c2b9154d))) (q (q (w 0x176c39480c91012 0x15e24e2c1370272 0x17dc14a84091b1e 0x2a9e1de86690d7a) (w 0x12c41b189c512cd 0xa5455384a50d6e 0xef435e85f70cd2 0x135a1dec2030f6a)) (q (w 0x89a490c9791242 0xa64473820506b2 0x4c43f8899b000e 0x2d449081ef03e6) (w 0x273c5cf83ed1332 0x23d41a08347073e 0x129c5cc880f0832 0x2d61de82030956))))) (q (q (q (q (w 0x89e1e8844f0ec5 0x218c00b8d270415 0xebc1f18226889f 0x1d6c195898a844f) (w 0x113c6cf816d1b62 0x218c1138d270812 0x2174597416d803e 0x22720b6c16d089f)) (q (w 0x2d40b685af101e 0x5b61de82030812 0x15e414b845b0c31 0xcec27e84fb03a6) (w 0xd8c20c848b0ff2 0x129c25a82270d6e 0x17dc69382030812 0x1af435d85850d6a))) (q (q (w 0x16f41498ca883a7 0x116442c83730af2 0x1acc05a86b70972 0x1af435d86b503a6) (w 0xef4204816d0d2a 0x113c0918ba0816b 0x242432f416d803e 0x35b43708bfd0bce)) (q (w 0xf741f6816d0a96 0x113c091870b173e 0x12b440783bd094a 0x5b600f8203016a) (w 0xf741f689090bb5 0x1adc3288459173e 0x1c2c0b686bb0d66 0x1294407844f0246)))) (q (q (q (w 0x80c1de80b5095a 0x162433440b5803e 0xfac45d416d8d7a 0x2e8a0e9c0b50406) (w 0x89e1df80db0f26 0xa5e1f5844b1c41 0xef624585870aad 0x80c0e98297173d)) (q (w 0x16ca05ac0b507d6 0x21220e9c5bf02b6 0x7c48942978e1e 0x5a406e87ae8897) (w 0x13c084814288b7 0x38ea27ec6ff149a 0x12ac69387b50b5e 0x155e25385af118a))) (q (q (w 0x155c2bcc3eb1171 0x7c2004557816a 0x1d8e083872a8c33 0x84c13c83ed0851) (w 0xb3c0f784cf0e26 0x129c2d78b1505a2 0x2d42ab84ab053a 0x16922abc0b50af2)) (q (w 0x15e62088415186a 0x1fe600f88d91b91 0x1b3c20186ef03b5 0x187c35f86d30cda) (w 0x1fe457c88910d06 0x10242748aa9061e 0x1e8c00f838d0f6a 0x15e417e83d901b6)))))))) (q (q (q (q (q (q (q (w 0x76e25a8c351552 0x1eac187caa11a5d 0x44c149811b01fa 0x11545198add0216) (w 0x201c18d831d0696 0x1e8c23b87b50852 0xbf40ed8411096a 0x46e00f8c351552)) (q (w 0x116c47883cf09f9 0x51a08dc1db0236 0x46c05a41db8212 0x291208dc5571a4e) (w 0x138c554846305fa 0x10541f589a30b4a 0x50c14444e38822 0x76a084c70f0212))) (q (q (w 0x42c08441db8216 0x2d4271811a8213 0x7c27e8da48217 0x12d44928a1918ae) (w 0x30d455482fd07b2 0x19a435e8d270812 0x138c0b686b70d6a 0x42e2ab80b50216)) (q (w 0xa3440181910019 0xb3c0be8109052e 0x2f0a084c29d05a2 0x30d4381842904f6) (w 0xc1c0be84150822 0xa7416882cf0212 0x7c22781c9096a 0x138c05a810b0aae)))) (q (q (q (w 0x72c5034109816a 0x41c559859d00ee 0x2d42ab81090972 0x2a7c59a86748213) (w 0x46e0ca81428217 0x12c408442fd8522 0x13f6252810889d3 0x56c221c24b0885)) (q (w 0x1b3432f86e117fa 0x155e2a58d6d0cea 0x2a84149834b057d 0x30d43b18cb7131e) (w 0x22bcc44f1552 0x100c118832d012a 0xf641c680bd0802 0x1c5c17882f707a2))) (q (q (w 0x19ac339864702b6 0x183433286610cde 0x1c2c08884090af2 0x11dc2ab801f186a) (w 0x12b4385844f0f46 0x2d408484e909fa 0x30c1844001803e 0x9e438a8bc3194e)) (q (w 0xb3c214888f02fa 0xa744c782d11416 0x42461a8aa90002 0x2d420a841109d2) (w 0x76c52e400189fa 0x30d45548a691442 0x104400084ad1266 0x62748109016a))))) (q (q (q (q (w 0xf440cc84e70521 0x4b4010831100fa 0x2acc4f28cff131e 0xfac55484e3020e) (w 0x13a405a8109094a 0x56c32c40018002 0x263c3d340958d8e 0x18dc359815b1172)) (q (w 0x30d455484e9095a 0x19440de8109016a 0x30e05a8ccb0002 0x288439d88fb0c35) (w 0x30c61a8aa914d2 0x2d605a81090002 0x34943ad88510c99 0x30e00f8d490cca))) (q (q (w 0x2f6a084c8ed0cd9 0x2c220dec0b51c6a 0x177c36781db9296 0x176a17bc5fb0cda) (w 0x17dc33486b703b6 0xf9c50c82f711da 0x147400f84b508ee 0x76e25a87a30f82)) (q (w 0x1aec3698d9712d9 0x16941c6839f03b6 0x104c204874b1c6a 0x2d40de80c3081e) (w 0x38d44c241db803e 0x194432b85510656 0x103c209840903b6 0x76e00f80c3016a)))) (q (q (q (w 0x177c2e081370dd9 0x16f217bc5fb0d9e 0x23b42fb86b70a66 0x42433442f785ee) (w 0xf9c40f898f05ee 0x38d43a587c10826 0x1c2c06181bd016a 0x263c46140c383b6)) (q (w 0x191c32c810988b2 0x38d4061865d0caa 0x76c0de80b50e96 0x365c2c140c3802e) (w 0x322422141bd803e 0x193434d869708b2 0x1f0438586650d3e 0x1b1c67d85c283b7))) (q (q (w 0x263c40f895a85ef 0x1d2c1f487c107ce 0x30c25284b10826 0xd2c5884309816a) (w 0x56c4c7832d8b6a 0xc24335874b1c6a 0x1294258847703b6 0x7c05a80c3095a)) (q (w 0x1d2c71a81088613 0x197432a86470cb2 0x30c25684a50612 0xf9c4fa4109816a) (w 0xc2605a84130e96 0x201c323815b0659 0xc243358e350852 0x103c23b81db0212)))))) (q (q (q (q (q (w 0x30c25884ad094a 0x12c43d1801f016a 0x30e05a84170186 0x2f62084c74b0169) (w 0x76e14f83711156 0xc262ef85510bb5 0xf9c200c88f06c1 0x12d4253840385d2)) (q (w 0xa7c1748873131e 0xba41f383608887 0x42422185af1412 0x42605a80c3053e) (w 0x1d2c71a898f0805 0x42425284b1053e 0x3432061c0b50186 0x5f447b410987d6))) (q (q (w 0x100e61e8dca87cf 0x30e05a81090185 0x42600f855112d9 0x110e526804f0dfd) (w 0x38d45348a21044d 0x2d606180b50e96 0x65c25284ad0401 0x18c2061c20914c2)) (q (w 0x12b42588d6b1aca 0xadc2c6887b0d0a 0x4c466875f0cc6 0x13d40fe8009001e) (w 0x80634682df05ba 0x8046f083ed06c1 0x2334275856309fe 0x19fc33b8e291412)))) (q (q (q (w 0x2d605a82df05ba 0x2d4493880f14e1 0x147429186dc8403 0x196c28b865c89c7) (w 0x30d450944e789c6 0x7c1e044e99552 0x101600f84048783 0xf1a1e2c01f0789)) (q (w 0x7c1e143c7803e 0x101e00f84068787 0xd521a9c01f06a5 0x7c1a84355803e) (w 0xd5e00f835686a3 0x164227ec01f1795 0x7c4f04533803e 0x15e600f897a8aaf))) (q (q (w 0x48223bc01f08ed 0x7c4824121803e 0x164600f87828b07 0x214a2d2c01f11bd) (w 0x7c3dc460d803e 0x198600f88ee8c3f 0x722341c01f1be5 0x7c09141c9803e)) (q (w 0x1afe00f89728247 0x8fa00fc01f1b89 0x1bb65ab8c3f06b2 0x24b45178a2d0401) (w 0x1bbe34586ab07d6 0x32343e6889712d1 0x18a623486288e07 0x25a2286c2670a19))))) (q (q (q (q (w 0x223464682d10536 0x9b453686288e2f 0x1cee215815308d2 0x99c1678b130a81) (w 0x13340f4842712d2 0x133639d8717099e 0x1ba64b586e91235 0x133433885890dbe)) (q (w 0xcac1ab44cd8d16 0x1cee16f8e108e2f 0x22bc27f849905de 0x1e0e25584768eb7) (w 0x199a3d5c5710785 0x191a3dcc6af0b12 0x179a3fcc65f0b12 0x19aa40fc5d30b12))) (q (q (w 0x2562428c6cd0b12 0x21761f588539732 0x218e34885890cc5 0x15c443dc0bf0789) (w 0x109c26782d2913b 0xfe43ad8a0d10c6 0x3632267c85d0a76 0x10923adc9590a06)) (q (w 0x162433244cf899e 0xfd4211485d8d42 0xfd4280890f099e 0x2312267c4cd099e) (w 0x1b5245dc5711222 0x30e43fc48c38b12 0x217417a83dd113a 0x14dc29d84d710a2)))) (q (q (q (w 0x12a45cc84ab12b2 0xff440f84a70f72 0x205c1a384cd07ea 0x14de26788630852) (w 0x5b429b84a90001 0x626684cf10c6 0x14fc22b88bb10a1 0x1ee442882f50a02)) (q (w 0x114c2be885d1306 0x41c183790842 0x643184cf099a 0x135a29bc2f5078d) (w 0x15f60a8817d11ba 0x1fe627f840f10a5 0xfac29f84670e95 0x1fe627f873b0ff2))) (q (q (w 0x2d43ad87cd1739 0x18a42548b99118a 0x133426787f90002 0x14ec3a18d8c8c53) (w 0x2e6464689590a06 0xfd426687f90002 0x133e267862907d6 0x2272314c5710789)) (q (w 0x106c353475b85ea 0x34dc211441b8656 0x207e1ca83c68ff3 0xfac1e8485385ea) (w 0x22ee2058108913b 0x18aa46cc5750369 0x99c46fcd770b0e 0x99c51b48ef84da))))))) (q (q (q (q (q (q (w 0x23e247bc8cb053e 0x232c4d088f704ce 0x23e60108aea91ef 0x241611484b31925) (w 0x311a484cadb0b89 0x243e498885b043e 0x10942148a110e95 0xa4c4b349118d16)) (q (w 0x294024859e9227 0x3244ee8131025a 0xfcc1148c931432 0x13a248dc4e31946) (w 0x87c13944e98d16 0x364069859e9263 0x11da499c7d30262 0x1ac045494b896a))) (q (q (w 0x360c2cf805903ce 0x221c020850d01a6 0x200450982ef0716 0xfac2d084291432) (w 0x24141148c930d16 0x12ec2718ca31236 0x15fc584894a8083 0x10433882291926)) (q (w 0x109202cc91b0bc6 0x4dc2ff83eb09d2 0x13a4020867089d3 0x324c48d85e300b2) (w 0x1062718ca30452 0x324c02084a70dad 0xfac48840418452 0x241a02cc4a70fca)))) (q (q (q (w 0x1a2c1bc8453127a 0x1f941f58059145e 0x12dc4eb44e3894e 0x24b406d83d5075e) (w 0xfac02c84e30dde 0x129c36487e50a4a 0x1d5202cc0410cb6 0x150a271c3770b5a)) (q (w 0x25a2274c2571736 0x2ddc53182d30346 0xa7c0ab450d84ba 0x1bbe1d883a48b5b) (w 0x1d5418580a50749 0x1a2c38a892b0762 0x196c06d83d500b2 0x10a43f283eb0082))) (q (q (w 0x1baa38ac7e507d6 0x241e2b889058276 0x263c212874b1455 0x12d432089070b8a) (w 0x19c412282630bc6 0x196c3458b530a8a 0x167a483c7150082 0x4c4096806b021a)) (q (w 0x2446020865b1bfa 0x98c162813b0bc5 0x196c2bf8571048a 0x6da48dc1dd0082) (w 0x2bdc0ac86411922 0x15fc0ee891b0482 0x246e2e280410cb6 0x246c338891f0c0d))))) (q (q (q (q (w 0x1b5c34589071222 0x1c54020865b00b2 0x2bdc0b487f08c0f 0x196c02c8ab10482) (w 0x1fc630387150082 0x4b409880491c25 0x229c6b9490784ba 0x28744b4874b093a)) (q (w 0x2bdc2a081610c82 0x205c1fc85710482 0x1b5c0ee87f11822 0x241c338813b00b2) (w 0x1a2c020865b0e2a 0x181c1fe85e30b8a 0x17140ee813b138e 0x16436b857f0ae2))) (q (q (w 0x19c430383fd0bc6 0x10432d8715120e 0x4dc713449d8d16 0x25ac2ff81d70dbe) (w 0x303c1bf89890c82 0x178c4838671093a 0x1a2c30383fd102e 0x1b5c020865b0ae2)) (q (w 0x167a1bfc71500b2 0x196c06b80d1083a 0x315405b449d8082 0x43c559804b0086) (w 0x167c06382950bfe 0x181e14980d701a2 0xbbc3a583430ad9 0x1fc64b58b8f18be)))) (q (q (q (w 0x1194523884708a9 0x181c3f886de908f 0xb144b382450526 0x7742bf85710d16) (w 0x171409d80590dae 0xdfc06385e3093a 0x15fc4a580410cb6 0x16b416940598e2a)) (q (w 0x19c41bfc25d14c6 0x12cc020865b00b2 0x2c146ff40598e2a 0x2e1c0b28a7a893b) (w 0x2bac2cf45ad800a 0x4b402485ad0c0f 0x127406d8dd90262 0x10432d80590202))) (q (q (w 0x1665ea894a8083 0x8fa24ec0dd1525 0x25d457945ad81b6 0x9143754715800a) (w 0x5d60ba84388fe3 0x10e6036806b0b3d 0x167a453c0410415 0x25a2483c0c50182)) (q (w 0x9944b4491183da 0x1b94049491b84d6 0x40c21c491f81ee 0xb4a4a5c131025a) (w 0x24464ca8ac71222 0x20e04182c90239 0xb4208ec5870415 0x25c041895b853a)))))) (q (q (q (q (w 0x2acc48881270872 0x2d9c55940979296 0xb441b08da10162 0x12ec1b381c9053a) (w 0x1a2c67f86dd082e 0x1faa04bc097084e 0x49c3034911896e 0xd144ce8103020a)) (q (w 0x1b94499887307c6 0x2302081c68b012e 0x1b941ff83b7876e 0x40c04b83190d16) (w 0x181e51c86d08207 0x205c1fa8345133d 0x1a2c04b88c18dca 0xedc50640978206))) (q (q (w 0x40e04b86d70d16 0x7bc16984a50af9 0x24ce15d820a876f 0x25a444681e50c82) (w 0x16140e4865b076e 0x2aa436f8d29063e 0x1b740818421082e 0x25c36b87030f9a)) (q (w 0x229a04bc0410d16 0x105c36f85871a52 0x1c0e5a981c88207 0x1b5c2c38103002e) (w 0x2aa445c86df0636 0x25c2128429082e 0x5c10540978d16 0x252e02081c90207)))) (q (w 0x40a4b6c26705e5 0x34a44a5896d0a1a 0x4d42e280410aa6 0x143604b85e30bfe) (w 0x103c21283b5109d 0x4d42e2868b100e 0x25ce04b85e30bfe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9298280541960866373746),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1491007),(15,599232499849341927386772070422),(19,828762948294205575),(26,12416393279),(28,7822338328240803946633),(32,16241320050),(35,9187577560622870315190),(42,16913080476),(43,36876591452328371157786674),(44,8522904704549994823712),(45,702645114417717281),(48,66498447197157976588845200),(51,24181431194046605044023303),(65,477900774514168514617399189647),(66,132504104657049),(67,114910240563337),(74,8855473083357954695207),(75,1089977223233077362),(76,134700644655253),(78,7895994640765840269329),(85,136127569817955574348880391086603411529738),(86,1745107),(88,869294244422115472),(89,972895731106586825),(90,133605495595214),(91,56826155056903920744022156),(97,9335147005212926419127),(102,1121523315305357481),(114,1859759),(115,1135043461982617789),(128,136355683942519),(129,100064149061750),(132,481935743771099215),(133,138554572800129),(137,13020659866),(138,954867036932235413),(139,121508115734677),(141,873794546454118534),(142,563017031550378046),(143,8117544759873340907660),(144,70729761325719340385222670),(145,1135043458492719232),(146,117110606110860),(148,139104597278893),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,594245071879327059109264850984),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(171,9298280515572386422961),(179,14429921343),(181,819750800968704134),(182,138551351058522),(183,55012618834602977764950150),(184,1103501219409232066),(186,297137347494716231541116469282),(189,623997044361407791257462661287),(195,72846488431829688402452620),(205,1053937981860438154),(214,130302598029450),(221,869295345544585383),(222,9150638973249540505662),(224,846778446919319706),(228,136352395354240),(233,8486322008206566809616),(237,626472622282310626644432699544),(245,8892294512816187121750),(248,139104060121269),(250,7084346957107501006992),(252,1080969475564880016),(253,2914864813214439653393),(256,69521389061617488005497026),(257,138553297805468),(261,70376932425790),(263,1089971177462849682),(274,118209782366271),(275,1094492919233134726),(277,6604465837232668205094),(279,35667111987164711735386134),(295,8154433764214355206280),(298,968374536675483801),(301,9335169525961721389239),(308,1121529912375025817),(314,963875881091752000),(315,1049465171377447046),(317,1116994424628682904),(331,73450877491609213990944902),(343,106114617548957),(362,6715263404610951700495),(363,828755250638954631),(368,15052993570294320398402),(377,12953518261),(379,4868347800819934109291414248882223),(381,113812943945863),(382,7158138437550581366918),(385,1040450275608486038),(388,128653062004760),(389,69521204589668203077492890),(390,963870386017124486),(391,614073271218727776875576688687),(395,1035941177348661382),(404,12013748371),(406,594269252609342146939411882022),(407,9298280542513307254996),(408,1067477914444718154),(409,128656686547147),(410,113263389532298),(411,128657693171867),(412,9150449851754151936057),(421,1080969473349263407),(424,43985767317574),(425,43985767317518),(426,43985767284750),(427,43435675926542),(428,12416622762),(429,132504104698031),(430,1080980472493310064),(431,10268819591),(432,9150454358654328406168),(433,133604085973038),(434,1116998273120706712),(435,138554572284025),(440,9335151511563211866284),(447,16711688375),(448,1085484072456175761),(451,8634098644228005576842),(455,76473561182700541968744619),(457,1139542660073562287),(459,139100369076394),(460,977398780709626007),(462,9335169525961520062647),(464,133055269994707),(465,117661972979858),(466,133055135768722),(467,133055269986450),(475,76171219011321789555417257),(478,4612235521361185693788),(480,531473140380483654),(481,531473140380483606),(482,531473140380385302),(483,531472590289027094),(484,131951798304880),(487,136355885326525),(499,76473745663680668939722921),(504,968384431072116872),(512,614090802156015483349516877968),(513,9335174031206992150696),(514,549489738181591066),(515,549489187821797402),(525,579425459515802144929881874446),(526,1187979),(527,463918595744325646),(533,139104932995265),(537,100067302817846),(538,16242229475),(539,16242262243),(540,1089951383904444530),(541,2535600817311215543840439949131810),(545,133603280740491),(547,105563519238208),(549,65289927034748691030958154),(551,138555110064257),(553,132505379938498),(557,1094501717473943687),(558,2535600816101219682461846952345634),(559,9335169527061702738093),(571,11677450286),(574,481939042305916970),(582,819741454247182390),(583,58335135439958580807794768),(585,65288783417697960520188038),(590,972895730905047175),(591,1080994218401956011),(613,1121515618254315714),(614,1121529364296507506),(615,136905371951218),(617,130307833077937),(621,96217603424391),(622,1139547611231699127),(624,36876591447820373215297586),(625,75264487703579775886549186),(627,136355683680375),(628,1121515066753458342),(632,118760679162013),(633,1035933479626129471),(638,68727597850686),(646,73147133214515037450682401),(647,9335169527061300125869),(649,1135041810500346035),(650,9298276039463032750258),(662,1117010369292337304),(665,576527828351696951),(667,4353895519991332724758),(683,517964540790063178),(684,58337459774754462762958956),(697,128657693196491),(700,576527280475168830),(702,623994626214584623076549796009),(704,1139528917117927618),(705,576529479699750974),(712,601692661014597148005957599258),(713,3350817),(714,1085473625350701102),(715,1135039063197180016),(716,1035908187906162790),(717,1139547611231772898),(718,11745312907),(719,1089951383434608754),(720,1769677),(721,481935193277063238),(722,549504033309073470),(723,1080944184179867760),(724,2170465435547780508135207559380998),(726,118209849516210),(727,15705358563),(742,684627416971264024),(756,702641815480746012),(770,7195099482442733838508),(771,8929287092249566265450),(773,136902151110825),(774,343045836833112708383660386761756633448504),(775,9187577558973267247304),(776,9335151508261589835914),(777,927821796849270862),(779,36876591452328371157786706),(780,549489738181656650),(781,80273610948698),(782,1116972981198831736),(783,4501523518525920698394),(784,1053922586415644778),(785,1139540461855793340),(786,544971292731129894),(787,1139516821013364889),(788,581012736281460758),(789,1135006073687965820),(796,864791194482761756),(816,481935193277063182),(830,9335174031211085889705),(833,69517588577404914498134038),(856,4243233078744013488178),(863,70729761370772379223457818),(881,864786795631353905),(882,121510599205058),(883,1080959577744744497),(884,139104932995266),(885,4722659247634904252433),(886,824253301218672790),(887,134706416476306),(888,1035947225669755014),(889,113809252540462),(890,134156727582867),(891,8966153548354129412230),(892,1139547609419407541),(893,133602945089690),(894,3800308532600855978026),(895,133603280740522),(896,5111761478491907553588130760482848),(897,1044953873759264896),(898,136354878636151),(899,65289816507438526236926088),(900,136353804632183),(901,136354878374007),(902,8855198355534348337206),(903,1094481374092542086),(904,118209782169742),(905,9298276039463032791218),(906,69521167655635012883234963),(907,481935193209880590),(908,544997684231585830),(909,38690090871220856651710520),(910,13892788359),(911,139104596893867),(912,3948067152569081397327),(913,1121502420356202632),(914,13960290457),(915,16175005903),(916,14429659278),(917,14429667481),(918,84672663699510),(919,963850593868234838),(920,118207768854664),(921,97868280184975),(922,106115490029738),(923,132504104657065),(924,16175005897),(925,16376553667),(926,6973445756352400326703),(927,1134987379708313724),(928,864771402066083904),(929,12953518253),(930,139102718124226),(931,139104932716738),(932,139102114037913),(933,139103053611202),(934,139102986444973),(935,657604169670803534),(936,6825826766117115576342),(937,12953493674),(938,116562259992770),(939,954878032853188672),(940,118761685377159),(941,38991658108215576318369817),(942,963875885588340800),(943,819735405792378934),(944,106115154256008),(945,14429692057),(946,139101174358189),(947,9150548936445525671993),(948,1135024766056366199),(949,1040432131183337622),(950,9187573042176412975271),(951,1121496924475826326),(952,13892796555),(953,1695883),(954,819739253143093302),(955,869296444452053116),(956,9298028306845622304814),(957,963855542207430742),(958,819735405523484726),(959,563016481593065532),(960,963869287847886934),(961,16173744174),(962,119309226680439),(963,127006479401023),(964,10336018579),(965,1253523),(966,1139547611231617208),(967,864775250356781120),(968,139101174382746),(969,1094492919233077382),(970,16980123832),(971,864771402401169472),(972,78624410157102),(973,10335953035),(974,10402971738),(975,11745280139),(976,14430003350),(977,105565331505215),(978,1139542662825058485),(979,72543149884003947343372326),(980,113811198787734),(981,581012736281559062),(982,1089988770453708864),(983,133602945056918),(984,1085473625686343855),(985,1139547611231699122),(986,138555109671041),(987,9335174030109896622264),(988,1135024766727495766),(989,1117010363989803073),(990,1135022013384884302),(991,1139547611231748312),(992,136355549544577),(993,12953452605),(994,7822320312739762667584),(995,9187528005075795230806),(996,136902151168153),(997,4722911480553876881456),(998,132504104575133),(999,139104395731117),(1000,121508719665298),(1001,10537255051),(1002,132505916858562),(1003,1089997560506671187),(1004,1089976668779077696),(1005,9297942725251046023214),(1006,783706608773414958),(1007,1099011912761753775),(1008,7932924192900087103622),(1009,1035923583082487942),(1010,133056343752823),(1011,100067303014454),(1012,12349530259),(1013,74962256217145972794523792),(1014,4464503913093844484121),(1015,918831641232777354),(1016,6825871803762119802897),(1017,1116998273120780461),(1018,103366375194771),(1019,1035927975893524519),(1020,9187568538578396356792),(1021,105563183693888),(1022,797171222059499534),(1023,529881862313000388621442007054),(1024,136903694753961),(1025,12416622746),(1026,7896039728446677811286),(1027,116562259886225),(1028,85221748457488),(1029,623997044361407791257462669479),(1030,6309079241272460451854),(1031,69521389057112788866498754),(1032,6604465837232600956950),(1033,563012083009683516),(1034,8929287110393790283914),(1035,136903761952962),(1036,10067550355),(1037,6604465837232668205078),(1038,6973445756352803045408),(1039,4353949565386219896854),(1040,3800308532600788828174),(1041,13892763783),(1042,544971292731113504),(1043,42041297813759992265004813484311380000),(1044,1116999922856960055),(1045,1067423488014942256),(1046,11476877451),(1047,4169243409676597600270),(1048,1117027414004408500),(1049,463901001410535438),(1050,76473708765686171906408642),(1051,118209849516179),(1052,76472675504764833776664624),(1053,6973445756352802979872),(1054,4464621031976145002543),(1055,601702334265841999153923293240),(1056,35666521691354353029759001),(1057,113809789468807),(1058,132505916866767),(1059,5050891987919620723782104919621766),(1060,1053940181017772170),(1061,7674638260566769148044),(1062,14430101639),(1063,139104597278913),(1064,1135033562820517990),(1065,35667554893689309088047126),(1066,118207634554904),(1067,4612231017210124443673),(1068,563012083009781840),(1069,1121528813870317752),(1070,1135020368680984654),(1071,65289816381322892860866696),(1072,38690090871222506590363704),(1073,138551552901249),(1074,968386083359834262),(1075,118211393167510),(1076,563012083009585200),(1077,129204830912566),(1078,995414828352340162),(1079,136903694622889),(1080,8486466149785069477952),(1081,119311441690818),(1082,1089989321216409735),(1083,12952510513),(1084,9334903783343110029358),(1085,4353827965996116664345),(1086,594280738807008908822534692914),(1087,97868280184971),(1088,8486326530506415587462),(1089,8486326528305781694598),(1090,1035928531287302278),(1091,118211526967441),(1092,995411530153058498),(1093,118761685926095),(1094,12953493680),(1095,1080970025589129360),(1096,4501487489728901693519),(1097,136353804820632),(1098,134705611301043),(1099,136902151151773),(1100,7121006224534896607312),(1101,299617156619161784526542594073),(1102,136903627784390),(1103,1116998823144915064),(1104,4722875449006467973137),(1105,702645110793838625),(1106,1802441),(1107,1089941486756053054),(1108,9335169527061367455961),(1109,9335151511563211866289),(1110,4612167954171159003215),(1111,1139547611231781084),(1112,15638134985),(1113,968380584526274698),(1114,44131105699797613446176793),(1115,57126467636042162480873497),(1116,1085489020728262813),(1117,4612167953620799184925),(1118,576527829425438775),(1119,9039899997201130422428),(1120,9187455944738481610904),(1121,1135035757615726657),(1122,133605831188693),(1123,553978492321464352),(1124,136905573990569),(1125,139101174431920),(1126,133605831098551),(1127,14765629585),(1128,14429904959),(1129,133605831123122),(1130,1099011915513651410),(1131,136903627784342),(1132,580990743364321294),(1133,4464404833902378024992),(1134,1135037413930541228),(1135,9298239976027773534337),(1136,133603012305043),(1137,119310703411353),(1138,481939042305957930),(1139,16443154602),(1140,1135039055748030576),(1141,8966158069548157419667),(1142,4722897966455654572094),(1143,76171514195240371220742273),(1144,134156727894199),(1145,13892796561),(1146,9298276039463033012434),(1147,76473745659151227567866031),(1148,133055336538247),(1149,1094503914349478027),(1150,106115221495953),(1151,139101174431901),(1152,36573806464478319221088278),(1153,113809789468811),(1154,4722659247634904195089),(1155,1089955232597753970),(1156,73145325262450780327764033),(1157,116010826260627),(1158,76171514204262965718819000),(1159,76171514204273961841918163),(1160,74962256217142672581918864),(1161,6973445782741283364896),(1162,139104060408001),(1163,1121529913046130869),(1164,118761685926023),(1165,8929093428119875035250),(1166,1094473127419191359),(1167,4482892896340643333590559902236808),(1168,74962293209714411527741616),(1169,9187564045973885362352),(1170,968369587530244159),(1171,69521204589670402503540930),(1172,1053937981860438171),(1173,9187577558973267239112),(1174,136903963369680),(1175,1121528812863414441),(1176,9039769388963176186008),(1177,576527830432014383),(1178,8486331036855090659496),(1179,824256598411174023),(1180,4243215057748501389391),(1181,15906570445),(1182,9187564034979104710865),(1183,12617859211),(1184,1121502422369616022),(1185,517963990832963654),(1186,1139540461520175292),(1187,8929070910122409279634),(1188,98968060395688),(1189,9150675037781224276082),(1190,1802321),(1191,38688024583653881836445721),(1192,544999334170386520),(1193,468430992672743503),(1194,139104597410005),(1195,139104530301141),(1196,1099011914909532372),(1197,12953452701),(1198,1745104),(1199,12953469085),(1200,1139544861982654658),(1201,1040450275608510671),(1202,4464404833902377828377),(1203,4722875425365692899360),(1204,1089970077414260850),(1205,139104932724930),(1206,16711688373),(1207,4722659247085215547417),(1208,963870386151424146),(1209,76473487256115405917143073),(1211,833262149740863630),(1214,127005270818862),(1215,9335147007963584700620),(1216,1139544311153000629),(1219,12617924765),(1220,13758603409),(1222,139104932954293),(1223,14497161361),(1224,120956816359563),(1225,124806851911818),(1227,16175038671),(1228,14564352151),(1229,1053937981860438159),(1230,8117522241875204046988),(1232,1139547607875846313),(1234,38688024583653881299574809),(1235,38690238206454624839532573),(1236,810743601982406702),(1237,1085488470972596418),(1238,9187559539076595622088),(1239,4243233079294843084879),(1240,6604483882421530288210),(1241,824254399454986286),(1242,139104597278877),(1243,616567892008685805612539707424),(1244,9335174029561080512725),(1245,114362901086361),(1246,66498742345067553988214924),(1247,4464621029226359300121),(1248,132504104665233),(1249,14429593735),(1252,1135040163111460976),(1253,38688024583651682276286481),(1254,302093037140544497380322107442),(1255,16174817453),(1256,626472924366164548418442690754),(1257,136905372696770),(1258,1094503914685259949),(1260,869298644146520118),(1261,76473708765689469971529922),(1262,118761685926041),(1263,12617859219),(1265,8929305111598294253712),(1267,1089989871509602502),(1268,44131105699797614385815567),(1269,132504104698001),(1270,12282183827),(1271,1139544311555875029),(1272,1139544311555596466),(1273,4722911480553876947000),(1274,968359691992703009),(1275,1103448436743397464),(1276,626468389196970286512340025478),(1277,139101174317210),(1278,6825871803763126665248),(1279,1040450275608019079),(1280,1089975025887764626),(1281,8929043885225304866962),(1282,1089971176791556242),(1284,139104530219189),(1285,129205234016395),(1286,132505916833986),(1287,8633923001094430376107),(1288,133055337078985),(1289,1089998117913944265),(1290,9335169527061703000269),(1291,9335174027911947329752),(1292,127008090284167),(1293,133603012305062),(1294,1135041812513890484),(1295,517971138665267270),(1297,1139544862318362829),(1298,1121515618656944322),(1299,1040450275608289415),(1300,136902151110809),(1301,9298280542513307295960),(1303,9298280542513911234761),(1304,990898032504709268),(1306,139103993299117),(1307,1089974476131958954),(1308,1090000867967975594),(1309,76171514204260216671445193),(1310,1135044011537080521),(1311,100616455241875),(1312,1135041812513849533),(1313,8154037410059590139964),(1316,117109666349102),(1317,1139531665762648237),(1318,133603280740506),(1319,136905506832565),(1320,1139544862318100653),(1321,1139544861915488429),(1322,106115221528730),(1323,118209782341695),(1324,14497161415),(1325,1035941176207663182),(1327,517964540790104138),(1328,139101174382762),(1329,136902151209143),(1330,121510599155912),(1331,1139516818865660028),(1332,1094493471136735379),(1333,1121529913046393045),(1335,133605160050835),(1336,599232500218713724553526886600),(1337,1121530463137759433),(1338,7379494858986439647366),(1339,133055471313042),(1340,1040450275608486035),(1342,616549754653358691810852618290),(1343,819754099772031030),(1344,626472622208523650349258932396),(1345,517963990832963606),(1346,1121523863249158325),(1347,12282175630),(1348,8929287110393790431402),(1349,13892763793),(1350,770151273629868046),(1351,1117024664621359272),(1352,116009685147786),(1354,100063947743286),(1355,128655075270710),(1356,7158183477946310934662),(1357,129204562903179),(1358,770149624362426382),(1360,1116992773347090489),(1361,129204563075226),(1362,475412501027287136226008105008),(1364,121509458231453),(1365,1286294),(1366,139104060350652),(1367,119311374639250),(1369,1286286),(1370,1035947225669755031),(1371,1080990366620901488),(1372,133603280724138),(1373,100065961099318),(1374,14765645969),(1375,106114684625049),(1376,106114214731921),(1377,106115490029721),(1378,133603280502931),(1379,106115221594269),(1380,7121294492848293650486),(1381,139102986313901),(1382,136905506963637),(1383,127005807689782),(1384,4612235521361185693756),(1385,481935743771074586),(1386,1121528811319910573),(1387,869296444452053046),(1388,752135225852944398),(1389,508963937799643153),(1390,7969961822627082592394),(1391,1121502422369714342),(1392,38688024583653881769361433),(1393,9298023808193931870364),(1394,9298023808193931911324),(1395,819734305005428752),(1396,824252201505603735),(1398,873796744135131270),(1399,4353949574183386660902),(1400,9150548930945954291766),(1401,8486470663288824971398),(1402,1089971177127100555),(1405,118207634554970),(1406,1139544861915586754),(1407,8744333213818339852305),(1408,1135039063399309484),(1409,72542670466864250772357264),(1410,1761427),(1411,5608490317826732245016),(1412,4169256924873861890073),(1413,3837386685927263756335),(1414,4464621008332886638617),(1415,105564861186112),(1416,2914864813214439620625),(1417,134706416558269),(1419,4169256928722152669198),(1420,55917542032601965157277728),(1421,100615448510550),(1422,963870386017198219),(1424,873799495061913738),(1425,995410430507106461),(1426,84122774093914),(1427,84122170114138),(1428,1139543762806513837),(1429,38688024583653881232490513),(1430,1466515),(1432,4722875446807444717585),(1433,117659958960218),(1435,8486470648443270488198),(1436,58640023505268317957251218),(1437,98967590600794),(1438,11745280135),(1439,11745304711),(1440,1117024664621293736),(1441,8523215467219075555382),(1442,968389380350853254),(1443,4501528034769931788338),(1444,133055739748507),(1445,74959009283906837427200087),(1446,4612194984015260295197),(1447,9335169523210190774445),(1448,9335169527061367193780),(1450,864790096045736000),(1452,14429692051),(1453,32342566113845914739662862),(1454,864787345521631296),(1455,112712559599764),(1456,74960559017599351705911430),(1457,10268860558),(1458,864749957629435968),(1460,9335142472474495918250),(1461,121510397894802),(1462,9003105604190109843602),(1463,73450730012249808406995078),(1464,76473708765660331235451051),(1465,55919534564749182701256838),(1466,116009886498963),(1467,106115154387089),(1468,96217066496016),(1469,106115154436265),(1470,968374534997622918),(1471,58034896454114358718414911),(1472,968374537145409671),(1473,1121502422503882887),(1474,7084360467906450227263),(1475,12282282131),(1476,136902218285209),(1477,968374534997680271),(1478,12685041814),(1479,1080981022584717456),(1480,1117024664419229808),(1481,9298212923638247186507),(1482,963870387493060671),(1483,1540235),(1484,1974499),(1487,138552962351260),(1489,6752183951195412414550),(1490,1080969475363045439),(1491,16174882969),(1493,1139547611231781052),(1494,136902151209113),(1495,9187532497135450030186),(1496,35667554911710304667295782),(1497,3948013104425213616154),(1498,7158183473546855112838),(1499,963875885588070463),(1500,1085488471039557785),(1501,8892199938323725557814),(1502,7121262966551994310710),(1503,990911229463224514),(1504,118211460300994),(1505,64080780052393803019288744),(1506,84122774093878),(1507,10268844167),(1508,508942495175229454),(1510,3800385093794521276433),(1511,4501415429385480650778),(1512,4501419935184466886730),(1513,4353895520541424082966),(1514,508942495779250208),(1515,34760565381070958293868591),(1518,873798945037435014),(1519,76473413397076021429518480),(1520,103916131229846),(1521,8486466157489234174016),(1522,9298194954321929101383),(1523,73148498557346151113310342),(1524,101167351849095),(1525,12282208403),(1526,75264635363083714307678375),(1527,133605830647955),(1528,133602945056915),(1529,11745419414),(1530,873798944500670602),(1531,4464621029226359283768),(1532,96217334956144),(1533,119310971920584),(1535,11745337483),(1536,1080981022718935184),(1537,4612194984015260254237),(1538,12282183833),(1539,1099011915244781735),(1540,1121530463808970936),(1541,7158165463547801387146),(1542,4501523517975896342554),(1543,11745280145),(1545,9150675058121249792105),(1546,8966171588593846730898),(1547,1116991675178483832),(1548,73450730007733566274945163),(1549,13087727702),(1550,569517100325535789667179954224),(1551,132505916686489),(1552,100615448510488),(1553,106115490046133),(1554,4501492001574866247722),(1555,56826339641450344322777230),(1556,12617703571),(1557,1053945678844510380),(1558,1139511322314227851),(1559,9298276039463032774791),(1560,16980131997),(1561,6973693516462031028362),(1562,995414829090488477),(1563,4612194984014454849553),(1565,6567734480320564944910),(1566,124806650757288),(1567,100617327837352),(1568,98967590600871),(1569,810742502202335366),(1570,106115221545133),(1572,8929151952371149840465),(1573,549489738181656602),(1574,1121502422705234089),(1575,391858252256108566),(1576,4612194984015327404061),(1577,824252201572737178),(1580,133603012305031),(1581,995413729243398294),(1582,4612194984014454988817),(1583,136903225057464),(1584,97867944616083),(1585,626472622208523650349258932401),(1586,7158183477944901517446),(1587,1040432681274720431),(1588,1040432681274671254),(1589,9298280515572386431159),(1590,9187568552321285021865),(1591,9298280542513306992820),(1592,118760209195161),(1593,1121521114201645228),(1594,139100369076378),(1595,16711868624),(1596,1058470721364090935),(1597,869293696008462448),(1598,810742502202212376),(1599,1053941280395296874),(1600,98967590625448),(1601,4464404830053214715921),(1602,1094498968627765394),(1603,927840490828922958),(1604,8486430115490425069607),(1605,1139547611231748280),(1606,136905372475561),(1607,139104597409985),(1608,8929151952371149299727),(1610,468430990793433135),(1611,810742502202146832),(1612,1035926881885814886),(1613,139101174423733),(1614,38689795484596856615796783),(1615,10335936647),(1616,7158165463547801428106),(1617,133055269232695),(1618,133054732394574),(1620,106115489980561),(1621,138555110088899),(1623,134156727763127),(1624,9150688561780017922200),(1625,124806113878154),(1626,106115489964177),(1627,13020659869),(1628,11745337489),(1629,13892821137),(1630,963856642323038294),(1631,7896075762190894997590),(1632,4464621008333423632416),(1633,11745312913),(1634,138552827404374),(1635,10537279627),(1637,13020700829),(1638,96218744414358),(1639,1116998273120706623),(1640,136905573802137),(1641,14497210513),(1642,972892431497535633),(1643,118760276205713),(1644,106663165239441),(1645,1094498968627724434),(1646,117659489140822),(1647,1121529912375124149),(1648,963839045975851037),(1649,118761484468369),(1650,977396031997624473),(1651,120959299428497),(1652,1139547611231649980),(1653,1139531664621772981),(1654,9335016377732847435862),(1655,127007955222614),(1656,136902151209141),(1657,75263528346772307533168726),(1658,6825975415691614281766),(1659,136903157973186),(1660,1121517817143247005),(1662,136903090782365),(1663,136903157891229),(1664,941321049181347888),(1665,127007955173462),(1666,1139547611231772903),(1667,16175038609),(1668,129206978396246),(1669,7896075755594160406614),(1671,139102718066882),(1672,1089998668676251814),(1673,76473745650166568704188588),(1674,103916131229862),(1675,136902218064017),(1676,136903963197585),(1677,139104932610193),(1678,355820107844632593),(1679,1121528813199048861),(1680,13490135185),(1681,7895909072372920229905),(1682,1117005970171502670),(1683,16913350779),(1684,16913416315),(1685,995412625906122888),(1686,806210858115325990),(1688,9298023803246062305434),(1689,138554707361915),(1690,9187573052623585460403),(1692,9187527987483609186358),(1693,126458199982199),(1694,4538191809097368862745),(1695,864786796167815192),(1696,9335174031210079502548),(1697,16242262139),(1698,5111781311528573983145394676039736),(1699,1089999766509543502),(1700,128656685883470),(1701,9150404794861318774800),(1702,7600923328665922953231),(1703,7084333430913241235519),(1704,73148498516796158119698478),(1705,4612231017210392879133),(1706,1094501715393568937),(1707,8966081488009433268358),(1708,8486331036854822207656),(1709,10402971676),(1711,1139547609419653304),(1712,1117025762320244814),(1713,1139544312159592621),(1715,131957099815024),(1716,133603280724122),(1717,126456924520550),(1718,138554572234864),(1719,136352327802970),(1720,810742502202245148),(1721,4722659249833994739744),(1722,873790147333865606),(1723,1080962878159519856),(1724,105561371533376),(1725,1121529913448792245),(1726,105561371598912),(1727,7084067686645966045206),(1728,98967926169768),(1730,126456051982451),(1731,1089999767046414422),(1732,138555176788151),(1733,1139544310817661106),(1736,74958123723086712128790590),(1737,136351656632410),(1738,9335151511563211907253),(1739,136355146326136),(1740,128658296496230),(1741,1094492369276207272),(1742,1094498966950027442),(1744,1080963428250927248),(1745,1053968764628787306),(1747,138548129783824),(1748,126452226809958),(1749,9335147007963584495797),(1750,138550679920694),(1751,12953428113),(1752,1117024661198004336),(1753,1035927980054863896),(1754,133051108515864),(1755,9150620989090956525687),(1756,8855473044873370263623),(1757,1139516820677820584),(1758,968374536943911051),(1759,139101174341777),(1760,136349844815992),(1761,927820694115704847),(1763,12617859229),(1766,8966153571994233585811),(1767,1094475325906215047),(1768,69521167673662056447795350),(1769,136355616063594),(1770,74960485185556822413017150),(1771,1094498968829091991),(1772,136355684073591),(1773,1053948427959181486),(1774,1116971880411979792),(1775,977399330868134008),(1776,14497276099),(1777,75264524637588223578980520),(1778,1117024656970113136),(1779,1117025764601946224),(1780,1090003066655006832),(1781,1089997567486255182),(1782,1035877398157582407),(1783,119310837670039),(1784,8855504605810728960144),(1786,648567828726947869),(1787,1135024762096869462),(1788,1117024662808698958),(1789,8523269561548874596490),(1790,12282110087),(1791,118209782104209),(1792,623997044361407779714067169424),(1794,9150512881256066572303),(1795,1117010364996706320),(1796,1053939631262097546),(1797,14429913271),(1798,4612194984014454841361),(1799,3800421136337515962385),(1802,12953510069),(1803,4169428079254035374094),(1804,63173495063077259947343960),(1805,8634040080387332194393),(1806,9297843626821280489496),(1807,1049465170840576134),(1808,75264598469620857803808968),(1809,15436898511),(1810,1117024664687747178),(1813,9335047915026075148482),(1814,136355549028442),(1815,9335151511563211907260),(1816,1117024664419311718),(1817,9150233649832362909775),(1818,1139532216323989698),(1819,136902151053457),(1820,702640711069343769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576914 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43403184390119 0xc8414f8113172e 0x10a4213874b0826 0x143436f8dbf12e6) (w 0x17fc09a85c50d16 0x1b7a21cc5e3012e 0x162c2c386dd1a36 0x4d42e284390d16)) (q (w 0x10e62f180970bfe 0xedc286c56509ad 0x212a1dbc2d3030a 0x22341db89690352) (w 0x7cc1c48d0713d6 0x4d42e284390dae 0x25e2f180970bfe 0x252a21cc017114d))) (q (q (w 0x1b7469486df0b0a 0x10a421383fd0e96 0x252e04b8ba70d16 0x124e07c80c50925) (w 0x9bc36e8585114d 0x21463880170926 0x103c1dd8d290dbe 0xe2422983f7084a)) (q (w 0x252e04b868b1296 0x25ce212811701ed 0x82c694850f1a85 0xd413786dd0b16) (w 0x252c36b80970082 0x43c54d49758e86 0x162c063843892f3 0x25c694894b0dae)))) (q (q (q (w 0xdac52184268873 0x10e24a5c8690916 0x246c16786dd053e 0x124a21cc09712ea) (w 0x31c412787d10112 0x10e41fe84250852 0x246c16782d30182 0x93a21cc09712ea)) (q (w 0x10942148c71010e 0x3d400c8a7492f7 0x3d2110c9690442 0x8840a9817f022a) (w 0x4b44bd83fb07ee 0xb4c16784390262 0x25e04b89751236 0xfec09c898f0b89))) (q (q (w 0x1a2c20b874b0bfe 0x40a08ac0970ce2 0x16240208107180a 0x17fc08a8d290dbe) (w 0x171404b86710272 0x34a406381028443 0x1624020806b0262 0x19c408a86df0442)) (q (w 0x4340964103812e 0x2f1c08189070b3e 0x1a2c67341038442 0xd1408f41158206) (w 0x4542e281390bfe 0x40c212868b11c6 0x40c21380970ce2 0x171409c85ff020e))))) (q (q (q (q (w 0x40e04b8671022a 0x45615c8cb90c81 0x17fc09d8cb90b89 0x19c408185e3026e) (w 0x1742504221812e 0xc7c04984d7094a 0x22e420b8aa90642 0x1b5c02ec3891a0e)) (q (w 0x744110864103ae 0x4ec2e289890d16 0x40c2f181370bfe 0x172110c0970ce2) (w 0x163c415405d9312 0x1b5c1b588171152 0x105c6838427084a 0x4ec2e289890d16))) (q (q (w 0x40c2f181370bfe 0x304a21cc0970ce2 0x21a426286d1095a 0x109436b836b102e) (w 0x26243458d07084e 0x4dc2ff813b0b8a 0x19c42c481030bc6 0xa4c65b44a1812e)) (q (w 0x1b7412882bf1153 0x1284208880719fe 0x1a2c21c86df0b12 0x171409b85ff022a) (w 0x19c408185e30276 0x15b204bc221012e 0x15bc4134103892a 0x12c423b41158af6)))) (q (q (q (w 0x10e615c85a48443 0x128615c884f0ce1 0x9442c68041104d 0xfdc36e85e3012e) (w 0xed425083dd07ea 0xa544b344a18766 0x48e3e481228b4b 0x1b5a2e2cd430415)) (q (w 0x209e6a181d7094a 0x313a483c2a31855 0x3fc35f491b85ea 0x25d605e857b0266) (w 0x25d44bdc06506ad 0xbd4239832b069a 0xdac1a8491b9236 0x260e1b5842292eb))) (q (q (w 0xd2c598498586a2 0x115c2da86650cde 0x15143cd84af094a 0x15d41ee83df0ce6) (w 0x18bc11a80c70ba6 0x36c33389790962 0x34406b8741088e 0x23ec33886691506)) (q (w 0x35c33384470e82 0x23ee05e80db01a2 0x318249bc9371101 0xf7c1e2498b840e) (w 0x267e05e83c6932b 0xd4a4d1c37306a9 0xdcc33049c596ca 0x164620585908cc3)))))) (q (q (q (q (q (w 0x5024e3c3951235 0x90411f8163040e 0x278607284f493af 0x19941ca891b161d) (w 0x281e57281ce93cb 0x1e8c33584b713c9 0x1e8c33884b50cd2 0x27c05087a313c2)) (q (w 0xe5430c49e181a2 0x288621688e48c33 0x82460a4a2d8312 0x19b44e386689467) (w 0x271e338801711f6 0x19bc521c37306a5 0x19a4335832b094e 0x1e5c03589c70b6a))) (q (q (w 0x19b44f0874100ca 0x35c22386fb11f6 0xf7c6bf48fb802e 0x353452149c78ce6) (w 0x23ec0974a458b6a 0x20b400b80d7088e 0x35c22389e10e82 0xc9c1ab482d802e)) (q (w 0x19a44f2866a91f7 0x4c24f0c4b5096e 0x385c2da49e5905a 0x129433787fb00da) (w 0x81c3cb891b0cda 0x19ac4f28065126e 0x1e8c3348395105a 0x2cc4337491b93c2)))) (q (q (q (w 0x129c2da834b08ae 0x94036879708aa 0x27962ba80050046 0x1fea523c161108d) (w 0x1fee416862f13ca 0x2a61d080bb0151 0x246c25684370ff5 0x1afa05dc4d913c2)) (q (w 0x2ec09980ff0966 0x15ec1ca891b095a 0x111a05dc669105a 0x4c409687af0046) (w 0x2ec338882d002e 0xda425783368177 0x1fee4688016866f 0x82a05dc0bb0cce))) (q (q (w 0x6a4049482d8a9e 0xcac203491b8346 0x27864d78684880f 0x42a4f2cad30d9d) (w 0x24e40b64a5d8952 0x42c00084a70d9a 0x1ed41f587b907ba 0x2f8a536ca5d10ba)) (q (w 0x15c41e084a9094e 0xe54536858907ba 0x42c00083eb0f72 0xcd22c4c16d0f6a) (w 0x230c3364335867e 0x5b41b585a29187 0x162426c8a2b0846 0x1ee452e885d05ea))))) (q (q (q (q (w 0x129446184a710a2 0x5b63da810b0002 0x10bc0b6845712a5 0x129c25288511186) (w 0x43dc8a5d10ba 0x108a0b6c7b50216 0x249c10089ab127a 0x28bc3dcc4a9094e)) (q (w 0x16240b6800109b2 0x608588630f6a 0x1f02085c4b31371 0x163436e416d8952) (w 0x12a40fc45898ce2 0x163c1ae41f9896e 0x163c33847578eae 0xe5435b47b58dae))) (q (q (w 0x9d613a858f0d52 0x28da428cd410f69 0x163c5aa485d86b2 0x42c3ab48639aee) (w 0x12a4214837706ea 0x42e0b6834d0002 0x12a40b6c3f90f81 0x163433648c38216)) (q (w 0x16343a0493d8da6 0xdd43ab49538c3a 0x198c1774757869a 0x25aa4dcc35d0b1e) (w 0x1d5c4dc8a5d85ca 0x425487c107ea 0x1ada085c8c30216 0x174a3abc6690b1e)))) (q (q (q (w 0x1aa2461c5e10b1e 0x199a536c6670b1e 0x205c49e47bb8f76 0x205c6924a758d0a) (w 0x162253dc10b0cee 0x1a0440b44cd899a 0x2a4e335858d0d96 0x24007801312a5)) (q (w 0x1634702835292a7 0x2a7e6a683529537 0x29d46b7832b1536 0x42c1fa8a7b094a) (w 0x11dc1c4837d06d6 0x2a4a53ac5750956 0x5403484a7083e 0x2400780130cf6))) (q (q (w 0xe241b58a7b08a6 0x377c2ba84ab08ee 0x154c3e2858d06fa 0x29d425d83830002) (w 0x174c05f864686fb 0x179405f865c94eb 0xce254dca750b1a 0x24e46b743399542)) (q (w 0xf744398a930f76 0x2a4e4a9810b1a4a 0x2a4a50ac4131429 0x13340008a15094e) (w 0x19fc49c8d6a9527 0x205c004867b094e 0xfac26683dd14f6 0xdf40008a5d1526))))))) (q (q (q (q (q (q (w 0xdf421344cd9526 0x1b2c2c6866a86fb 0xe344668a9a8b1b 0x163417a83c1078a) (w 0x12943dd84a70b5e 0xdf43a58e3507f6 0x13642678d2512a6 0x42c0008571099a)) (q (w 0xcc46a0437d87ba 0xfac2b78331915e 0x1f041fa89b90826 0xf06000837d02da) (w 0xf0a266c58f0d8d 0x13343354a5d872a 0x1ed449c84b5099b 0xfac53683dd0782))) (q (q (w 0xf06195837d0f82 0x19ba53dc807084d 0x11dc195810b148a 0x104c53d85750782) (w 0x5b44dc82e50002 0x29161be87c107ea 0xa9c61f826118d1 0x2f3a549c28d0522)) (q (w 0xe540c48a9301fe 0x29ec1a588d89527 0x26e417280010826 0xdf43e083f502da) (w 0x19642e18a9300d2 0x2fc53d8a450b1e 0xff4461856f017a 0xfd44dc841305ca)))) (q (q (q (w 0x11dc195800102da 0xfac53685750782 0xe541e1837d0f82 0xfac53683dd0ae2) (w 0x1ed21e0c37d0f82 0xfac2b783c10662 0x1f041fa89b90826 0xcac000837d02da)) (q (w 0x133449c88508663 0x29b41ee83310b5e 0xdf43e083f507d6 0x16ba198c4730002) (w 0xcc43ab43c18892 0x163c34d433186fa 0x1332224c10b0cca 0x1d5c49c8851895a))) (q (q (w 0x1b3c24a88af0f6a 0xfac53683dd0b1e 0x1f041fa89b90826 0x1124198800102da) (w 0x107c42848c386fa 0x11dc2da8d4d06e6 0x42c2ba84b114f6 0x104c33782e514da)) (q (w 0xfd44dc83eb0002 0xcc4336816d0f82 0x5b6461837d0892 0x1332198c4170849) (w 0x26121bec42d0882 0x2a7c23b444197c6 0x19b46a682209187 0x42c2ba85a306aa))))) (q (q (q (q (w 0x6246a681b4930b 0x12c451c84770dc6 0x2612522c10b0aea 0x279c2da82f106e6) (w 0x1d2c20780b5131e 0x198c0b6810b0002 0x5b421286690cde 0x2914390866c9527)) (q (w 0x19bc2da8373099a 0x29163348a9314da 0x42c2ba84b51185 0xcac33785b506e6) (w 0x291433484ad0cda 0x29160b684249187 0x29143a5855f14e5 0x198c3e0816d0002))) (q (q (w 0x26165f1898494e7 0x19a408588c314e6 0x19bc2da83731526 0x19a408589849187) (w 0x261633785b506e6 0x1d2c4e8893b12c1 0x13fc4c284ad08c6 0x5b400088c30f7e)) (q (w 0x230e54986630f82 0x230c49dc98f1a1d 0x230e000816d0cc6 0xd42539c2f506a1) (w 0x29cc53689e705e2 0x24ec2da837309b2 0x198c193866f02da 0xd464618001081e)))) (q (q (q (w 0xd443da80b51309 0x198c49d810b087a 0x15cc428800102da 0x11021a8c8c30216) (w 0xccc25683271422 0xcf44dc831b0f7e 0x24ec0858b8f1186 0x5b41a884230cc6)) (q (w 0xd4a199c0010f82 0xd46195833d80d2 0xd5436780690441 0x170c3ab85750b46) (w 0x40b686891276 0x1b3a110c3330b1e 0x2e407b44418212 0x9d425684408ae7))) (q (q (w 0x133423187bf0f6a 0x10243e0822105ea 0x29b452287570e96 0x163c000816d0d12) (w 0x118c1be42218666 0x15c43df8d4108ae 0x1a24207874b0f82 0x2914199858f02da)) (q (w 0x115c50f437d8002 0x168e47d84868883 0x13a443184970326 0x11dc034844502b2) (w 0x110421786cf0962 0x24ec2e185750ae2 0x10d426687b502da 0x1d2c3e0846b08ae)))))) (q (q (q (q (q (w 0x163c3448001148a 0x325432c44418666 0x1b3c258844108ee 0x163c2ba8457135e) (w 0x110626687b50666 0x9842d1819310c5 0x1962222c4350f82 0x1b9c034844505ee)) (q (w 0x170c2ba84b108ee 0x157c28585451276 0x1a241be84410a7e 0x1f0453683330b1e) (w 0xbde0008a4502da 0x1b3c220c32b0aad 0x163c3ab840905ee 0xdf43da82750666))) (q (q (w 0xcac52f4275948a 0x1ed413a84ad0d9e 0x29b43ab840906fa 0x9d6199858f148a) (w 0x34440c1801d0079 0x118c3df8545064a 0x9d417882f5099a 0x24ec110836b0e4a)) (q (w 0x29143a587c102da 0xccc2c786890002 0x28444b5401d94da 0x29143a5801d016a) (w 0x1f04199858f0d12 0x249a00ec10b0002 0x129c0b6810b0e72 0x1ba43dd403d803a)))) (q (q (q (w 0xe541c68001007a 0x378433d403d803a 0xe540b6803d0443 0x9d639c8d0e807b) (w 0xbde00e816d0002 0x7401e84cf12a6 0xc962638422807b 0xf601e867f05ed)) (q (w 0x7217bca710741 0x224433f4333894e 0x108c204874b0d0a 0xdf6248846709a2) (w 0xf41be8a170649 0x15bc000816d003a 0xdf62848954864b 0x1c841d0c4a50d09))) (q (q (w 0x26ac34082210cfe 0x11161be842306d6 0x110633f84410d09 0x15c42b789b10511) (w 0x114c26b817d03ea 0x12ac25284411276 0xdf4267803d0a8a 0x11142b184f70812)) (q (w 0x40b6801d064a 0x74253816d0a7e 0x287c21783a083eb 0x1edc340822105ea) (w 0xdf623084570a72 0x1d2c34089e10441 0x11841be84a50ace 0xc940fa845708ce))))) (q (q (q (q (w 0x740b68001099e 0x1294448893c83eb 0x7401e856f0812 0x159a192c1f51ade) (w 0x741928423098e 0x24f2192c00102da 0x129c252858d0c2e 0x15c42b7832509ee)) (q (w 0xc960fa803d003a 0x27bc6b787210f75 0x254c21189ab06d6 0x1624000816d003a) (w 0x7d449e858d064a 0x1eea199c3330b5e 0x35bc05a832b17a2 0x15bc49e83330812))) (q (q (w 0xc942c4803d0216 0x7600e84a503ea 0xf600780130029 0x1124085867704e9) (w 0x6000816d003a 0x82a00ec10f1859 0x4105410b8a4a 0x7d63d1847682db)) (q (w 0xc9628583590a85 0x1a82199cda90d99 0xa9c525437d8b0e 0x96e531825a8883) (w 0x82a20dc41b06a5 0x2d1c34544458fca 0x10fc68444498cf6 0x2cc42588635036e)))) (q (q (q (w 0x1a9c1b9800106aa 0xe642a2443f8656 0x12b460e43998482 0x131422b853f0d5a) (w 0x1c6a230c6a906d6 0x156c352843b07c2 0x1ab438484ad0aba 0x964135826d0bb2)) (q (w 0xa4c3c0824502e6 0x744168888d05a6 0x152c44c86a708c2 0x1d2c1dc86a30d5e) (w 0x18541c288071b5e 0x1b94204836b0cf2 0x199a1f0c6a90cf6 0x10ee14c82a11a46))) (q (q (w 0x4d43338ac30bb1 0x19ec65b44618272 0xe241db8d0688cf 0x36bc4f5888d0f02) (w 0x1742fa43b783e6 0xedc333867b026e 0x2f1c20e872e80bb 0x174235c5d90f16)) (q (w 0x7ac150846680bb 0x4dc235405d80ba 0x199c02e85f503d7 0x38543c0405d876e) (w 0x1172150cdaf16ee 0x14b4177836b0752 0x19e430a867b00aa 0xede35788930d5a)))))))) (q (q (q (q (q (q (q (w 0xc84397806d0119 0x1b943a5810d035a 0x24ec2b58c75172e 0x17435483b70ad2) (w 0x99444681d10422 0xb3c133821f0426 0x20a1dbc67b0532 0x22341db8ab3020e)) (q (w 0x20e14c82cf043a 0xed427e84ef0d55 0x28440383e1084a 0x2bb4031872f0126) (w 0x4bc096879b00da 0x60c15080170cf6 0x17435486ad0b16 0x182c449829f0d5e))) (q (q (w 0xb4c13582d1053a 0x36bc041878103da 0x1cbc036808a8543 0xa84087810d00c6) (w 0xa7413581831126 0x7b430582d105a6 0x20e6d780830f02 0x60e04181eb0ccd)) (q (w 0x30a431a8293061d 0x2c6c40b81d70e5e 0x262466b863500da 0x3364559879b1556) (w 0x174354867b1972 0x17d404186670002 0x60c2fa81070306 0x20e14e828c80bb)))) (q (q (q (w 0x24520c1c0c51555 0x82c2a586af0826 0x69c0f486a90b16 0x1c244b9878111c6) (w 0x2eb4561826b0d5a 0x5c33d82d1059e 0x1e0413582d683d7 0x1a8c0f5843b0536)) (q (w 0x4c409680190ec2 0x17d409c8667018a 0x60e02e85bb0306 0x7ae0838c9f1565) (w 0x7243c0858b1a15 0x7ac2fa42a18d5a 0x16ec0c185d9026a 0x2e3c4ce418380ba))) (q (q (w 0x33fc2a28421061f 0x12402180750392 0x1abc39785870fa6 0x4d42fa82b317d6) (w 0x16ec33d87610bb2 0x1cdc354818300ba 0x964169818102fe 0x1f2422781228093)) (q (w 0x17d409a85d9010a 0x16ec0248cbf19da 0x94c150404980ba 0xb441678a6304b2) (w 0x371c2fa40498092 0x99c2ec8d81026a 0x5f402e85bb04de 0x1cba042c2d1059e))))) (q (q (q (q (w 0x36040c1878b127e 0xb3c0be804906c2 0x37a042c08505a2 0x17d465e812d0162) (w 0xb3c042826508c2 0x1240c1805d0b76 0x113c2c186a2810b 0x31c40f783fd0f0a)) (q (w 0x1abc09a85d9157e 0xa6c14f85f50f02 0x5c042829d0876 0x12602e85bb0092) (w 0x2165d38aa9183d 0x1aa4351843f1485 0x2edc34981d5010a 0x1cbc03280750c6a))) (q (q (w 0x1e2c559809d180a 0x4e42ec85f5197a 0x60c02486670276 0x12633d805d0b76) (w 0x17631a8bd50d51 0x15ca04ec3bb0171 0x195a058c2eb0632 0x2a12091c6a70a52)) (q (w 0xa9c5d541838436 0xa86244848b0d5e 0x44a1dbc049136d 0x12441d43e18cf6) (w 0xeda21dc57f0ae2 0x33a427f8413102e 0x2d343b443b78cf6 0x12b43548123076e)))) (q (q (q (w 0x34ec2bf8571094e 0x17d43278ca30e12 0x10ec1f08b33020e 0x1abc4c687808247) (w 0xa86244848b0542 0x115c23287c7097e 0x10ee1338d7a87c3 0x1da427b848b0ab1)) (q (w 0x15c41368c8b0a82 0x1c2425386a90aee 0x193c65181230cce 0x22842dd443f9a76) (w 0x10fc3c082a11b5e 0x129c35484b30d26 0x1c2469d85710876 0x48c333864f1946))) (q (q (w 0xa6414d87808247 0x15c41f08122887f 0x328c29387091a76 0x48e69d8d030c9e) (w 0x1aa40eb860b0ccd 0x7442bf8477094e 0x12d469d87090246 0x24c42a243e19a76)) (q (w 0x12d469d44618a7e 0x75c6d7866688cf 0x11dc09181d90b76 0x1e04677857f08ce) (w 0x30aa235c3e11a76 0x8140aa87c70306 0x10fc13382cc8307 0x31e40c181d70cce)))))) (q (q (q (q (q (w 0x119c23b846b159a 0x149c09181d107c2 0x193c2bf87091946 0x1abc2a484788247) (w 0x12ec14483710312 0x10b4102850302aa 0x2b3421886a70542 0x1524105418382a6)) (q (w 0x2edc1f0c6af0543 0x60c14c82a30002 0x48c56684310d4e 0x1e0415383e08307) (w 0x54414d80010d4e 0x119e2a4843887c3 0x1abc27b854915a1 0xa4c136829f0a82))) (q (q (w 0x44b3866688d7 0xf843c0846508d6 0x2e5431a84ad0d4e 0x48c0248293096a) (w 0x152408e41838306 0x38ba08ecb950246 0x1a9c08e86af09fe 0x47625681830976)) (q (w 0x1a9c23383b70d5d 0x433381d7095a 0x48c5ca8635023a 0x82a08ec4b50306) (w 0x12d45ca41838246 0xf862a886a2876f 0xedc35381230416 0x47608e86ad0b16)))) (q (q (q (w 0x1cbc38e8ad30d25 0xede07f810f0d46 0xe8a233c293118d 0x12b408e446b814a) (w 0x23f421f82ce823b 0x2f1c3bd812e88f3 0x12416244bf96c6 0x13366c3820a898f)) (q (w 0x1aba268c5870b05 0x1a8c26884e9853e 0x269c35744d1859e 0x199c0eb80010092) (w 0x25bc2ec45098bea 0x1a4c28487490a4b 0x19ec2dd80691566 0x75c00080650092))) (q (q (w 0x12fc29245098cce 0x199c0eb85090092 0x48c03284d10002 0x12fe31a864f172a) (w 0x193c33381d71065 0x11e625f84790c6a 0x42c384e9059d 0x12fc23c87fe89a3)) (q (w 0x18d45ca864f02b6 0x48c2a3820a88f3 0x1a9408e86ab172a 0x199a25fc4d108f2) (w 0x20e2274c29f0872 0x25aa284c42706d6 0x1424356874b18be 0xb3c33381d71982))))) (q (q (q (q (w 0x1abc351854f09d2 0x12433d84d1097e 0x1aac31a81230c9e 0x11e623c86a5023a) (w 0x1d2a25fc04917a9 0x18d2268cce71a42 0x12fe23c8245097e 0x121a274cb7110b9)) (q (w 0x208c44a86a7066a 0x298464783b7018a 0x6740d384090e5e 0x1e2c5cb8113023a) (w 0x1ddc27482d10e9a 0x11e433d826f04ca 0x12fc333829f0aa6 0x365424184ec823b))) (q (q (w 0x84c0f88359043e 0xede14f84bb06c2 0xedc35585790d45 0x11e45ca86ad0b16) (w 0x47625f8667023a 0x6740d38bab10b9 0x99c3c082d1076f 0x199c14f811d04da)) (q (w 0x60a08ec479097e 0x4743578587172a 0x11e408e8cc488f3 0x201223cc4b1023b) (w 0xb3c16887650726 0x1abc61b8692897f 0x12fc25b85bb03a2 0x1a9c25d8ca905a2)))) (q (q (q (w 0x320208ec479023a 0xdc410c8a81189a 0x338440944bf831e 0xa7c14e86af0bea) (w 0x11e4353811d0526 0x13a60aa8d12823b 0x4745db80010305 0x11e4353411d87c2)) (q (w 0x239c2b4411d823a 0x7c45a841838546 0x11e608e8cdc87c3 0x14266048a1d10b5) (w 0x1aa409184a50999 0x133623c8b95023a 0x273c646843f19e5 0x10fe00085850d5a))) (q (q (w 0xd6440184911251 0x11e4167852583e2 0x10fc357829f1652 0x1334000811d0d52) (w 0x2c02789468a5b 0x12440f7819b059a 0x14b45a88781146e 0x1abc2158b29053e)) (q (w 0x11e42668001087e 0xb42266c11d0d52 0x1aa40f7852d853e 0x1aa22abc781023a) (w 0x2daa2acc11d139e 0x157642784ef0dea 0x15642ab82050a0e 0x2db22abc4cd053e))))))) (q (q (q (q (q (q (w 0x30922acc6f5040a 0x19f43b3455f8aa2 0x133408e86a9048a 0x8ac61545738aae) (w 0x20745db81230c9e 0x28240ad87810ae6 0x129c2528b990d4a 0x193c02484790c6a)) (q (w 0x4266811d0d52 0x11e62ab8667176e 0xa2c27a8bef0745 0xe061c084d68ae7) (w 0x1a940ad822b0ae5 0x18d43b384a71732 0x29442558bab0a0a 0x193c23c82a70936))) (q (q (w 0x133408e86a90246 0x11aa115c557176e 0x2e54150446b875e 0x48c25284ab0d4e) (w 0x1aa411586af087e 0x3674615411d823a 0x8140aa84a51732 0x350c3ec86be8247)) (q (w 0x10fe6be86708457 0x162c32a870b0e35 0xdb417044798cba 0x5f46c042e186de) (w 0x197a1b6c2d1059e 0x102c569436f90d2 0x155e15e816c899b 0x109c2b9c337025d)))) (q (q (q (w 0x4c42148ab50b13 0xf342c4458d8966 0x162621481310b1a 0x18a41a7c34f0809) (w 0xfa41fc86a91c5a 0x16361ee84090ade 0x1aa41e2856f069d 0x1d2c22786b707d6)) (q (w 0x1a6c05e80ff0b1a 0x1a242c48131025e 0xf74204857106d6 0xfac71a844e869f) (w 0xa7c1b045a38d12 0x223c2d388850bb3 0x12dc25982fb00ea 0x2fe217dc68900e2))) (q (q (w 0x4b425c85af17de 0xbd44a186d70186 0x30e34d86b7087a 0x1964061839d0d8d) (w 0x1a6c2c680bd017e 0x1aa41ee800105f6 0x17844b5834f0b46 0x1a24213874b07f6)) (q (w 0x44a061c36b0852 0x1a2406180ff053e 0x12bc14b40c38002 0x150458e8b1300fa) (w 0x7140c08c7b02ae 0xa6c6bb88ef0c16 0x434481130532 0x168c0968021089e))))) (q (q (q (q (w 0x113c1fe8427069e 0x55e1b584290186 0x19620e2c9e50d35 0x250c36b87af10f6) (w 0x71425686c705ea 0xf2403c80230d36 0x15c40ab80ff024e 0x1aa435b83dd0812)) (q (w 0x1784213834f0b46 0x10a4061844f07fa 0x1d0c00040c386d6 0x71619586b682af) (w 0x58c34483c91531 0xa8c1538d7685f7 0x8fa17dc15d05f6 0x57461f8d770436))) (q (q (w 0xe760b183c8869f 0x27242c6cde90415 0x1a6c5ad86b68b47 0x4cc3d486a900ca) (w 0x12c436785a314ae 0x67c000839d0df6 0x594363834f0536 0x1a2454c42fb85f6)) (q (w 0x58c1e482fb02c6 0x1b1c27086ce85f7 0x15ec0fe84b50962 0x1aa435b83950afe) (w 0xbec3d786d714ae 0x113a1a7c2fb0486 0x81c59c81c90a5a 0xbec4a0868903fe)))) (q (q (q (w 0x153425a858c873b 0xd3c3d786d70d9e 0x12c417d839d0002 0xe763d28a80869f) (w 0xbee17d834f0485 0x35c2d383c910fd 0x8d41a7c2fb01a2 0x297435b44e185f6)) (q (w 0x36c2f086a907be 0xbec36c80bd018e 0xd3c1048de70dae 0x2a442d788cc869f) (w 0x6540cb8a1b02ca 0x16360ca8bf48a9b 0x138417d86891941 0x202c1118bec8b47))) (q (q (w 0x8e40ae8287185a 0x1bec1a784e105f6 0x65425a80030792 0x2a0c35b42878b46) (w 0x35dc0c0854507ba 0x73c0ff828d0346 0x1bec36b8287047a 0x36c1e480730d52)) (q (w 0xd3c27082fb017a 0xa1e2d181950006 0xbee4bc81991405 0xd3e0d5856511b9) (w 0x15b2270c3df10f5 0x133c36e45a39226 0x17d62c385850dae 0x244049804300c5)))))) (q (q (q (q (q (w 0x1856648835280c7 0xb3c0be821f12d1 0x200c1b6461785a2 0x41c154828d11fe) (w 0x25a42a78b3a8c53 0x23408787ee8c9f 0xc84048c091025e 0x194648898f1566)) (q (w 0x2c246da467985d2 0xbbc14981028cfb 0x15bc41384a10586 0x1a2c6a18d290af6) (w 0x213c24a81708207 0x40c21f46bf922a 0x350c3a584230d7e 0x40e04b8d290d16))) (q (q (w 0x2c3208ac5770229 0x36d41fc86dd012e 0x350c25286d707f6 0x1c6e25886408d7f) (w 0x185235fcd430d7e 0x28e4193871b1892 0x18564158ca51a86 0x2172081c6bf0205)) (q (w 0xb3c0e481d1153a 0x15ec2b7881705a2 0x1a2c3a586790826 0x19e62148d29053e) (w 0x18520dac57b0369 0x10a20dac1b50312 0x1d2c33c843f0d7e 0x350a30ac68b1a52)))) (q (q (q (w 0x108c30a8679895e 0x6d2081c43f0206 0x6d664888270ade 0x1a2c20788070eaa) (w 0xdac36b843f1a52 0xe140da46bf8206 0x12542d141b586d6 0x350c694856f0716)) (q (w 0x128449d45a38dae 0x1a2c0da85a3100e 0x19e436b80971a52 0x25e21f81030d7e) (w 0x25a081c4a51a85 0x185204bcd43094a 0x6d66a18427095e 0x185c38183b707c1))) (q (q (w 0x1b9418d82d1059e 0x15bc6478915128a 0x34a404b829f0d16 0x2c0c16843e1836a) (w 0x213a250c40f100e 0xf8424b84a10c2e 0x25c14f84a5036a 0x34a43458d430362)) (q (w 0x371a04bcd430e36 0x14459041b58552 0x17da028c28d146e 0x193a1f0c139036a) (w 0x168e69482a3054e 0xdb230ac4b11a85 0x1bb230bc2cf0426 0x217412e82590a1e))))) (q (q (q (q (w 0x19e6694829f1a86 0x19e235fc7951a51 0x84c1b689fb024e 0x1afe694829f0d7e) (w 0x7da376c4a50d6d 0xdb403f817d0a4a 0x25c2a7880905a2 0x64c14f828b0c2a)) (q (w 0x1c0e6a18d2914c2 0x62438187fd1195 0x15ec30a847714c2 0x1afe35f8d2900ca) (w 0x1c0e1098b2d041d 0x28e403c83350ad9 0x740c98497029a 0x350c69485a30c9e))) (q (q (w 0x84c04b854f0cfe 0x16f2327c703040e 0x153c2b7806d1396 0x1afc21f81d7012e) (w 0x1c6e2bd861508ee 0x1342de8aff1471 0x2d843a7819900d6 0x350c2b781d70e36)) (q (w 0x15ec30a84770cfe 0x25c2a786bf087e 0x98412f8db50dda 0x25c2a78d430c9e) (w 0x193e3818207048a 0x1ada381cbd50d6d 0x2fa40a1471b92ce 0x1d3e103867f0332)))) (q (q (q (w 0x16f414983e11655 0x186c3ce806b051a 0x25c2a78d290ade 0x10fc2bd861508ee) (w 0x81c3a78be90d7e 0x193c04b854f1a86 0x3d433e86b68e9f 0x49c248801907c2)) (q (w 0x85c0c1879d1012 0x60e500820f051a 0x3d407c832110d9 0x34a45968182842f) (w 0x15ec30a84771a86 0x194432786bf087e 0x60e04b854f0e9e 0x1942bd8b1708ed))) (q (q (w 0x1afc0c18189087e 0x25c2a786ed0c2a 0x104c2b541839a86 0x3ec2d1809911c6) (w 0x153c33f82d701ea 0x2666948107012e 0xf861fb83fb1069 0x15bc61d87f10131)) (q (w 0x1b42de81d50032 0x194592878b0c36 0x153c6a1818312f2 0x15ec30a8477012e) (w 0x17da04cc6bf087e 0x2640968139020e 0x1e2c30d806d0b7a 0x10fc04b854f164a))))))))) (q (q (q (q (q (q (q (q (w 0x350c0c189790d7e 0x4dc61885f68133 0xaa44c344918cfe 0xa2440688088b47) (w 0x193e032857b0516 0x193c14981030e35 0x60c04c8db50922 0x34a42b786bf087e)) (q (w 0x185423b80970a9e 0x75c37640998af6 0x36d424882c28207 0x10fc08182930ade) (w 0x15ec30a8477053e 0x34a46a180970a9e 0x153c04c8b270207 0x2c940994183812e))) (q (q (w 0x350c4bc81828c9f 0x4cc06382fa8307 0xa04081864f16c6 0x25c2a78d430306) (w 0x66449f41038132 0x350c0818b270307 0x193e04b854f0132 0x2fd463486151ab1)) (q (w 0x64c33f81030306 0x19f604b854f1a86 0xa2c11d815f0f39 0x1bb60af8b208d7f) (w 0x19f435f828518ca 0x25c2a7867f17ea 0x19f66a181030306 0x277c30d867f0dd9)))) (q (q (q (w 0x60c04b854f0cfa 0x28d235fcd430206 0x125c51c8815067e 0xa240ff86bf1676) (w 0x25c2a78d290cfa 0xcfe6a181030306 0x1adc58482cf087d 0x15ec30a8477094a)) (q (w 0xcfc328864f1b6a 0x25c2a78d430206 0x34a4248843e867f 0x193c6da80970a9e) (w 0xcfc08182cf0923 0x12442528702867f 0x11dc04b854f087e 0x9146a1857b0c2a))) (q (q (w 0x1284046443f867e 0x368400d81ad0ad6 0x1e7429281f1043e 0x4c409782d106da) (w 0x26430a867f0326 0xcfc6a181030306 0x25c2a7843f0c52 0x8d433c40979a52)) (q (w 0xcfc081828910ba 0x2a0a04bc097087e 0x148430d839514fa 0x167c11a80bd03fa) (w 0x26658d8209040e 0x40e0978281059d 0x26610480970131 0x1a4a0d6cc6d1bc5))))) (q (q (q (q (w 0x1a7434c8697139a 0xcfe3f280970d2a 0x10fe2f385470bc5 0x82a248c5210081) (w 0x1244105454f812e 0x1d2c22089d08c2b 0x34442328463000e 0x104c220464f8012)) (q (w 0x26606b80988883 0x1ad233cc0010889 0x18da33ec6b900ae 0x1a6632086351506) (w 0x82c35fc2b90175 0x1f94381c6990ddb 0x2f41ee8d330002 0x129406d84ab035a))) (q (q (w 0x82411a81ff0a12 0x144c3768a488e37 0x1294699871b0a86 0x14240d687e50002) (w 0x8d425581ff0412 0x25c38141ad81b6 0x37bc68887e50002 0x10ac06d80bd0952)) (q (w 0x74234892f07ba 0x8e410484ab035a 0x437641ad8132 0x40c289c0970a13) (w 0x8243f28075046a 0x144a381c0db0132 0x144e03a81030fca 0xda402987f900a1)))) (q (q (q (w 0x12dc289869880a3 0x26411a8209017a 0x3c028451381b6 0x15143aa827700ea) (w 0x1c0c23b85751492 0x7fc104851307ba 0x36c0078003046a 0x14611c8099096e)) (q (w 0x18da13bc4910a11 0x12cc02845139286 0x7fc52a894880a3 0x1c0e04c810f046a) (w 0x362414f8bb50971 0x291c08781ad001e 0x10dc04c80030e06 0x1aca381c0db0412))) (q (q (w 0x1a5238dc6c91506 0x1ae2341c6831506 0x1d3e341801f803e 0x199c3498adb0b75) (w 0x1a9c02b86a48eaf 0x15e3f280970d56 0x25c26f83950cf9 0x15c38d801f09bf)) (q (w 0xf7427b8d110fca 0x7e2a285410732 0x1b1c34b8adb0b7d 0x13dc26f40578cd6) (w 0xe66104849103fa 0xe642a183dd0e9d 0x7c22b80570922 0x1e6c381823901b6)))))) (q (q (q (q (q (w 0x6b40288099021e 0x7f410480bd046a 0x1b5c484867080af 0x43c3cd80570d3a) (w 0x144381801f08ae 0x8e404c81ad01b6 0x7f410480bd046a 0x19c421c864080af)) (q (w 0x300c2f543998dae 0x19f631e86370c8a 0x19f421c8b310b69 0x18fa33ec0010dc6) (w 0x199234bc0010dda 0x1a5c33e86330872 0x644629828d0526 0x211c25a801d1292))) (q (q (w 0x25c001849100ae 0x115c087879b086e 0x36c0288703003e 0x8d411c8099035a) (w 0x7f410481ff017a 0x15c3ab86a880af 0x1e6c381801f08ae 0x2f410481fd00a2)) (q (w 0x36c0d68239046a 0x18ea00fc099021e 0x11dc2bf84ad0a6e 0x18dc2578633072a) (w 0x259a028c6410c6a 0x25c21c84910092 0x14400081830526 0x1eb4284862e80a3)))) (q (q (q (w 0x1a5a028c09700a2 0x25c02886a90922 0x1444fd8c6a80a3 0x7c0cc84b10306) (w 0x6b411a80bd0412 0x7e04c810f01b6 0x357a028c191035d 0x11a4637405787ea)) (q (w 0x2b4c359409984c2 0x904634817a835b 0x8244a482610132 0x23b204cc01f03fe) (w 0xe5435844378922 0x19f61308d548a6f 0x192c326875519fd 0x5e44018c808d2f))) (q (q (w 0x98c1fe85448dc7 0x1c0e11480168ddb 0x4344d986f30261 0xf7c34c471b821e) (w 0x2f400f86350c86 0x81c37981330e22 0x1d242e7828b0d33 0x207a3a7c71b0c62)) (q (w 0x14c1b4863705e2 0x15fc09980bd1366 0x2a2029c6350c82 0x14c3cc86f31366) (w 0xaa434c82250522 0x1d5438d874f0546 0x15d43a48a490b9e 0x28ca029c6310c66))))) (q (q (q (q (w 0x12bc25985af1b9a 0x14c3198209044a 0x336c0b48e2280a7 0x2a610487af044a) (w 0x15ec43a861f0c69 0x2a432086450816 0x26cc3ee81070bd6 0x3fc0868637021e)) (q (w 0x1bcc09740a98c5a 0x2a4096862d01a2 0x1c0c316863300a6 0x15d41bf81c880a7) (w 0x204c32c40a98d7e 0x14c05480168c67 0x14c381843280a7 0x10ce07f84048153))) (q (q (w 0x151234cc4b700a5 0x28fc30946f3902e 0xcfa0e6c077039a 0x58c3d7824303fa) (w 0x734099810d0c26 0x14c52b84b1096a 0x14c3cf86990152 0x1a7c1ef8682867f)) (q (w 0x1a4c2bf8291003e 0x31c2eb80bd14ae 0x12d408786fb0d3a 0x35c0688613032a) (w 0x1a6402980a9067e 0x2a61e686f080a7 0x8fc622815d187d 0x14c105433f8482)))) (q (q (q (w 0x35dc2c58c168d07 0x2ddc64d8dbf0d33 0xdf434d46f1889e 0x142e2858d9486fb) (w 0x94e1298d15059d 0x305c381c5850c55 0x17d62fa86de8e37 0x310a3a7c5850d3d)) (q (w 0x8f40ae81630376 0x974622833f003e 0x72425b8df88377 0x2d3c12d41bb8376) (w 0x2f7c14f82590d32 0xb3c0e4844f0de2 0x6ec0e4844f053e 0x96e00f82408377))) (q (q (w 0x6ea19fc25d15be 0x2e646eb41bb86fe 0x1db42158099047e 0x9740dd8ad5067e) (w 0x12943d88dda8133 0x2646368c430532 0x97419f8ad5004e 0x1c0c44f40998376)) (q (w 0x1c6c611825d8532 0x1c0e2548c86867f 0x1cdc4e7833f1936 0x26604c81bb0392) (w 0x30ac45f8cff079d 0x145422088e28377 0x54449a853b06ca 0x114c50684290376))))))) (q (q (q (q (q (q (w 0x48c33b84ed11a6 0x12ac25384a91732 0x6ee1048099094a 0xae01580290f5d) (w 0x11da19fc0231b9d 0x67c614475797aa 0x67c37147619316 0xb7446646e38df6)) (q (w 0x30a43b3c143028e 0x32cc46647698dfe 0x2c4c580a10ec2 0x90c3718a4c8edb) (w 0x1bda371c209047e 0x1b8c5f780e508a2 0x824002876d0486 0x1bfc0eb873c8edb))) (q (q (w 0x12bc242869b0cca 0x39422884770b5e 0x6ec04c800100a6 0x824121823f048a) (w 0x14ec1ec8cda8e7b 0xac3b682a7185e 0x5e4276821f000e 0x1dde1048243047e)) (q (w 0x127429d825504f9 0x1bfc4ea84b9190a 0x1db40b480070eee 0x87c12181790dc6) (w 0x35d4104823f09da 0x1b8c3b681bb0132 0x1cf446682dd0486 0x58c6ba449d8412)))) (q (q (q (w 0x1cf446682dd093a 0x1db410482430dc6 0x35c06d8d56893b 0xa9c1528d31021e) (w 0x1db4104809902aa 0x1f7c60387e28e7b 0x54c1118d150e76 0x1dde1048c188e77)) (q (w 0x1bec3b3804b1565 0x1db404c82b5020e 0x127406b873b0e7a 0x2c3434f477b8412) (w 0x17cc2eb867d026e 0x11dc34d8665190e 0x26402984b50966 0x1cec06381bb0e7a))) (q (q (w 0xaa4104849d01ae 0x1ddc3b341bb8ef6 0x43c6ab467d8df6 0x35c06d81bb0cfa) (w 0x6ee24e876d0412 0x6ec22180d70ed1 0x185434941bb893a 0x351c02980990002)) (q (w 0x171224ec2890326 0x127425987e50002 0x6ec04c82890326 0x5545b4449d80a6) (w 0x96e12d823c8b8b 0x75436783810b81 0x253a1c0c68503ae 0x19f62bd856f0492))))) (q (q (q (q (w 0x32c0af825f0475 0x1cee130825a8477 0x15642b5473d82be 0x16bc0a3845b1a4e) (w 0x110c10f88f10dea 0x153411f45599a86 0x350c37f8c2b0ab2 0xa8c693454d82aa)) (q (w 0x253c2fd454d8a9a 0x97c2ef8d270552 0x15bc0b08a1b048a 0x67c63f82930af6) (w 0x12e22acc66d1a86 0x158c0dd834d1356 0x1b8c3428d271332 0x350c2d788d309da))) (q (q (w 0x1566141854d0ab2 0x14142fd83811349 0x349c2ef82a90ac2 0x286c12f817d030a) (w 0x32bc46685af02c2 0x350c2b7866d0ab2 0x31fc2bd84770526 0x349a1c0c54d033e)) (q (w 0x177a1c0c381053e 0x15bc122825f129e 0x43c31045058af6 0x141462c823f1316) (w 0xaa43368c7f0bf6 0x1bec693829f054e 0xa4c2a68d430702 0x31fc1538d268703)))) (q (q (q (w 0x15346a18a1b02ba 0x68c63f45058702 0xcfc0b18977039e 0x1414087810d0c42) (w 0xe042a68d430506 0x1b8c2c686fa8a0b 0x1a146a183810a0a 0x5745fa87ae8703)) (q (w 0x1534342818f18fe 0x350c1c086ff0886 0x110c3428bf48a0b 0x9f22accd430dfe) (w 0x16bc66d82550392 0x349c3b38bab02d2 0x15bc2ac87af021a 0x5442218a4d0a9a))) (q (q (w 0x1bfc2828c2b0342 0x8fa282cd430702 0x110c2828c590ed2 0x1da21c0cd430702) (w 0x1d840cd45058886 0x16bc0a381651316 0x5966a18a91119a 0x14141418c2d1a4d)) (q (w 0x286c0b081651a86 0x15366a18c59047e 0x15342d7871119b5 0x2c28282830096) (w 0x316450d823f02ca 0x1e7437d41659a86 0x15446a18c5902ca 0x35c3ce41658702)))))) (q (q (q (q (q (w 0xe042a88d430df6 0xc244a786688a9b 0xaa42bd856f0bee 0x9141c08551053e) (w 0x67c640825f0526 0x153406b85050436 0x153669381651a86 0x156650487b304f9)) (q (w 0x1bfc1ac82a71675 0x9540e485588ac3 0x15841c38cdb0f66 0x5e4693810f021a) (w 0x5942a687af0dc6 0x350c2b783810aa2 0xf0c1c6883e82cb 0xe061568daa84ab))) (q (q (w 0x4e42ef84d10b81 0x19b42d185fb026e 0x13442de43c38d0a 0x17dc09b81390612) (w 0x15442d186690cfe 0x7941c943c38786 0xa2c0278e0906da 0xf0c14f8a6105a2)) (q (w 0x7842a48c7e8787 0x349a2a6c1b10ef2 0x152439f43c38786 0xf8c6ef45598c42) (w 0x158e27f84ea8ac3 0x2091c4ab0245 0xbb44bf458d8de2 0x1bd60028b368de3)))) (q (q (q (w 0x1bf23b4c8ef0001 0x378456e46fd8576 0x1de600288828eef 0x16923bdc0030f25) (w 0xa7c12e458f8b1e 0x16966f0892684bb 0x38823c0c90100a5 0x14442479385d6)) (q (w 0x1e66175880e8f2b 0x20b22bec1850af9 0x55429247a38a42 0x2c618e80b08a4b) (w 0xf821dbc1a3076d 0x2ecc02943e187fa 0x1ea62278d448f4b 0x8023d6c58b0f95))) (q (q (w 0x2c17d42019bc2 0xae615c870085f7 0x37520e6c4b70399 0x2ec19647018002) (w 0xd9e1b3860c865b 0x334a25fc197097d 0x4c425980290152 0xda61bd807106d2)) (q (w 0xb0e15e80010585 0x113a014c0290151 0xb9457e40a98ed2 0x97612e80008c1b) (w 0x20823b4c58b13e5 0xb9c3cc47b18576 0x1c5606a87148f33 0x1c020e6c0730399))))) (q (q (q (q (w 0x14ac1b347018176 0x136e06284da86cf 0x336a3daccb30f65 0x35e433640e581ca) (w 0xc243e0cae10f77 0xa2c149829f152e 0xf0c0b2857b0ade 0x43407247c79a4e)) (q (w 0x1f266a183bf01cb 0x1eea3e5c5510c41 0x1f4e5308289116e 0x9523e3c7c90f8d) (w 0x2eac6cb83df049a 0x15bc141819b0342 0x2fc3e38d430aee 0x43c1848165152e))) (q (q (w 0xf0c2b787d31a4e 0x59454b857b1a4e 0xa7c3e042558612 0x2a5c12a828b0526) (w 0x5942bd856f0612 0x1e7212acd270786 0x2cf43e0c10d0f96 0x1f2a3e3c195025a)) (q (w 0x1f1c0608b25018a 0xa423e3c255032a 0xefc3e38d4301ca 0xa0c4cd812e81cb) (w 0x1f1e0728d27054e 0x15b447181170925 0x59415e87f30882 0x2f1c0048c2b02a2)))) (q (q (q (w 0x394145810f0f82 0x349c6a18bab04aa 0x45c16887ba822f 0x3943e38c2b0342) (w 0x124e2a886c4822f 0x3940ce87c71855 0x349c0aa89068f8f 0x1f243e381168f93)) (q (w 0x27f416b411781ca 0x168c1e1857b0ade 0x9541498a610f76 0xa9c07287c9000e) (w 0x43c3e08d270512 0x1572072c1170522 0x15443424117853e 0xa8c61e42558cfe))) (q (q (w 0xd1c5d542d7854e 0x118c16b82ef0ad6 0x2a5a232c4ff08ca 0x1622aec1650496) (w 0x16bc2538d670af6 0x218202cc55d0786 0x30aa2d1c5770ade 0x2074693856d0936)) (q (w 0x359c25584a9016a 0xf0c2bd856f0b46 0x39408e855d1a86 0x359a2d1cd9902ca) (w 0x168c25384b50eae 0x15ec02c84ed09ee 0x1662ae8d430786 0xf0e2fd85510bed)))))))) (q (q (q (q (q (q (w 0x350c308850706d9 0xa2c530804f053e 0x349c02c87bb053e 0x11941f587be80b3) (w 0x365c3d982df0b5e 0x4746938d8b00b2 0x1666a1816501ca 0x30a072c0690371)) (q (w 0x162c2e144659c66 0x161435e44ed8b8e 0x16142e3455d8d76 0x37b435145a38b92) (w 0x5921aac41b06aa 0xab44c041658412 0x23c0d4825c8837 0x2ddc1c481f313d6))) (q (q (w 0x326c64b408f8b1a 0x2642ca80690b46 0x163639b8065011e 0x1f3c2d180690f05) (w 0x23c2ba80990b1a 0x1d9434c458d80ca 0x1a464d847716f6 0x23c2c684ed089e)) (q (w 0x72403280990aea 0x6a40d58186811f 0x1f3402a8920830f 0x7a416881ab0f9e) (w 0x23c1a980988b1b 0x374a2c6c58d06d6 0x15742c6832b0b0a 0x184604c87cf0392)))) (q (q (q (w 0xcac30884a50da9 0x2640e4855d0b1a 0x2b6412940998f9e 0x165444681d1011e) (w 0x26439b871b0aea 0x326c6dd408f8392 0x23e04c8737011e 0x72204cc043016d)) (q (w 0x72205bcdbb0e36 0x69c5a881c9889e 0xa6c1b682d10dfe 0x722129ce15011e) (w 0x2dc12c82cf053e 0x23e0478e1504a6 0x103c16885111155 0x23a05bc74d0562))) (q (q (w 0x15d40db408f86fe 0x180c2c385fc8393 0x9660348e1684a7 0x161c2e486af0d9a) (w 0x1aa470786c686ff 0x16361bf85c30186 0x24b22cac1df0c09 0x197a302c3eb0402)) (q (w 0x147410546118a96 0x101e07f84068e6f 0x13d23abcae70b7d 0x1af23c1c39f041a) (w 0x6ac45747c79726 0x18443fb47c999d2 0x1602308c33302b6 0x1f2e20980b505ba))))) (q (q (q (q (w 0xefc1108e2b07a1 0xaa471c88da87a3 0x24542b687bb0526 0x21cc21388070686) (w 0x349c12a857b1c6a 0xfb4184824d07c6 0x25c02c8209152e 0xf42126c3eb1b2e)) (q (w 0x349c04b80b50f96 0x9361268425049a 0xaa60ad84930fed 0xb3c168817d1291) (w 0xaa454b43438e9a 0xaa604b80590412 0xdec1b48bfb19a5 0x2ec0b6436980aa))) (q (q (w 0x1f2e6dc869a8927 0x11a3e6c03b0e0d 0xbba023c503122e 0x9142d645038a02) (w 0x110c0cd86fe8b5b 0x1f4e62c86f68f9f 0xd823ecc3bb01f9 0x145c10547ef811e)) (q (w 0x22940b847f19a86 0x33520b8c4170662 0x1fe64c48bc110e6 0x9ac47187cd0e95) (w 0x104c207841702a6 0x2de28780b684d7 0x16e2287c155016a 0x2c2a3e6c5bf083e)))) (q (q (q (w 0x2bc423c47fd88b2 0x1ffe122808f15ae 0x135618d84d508d9 0x19da402cdd90415) (w 0x19fc20484b31122 0x25c11083950d0a 0x68c5d5868b0cfe 0x103c20981a705de)) (q (w 0x10a2404c4631596 0x20260a8880909aa 0x1aaa405c0ff0519 0x2a24404480d93ce) (w 0x69c5d58413033a 0x181a404cacb0346 0xa32303c3270656 0x8a451b480f8866))) (q (q (w 0x14c303880e903b 0x1bb42f18137058a 0x4338881d0cb6 0x181e0aa8545048a) (w 0x744303808f0b89 0x1ae404b8409033a 0x68c0d38bab0bfe 0x17fe5658809082e)) (q (w 0x18dc25a84df0d65 0x16f419a86eb1472 0x7f400e893b03f2 0x176c33481370512) (w 0x13dc0ce81510cfe 0x2eac2488acb0ad2 0x437681a3034e 0x20242a28245011e)))))) (q (q (q (q (w 0xe544058c4a83f3 0x25c204819d03f2 0x68c0d38bab1596 0xa241ca89b083f3) (w 0x105c0ce81f90bee 0x2b2c2b484f7012e 0x68c0d38bab0922 0xcd6248854e83f3)) (q (w 0x6742ff81f90b89 0x7e60d181a71756 0x23c3338001098d 0x2b4c3534491823a) (w 0x1afc31a84b1098f 0x3fc122849100a6 0x474146808f0a8a 0x6740e881f90d46))) (q (q (w 0x2b2c0d188090812 0x279c52c874a83f3 0x2eac0fc83bf0442 0x2b2c20781a3034e) (w 0xbe405a8b5083f3 0x33c3d083d90e96 0x33e0aa83650fe6 0x1d2205bc155016d)) (q (w 0x9ec05b80b51bc2 0x69c067808f03d2 0xb3c0fc8acb0346 0x284c40240b78346) (w 0x46f0874b012e 0x2de56581f9016e 0x378405b85810169 0x3da05bcacb0826)))) (q (w 0x1d2a067c0fb043a 0x17c43a540fb8cc6 0x7e41b042f9882e 0x23c0aa82b105a2) (w 0x923 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1572993),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1491007),(14,139100503212171),(15,136901480046743),(19,828762948294205575),(20,126458401448087),(21,133604018937991),(26,12416393279),(28,7822338328240803946633),(30,107212048482320),(32,16241320050),(35,1121529913650462901),(36,14362001441),(40,8707709976289488240779),(41,639039),(42,16913080476),(43,139104932765880),(44,15704932475),(45,702645114417717281),(46,72543445167014916695457824),(48,66498447197157976588845200),(49,62871669684270893469147272),(51,24181431194046605044023303),(65,106114281873562),(66,132504171552921),(67,114910240563337),(71,1581239),(72,7674764354758795968648),(74,8855473083357954695207),(75,1982587),(76,465519862226156918735029526667),(78,995394484165582994),(84,1135039059909247105),(85,136127569817955574348880391086603411529738),(86,1745107),(88,63173790476715710720688274),(89,972895731106586825),(90,133605495595214),(91,9335025397025924816958),(93,12885426239),(97,131950053294161),(102,1121523315305357481),(103,972877035583225992),(114,2914864812664348262417),(115,1135043461982617789),(125,1139532215182950464),(128,136355683942519),(129,106115221577870),(132,481935743771099215),(133,576527829425643582),(137,13020659866),(138,626464155336925249773901381664),(139,9335151513211137171634),(141,873794546454118534),(142,14362787926),(143,8117544759873340907660),(144,70729761325719340385222670),(145,16309428405),(146,117110606110860),(148,139104597278893),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,594245071879327059109264850984),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(171,12349448321),(178,133606367748219),(179,14429921343),(181,819750800968704134),(182,105561304514622),(183,55012618834602977764950150),(184,1139545409590935709),(186,297137347494716231541116469282),(189,623997044361407791257462661287),(193,15772123275),(195,72845455328593169156866193),(205,1053937981860438154),(214,8485984215147790065690),(218,16979935389),(221,16308953166),(222,9150638973249540505662),(224,846778446919319706),(226,1080925490401370187),(228,580990743364288526),(230,824254949143732302),(233,8486322008206566809616),(237,626472622282310626644432699544),(245,1286279),(248,139104060121269),(250,105565331505198),(252,1139547609419358381),(253,2914864813214439653393),(256,8486497688185728516296),(257,138553297805468),(261,70376932425790),(263,1089971177462849682),(267,66800678679089828448092308),(272,14497112150),(274,118209782366271),(275,1094492919233134726),(277,73148646090758643333464090),(279,35667111987164711735386134),(285,824256599686324359),(294,15705235579),(295,8154433764214355206280),(297,1135039057962737692),(298,15705071739),(300,4169428079254035619857),(301,136901547188390),(302,1116996622980808833),(308,1121529912375025817),(309,9335047903480263286937),(314,139104395919554),(315,1089976671127920687),(317,1116994424628682904),(323,131953677688944),(331,73450877491609213990944902),(336,576529479699882046),(340,1053968764896665639),(343,106114617548957),(348,623994321104969183787210891296),(353,292768064666468384),(362,6715263404610951700495),(363,139103456174248),(368,123314603015258981840576578),(377,12953518261),(379,73148498561853053369696456),(380,139103053611036),(381,1090000314654998667),(382,7158138437550581366918),(385,1040450275608486038),(388,128653062004760),(389,69521204589668203077492890),(390,963870386017124486),(391,4868323061667661309640852731199628),(395,1035941177348661382),(402,1139547609419391146),(404,12013748371),(406,72542633375163836296192038),(407,9298280542513307254996),(408,16980312221),(409,138553901146214),(410,133049497608254),(411,8154397743114857177230),(412,1116998272919207993),(414,360331405865377809),(415,133602944868487),(417,9335043399330544648371),(421,1080969473349263407),(423,130307833176253),(424,3948013103325701857297),(425,43985767317518),(426,8634112172063478898702),(427,43435675926542),(428,12416622762),(429,132504104698031),(430,1080980472493310064),(431,10268819591),(432,9150454358654328406168),(433,133604085973038),(434,1116998273120706712),(435,5111766455643270295039847380271160),(436,138552357912721),(438,106115490021547),(439,76169041759530055417380912),(440,9335151511563211866284),(446,1135039061318180942),(447,623991300930314552546817597487),(448,9335147007963584536757),(451,8634098644228005576842),(455,76473561182700541968744619),(457,1139542660073562287),(459,139100369076394),(460,73148867388627239809499250),(462,626472622208523650349258973356),(464,16174833770),(465,117661972979858),(466,133055135768722),(467,133055269986450),(475,9335173999321289203885),(478,4612235521361185693788),(480,15705383139),(481,128653330440220),(482,531473140380385302),(483,531472590289027094),(484,131951798304880),(487,136355885326525),(488,9335047915576367923407),(496,9335142501614037254297),(499,76473745663680668939722921),(504,968384431072116872),(512,614090802156015483349516877968),(513,9335174031206992150696),(514,549489738181591066),(515,5719040160834479865935),(525,1139544311153041589),(526,1187979),(527,463918595744325646),(533,139104932995265),(537,698125018626482250),(538,16242229475),(539,73144734935103128461762622),(540,549504033309073455),(541,1121529913448865973),(543,1135040157205880856),(544,16980222125),(545,133603280740491),(546,8929260077246053302334),(547,105563519238208),(548,73147908171417618089730098),(549,65289927034748691030958154),(551,138555110064257),(553,132505379938498),(557,1094501717473943687),(558,2535600816101219682461846952345634),(559,9335169527061702738093),(560,75264192533143952200892568),(562,9150666003644001427535),(563,851247953900666912),(565,121510397894811),(571,11677450286),(572,74961887138098175719964726),(574,481939042305916970),(582,819741454247182390),(583,58335135439958580807794768),(584,1139529465933963416),(585,105561304514624),(590,7896053240894894481486),(591,1080994218401956011),(592,5132043907743592746326121849929900),(607,626470808745795557638800793771),(611,70730056068300553677561882),(613,1121515618254315714),(614,4612167953620597448730),(615,136905371951218),(616,139101241286801),(617,130307833077937),(618,1049465171041722536),(621,96217603448967),(622,1139547611231699127),(624,4464643538427195088921),(625,75264487703579775886549186),(627,136355683680375),(628,9335174029561348718773),(630,1117024658647949328),(632,118760679162013),(633,1035933479626129471),(638,68727597850686),(641,9187582064220417097922),(642,1094478075826200710),(644,105561304514607),(645,9335174029561348759733),(646,76473450466225446849061040),(647,626472622134651095217348288685),(649,6419984899992422236206),(650,9298276039463032750258),(658,1139543209292505262),(662,16980123824),(665,576527828351696951),(667,4243233078744281964594),(678,623992509081533072059217051771),(679,133049497862206),(683,67078128672830),(684,9298212935736029659259),(686,138555109154906),(687,486447589735653418),(688,119311441690744),(689,1139547611231699154),(697,995409880751325326),(700,576527280475168830),(702,76171219020328988810092713),(705,576529479699750974),(708,13960339598),(710,623994323835474659699786899503),(711,4612194960922563051549),(712,601692661014597147454121156634),(713,3350817),(714,878308042290372783),(715,1135039063197180016),(716,1035908187906162790),(717,1139547611231772898),(718,11745312907),(719,1089951383434608754),(720,1769677),(721,1135043455203942416),(722,8486475169637500305608),(723,1080944184179867760),(724,2170465435547780508135207559380998),(726,118209782366265),(727,15705358563),(738,1139543758846927018),(742,684627416971264024),(748,9335169500119708369048),(756,702641815480746012),(762,138554706501746),(770,9187514494833112236232),(773,136902151110825),(774,139104597401805),(775,9187577558973267247304),(776,9298194941127722131495),(777,927821796849270862),(778,1089941486755831870),(779,106115490013355),(780,4501523518525920698442),(781,80273610948698),(782,1116972981198831736),(783,4501523518525920698394),(784,1053922586415644778),(785,1139540461855793340),(786,544971292731129894),(787,1139516821013364889),(788,16980123805),(789,1135006073687965820),(793,72542264354729364227063862),(796,864791194482761756),(807,42041886285924796943936058822319456391),(816,4169446095851568111630),(828,8929260077250348269630),(830,4538191809097368838169),(833,70376932425806),(843,9187433411894454108214),(844,9150666023438097121409),(856,4243233078744013488178),(863,12885418031),(881,133602944958614),(882,121510599205058),(883,1080959577744744497),(884,139104932995266),(885,4722659247634904252433),(887,134706416476306),(888,1139544312495554773),(889,1121523864255873208),(890,1035946124077547667),(891,8966153548354129412230),(892,1139547609419407541),(893,133602945089690),(894,463901001410535466),(895,133603280740522),(896,1116998272918962240),(897,1085466477786890318),(898,136354878636151),(899,65289816507438526236926088),(900,136353804632183),(901,136354878374007),(902,8855198355534348337206),(903,1094481374092542086),(904,118209782169742),(905,9298276039463032791218),(906,8486470661088258408595),(907,481935193209880590),(908,544997684231585830),(909,9298276004824792498305),(910,13892788359),(911,139104596893867),(912,3948067152569081397327),(913,1121502420356202632),(914,13960290457),(915,16175005903),(916,14429659278),(917,14429667481),(918,84672663699510),(919,963850593868234838),(920,118207768854664),(921,97868280184975),(922,106115490029738),(923,576527830633398327),(924,16175005897),(925,136901479964838),(926,136901479964807),(927,1134987379708313724),(928,864771402066083904),(929,12953518253),(930,139102718124226),(931,139104932716738),(932,139102114037913),(933,139103053611202),(934,139102986444973),(935,1117005965943611470),(936,6825826766117115576342),(937,12953493674),(938,116562259992770),(939,1035927979517992976),(940,118761685377159),(941,38991658108215576318369817),(942,963875885588340800),(943,819735405792378934),(944,100616925012115),(945,14429692057),(946,139101174358189),(947,8965941872572694085766),(948,544997684231733304),(949,1040432131183337622),(950,16308953235),(951,1121496924475826326),(952,13892796555),(953,1695883),(954,819739253143093302),(955,972895730300936330),(956,1035928531287326867),(957,133605092679819),(958,819735405523484726),(959,563016481593065532),(960,4464575984432314523670),(961,133605831139475),(962,119309226680439),(963,127006479401023),(964,10336018579),(965,1253523),(966,1139547611231617208),(967,864775250356781120),(968,139101174382746),(969,9187573055373639868629),(970,126456119541907),(971,864771402401169472),(972,1035949424760234190),(973,10335953035),(974,10402971738),(975,11745280139),(976,14430003350),(977,576523980329639998),(978,481935193411149850),(979,72543149884003947343372326),(980,623996742129952878801927929912),(981,581012736281559062),(982,544997684231667760),(983,133602945056918),(984,463901001343385614),(985,1139547611231699122),(986,76473745663646580186898570),(987,9335174030109896622264),(988,9187564034979238838466),(989,128655746359360),(990,1135022013384884302),(991,1139547611231748312),(992,1053927534217969787),(993,12953452605),(994,7822320312739762667584),(995,1135035757279961163),(996,1139547611231649965),(997,8855473096552094556231),(998,69520835334965726346870798),(999,8966171565502022140076),(1000,121508719665298),(1001,8966153548904489402518),(1002,132505916858562),(1003,1089997560506671187),(1004,8154433775209471484040),(1005,9297942725251046023214),(1006,783706608773414958),(1007,1099011912761753775),(1008,7932924192900087103622),(1009,1035923583082487942),(1010,133056343752823),(1011,100067303014454),(1012,12349530259),(1013,74962256217145972794523792),(1014,4464503913093844484121),(1015,1116998823077904536),(1016,8929278044365092970558),(1018,103366375194771),(1019,1035927975893524519),(1020,118210520391825),(1021,1761343),(1022,36574175471421786570547247),(1023,614087780616252217519651037238),(1024,136903694753961),(1025,12416622746),(1026,9150675058122189389886),(1027,116562259886225),(1030,8929197025756456042582),(1032,6604465837232600956950),(1033,563012083009683516),(1034,8929287110393790283914),(1035,136903761952962),(1036,10067550355),(1037,6604465837232668205078),(1041,13892763783),(1042,544971292731113504),(1044,1116999922856960055),(1047,4169243409676597600270),(1048,1117027414004408500),(1049,463901001410535438),(1050,76473708765686171906408642),(1051,118209849516179),(1054,4464621031976145002543),(1056,35666521691354353029759001),(1057,113809789468807),(1058,132505916866767),(1060,1053940181017772170),(1061,7674638260566769148044),(1062,14430101639),(1065,35667554893689309088047126),(1066,118207634554904),(1067,4612231017210124443673),(1068,563012083009781840),(1070,1089974476333301930),(1071,65289816381322892860866696),(1074,968386083359834262),(1075,118211393167510),(1076,563012083009585200),(1077,129204830912566),(1079,136903694622889),(1080,8486466149785069477952),(1081,119311441690818),(1082,1089989321216409735),(1083,12952510513),(1084,9334903783343110029358),(1086,594280738807008908822534692914),(1088,8486326530506415587462),(1091,118211526967441),(1092,995411530153058498),(1093,118761685926095),(1094,12953493680),(1095,1080970025589129360),(1096,4501487489728901693519),(1097,136353804820632),(1099,136902151151773),(1100,7121006224534896607312),(1101,299617156619161784526542594073),(1102,136903627784390),(1105,702645110793838625),(1106,1802441),(1107,1089941486756053054),(1108,13020405821),(1109,9335151511563211866289),(1110,4612167954171159003215),(1111,1139547611231781084),(1112,15638134985),(1113,968380584526274698),(1114,44131105699797613446176793),(1116,1085489020728262813),(1117,4612167953620799184925),(1118,576527829425438775),(1120,9187455944738481610904),(1122,133605831188693),(1124,136905573990569),(1126,133605831098551),(1127,14765629585),(1128,14429904959),(1129,133605831123122),(1130,1099011915513651410),(1131,136903627784342),(1132,580990743364321294),(1135,9298239976027773534337),(1136,133603012305043),(1137,119310703411353),(1138,481939042305957930),(1139,16443154602),(1140,1135039055748030576),(1141,8966158069548157419667),(1142,4722897966455654572094),(1144,134156727894199),(1145,13892796561),(1146,9298276039463033012434),(1147,76473745659151227567866031),(1148,133055336538247),(1150,106115221495953),(1151,139101174431901),(1153,113809789468811),(1154,4722659247634904195089),(1157,116010826260627),(1158,76171514204262965718819000),(1159,76171514204273961841918163),(1160,74962256217142672581918864),(1162,139104060408001),(1164,118761685926023),(1165,936852637952909448),(1166,1094473127419191359),(1167,4482892896340643333590559902236808),(1168,74962293209714411527741616),(1169,9187564045973885362352),(1170,968369587530244159),(1173,9187577558973267239112),(1174,136903963369680),(1177,576527830432014383),(1179,8486326530506415587471),(1180,4243215057748501389391),(1181,139102718017681),(1185,517963990832963654),(1186,1139540461520175292),(1188,98968060395688),(1189,38690238463187845105811504),(1190,1802321),(1192,544999334170386520),(1195,139104530301141),(1196,1099011914909532372),(1197,12953452701),(1198,1745104),(1199,12953469085),(1200,1139544861982654658),(1201,1040450275608510671),(1202,4464404833902377828377),(1204,1089970077414260850),(1205,139104932724930),(1206,16711688373),(1208,963870386151424146),(1209,7969804172997873025160),(1210,114904267309126),(1211,833262149740863630),(1212,15772041355),(1213,78620383592518),(1214,127005270818862),(1217,14765719633),(1220,13758603409),(1223,14497161361),(1224,120956816359563),(1225,124806851911818),(1226,4464643538427194843158),(1227,16175038671),(1228,14564352151),(1229,1053937981860438159),(1230,8117522241875204046988),(1231,680108420758126662),(1232,1139547607875846313),(1233,508950193299922958),(1236,810743601982406702),(1237,1085488470972596418),(1238,9187559539076595622088),(1241,824254399454986286),(1242,139104597278877),(1245,114362901086361),(1246,66498742345067553988214924),(1247,4464621029226359300121),(1248,132504104665233),(1249,14429593735),(1250,7084031653450363699214),(1251,74960484883793103498190870),(1255,16174817453),(1257,136905372696770),(1259,7158165463547801419914),(1260,869298644146520118),(1261,76473708765689469971529922),(1262,118761685926041),(1263,12617859219),(1265,8929305111598294253712),(1267,1089989871509602502),(1268,44131105699797614385815567),(1269,132504104698001),(1270,12282183827),(1271,1139544311555875029),(1272,1139544311555596466),(1274,968359691992703009),(1275,1103448436743397464),(1276,626468389196970286512340025478),(1277,139101174317210),(1279,1040450275608019079),(1280,1089975025887764626),(1282,1089971176791556242),(1283,5111642646223656232253289531670670),(1285,129205234016395),(1286,132505916833986),(1287,8633923001094430376107),(1288,133055337078985),(1289,1089998117913944265),(1290,1139547061408899277),(1292,127008090284167),(1293,133603012305062),(1294,1135041812513890484),(1296,1022375945392742442),(1297,1139544862318362829),(1298,1121515618656944322),(1299,1040450275608289415),(1300,136902151110809),(1301,9298280542513307295960),(1302,1022411130838671439),(1303,9298280542513911234761),(1304,990898032504709268),(1306,139103993299117),(1307,1089974476131958954),(1308,1090000867967975594),(1309,76171514204260216671445193),(1310,1135044011537080521),(1311,100616455241875),(1312,1135041812513849533),(1316,117109666349102),(1318,133603280740506),(1319,136905506832565),(1320,1139544862318100653),(1321,1139544861915488429),(1323,118209782341695),(1325,1035941176207663182),(1328,139101174382762),(1330,121510599155912),(1331,1139516818865660028),(1332,1094493471136735379),(1333,1121529913046393045),(1335,133605160050835),(1338,7084369463005371957271),(1339,133055471313042),(1340,1040450275608486035),(1341,120960507723921),(1343,819754099772031030),(1344,626472622208523650349258932396),(1345,517963990832963606),(1347,12282175630),(1348,8929287110393790431402),(1349,13892763793),(1350,770151273629868046),(1351,1117024664621359272),(1352,116009685147786),(1354,100063947743286),(1355,128655075270710),(1356,7158183477946310934662),(1361,129204563075226),(1362,475412501027287136226008105008),(1364,121509458231453),(1365,1286294),(1366,139104060350652),(1367,119311374639250),(1369,1286286),(1371,1080990366620901488),(1372,133603280724138),(1373,100065961099318),(1374,14765645969),(1375,106114684625049),(1376,106114214731921),(1377,106115490029721),(1378,133603280502931),(1379,106115221594269),(1380,7121294492848293650486),(1382,136905506963637),(1383,127005807689782),(1385,481935743771074586),(1387,869296444452053046),(1393,9298023808193931870364),(1396,824252201505603735),(1398,873796744135131270),(1399,4353949574183386660902),(1400,9150548930945954291766),(1401,8486470663288824971398),(1402,1089971177127100555),(1405,118207634554970),(1408,1135039063399309484),(1410,1761427),(1411,5608490317826732245016),(1412,4169256924873861890073),(1414,4464621008332886638617),(1416,2914864813214439620625),(1420,55917542032601965157277728),(1421,100615448510550),(1422,963870386017198219),(1424,873799495061913738),(1425,995410430507106461),(1428,1139543762806513837),(1430,1466515),(1437,98967590600794),(1438,11745280135),(1439,11745304711),(1440,1117024664621293736),(1441,8523215467219075555382),(1442,968389380350853254),(1444,133055739748507),(1445,74959009283906837427200087),(1446,4612194984015260295197),(1448,9335169527061367193780),(1450,864790096045736000),(1452,14429692051),(1454,864787345521631296),(1455,112712559599764),(1456,74960559017599351705911430),(1461,121510397894802),(1463,73450730012249808406995078),(1465,55919534564749182701256838),(1466,116009886498963),(1468,96217066496016),(1470,968374534997622918),(1471,58034896454114358718414911),(1472,968374537145409671),(1473,1121502422503882887),(1474,7084360467906450227263),(1475,12282282131),(1476,136902218285209),(1477,968374534997680271),(1478,12685041814),(1479,1080981022584717456),(1480,1117024664419229808),(1483,1540235),(1484,1974499),(1487,138552962351260),(1489,6752183951195412414550),(1490,1080969475363045439),(1491,16174882969),(1493,1139547611231781052),(1494,136902151209113),(1495,9187532497135450030186),(1496,35667554911710304667295782),(1500,1085488471039557785),(1501,8892199938323725557814),(1502,7121262966551994310710),(1503,990911229463224514),(1504,118211460300994),(1505,64080780052393803019288744),(1506,84122774093878),(1507,10268844167),(1508,508942495175229454),(1510,3800385093794521276433),(1512,4501419935184466886730),(1513,4353895520541424082966),(1514,508942495779250208),(1515,34760565381070958293868591),(1518,873798945037435014),(1520,103916131229846),(1521,8486466157489234174016),(1522,9298194954321929101383),(1523,73148498557346151113310342),(1524,101167351849095),(1525,12282208403),(1528,133602945056915),(1529,11745419414),(1530,873798944500670602),(1531,4464621029226359283768),(1535,11745337483),(1536,1080981022718935184),(1537,4612194984015260254237),(1538,12282183833),(1539,1099011915244781735),(1541,7158165463547801387146),(1542,4501523517975896342554),(1543,11745280145),(1549,13087727702),(1552,100615448510488),(1555,56826339641450344322777230),(1557,1053945678844510380),(1558,1139511322314227851),(1560,16980131997),(1561,6973693516462031028362),(1562,995414829090488477),(1563,4612194984014454849553),(1566,124806650757288),(1567,100617327837352),(1568,98967590600871),(1574,1121502422705234089),(1576,4612194984015327404061),(1580,133603012305031),(1581,995413729243398294),(1582,4612194984014454988817),(1583,136903225057464),(1585,626472622208523650349258932401),(1587,1040432681274720431),(1588,1040432681274671254),(1592,118760209195161),(1593,1121521114201645228),(1594,139100369076378),(1595,16711868624),(1597,869293696008462448),(1598,810742502202212376),(1599,1053941280395296874),(1600,98967590625448),(1601,4464404830053214715921),(1603,927840490828922958),(1604,8486430115490425069607),(1605,1139547611231748280),(1606,136905372475561),(1611,810742502202146832),(1612,1035926881885814886),(1614,38689795484596856615796783),(1621,138555110088899),(1623,134156727763127),(1624,9150688561780017922200),(1626,106115489964177),(1627,13020659869),(1629,13892821137),(1632,4464621008333423632416),(1633,11745312913),(1635,10537279627),(1637,13020700829),(1638,96218744414358),(1639,1116998273120706623),(1640,136905573802137),(1641,14497210513),(1643,118760276205713),(1644,106663165239441),(1645,1094498968627724434),(1647,1121529912375124149),(1649,118761484468369),(1650,977396031997624473),(1651,120959299428497),(1652,1139547611231649980),(1653,1139531664621772981),(1656,136902151209141),(1658,6825975415691614281766),(1659,136903157973186),(1660,1121517817143247005),(1662,136903090782365),(1663,136903157891229),(1664,941321049181347888),(1666,1139547611231772903),(1667,16175038609),(1672,1089998668676251814),(1674,103916131229862),(1675,136902218064017),(1676,136903963197585),(1677,139104932610193),(1678,355820107844632593),(1679,1121528813199048861),(1680,13490135185),(1683,16913350779),(1685,995412625906122888),(1686,806210858115325990),(1688,9298023803246062305434),(1690,9187573052623585460403),(1692,9187527987483609186358),(1693,126458199982199),(1694,4538191809097368862745),(1695,864786796167815192),(1697,16242262139),(1700,128656685883470),(1701,9150404794861318774800),(1702,7600923328665922953231),(1703,7084333430913241235519),(1704,73148498516796158119698478),(1705,4612231017210392879133),(1709,10402971676),(1712,1117025762320244814),(1713,1139544312159592621),(1715,131957099815024),(1716,133603280724122),(1718,138554572234864),(1720,810742502202245148),(1721,4722659249833994739744),(1723,1080962878159519856),(1724,105561371533376),(1728,98967926169768),(1730,126456051982451),(1733,1139544310817661106),(1736,74958123723086712128790590),(1737,136351656632410),(1739,136355146326136),(1740,128658296496230),(1741,1094492369276207272),(1744,1080963428250927248),(1745,1053968764628787306),(1747,138548129783824),(1750,138550679920694),(1751,12953428113),(1752,1117024661198004336),(1753,1035927980054863896),(1755,9150620989090956525687),(1757,1139516820677820584),(1758,968374536943911051),(1759,139101174341777),(1760,136349844815992),(1761,927820694115704847),(1768,69521167673662056447795350),(1772,136355684073591),(1774,1116971880411979792),(1776,14497276099),(1778,1117024656970113136),(1781,1089997567486255182),(1784,8855504605810728960144),(1786,648567828726947869),(1787,1135024762096869462),(1788,1117024662808698958),(1789,8523269561548874596490),(1790,12282110087),(1791,118209782104209),(1792,623997044361407779714067169424),(1794,9150512881256066572303),(1795,1117010364996706320),(1797,14429913271),(1798,4612194984014454841361),(1799,3800421136337515962385),(1803,4169428079254035374094),(1804,63173495063077259947343960),(1805,8634040080387332194393),(1806,9297843626821280489496),(1807,1049465170840576134),(1810,1117024664687747178),(1816,1117024664419311718),(1818,1139532216323989698),(1819,136902151053457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576914 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe60f6803900c5 0x1d2a031c7090415 0x13fc46444df88c6 0x17fe69e83088b03) (w 0x16ca303c7bb0e01 0x1da433546ed977a 0x160420147f38cde 0x205c224867e9013)) (q (w 0x110437788d7084a 0x28d46a1812909ee 0xa2400f81fd13be 0x1126153856d0342) (w 0x55422488310849 0x23c33c41298252 0xd3402984b3012e 0x112406d8c5a8893))) (q (q (w 0x277c20783a50882 0x112609481a1054e 0x14ec00487e304b5 0x111233cc151102e) (w 0x25c3bc86ef07a2 0x4094834d00a6 0x15a425b8679011e 0xa9c0aa844916a2)) (q (w 0x1272222c4410966 0x1d8400f86ef07a2 0x15a425b8679088a 0x11040aa844916a2) (w 0x12cc1a68129054e 0x125c0c98a8887a3 0x142222c2a70882 0x3c022881703f2)))) (q (q (q (w 0x96a028c2a70882 0x6bc0fc81c30a76 0x7c0288c0f00be 0x12e40c78289051a) (w 0x11040aa8b510ad2 0x11140948417054e 0xdcc1aa405187a2 0x309c03281cd16f2)) (q (w 0x17c5f9824080bf 0x49c0e7405f98b6 0x12e4143805f0472 0x6be49c863680bf) (w 0xa3414489df00bd 0x69c0d089df074a 0x103c153844100a2 0x1461e884450252))) (q (q (w 0x1a4a02fc8731425 0x19dc3a5805f0f46 0x110402986950d3a 0x1afc448863c8387) (w 0x25c20483950f46 0xf4422281c3096a 0x4a4028808f0002 0x12402e8666839b)) (q (w 0x118c2a28245039a 0x11040aa8511102e 0x23c02884b5081e 0xd9202ec1290e96) (w 0x8cc01a83010c9e 0x1e8c00e8dfb028a 0x277c14680ff098e 0x55402e871f0512))))) (q (q (q (q (w 0x70c20482a702a2 0x41e8844500a2 0x176094874b011e 0x25c02e80410731) (w 0x1760478051096a 0x17435182770c6d 0x23c02884b5012e 0x19ec6a7843680bb)) (q (w 0x3c009867f0d0a 0x70c25a805d0012 0x4a41e8844500a2 0x306a02ec08f0002) (w 0x17c3a541c3877e 0x1104028805d0386 0x114c49140518252 0x1e8a02ec40f0e96))) (q (q (w 0x3784345867b1a9e 0x2400780130cfe 0x12ac33c81f900ba 0x117c24d8a51094e) (w 0x23c000812900a2 0x4c2028c2a70882 0x316419f83650196 0x1db40d087671756)) (q (w 0xa9c02886ff0886 0x2d042144051811e 0x23c00b405d951e 0x179426885c680bf) (w 0x32e34681370272 0x4a66ec8b6f0e09 0x28ba0d0c00516dd 0x8141b641c389b2)))) (q (q (q (w 0x1620e6c28b051a 0x100a0fccd43040a 0x33a43c685810436 0xc06252866e84ef) (w 0x4b21aacaa9084d 0x268c180436581b6 0x1c5c336430185ea 0xd5a180c2f50602)) (q (w 0x6ac243439990e2 0xc042da43d195c6 0x20cc252834a8603 0x11dc256866b00ca) (w 0x100e03680770176 0x12943f983eb0ce5 0x191c590824507ba 0xc33183d90806))) (q (q (w 0x8c01284ad0042 0x100c18086668807 0x19403687970cd2 0xc06256866b000a) (w 0xe6213bc7c904ed 0xe66334866d0656 0x2ec00085790cd1 0xa646b444038ce6)) (q (w 0x111614c8ab8886f 0x11144a483e71341 0x166208bc4ff022e 0x81c39943e780ee) (w 0x1afc31d810d0266 0x18ec3cf859909e6 0x101c36244498d7e 0x12c409986b30fae)))))) (q (q (q (q (q (w 0x11240b180770f5e 0x295c35280530af6 0x101e27986bf0c76 0x1f92224c05302d9) (w 0x117e1a681bb0966 0x6ec04b808f0891 0x25a224c45f069a 0x284371416582ca)) (q (w 0x8244668cdb014a 0x176c2a585e688bf 0x1276443842888c7 0x10a4673834911c5) (w 0x13ce17a8718898f 0x193e06880d70bd1 0x19e62138ce50849 0x1a9606c80d30c39))) (q (q (w 0x1c2a362c0b50849 0x4ba377c229095a 0x47409880d91b82 0x1c5e28e82290a52) (w 0x1c6611484a70e15 0x29ec330c6610b8d 0x1bc4259869f016a 0x1a343858529023a)) (q (w 0x1bbc36982291b26 0x10438b80650a3a 0x1872399c4bb0a46 0x1e403a86a511d6) (w 0x1ccc2538db08ec3 0xd5a399c2290e16 0xe7c1ed835785e2 0x1b403586a50c3a)))) (q (q (q (w 0x1d8434f832b00ca 0x148c020870b0e2e 0x1bbc3698529023a 0x198428e82291b26) (w 0x1d8434f87190db2 0x1bbc369871700ca 0x47428e870b1b26 0x148c02082290a52)) (q (w 0xd4c1b5892c8cc3 0x4741a680b50cc2 0x148c02082290a52 0x1bbe1cd85a48d4b) (w 0xe0e1f584530706 0xf9617583e50ddd 0x1a92059c0b30b49 0x215c32145a58656))) (q (q (w 0x345469846a58b9e 0x35c4d98505021e 0x1bbe10486bf0f5e 0x43c37d818908f9) (w 0xa5a23ec0530656 0x5a423e87dd021a 0x1904218863d0dde 0x154c16f842d096a)) (q (w 0x117a216c7870d7e 0x1afc3208209044a 0x1e1c21684b5044b 0x12b4456863c885b) (w 0x102c0298635072a 0x1afc21684b50bd6 0xfac1f686a488fb 0x152c195844b07ba))))) (q (q (q (q (w 0x17ac20580bb00a6 0x11f406d897d0d7e 0x1e1c21686bf096a 0x1bec5168224885b) (w 0x18f4083805309b2 0x186431a447d8d7e 0x1fec029832b0d7e 0x12b431e847d0c82)) (q (w 0x10b42a584b50d7e 0x10c4d9447d802e 0x2acc602812d133a 0x1afc2ba81071492) (w 0x5c23e8409096a 0x35c099442d885a 0x117c429859e88fb 0x34406b89931636))) (q (q (w 0x14c2bf8aab017a 0xa4230ccbff14ae 0x2fac1f346a5999a 0x5c5ff86191566) (w 0x25ec09943e7885a 0xbd42bf899e8c33 0x1c5e45d80528ddf 0x14c19582f50c31)) (q (w 0x90c0b18b7e8c33 0x167c1ca87168e33 0x2c6c258845f0c42 0x35c0688a571326) (w 0xa4411c8a068e2f 0x1cc0ca810f1532 0x193a3b0c0d7001e 0xf9c2a987610e2e)))) (q (q (q (w 0x167c29b86208c9f 0x7f410385990e5e 0xa44619828a8a6f 0x295c37184b10a6e) (w 0x12c429b87188e2f 0x10b438b8b7f0f5e 0x193c59e864f14ae 0x195a29bc64f0f3e)) (q (w 0xadc25884ab0c66 0x14dc31c82950816 0x18d21f3c0bb07ce 0xd341c683951ba2) (w 0x60c31e453780a6 0x54431a82b50d62 0x7fc3f187dd17ce 0x9043bc8be903fa))) (q (q (w 0xd340998537047e 0x1afc31d81f500a6 0x214c31a453789b2 0x14c2bf80bd124a) (w 0xf9c35f80bb0c76 0xf440c14633885a 0x268c31f43d18096 0x1f7403685b1094a)) (q (w 0x1864193863d07a2 0x18d417a839517a2 0x14dc032893702ce 0x10d431987790266) (w 0x7d4029854b09b2 0x102c2a9842d0c76 0xf461f386bf0bd6 0x1b8c2d7819917e9))))))) (q (q (q (q (q (q (w 0x7d432082250df6 0xf44112c6bf0c62 0x16421e8c3e7085a 0x17ac2ba8641123a) (w 0xf4407f80bb0fb6 0x10d635f83e70aa6 0x10d430f88d10c69 0x17ac20583d101fe)) (q (w 0xf9c35f81f50a96 0x2f9c47c871087a3 0xd3431a80db0dea 0x136435f81f500a6) (w 0x1bbc31d4435844a 0x10d41ca80530d7e 0xf9c1e88107044a 0xf461e88aab085a))) (q (q (w 0x19a1f3c0d90261 0x17c1e8402d805a 0x11f43458a9880cf 0xf4633882b70cb6) (w 0x10b636f80670d71 0x6540ae8bf50485 0x1afc15b86410cb6 0x31d414f8c810ce2)) (q (w 0xa2c148819f085a 0x1dc1e844358d16 0xadc320865b1532 0xf4634586710d7e) (w 0x196c25f82bb0c81 0x12ec13f83d1011e 0x1cc2cf43d1886a 0x1e042f144bf80ee)))) (q (q (q (w 0x96c05e80c70dba 0x1b2425f89770262 0x81c0ae86ab096a 0xadc320865b14ae) (w 0xa9c33886bf12d2 0xf4414689fb042a 0x1a1e8c42d086a 0x73c631873d00a2)) (q (w 0x19c0b186df0962 0x1ae42cf84bf03fe 0xadc08786410cb6 0xa0402f86710d7e) (w 0xf4425d80a3050a 0x167c06b8718839f 0x43c08686410cb6 0xf4433886bf056e))) (q (q (w 0x19020e7c05f039e 0x1b5c02f86bf0956 0x12ac36b41cf839e 0x10b60e788a687a3) (w 0x83c21ac213059d 0x12fe596808f1402 0x14de0e780410a9d 0xa7c2c8ccf106d9)) (q (w 0x1b7436f859f94c2 0x12fc29b858b0b0e 0x129461545e38dae 0x14dc2fa829f1652) (w 0x31c225fc4bf0bc6 0x42a7453787fa 0x12fe0e78041097e 0x10b22f1cd430859))))) (q (q (q (q (w 0x57439d442d8bea 0xa244738c3f1502 0x1042ab461986e2 0x12d425f4557839e) (w 0x1b7c15689448c3f 0x77c36b896910d2 0x155c33881e503c2 0x12fc34581d109a6)) (q (w 0x134e1b586d11a86 0xf7436e87690dad 0x25a4212860b0956 0x1b2434587650e96) (w 0xb4c122888d0c3e 0x12ac1b34557897e 0xfac08586aa86cf 0x1041ee83670dba))) (q (q (w 0x350c30f86c9039e 0x17d425f82d3048a 0x102440983d086cf 0x155c36f8367084a) (w 0x1b4425f82d10526 0x73c020816d09a6 0x1d2c21640419a86 0x1042138d430d16)) (q (w 0x1ae4390880c8083 0xf420b6c61f0d92 0x1a2c4b586dd0b16 0x1a720e7c5f5097e) (w 0xddc18c831102da 0xbac2f181cf06d6 0x12fc25886d10082 0x23c22383648083)))) (q (q (q (w 0x73e30a866682db 0x73a04cc099025d 0x350c04780bb0002 0x20d470e8950839f) (w 0xf4625785d686cf 0x17842c585190d05 0xfac2f285d70952 0x175c259824d0bba)) (q (w 0x13dc30643d187a2 0xf74105852f08c6 0x162c28c85d510e6 0x10b61f585e508b2) (w 0x10b621684b11a7d 0x56c15d81d91621 0x233c2e883630b56 0x2d4216808f0962))) (q (q (w 0xd342ea887307d2 0x1021b1c5dd07a2 0xd8c2f285d506ce 0x17741f183e907ba) (w 0x12942f0436387d6 0xd8e256836306cf 0x34fc15d808f0ba1 0xa82216c4b50b9e)) (q (w 0xcf2150c58b0a3a 0x29ec2d5433d86e6 0xcf62ea832b067a 0x176a25fc7f10081) (w 0x177c1f1874b067a 0x12d425385e10b9e 0xfa42ea83d106c6 0x301c1e587ae867b)))))) (q (q (q (q (q (w 0x173422180e7195e 0x10422d82090eda 0x179c15085d109fa 0xf8c25385e1067a) (w 0xd8c2ef83eb0bca 0x2d446740e7885a 0x21cc42c83730b56 0xf442ef834d0baa)) (q (w 0xfac2f2845906c6 0x76a150c0e70bba 0x17941ee89f7011e 0xd8c07385dd07d6) (w 0x76e2f082a10bce 0x23c2150c3630499 0x14d44a8833909ee 0xd8c2d783dd03b6))) (q (q (w 0x178422c858b0a32 0x39c2ee83eb0bca 0xadc02f85d283b7 0x174452b84b8867b) (w 0xd8c1e8834d067a 0x162c28c820b01ce 0x350c1f585e50bc2 0xd8c07385dd03b6)) (q (w 0xf4669f820a83b7 0x12ac48a82a10002 0x21cc1f4874b0932 0x179407385dd0a32) (w 0xa862ea81db07d6 0x15242ee851907a1 0x17942f385850bbe 0x17c105442d8956)))) (q (q (q (w 0x39c2ee8519085a 0xd8c2ef854903b6 0x179415085e70b0a 0xcf410540e787d6) (w 0x14642c2808f0ba2 0x17742ef85490bca 0x15241e841db8bce 0x16142ef81db0956)) (q (w 0x17742f285190bce 0xe6c05941db894a 0xa8642284231356 0x28ba1b1c0e70849) (w 0x39c1b18201016a 0x76e25384a903b6 0x76c2ea80e704e9 0x23c52b8d3e83b7))) (q (q (w 0x278a19ec33d0ba2 0x76c2e684b70056 0x1e7c07383d507b2 0x2c142e880db181e) (w 0x12c4126820a86c7 0x8a425a8db30002 0x175a1b1c33d06c6 0x174c0eb8305179a)) (q (w 0x76c2f085d107b2 0xc160738a190bba 0x17841828b191c15 0x173c000833d03b6) (w 0x174c08389f506c6 0xc1642a810d0b9a 0x2e8c03e8a790de9 0x17721cdc3bf0eb2))))) (q (q (q (q (w 0x1f453c83d19066 0x174c2e781d7000a 0x174403281db0bc2 0x1fc18281330736) (w 0xe6e073836310aa 0x4cc1cd87590b99 0xc1642a80e7060a 0x16ac4e18b050b99)) (q (w 0xf442e84305860a 0xf4636280408737 0x12b412643d58a46 0xe6c1ea820b0847) (w 0x19403a80db0ba2 0xcf4073812f025a 0xd8c2e781d70002 0x43c0ed85e10ba6))) (q (q (w 0x137c3df4075860a 0x12b42ee430584ee 0x21a426285df08b2 0x1043bf88770b16) (w 0x1d2c1b580b50bce 0x10942148cd30812 0x178407385d5131e 0x1eb219ec07503b6)) (q (w 0x12c42e7836383b2 0xef42ef84ad0bba 0x1784020843f09f2 0xebc445439b8bce) (w 0xe6c66580b5173e 0x109420481db0baa 0xcf42d5842906d6 0xcf603a80e70bca)))) (q (q (q (w 0x12441b083930941 0x1094214833d053e 0x23c0ed80e70baa 0xc946dd433d80ea) (w 0xa7c2c888010922 0xcf403a80e7064b 0x99c6d78c7c8737 0x138c05a890d1c02)) (q (w 0x175421485a11002 0xcf403a81db01ce 0x39e07384250736 0x76e1a08a110715) (w 0x10208ac3390229 0x141c1c7433d8b36 0x7840ef8dbb088a 0xe3e14f852d03ca))) (q (q (w 0x79414f84b106e1 0xe6c0df88e68737 0xe721cdc1e11b76 0x23dc42e81970956) (w 0xa7c047839b059a 0x63c2e242cd871e 0x63e047838f059a 0xa7c047836d0b89)) (q (w 0xedc1b042cd82aa 0xa7c04782cf05a2 0x314058438f82aa 0x1662058c70f0e96) (w 0x1a340b584550f5a 0x2c400482d90d12 0x82a058c10d06d6 0x1a34243858b0f82)))))))) (q (q (q (q (q (q (q (w 0x26ec532835d0012 0x139405884290e4a 0xa24384805d0ad2 0x103c0e883b7034e) (w 0x2e5c0e6836d071e 0x5c16782d1139e 0x23c22086290e9a 0x5440aa818f053e)) (q (w 0x120c08b405d859a 0x2eac1b88d050b36 0x10ac02e829f09fe 0x45e2c882888163) (w 0xa7c047836d146d 0x2c414f859f086a 0x69e04784008163 0xb36058818f053e))) (q (q (w 0xb34167852506c1 0x2c40c7829f011e 0xd642408370831f 0xb3c1b0821f03e2) (w 0xa7c047818f13d6 0x1962058c0b100ba 0xdc20c7c5e1017e 0x8666158a810432)) (q (w 0xe542ed83df0d75 0xb3a166c3c5078e 0xa7c02e80b10c4e 0x9d471a87d480bb) (w 0x9d43a58bb886b3 0xd6402e4371974e 0x4367868506b3 0x31fc5d782f28737)))) (q (q (q (w 0x16143698c8d139e 0x4367839b0daa 0x2eb41f583248737 0x414f83c780ba) (w 0x161c36a84bb1c4a 0x8403e439b8736 0x23c096812f163a 0x27ac0f9850c87ab)) (q (w 0x2de1f680b68803 0x8140be8dbb071e 0x298416782d110ba 0x23c2ba829f00ba) (w 0x1f52216c1890002 0x16143464435816a 0x97439a443f8d22 0xd1c49081ef0e36))) (q (q (w 0x10fc43984530faa 0xfa41f1844f139e 0x10b40c4800107d6 0xd1e3a9800084bb) (w 0x1c6c0f7857d05a5 0x422789cf068e 0x2a0c59d44458842 0x32345dd8c7d017e)) (q (w 0x1206000808f099e 0x134e26c8a410a81 0x1eac1c6881109e9 0x16bc04a84d30082) (w 0x196408e85750ae2 0xe362c38001011e 0xdf4195843307a9 0x6c4000856f0867))))) (q (q (q (q (w 0x12cc1c644d38d6e 0xe6c2c3818f09a6 0x1024047811d07ba 0x97422283fd0766) (w 0x41678189085a 0x7260ad81c8871b 0xdf40e480650b11 0x197c36d86cd06fe)) (q (w 0x10ca0e4c001011e 0xe3435e81c90966 0x120446f818103da 0x15bc169815703a2) (w 0x4741ee839b0362 0x10842048001011e 0x10b412e844507fa 0x2ac2e4437f8312))) (q (q (w 0x36bc05f86030676 0x18ac2f38cff102e 0x1b0c34786910cbe 0xff421083dd011e) (w 0xe36000826d048a 0x31ec25984a709a5 0x63409f838d0b0e 0x1024047811d0736)) (q (w 0x10b412e844507fa 0xe36000837f0312 0x170c0c780ab04a5 0x23c36086870bc2) (w 0x273c24044338002 0xcec20a84330903 0xf741cd818d027e 0x11141fe808f023a)))) (q (q (q (w 0x9140c4842d04ba 0x10ce0008c7b06fe 0xf74219848106b9 0xecc000808f023a) (w 0x97422283f907fa 0x722219c189085a 0x12ec2c388df1b5e 0x9b4210838d0866)) (q (w 0x974222800106fe 0x7260e88189085a 0xa6c1a784d70151 0xdfc29e81c905a2) (w 0x10b422284210002 0x4222896d0312 0x1b2a0e4c42d0312 0xd3e34f8e05083e))) (q (q (w 0x16143de8e0f0d99 0xdac1c485a3069e 0x12ec25384a9084e 0x4047811d089e) (w 0x2fc1178c98869f 0x273c63e8a7f094e 0x404785750ae2 0x161c348422f87fa)) (q (w 0x109c1ba84cb06ba 0xdd61fa83f906fa 0x63c1bfc81b0511 0x23c2ba85710cb2) (w 0xdfa1c6c2450002 0x161c32f85e7017e 0x8bc46f829b071a 0x9141a783fd04da)))))) (q (q (q (q (q (w 0x7241a385750ae2 0x4047825d023a 0xd4a117c189085a 0x91c0ba84c108ea) (w 0xcec04080ab005e 0x2fc0348373026a 0x197c2f385c90de6 0x161c361868f0d22)) (q (w 0x62c09f8001011e 0xeaa0bac52b031a 0xbc0a4840d0722 0xb404085a901c6) (w 0x1a434386c10316 0xcec0558247026a 0x178406185c3031e 0xd7436086870cb2))) (q (q (w 0x150427b81750db6 0x7b41ba858d087a 0x237c12981730302 0x4741ee818d027e) (w 0xff40e88001011e 0x321a016c3f507f2 0x129c64c875b132e 0xb46468bbb18fa)) (q (w 0xd1c1ee839b07fa 0x23c12e811d0392 0xb4c0ab8189085a 0x411782cf053a) (w 0x113c0f7871a805b 0x8bc1698157005a 0x10b40c48001068e 0xbe3a786a0805b)))) (q (q (q (w 0x231402083950212 0x109422984090aba 0x129c21f85af0852 0x2063938001191a) (w 0x44e783470e35 0x29fc5eb8c988157 0x30e000808f04ce 0x107a071c90d0001)) (q (w 0x326403480e31306 0xb3c4e08299192e 0x136400089cf0186 0x25b464340e3899e) (w 0x20405584a701c6 0x273c216839b0312 0x20601687270002 0x1ce4055c4a70401))) (q (q (w 0x1c9c040811d084a 0x2060168001011e 0x38044868daf0151 0x168421284e3016a) (w 0x23c08e82210852 0x237a071c44f0002 0x28dc40081098536 0x113c000808f068e)) (q (w 0x17242c385c2827f 0x197c2c386588293 0x4fa0b9c001011e 0x21042f3413f8312) (w 0x5cc07185750ae2 0x55c122829b175a 0x113c66f880111be 0x63c11641758002))))) (q (q (q (q (w 0x9140fe81750b0e 0xa6c0ab8bad0512 0x4fc66f880111be 0x20422780e302e6) (w 0x23c2ba8571005a 0xb621681890002 0x20634885870d11 0x23c32c858b0cb9)) (q (w 0x74446c40e38002 0x129c37e8c98827f 0x23c10981579776 0x7a40f781d1005a) (w 0x161432e41758002 0x5d4167418b8cbe 0x161c2f341758002 0x72625989ac831b))) (q (q (w 0x1e40e487550b11 0xa34051810f028a 0x28c0fd837c8147 0x41c02a80810aea) (w 0x79c0a4819d051a 0x113c00082cf0152 0x28e0ba802d03a2 0x28c21281fb06e9)) (q (w 0xb3c05481e70292 0x401681d10aea 0x189a051c175089e 0x15d41678361016e) (w 0xf1c000805d011e 0x28c00082cf0426 0x2de16880008147 0xff442540a38146)))) (q (q (q (w 0x1b1a0bacce3100e 0x4220cec6cd0b0e 0x113c10a80010c16 0x28c000829f0146) (w 0x72614f80008213 0x1e406f41fb8146 0xff4096810307aa 0x23c106880107d6)) (q (w 0x1e622781b10002 0xa0403c8329041d 0x68c0fd88df03da 0x404781090592) (w 0xca203cc0a3042a 0x1364081c20f0502 0x854000808f099e 0x1c6a084c0790146))) (q (q (w 0x28c10a80010536 0x23c0c541fb8212 0x12a421a418b8002 0x4b4097802101be) (w 0x23c140820d157e 0x40fd843f0146 0x23c081810900f2 0x40e05182150002)) (q (w 0x7440d181ef02ad 0xb4000808f0206 0xa7c03c80a3042a 0x10203cc0a30002) (w 0x1a438140a38e26 0x276464b815b0372 0xa6c047857504da 0x401682d30532))))))) (q (q (q (q (q (q (w 0x12a4072802e8207 0x40c0c585a302b6 0x1b2a017c02d0aea 0x129c072c6cd0b0a) (w 0x32342538c988207 0x414d82990206 0x1f541a7402f805e 0x31dc08e41038afa)) (q (w 0x129c1698c870186 0x1c6c63f84cf0952 0x30e1c48001011e 0x11ba084c88d0001) (w 0x135c19184a71452 0x30c0d581871236 0xbc08483890002 0x323421f81028187))) (q (q (w 0xbc1c4800105a6 0x3262017c0b70186 0x129c0f481ef12da 0x2eea061c001005e) (w 0xbc061815b12da 0x15d40d98001011e 0x30e016802f03a2 0x472072c6fd01c9)) (q (w 0x13d40204103883e 0xb40e880e48213 0x129c061802f0316 0x30e2548676805f) (w 0xbc06183590001 0x396016813e8187 0x42b680b500b9 0xbc061834d0992)))) (q (q (q (w 0x1e461540c3816e 0x4fe017849b0362 0x15a428881f1059d 0x4017842b155a) (w 0xbc14f80c3027e 0x283c530402f8002 0x4fe07280b68187 0x55e36a85870d9d)) (q (w 0xb42b781c508f5 0x61e017837d02ae 0x35dc06683eb09a5 0x113c000829b0532) (w 0x56c0ce84b302ae 0xbc36d855502e6 0x674259813f030e 0x20bc017817302b6))) (q (q (w 0xbc0a4802d0aea 0x2a447e88de830f 0x62e000829b0532 0xcac3e385870d6d) (w 0x212c1b5835302ae 0xb4c30580a90352 0x12cc1be818701ca 0x4fc000815b033a)) (q (w 0x3960178173089e 0x23c0c780bf0319 0x24320abc1730002 0x150c21285a10a06) (w 0x3940dc41878002 0x61a016c02d0aea 0x9bc1fe85451162 0x42278081005a))))) (q (q (q (q (w 0xf04645402d805e 0xb2072c0410f66 0xb6000813f053e 0x414f80c3016d) (w 0xbc03c81b1089e 0x413682ce80f3 0x132c2c440c380f2 0x7240a4806906fa)) (q (w 0xff41f5830d0012 0xbc04781ed1002 0x1e4000802d00ca 0x413680c305a6) (w 0xbcc46f40c380f2 0x61e000813f8152 0x30c0c3850b1b75 0x30e03c802f0002))) (q (q (w 0x1244168853b1155 0x61e000826f0562 0x1d5426589ad0849 0x636259858906ee) (w 0xdf40348daf0291 0x1d0c0c38081031a 0xb4032802f0002 0x1a62016c0c300f2)) (q (w 0xbe00082b1055a 0x1294040889d00b9 0xb6416e802d0002 0xfe4218846c80f3) (w 0x54c21d8cdf008e 0x12b42c640478002 0x80405a8a3a8103 0x109421484af0f32)))) (q (q (q (w 0x202061c3eb095a 0xdfa040c02d0316 0x2041678591048a 0x4740ab84af06fa) (w 0x15d42b881730186 0x2060168001011e 0x159c4b584211011 0x13fc023847f14a6)) (q (w 0x172023c0010b36 0x30e040800107d6 0x16840068c811029 0xb402380c31002) (w 0x20403c8d1b111e 0x1282023c0010362 0x125440b84250aca 0xb40d88001008e))) (q (q (w 0xe3c03c808112d6 0xb425280010102 0x11c252844e808f 0xab405b4079805a) (w 0x162c1b340818002 0x30e01680470bca 0xb3a0a4c4a50059 0x42ba85710ea2)) (q (w 0x2f0c5e0811d017e 0x5540478413081e 0x11c07180c3055a 0x1e404081b10292) (w 0x21cc65840c38002 0x109446788a50ad6 0x368415680470186 0x1e404081b10292)))))) (q (q (q (q (q (w 0x162c34440818002 0x11c0a480810d1a 0x162c1d086888103 0x38c2061c4730d1a) (w 0x204071815b095a 0x2060238149005a 0x11c040802f06c1 0xb42528001011e)) (q (w 0x2040a4844e8103 0x23c2ec4081808e 0x2040a980790002 0xfb40814047808e) (w 0x1a4047826b084a 0x1d246fc846509da 0x11c22784d10002 0x1e6718802d0186))) (q (q (w 0x206227802f016d 0x107c2b6850f0239 0x6c404781f71be2 0x38c403c802f0102) (w 0x37e423284ed00d2 0x113c26880010e92 0x12b401680c3008e 0x3e2016c149005a)) (q (w 0xfc002801b0fa2 0x10a41278089063a 0x2eb45148c71084a 0x11c016826f07fa) (w 0x239c455401b8002 0x78434c84b1037e 0x11dc05b81df03ca 0xb600085750036)))) (q (q (q (w 0x11da017ca830239 0x42ba801b0eca 0xb3c1338dba808f 0x6c23b8c4d008e) (w 0xa7c000802d0aea 0x1454020402d8002 0x1e64698040808f 0x7940f081df027d)) (q (w 0x42ba801b08ee 0xa6c0544081805a 0xb400080b705a6 0x6c23b84ab0102) (w 0x252c63f40018aea 0x18ac6bb84b10a9a 0x7840e882930532 0x321a00dc00103be))) (q (q (w 0x12c463f8c37096e 0xb63158d77192e 0xb413380551221 0x77c0f1801b059e) (w 0x82a00dc1d103c2 0x153a016c00103f2 0x18a040c0010e26 0x121404040638002)) (q (w 0x1c2401682890e12 0xa6416782670426 0x45a016c08f002e 0x38401682790592) (w 0x2102040c08f02fa 0x2d0c20240a98a52 0x1bb405bce170caa 0x19343288a950816))))) (q (q (q (q (w 0x914054865f0cb2 0xb52054c0ff011e 0x30e047864d177a 0x2f406185290459) (w 0xa3405480650262 0x5c00d8477023a 0x7f404780e1048a 0x44401682c90102)) (q (w 0xb413c82c90b22 0x206047817d01c2 0x7b4036801101bd 0x23c1ea812d025e) (w 0x14cc08e40118536 0x38e000808f0153 0x3e634a8dc31c2d 0x3e42a582590d41))) (q (q (w 0x366c19981ed1b4e 0x349c6b68097095a 0x38e047811d01c6 0x30c54a840b016d) (w 0x19343288bbd0b66 0x474071865f0cb2 0xa6c00880ff08ee 0x38400d802d059e)) (q (w 0x23c00b81110102 0x187406a81288023 0x376438282091702 0x12dc08784b50e16) (w 0x12d46db870a8037 0x12c40de801b8036 0x19c35d402d8002 0xadc05d829f0dc2)))) (q (q (q (w 0xb632e828d005a 0x410540818df6 0x35603b847c816f 0xa3400280811402) (w 0x1874103802c81c7 0xbd4166402d81c6 0x1e7c35680bd018e 0x12dc34f8af51b7a)) (q (w 0xb402086cb0036 0x1aea00dc2910102 0x6a016c6e10a96 0x3702040c197096a) (w 0x20604080e380ee 0x1dac00d8c330fe9 0xadc32e820701a2 0x38c30e805f0ce6))) (q (q (w 0x201200dc07700e6 0x34402c86e30ed6 0x204071801b040e 0x403980770c3a) (w 0x19743308d9081c7 0x1a7c00d86d301c6 0x6e000808100f6 0x1402c870f1a85)) (q (w 0x684020407b8016 0x334c05a8ce68103 0x42c140e387da 0x44620f833281f3) (w 0x327208bc0010a65 0x426241298002 0x6940d189bc827f 0x23c13d87fe8293))))))))) (q (q (q (q (q (q (q (q (w 0x2cec0f38dc282af 0xd84394805c82e7 0x61e14f8065011e 0x36ec51b80b51469) (w 0x62e02e808f1b02 0x5f46dd83b7030d 0x5f6047829f059e 0x2a20c3c9e90c25)) (q (w 0x61c098800101b2 0x23c0e6810d021e 0x28dc69382bb00ca 0x102c20240a9811e) (w 0xcac1468d5b01fe 0x321c003862b18fe 0x5cc69380a9196a 0x35c2054c0c31b02))) (q (q (w 0xa4c14e81879806 0x18ac63f8c7b0152 0x6360f6817303ce 0x2dc29384ad1931) (w 0x325c0c681730a96 0xaec643862b00d2 0x2a20c6c17d0186 0x2a60c6829b02fa)) (q (w 0x5f60e980691911 0x2a20c6c0011265 0x1d5a054c15502a2 0x634061419d895a) (w 0x33d4167418d82aa 0x194256817d0262 0x1a40ce82bb0346 0x79c0aa80c30152)))) (q (q (q (w 0x152c350417d811e 0x5540c58173033b 0x5f405481a302a2 0x12b452d4173831a) (w 0x23c054817d02e6 0x5ce00087368153 0x1020bec2050081 0x13bc020418b89d6)) (q (w 0x6862188040831b 0xb120d4c70f0081 0x416341b38002 0x6f600082be8373) (w 0xe920dfc4d9041d 0x13fc02041c589b2 0x73600085308393 0x1020efc4d9074d))) (q (q (w 0x426141e3873e 0x7a6000855a83cb 0x1020f8c2090081 0x83402041f98a02) (w 0x80600082c083f7 0x102102c4d9065d 0x23d40204209919a 0x83645780408417)) (q (w 0x12f2107c7af0081 0x255c02042158002 0x8be3788040845b 0x102123c4d913cd) (w 0x4476425393de 0x9ae470804084bb 0x102136c0010af1 0x136451e427994d6))))) (q (q (q (q (w 0xac626c8a1084f7 0x10215dc9590081 0x136441a42bf94d2 0xb1626e80408583) (w 0x28aa163cacd0081 0x13645a442c989b2 0xb565628040859b 0x102179c7b30081)) (q (w 0x3164020430d8fbe 0xca647880408647 0x102197c6ff0081 0x2eac020433b9436) (w 0xd3e4f88040868f 0x2a021a9ccab0081 0x32bc020435989b2 0xd9e527804086bb))) (q (q (w 0x28e21bac4d91439 0x33a4020437d89b2 0xe363c6804086ff 0x5ea1c7ccdb0081) (w 0x4375417b89b2 0xe6e26c8d508723 0x35ca080c4d90201 0x136451b439f8002)) (q (w 0xe9626c87e48743 0x37621d3c4d90f51 0x13646f543ab89b2 0xf0626c8d60876f) (w 0x20521e3c8d50081 0x1bdc020440589b2 0x107e3c98040881b 0x3802210cd8b0081)))) (q (q (q (w 0x136447c442b89b2 0x10c626c8874885b 0x102219c4d917cd 0x136427344358ef6) (w 0x2d605a8040887f 0x102222c45b0081 0x358c02044438886 0x89e1138040889f)) (q (w 0x10222dca6f0081 0xa5c02044659a6a 0x11be26c890e852f 0x1e8a239c4d91429) (w 0x136468844758002 0x11f637d804088f7 0xbda23fcd9b0081 0x158c02042f789b2))) (q (q (w 0x124600089048903 0x102085c0010215 0x2934020443b8876 0x48e09180408937) (w 0x185217dc4d905f5 0x102250c4d90002 0x136404b41bb8376 0x12f63b38040812f)) (q (w 0x102260c7b50081 0x141402044c38dc6 0x132626c8a04898b 0x350a267c4d914ed) (w 0x13641f044d389b2 0x13763b6804087c3 0x10215cc0010571 0xac020433f867e)))))) (q (q (q (q (q (w 0x8ae26c822a8057 0x10226fc8090081 0x1f3c020441b8836 0x139e2c0804089cb) (w 0xcd600084d90669 0x102275c7830081 0x10dc02044ed8fa6 0x13be00088bc886f)) (q (w 0x1021c1c3830081 0xf94020427784ee 0x117e22f804087cb 0x13d600084d90a9d) (w 0x186227ccbf10081 0x13640e744ff89b2 0x136400084be839f 0x12fe26c89da8003))) (q (q (w 0x102150c2a10081 0x13640ed4305860a 0xe7626c839c83b7 0x10210cc4d90431) (w 0x38c02043818702 0x106134804081c7 0xf9a134cd4b0b69 0xa1427f43e780ee)) (q (w 0x71226cc0510502 0xadc05d44ff9802 0x1e42280c0b7056f 0x140e4fd829f0c2e) (w 0x141616a811b0519 0x141e32880670cbd 0x2c143af855902e5 0x4bc039801b002e)))) (q (q (q (w 0x140c258808f07ce 0x10a421580b48037 0x330c1f585a1084a 0x142e29180b68857) (w 0x143635a80670da9 0x10aa287c4f703d1 0x12dc00d85030956 0x10ae03380b68037)) (q (w 0xa7c047836d0741 0xa7c1ad839286db 0x148c215873f06da 0x1f043ce808f1576) (w 0x4341f3810f0962 0xd4c0a7435b8036 0xb1e0a38381058e 0xa041428b730595))) (q (q (w 0x16543d08109024e 0xb1c0a3808f05ba 0x434087835b0956 0xb1e1f384b10036) (w 0x51453084cd0e7d 0x12dc30982c70236 0x43c6ad879d0c42 0x12c400d80ff021a)) (q (w 0x13bc2cc401b87ce 0x1f0455d82b7096a 0x43400d8b7d0962 0x140208dc10f07ce) (w 0x2dd45a2401b8036 0x12d42cc41cb8396 0x6c2938b05058f 0x2df43af401b87ce))))) (q (q (q (q (w 0x4cc1f381ca8597 0x6c165811b01a6 0x12c4126401b87ce 0x46c2ce801b8036) (w 0x72e245855e8237 0x18da1adc43f016d 0xdb6322847700ce 0x19721c9c017016d)) (q (w 0x13f432f426d84da 0x1942277c65d07cf 0x12cc014450188ea 0x38d2014c127066e) (w 0xfac32e83e70c96 0x140e00b84fc866f 0x233c2d945118cba 0x12fc32f4515826a))) (q (q (w 0x11dc58685110cb2 0xfa41f5865d0236 0x21cc1f680e70a2a 0x17b400b83370c96) (w 0xa7c2398218866f 0x191c1f382c10882 0x21cc1f483e3066e 0x197400b811b0c96)) (q (w 0x5c28042c187d6 0x16ca160c2c1023a 0x1e1405b433789a2 0x267225fc01707cf) (w 0x9b2280c2ef068a 0x9b6328801707ea 0xbe05e80d9005d 0x4fc32a845708f5)))) (q (q (q (w 0x764216811d1272 0x1dc011802508ee 0x29ec2d9836b0262 0x1d543268a0d0cb2) (w 0x1234017842704da 0xb0400b864b0ca2 0x109c136850107ba 0x12fc160864b114a)) (q (w 0x105c67f84ee8047 0x5c32580230dca 0x1952011c0970582 0x26c42f402f9c2e) (w 0xc4418e83f107a6 0x1b94198874b081e 0x9b6325809b8192 0x1d7a188c64b0e95))) (q (q (w 0xf4e4e18b59198e 0xe0416784ad02ad 0x100453f8659055a 0xb0471a831f0072) (w 0x346c6df898f100e 0x4dc09a86470b66 0xba417584170bda 0xe632585d10622)) (q (w 0x55e3258139066d 0x17413684131781 0xe432581570c8e 0xe420b85ec8073) (w 0x55e6638bc48073 0x1232136c7690ca9 0x192c26842ad978e 0x195422c82148623))))))) (q (q (q (q (q (q (w 0x8b41178489078e 0xdac16083b5075a 0x24ec53d86590cba 0x192c6838d1b084e) (w 0x33ac5de42158072 0x8b615988ff05a2 0x8bc32c83c704d9 0x8c32e8339075a)) (q (w 0x29ec683817107ba 0x8b44c483311a2e 0x85418880390c96 0x8563258c3082e3) (w 0x191c21283ed00b9 0x17b409a81390ba2 0xe40b885b3042a 0x11643f384768073))) (q (q (w 0x5c434885903b2 0x12b432b80390cbe 0x197424784590caa 0xdac32c878507fa) (w 0x28342d983dd0ba2 0x29ec2d08515084e 0x5c62f682ed0c96 0x5c10ac0f90ca1)) (q (w 0x8b638480390cbe 0x34642128a7b07c6 0x238c212426d8c96 0x9b42d981350ba2) (w 0x5c60b885ed0c96 0x277405b8cd10e11 0x238c17783af0772 0x19442a58d21002e)))) (q (q (q (w 0x9b601c865f0c96 0x24e16980f30125 0x7a427d82e108b9 0x19641088ac30526) (w 0x24c0e881f3177a 0xd242d083fd0cba 0x152c326826d0682 0x4f432883690b26)) (q (w 0x1924304865301c2 0x102415e80390cbe 0x42049c07f02e2 0x8c05a85d103e6) (w 0xe40b883690b42 0x5d209ec5ed0126 0x2d4449813d0c16 0xd242d083690046))) (q (q (w 0x5c401c864b05da 0x12b430740938126 0x19644098657027b 0xe1440383890772) (w 0x197c3258cf7102e 0x24c0b884090072 0x18a0bac2d10526 0x19442a5877f016a)) (q (w 0x102401c865f002e 0x1974168829302e2 0x5d601c836902ea 0xea44ae836b08b9) (w 0x197c32486090832 0x74404981710072 0x2ef410881f30cb2 0x2ef44b6865d02ea))))) (q (q (q (q (w 0x21c1af409382ea 0x10a4127831d007e 0x5d629b83fd04de 0x5d439487090855) (w 0x1744328865f152a 0xe404985b3026a 0x19520f4c5ed02e2 0x1e1410a41f3959e)) (q (w 0xe432f80170852 0x24c2d981350ba2 0x5c07c42118bda 0x5d438480390cbe) (w 0x24c2d981350ba2 0x85632885ed02e2 0xefc06489730e59 0x21c1278265042a))) (q (q (w 0x7a410886e518e2 0x24c2d981350ba2 0x24e2f681710c96 0x247c0b8c1d10379) (w 0x3bc07880f3098e 0x192c67380170dca 0x5c0b840f1848a 0xe432f8295048a)) (q (w 0x3ce2f680930c8e 0x1ac04580450f35 0x2e7c6738d2b178a 0x4dc2e8864b01e2) (w 0x16cc01c865f052a 0x17b404986470272 0x4a4316404581e6 0x196402280ed181e)))) (q (q (q (w 0x91407884290712 0x174432f8295002e 0x4e42d98039026e 0x1162f680930c8e) (w 0x22e17683bb042d 0x4f432a87ad0cb9 0x18b432b81d7095a 0x4bc027816f1026)) (q (w 0x2240438bc50cb2 0x2574045836b0712 0x348414a83b30772 0x192c32f8ce70812) (w 0xc401b80450072 0x4dc2e881390b66 0xde2f680930c8e 0x5c01b83e7173d))) (q (q (w 0x4dc2e886510a96 0x197c2f680930c8e 0x206407a40378072 0x1ac0368bc50ebe) (w 0x4e42d981370ba2 0x1142f680930c8e 0x1f64403404f806e 0x131c04640878dca)) (q (w 0x11401b804f010e 0x4e42e885b319ce 0x17b40498647026e 0x2f1407a40378c96) (w 0xdc156812e808b 0x1ac036875e809f 0x13c044c0af010f 0x13c03580448117)))))) (q (q (q (q (q (w 0x22601b804f0112 0x22401b80ef1555 0x2360ab80368113 0x224046808b01ed) (w 0x12343c44089806e 0x2240188037010e 0x5fc0224031809e 0xb3c5648abf1322)) (q (w 0x28c456b4045806e 0x21aa022c037008a 0x21a409f865708b2 0xdac0ee865d009f) (w 0x1094213865907fa 0x192c0228647010a 0x16cc01b80390cbe 0xa4c50540458062))) (q (q (w 0x9144348657037a 0x3dc1b580fd178a 0xfec392831d03ba 0x191c0428aa90cb2) (w 0xe432f80170c96 0x11401885b3006e 0x18b40ec804e8113 0x1c8c56b865d055e)) (q (w 0x19641c5831d01fa 0x22401b80390cbe 0x1b941b580310b66 0x21402283410c96) (w 0x192c591864b006e 0x26ea027c045006e 0x1dc43af4089882a 0x222045c71d091a)))) (q (q (q (w 0xdc3258045009e 0xdc5e28aaa808b 0x21a470b81f2809f 0x214214865906d6) (w 0xe432f864b03aa 0x18b401885b300d2 0x4b4075872d17fe 0x22601b8105008a)) (q (w 0x23670b8e0d03e5 0xb4c56481ef0cb2 0x3a40448647059e 0x18b4034812d0e5a) (w 0x197c0278bff020a 0xc42d980370072 0x2bc045864d008a 0xd52018c037008a))) (q (q (w 0x36b405b40458c96 0x1fe468b822c809f 0xe4a044c0370c96 0x22a40de408b8e12) (w 0x24e01b80170c96 0x197c44c8acf08f1 0x256c32340af8072 0xc42e885b30276)) (q (w 0xa741b040e9806e 0x16cc09d8647006e 0x3ae01885d10112 0x78431680c30119) (w 0x4740a4869714fe 0xfac1fa84cb1552 0x196407583f919fe 0x4ec32380e91776))))) (q (q (q (q (w 0x197c32580890b66 0xc42e880370072 0x23613d84f08113 0x2a470b40c38852) (w 0x1a5c157811d0c5a 0x11842d98cf9016a 0x135468b8425024a 0x30c25686550852)) (q (w 0x6940d180310c96 0xdc044886f14fe 0x340432b40a98072 0x10a40e8865f0152) (w 0x1962054c0890072 0x192c21280a91a3e 0xf52054c089006e 0x4643bf81e1016a))) (q (q (w 0x191c1b082931592 0x1024554813b06ee 0x1094214865d0b66 0x197c32580a919ae) (w 0xc42e880370072 0x2bc405740a98112 0xb4c3bf8245016a 0x4ec32382d10526)) (q (w 0xdac1bb83850b66 0x109421484091552 0xdc01c865f0c96 0x22432e80310ba2) (w 0x22e421240af8152 0x2b22061c0370c96 0x4ec32382d10c16 0xdc3258cd70b66)))) (q (q (q (w 0x196405780310ba2 0x22604480a90186 0x335a054c2ab05a1 0x192c09d85b30046) (w 0x2be01885d1006e 0x197401c85030cbd 0xdc15582cf04ce 0x2be04480af0c8e)) (q (w 0x225c00b83d300c5 0xc32061c0370112 0x87c10980af0c96 0x2be0448037158e) (w 0x2bc5e18bc100c5 0x2d7c06180610822 0xaac44b8ac7043a 0x54c01b80170c96))) (q (q (w 0x19442a5808902aa 0x24a030c0390cbe 0x4ec2d98d170672 0x192c0e880610c8e) (w 0x18601885d1006e 0x16cc3fc8d1700c5 0x5c32586470276 0x152c01885d1006e)) (q (w 0x2a401c865f0ca2 0xc6044803700c2 0x1c2400b89b5009d 0x336418c8cb10dca) (w 0x192c66b87f91a2e 0x197c2a5808a806f 0xdc2138651082e 0xde32587f91a2e)))))))) (q (q (q (q (q (q (w 0x191a027ca97016d 0x197c20b805d022a 0x197401880b70a96 0x1944578834d00a6) (w 0x18e5df842480c3 0x2aa420a83771781 0x192c030806380c6 0x184259870a80c3)) (q (w 0x114093850080c3 0x123409740898c96 0xf6c044870901b2 0xf8c1f4864b186a) (w 0x12b409040898e12 0x114098836b00ca 0x18404489990ca2 0x22638483e90e16))) (q (q (w 0x184326832b06ae 0x194246812a8117 0x195c04586508127 0x22418383cd0126) (w 0x1c2c25687090e16 0xdac1b186588113 0x12c431684270faa 0x16cc32582ed07fe)) (q (w 0x22e32a865d006e 0x22c1b588730205 0x193432588a5084e 0x42a045c65500c2) (w 0x141c32f811d0a96 0x19443258417186a 0x22e25686550116 0x24e03484b10c59)))) (q (q (q (w 0x16cc030864d0116 0x5c0274061806e 0x2d2027c08900c2 0x18605b8709087e) (w 0x2aa41bb86510a96 0xcc421284290cbe 0x47a044c0170c96 0x10540228345020e)) (q (w 0x22402788e307f6 0xff446040458c96 0x13e325804519fe 0x102425683bd0cad) (w 0x1944198865f0a96 0x14fc27b8d1f0cb2 0x33fc2128aa90636 0x226022804f0c96))) (q (q (w 0x1c8470b80930cad 0x22c04486548117 0x196467c80b5023a 0x109468f84110d2e) (w 0x33fc1b58651009e 0xdc2d9864b008a 0x8c198808c806f 0x192c0228cff006e)) (q (w 0x19cc06586008047 0x2409c803c806f 0x104c17780fb05f2 0x11609b8308807b) (w 0x1752027c1390029 0x22633185f1026e 0x22e3328d4d0731 0x19b2046c4af0169))))) (q (q (q (q (w 0x24e412e866b095a 0x1c42b940938176 0x40402480930cca 0xf7440b831310e6) (w 0x4d42da898f100e 0x17bc2e980fb0cd2 0x105c209840f0112 0x17ac35f84748127)) (q (w 0x34fc23a40a980de 0x24403780a9026e 0x24ec19088070092 0x24ec439805b0112) (w 0x24c02d874b1146 0x105c044840f0826 0x25c291839280df 0x1bc0478039011e))) (q (q (w 0x17dc09a85da80df 0x23c1c940898b7a 0x23c0ba80390e66 0x35c2048c09700de) (w 0x24e5aa8c970272 0x97c138803500c1 0xec38382e30e8a 0x1bc049803d07f6)) (q (w 0xee0488097081e 0x26c02482b70669 0x33c063803905c6 0xf41fd8725063a) (w 0x1bc01d840f0122 0x148401a84f48073 0x26c18e80490e0e 0xf417183fb0e4a)))) (q (q (q (w 0x1bc048803902aa 0x154c5334039881e 0x171c09c86008077 0xc044e2866c807b) (w 0x1b42da837300ca 0x12241be40618f2e 0x5b423e81cf03ca 0x1eea037c373088e)) (q (w 0x16943344091895a 0x24424984ad0cda 0x12ec1a5806f0c8e 0x134025806b0b6a) (w 0x2d7431780610e82 0x19aa048c0650f2e 0x1bc32380911066 0x13402585b50696))) (q (q (w 0x18bc030874100d6 0x19425d8b5d0f2e 0x1be541867e80c3 0x11ec1ef82f10a25) (w 0x9840b081850c86 0xd469f81f50c6a 0x353a048c05d08ee 0x26cc086824302d2)) (q (w 0x26a461f801d1006 0x1740fa84770122 0x4ec14981b88123 0x12b42d886e70432) (w 0x96c32182510f36 0x34fc00e810f02c2 0x24463480c71366 0x7d423b862f094e)))))) (q (q (q (q (w 0x184a048c4b500ba 0x1e7460686210656 0x24e26980ff021a 0x24604884b506d9) (w 0x10c204dc3ed13b9 0x152405b40a981ba 0x30e2cb80b6815f 0xb7433c88890851)) (q (w 0xb7405687548197 0x2845578428815b 0x2b41e5842881bb 0x8f2056c0ad01ba) (w 0x71405a40dd848a 0x95c013825a81d3 0x2b418140eb82aa 0x3be1f580ed92c6))) (q (q (w 0x2892078c9751259 0x3ce0e482771446 0x95207ac0b51259 0x201c49640f7895a) (w 0x3ce05a80f281f7 0x199a07ec73d000d 0x34c39f41038456 0x94c177410581b2)) (q (w 0x13aa08ac4950906 0x50a08cc097090a 0x1a240cc811901b2 0x4640a182ff10ca) (w 0x466344819905d2 0x4cc0368d1d0b85 0xa0c582814301b2 0x65c23b81990312)))) (w 0x15b4337869b0d12 0x45405a857b122a 0x1a2408c80971ada 0x115895e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128650981564478),(3,98967590600839),(6,98967590600843),(8,623994323245142847485317980185),(10,657604719695413264),(11,1491007),(13,14429839498),(14,139100503212171),(15,136901480046743),(17,12215099446),(19,828762948294205575),(20,8154438276061863305367),(21,109413688991858),(22,138555109105784),(23,569507428365423409341319487502),(24,12214255649),(26,12416393279),(27,9335169499568207233057),(28,9335047882586253582369),(29,139101174177937),(30,9150287701274698194977),(32,1121515066619011186),(34,8633760841263757926429),(35,9298276030114096889970),(36,14362001441),(39,44131105699797613446176797),(40,16980041901),(41,639039),(42,16913080476),(43,139104932765880),(44,15704932475),(45,702645114417717281),(46,16980295873),(47,1581119),(48,864771402401456192),(49,118211393110173),(51,8389353535),(55,878265155162136598),(58,118210386133016),(60,124259109585010),(61,128655880773755),(64,8486470661086043594866),(65,106114281873562),(66,132504171552921),(67,819735406262214710),(68,702645114417922081),(69,579425459516320120464042623023),(70,129207449084018),(71,1581239),(72,1040449173210423342),(73,70729761204147992593850455),(74,8855473083357954695207),(75,1007731),(76,56826155056903920744022155),(77,14430126233),(78,995394484165582994),(81,9298276030114432434290),(84,968387731620159603),(85,8892326057807338651848),(86,14161666199),(87,68727396458558),(88,139102583791768),(89,8486475169637500330190),(90,121510464962674),(91,8188248126),(93,12885426239),(97,9298240005710963146814),(101,118761417466009),(102,1121523315305357481),(103,972877035583225992),(106,100617059254407),(110,100617260679225),(113,968380582781395058),(114,9335174026259458310258),(115,14429650968),(116,8154429271061900673170),(117,136901480063111),(118,127008090284239),(119,136904701567183),(120,9187469458828180406342),(121,76473745654659724179161202),(122,1121514518675570802),(123,15503745147),(124,68727396327486),(125,9187469458837106868369),(126,1121496924610199687),(128,136353804116083),(129,70730056581766438481035290),(130,1135025313731919996),(132,124258908258418),(133,67077122220094),(136,76170812691986132691968014),(137,13020659866),(138,8855495619501993451632),(139,67076048273463),(141,1761455),(142,14362787926),(145,16174719090),(148,4169256928723025199151),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(178,15704973435),(179,14429921343),(181,819750800968704134),(182,118209782005824),(185,67078329974839),(186,1121517816203387024),(189,623997044287575753677247668339),(190,12148170866),(193,15772123275),(195,3651259630811455218102576257654844),(197,134155586912370),(198,134154512908402),(199,8855256894083166822423),(205,1053937981860438154),(206,1135020364050161742),(208,129208120270962),(211,74962256122560483270262928),(212,873796743262683250),(214,8485984215147790065690),(215,52592516368292468266491950),(217,292768064398032928),(218,16979935389),(220,292766964886405152),(221,12281856078),(222,292768064666533936),(223,819754100241612915),(224,846778446919319706),(225,9298280541962477576307),(228,139104933027954),(229,4612194984015260409898),(230,545000433883349048),(233,8486322008206566809616),(237,72543703606147162779549811),(239,117661905338483),(241,118211661160562),(242,62129655382064),(245,1286279),(248,12282388594),(252,136905641074802),(253,12013690994),(256,292768064666533920),(257,138553297805468),(258,9298280537014675341427),(260,124258908299378),(261,9298276030116244635762),(262,1139547610761887858),(263,100616455241842),(272,14497112150),(274,8486367060702696194111),(275,968374534997590130),(279,1139542662825287794),(285,824256599686324359),(291,972895731240714355),(294,15705235579),(298,15705071739),(300,4169428079254035619857),(301,136901547188390),(308,9150449851753615007760),(309,101167351881842),(314,139104395919554),(315,1139547609688113266),(316,1121520566459342962),(323,131953677688944),(331,70729318567867412846264434),(336,72846267124965993877094514),(340,1053968764896665639),(344,118211527385203),(348,76171181775474298347446304),(349,1099002568255373426),(351,972895729294139506),(353,292768064666468384),(354,1139547610090496114),(355,788210208400785510),(356,9298280537015010918515),(357,968354193495605302),(358,121510196109427),(362,103364428980338),(363,139103456174248),(377,1139547610090455154),(379,69521204576160153377243251),(381,1058445978326098035),(382,7158138437550581366918),(386,9335174024612338483314),(388,128653062004760),(389,69521204589668203077492890),(391,4868323061667661309640852731199628),(395,1035941177348661382),(401,101167351783538),(402,1139547609419489432),(404,134155586691186),(406,72542633375163836296192038),(407,103366375325810),(408,16980312221),(409,138553901146214),(412,1116998272919207993),(413,101167352037490),(414,1139547610694828146),(415,100614911615090),(417,9335043399330544648371),(419,1139547610761625714),(421,1080969473349263407),(423,1139534962686836850),(424,3948013103325701857297),(425,138555109695602),(428,626472622134709627167352127603),(429,1116992771334234174),(430,134154512949362),(431,10268819591),(434,14429905050),(435,136903292002418),(436,138552357912721),(438,16912859182),(439,76169041759530055417380912),(440,139104395739289),(442,1135041810835865715),(446,1062978718233084019),(447,1139547609687883890),(449,616566985831221821046609428594),(451,8634098644228005576842),(454,1139547609419415666),(455,1017931175476478066),(456,292764765259038737),(459,139100369076394),(461,69520835470089108868227118),(462,626472622134709627167687671923),(463,292766964349526048),(464,846776797584769139),(465,117661972979858),(466,126458199466099),(467,623996742056048774829434601528),(469,136354877857907),(475,1035941171979771982),(480,1117005965272440910),(481,128653330440220),(482,531473140380385302),(484,131951798304880),(487,136355885326525),(488,118761685893234),(496,9335110966519497171059),(498,9187514494833447780466),(513,136352327688256),(514,8707921660864936099955),(515,1035933477478645823),(518,8486326528305781588082),(525,1139531664957284466),(526,1187979),(527,9187559539076192968818),(528,1139528917520367730),(529,15503908987),(533,68727664984155),(534,118207097659507),(537,69521167655616869062197363),(538,118209782046834),(539,106115020046450),(540,549504033309073455),(541,1121523863517569138),(543,136351656632435),(544,16980222125),(545,103366375071858),(546,1040449723704598642),(547,105563519238208),(548,14362992823),(549,65289927034748691030958154),(551,1139539910623338610),(553,132505379938498),(557,118761685409906),(559,124259176734834),(561,138548666654744),(562,9187537010630480781426),(563,851247953900666912),(565,121510397894811),(567,76171514199764863649734771),(569,1139547061341495411),(570,63228026216510),(571,11677450286),(573,1044962120431878259),(574,100616723710066),(575,963869287847886962),(576,1139547610090717298),(584,292764765258981393),(589,103366375194738),(590,118761685434513),(591,1080994218401956011),(592,67077927526462),(606,6752278526787587194994),(608,76473745370909305805553778),(609,100615649935474),(610,846777345394131058),(612,819748601005752435),(614,4612167953620597448730),(615,119311172780147),(616,139101241286801),(617,15704481907),(620,626470204061479780495354191987),(621,96217603448967),(622,12282126450),(623,9335174016363585175666),(624,4464643538427195088921),(625,75264487703579775886549186),(626,8633923003843008102514),(627,1139547609419292786),(628,9335174029561348718773),(630,8486331036854822027378),(633,4464621029226292305958),(634,7919788094),(636,100616455217266),(638,68727597850686),(639,8855387528161456685171),(642,7158183473546854973554),(644,105561304514607),(645,67077927321655),(646,138554169442367),(647,1103450636370542652),(658,1139543209292505262),(687,486447589735653418),(688,119311441690744),(711,4612194960922563051549),(712,136902151209131),(716,1035908187906162790),(718,11745312907),(720,1769677),(723,1080944184179867760),(726,118209782366265),(727,15705358563),(742,684627416971264024),(756,702641815480746012),(767,70727768811632706745458720),(770,9187514494833112236232),(771,1117021363334725696),(773,136902151110825),(774,139104597401805),(776,9298194941127722131495),(777,927821796849270862),(779,106115490013355),(781,80273610948698),(782,1116972981198831736),(784,1053922586415644778),(785,1139540461855793340),(786,544971292731129894),(789,1135006073687965820),(816,16643973175),(828,120960172179609),(830,4538191809097368838169),(850,801736952147820694),(856,4243233078744013488178),(863,12885418031),(884,139104932995266),(890,1035946124077547667),(892,1139547609419407541),(896,1116998272918962240),(899,65289816507438526236926088),(900,136353804632183),(901,136354878374007),(902,8855198355534348337206),(904,118209782169742),(906,8486470661088258408595),(908,58035191651570129424269375),(910,13892788359),(911,139104596893867),(912,3948067152569081397327),(915,16175005903),(916,14429659278),(917,14429667481),(919,963850593868234838),(920,118207768854664),(926,136901479964807),(927,1134987379708313724),(928,864771402066083904),(930,139102718124226),(931,139104932716738),(932,139102114037913),(933,139103053611202),(938,116562259992770),(940,118761685377159),(942,963875885588340800),(943,819735405792378934),(945,14429692057),(948,544997684231733304),(951,1121496924475826326),(953,1695883),(954,819739253143093302),(955,972895730300936330),(958,819735405523484726),(960,4464575984432314523670),(964,10336018579),(965,1253523),(967,864775250356781120),(968,139101174382746),(970,126456119541907),(973,10335953035),(974,10402971738),(975,11745280139),(976,14430003350),(978,481935193411149850),(979,72543149884003947343372326),(984,463901001343385614),(987,9335174030109896622264),(988,9187564034979238838466),(989,128655746359360),(992,1053927534217969787),(993,12953452605),(994,7822320312739762667584),(997,8855473096552094556231),(998,69520835334965726346870798),(1002,132505916858562),(1006,783706608773414958),(1008,7932924192900087103622),(1012,12349530259),(1013,74962256217145972794523792),(1014,4464503913093844484121),(1015,1116998823077904536),(1019,1035927975893524519),(1020,118210520391825),(1022,36574175471421786570547247),(1024,136903694753961),(1025,12416622746),(1027,116562259886225),(1035,136903761952962),(1041,13892763783),(1042,544971292731113504),(1044,1116999922856960055),(1049,463901001410535438),(1051,118209849516179),(1054,4464621031976145002543),(1057,113809789468807),(1060,1053940181017772170),(1061,7674638260566769148044),(1062,14430101639),(1065,35667554893689309088047126),(1066,118207634554904),(1071,65289816381322892860866696),(1075,118211393167510),(1081,119311441690818),(1084,9334903783343110029358),(1086,594280738807008908822534692914),(1088,8486326530506415587462),(1093,118761685926095),(1094,12953493680),(1101,299617156619161784526542594073),(1105,702645110793838625),(1106,1802441),(1113,968380584526274698),(1114,44131105699797613446176793),(1116,1085489020728262813),(1127,14765629585),(1128,14429904959),(1131,136903627784342),(1137,119310703411353),(1138,481939042305957930),(1140,1135039055748030576),(1145,13892796561),(1153,113809789468811),(1157,116010826260627),(1164,118761685926023),(1173,9187577558973267239112),(1174,136903963369680),(1179,8486326530506415587471),(1180,4243215057748501389391),(1181,139102718017681),(1185,517963990832963654),(1188,98968060395688),(1190,1802321),(1198,1745104),(1199,12953469085),(1200,1139544861982654658),(1202,4464404833902377828377),(1205,139104932724930),(1206,16711688373),(1208,963870386151424146),(1209,7969804172997873025160),(1212,15772041355),(1213,78620383592518),(1225,124806851911818),(1226,4464643538427194843158),(1229,1053937981860438159),(1230,8117522241875204046988),(1233,508950193299922958),(1238,9187559539076595622088),(1241,824254399454986286),(1247,4464621029226359300121),(1249,14429593735),(1251,74960484883793103498190870),(1257,136905372696770),(1259,7158165463547801419914),(1270,12282183827),(1274,968359691992703009),(1276,626468389196970286512340025478),(1277,139101174317210),(1279,1040450275608019079),(1292,127008090284167),(1296,1022375945392742442),(1298,1121515618656944322),(1299,1040450275608289415),(1311,100616455241875),(1328,139101174382762),(1338,7084369463005371957271),(1341,120960507723921),(1347,12282175630),(1349,13892763793),(1350,770151273629868046),(1352,116009685147786),(1354,100063947743286),(1355,128655075270710),(1361,129204563075226),(1362,475412501027287136226008105008),(1365,1286294),(1367,119311374639250),(1369,1286286),(1371,1080990366620901488),(1373,100065961099318),(1374,14765645969),(1376,106114214731921),(1377,106115490029721),(1385,481935743771074586),(1396,824252201505603735),(1398,873796744135131270),(1399,4353949574183386660902),(1401,8486470663288824971398),(1405,118207634554970),(1408,1135039063399309484),(1410,1761427),(1411,5608490317826732245016),(1412,4169256924873861890073),(1414,4464621008332886638617),(1421,100615448510550),(1422,963870386017198219),(1437,98967590600794),(1439,11745304711),(1445,74959009283906837427200087),(1446,4612194984015260295197),(1456,74960559017599351705911430),(1461,121510397894802),(1470,968374534997622918),(1473,1121502422503882887),(1474,7084360467906450227263),(1475,12282282131),(1476,136902218285209),(1477,968374534997680271),(1478,12685041814),(1479,1080981022584717456),(1480,1117024664419229808),(1484,1974499),(1487,138552962351260),(1490,1080969475363045439),(1491,16174882969),(1496,35667554911710304667295782),(1507,10268844167),(1508,508942495175229454),(1513,4353895520541424082966),(1514,508942495779250208),(1518,873798945037435014),(1520,103916131229846),(1521,8486466157489234174016),(1522,9298194954321929101383),(1530,873798944500670602),(1531,4464621029226359283768),(1538,12282183833),(1541,7158165463547801387146),(1543,11745280145),(1549,13087727702),(1552,100615448510488),(1557,1053945678844510380),(1558,1139511322314227851),(1560,16980131997),(1562,995414829090488477),(1566,124806650757288),(1567,100617327837352),(1568,98967590600871),(1576,4612194984015327404061),(1582,4612194984014454988817),(1583,136903225057464),(1587,1040432681274720431),(1588,1040432681274671254),(1593,1121521114201645228),(1595,16711868624),(1598,810742502202212376),(1599,1053941280395296874),(1601,4464404830053214715921),(1627,13020659869),(1629,13892821137),(1632,4464621008333423632416),(1637,13020700829),(1639,1116998273120706623),(1640,136905573802137),(1641,14497210513),(1662,136903090782365),(1667,16175038609),(1675,136902218064017),(1676,136903963197585),(1677,139104932610193),(1678,355820107844632593),(1679,1121528813199048861),(1683,16913350779),(1686,806210858115325990),(1688,9298023803246062305434),(1692,9187527987483609186358),(1693,126458199982199),(1695,864786796167815192),(1700,128656685883470),(1702,7600923328665922953231),(1703,7084333430913241235519),(1705,4612231017210392879133),(1709,10402971676),(1715,131957099815024),(1718,138554572234864),(1723,1080962878159519856),(1724,105561371533376),(1730,126456051982451),(1739,136355146326136),(1740,128658296496230),(1745,1053968764628787306),(1747,138548129783824),(1751,12953428113),(1752,1117024661198004336),(1753,1035927980054863896),(1760,136349844815992),(1774,1116971880411979792),(1778,1117024656970113136),(1786,648567828726947869),(1787,1135024762096869462),(1789,8523269561548874596490),(1790,12282110087),(1791,118209782104209),(1795,1117010364996706320),(1797,14429913271),(1804,63173495063077259947343960),(1805,8634040080387332194393),(1807,1049465170840576134),(1818,1139532216323989698),(1819,136902151053457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576914 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138208cc09706b5 0x233c439411f97ca 0x369c092c4250243 0x49e3488603026a) (w 0x4ec082806b1b4d 0x41c33a812d025e 0x49c095c6911996 0x1aba093c097016a)) (q (w 0x1b842bb8127023e 0x4d41b48da6823f 0x49e093812b0c06 0x129431580110c15) (w 0xda46d7811f12da 0x332c30181351b4e 0x349c25681270d22 0x345c65d811e824f))) (q (q (w 0x4dc09d86031b4e 0x1a4425681270cea 0x12b4693411f9a4e 0x1c2c15e8508824f) (w 0x23c1438ba48257 0x4fe1ca87a4827b 0xdb20a4c05f199d 0x319c0b08153803a)) (q (w 0x37ec35f81f10676 0x77c02f82dd1216 0x54c6fd41579216 0x18c40488151040e) (w 0x26ca0b7c05f0d7e 0x5440b7823f02a6 0x12d402f86bf0122 0x2ba40c88c4082df)))) (q (q (q (w 0x1f74262810f0446 0xc8c11f8c6702c2 0xd740f8833b04d6 0x17c35f815702de) (w 0x37ec0a8815282af 0x46c41b8c1b18d2 0x1afc0ab83bf01b6 0x268c2d8415380be)) (q (w 0x1afc029806500d6 0x129409e813300be 0x18dc1ca86b10c7a 0x18ec468863505ea) (w 0x17c08780530d7e 0xc0a9888103fa 0x25e4577863c80d7 0xbd42bf806b0472))) (q (q (w 0x1afc31d88d10c6a 0x564029815300be 0x1014311837c80d7 0x1ac431e8193092e) (w 0xdb431b82a7072a 0x353c11f802703fa 0x234431a806b1366 0x54c02f86bf0c76)) (q (w 0x31c4ca8d3e804f 0x96c1208643017a 0x18d417a857f004e 0x17c35f863b11a2) (w 0x892013c05302a6 0x1afc19187dd021e 0x1e54013815300be 0xe5433f402782a6))))) (q (q (q (q (w 0x7f40f886210d62 0x2433d86810962 0x54c3cf89d7047e 0x1ae01387e911a2) (w 0x16643108bb10411 0x14c2bf8a911636 0x16bc0ac80d70fd2 0x1ac11c80271546)) (q (w 0x2bbc366415782a6 0x15fc03386af17ca 0x1a8a0b7c053069a 0x14340b786b31762) (w 0x55c0ca801d08fa 0x54c029857f1546 0x9c0ae815911a2 0x1a120abc06b0472))) (q (q (w 0x12c410483950f4a 0x264c5488b1b1816 0x55c07f810f0f3a 0x1ac06b80270fd2) (w 0x30843c0859882af 0x54c0878dc11636 0x1ac06b80bd0fd2 0x1ba0a9c15704b6)) (q (w 0x1fa45768b1b1696 0x1ac06380d7017a 0x55c11e833b04b6 0x9e01381530b3a) (w 0x264c3ce885308bd 0x14c2bf80bd01ae 0x1ae087802702ce 0x14c087834d0125)))) (q (q (q (w 0x1b4c37c80fc80df 0x59c2868e1b00a2 0x250c1ee8027006a 0x1bc17a80ff027e) (w 0x4f2049c0530962 0x17c05d81dd0956 0x54e61f8242827f 0x54c39e84ab0739)) (q (w 0xa4c14a86bd00a2 0x303c2de813f0372 0x58c01382450176 0x24c2fb88a300be) (w 0xd405d84b100de 0x1ac02f8107004e 0x1bc0f8871880df 0x26fa035c05f00d6))) (q (q (w 0x1494321813d07be 0x16bc2278c3d18e6 0x2ec107845f02f2 0xd469f843d02ce) (w 0x17c35f836d004e 0x24e07580fc80df 0x1afc1ef80510c86 0x17c01380351a7e)) (q (w 0x18dc03780bb9272 0x1ac4d98d4f06da 0x43408786bf00a6 0x144048406b80be) (w 0x59c35f863b06da 0x1be035805f004e 0x17c06b84b5080d 0x43408782c681d7)))))) (q (q (q (q (q (w 0x1be035806f01d6 0x83c38c81690c75 0x7c422f81471326 0x59c35f806b00de) (w 0x17c086810f004e 0x12ac26c871880d7 0x19c258820f0d5e 0x1cbc58d86a302c6)) (q (w 0x43c086806b0c6a 0x9c02f81670d7e 0x1cba037c0d500d7 0x8d417e40d5947e) (w 0x19ec035813101a2 0x59c35f863500de 0x352068c05f004e 0x1bc06880731636))) (q (q (w 0x9c0b386bf0c6a 0x1ac14840d580be 0x19ec068807317ba 0x59c35f863500de) (w 0x352039c05f004e 0x18d40688073038e 0x17c01381670d7e 0x1bc27c84bc80e7)) (q (w 0x239430d40d1832a 0x14c3108599085e 0x239402940d58312 0x12d45c380d481d7) (w 0x3440cb819500de 0x15fc5e9863a81a3 0x1ac09980bd00a6 0xd469f83df0d7e)))) (q (q (q (w 0x356039805f004e 0x14c22f8a210c6d 0x25e431e802702ce 0x354048805f0d7e) (w 0x64400682610c86 0x4cc40189b3046a 0x62403581670d7e 0x36068805f004e)) (q (w 0xf7c013824517ed 0xe6c26140d580e6 0x1cc0358053069a 0xe6a07ec05f0d7e) (w 0x1afc0398053069a 0x3ac31b413f80be 0x130c0c4863d085e 0x1afc006804b1366))) (q (q (w 0x3ae03580d100be 0x2e141ef82610c85 0x18ec075819301fa 0x9c01a8d3f00e6) (w 0x1afc006804b1366 0x11ea075c0d100be 0xdb4012871f0a72 0x24451f81490286)) (q (w 0x130c318802702ce 0x1afc006804b1366 0x3603580d100be 0x9c006880301d5) (w 0xf7c09f400d80d6 0x11f45c282610c86 0x17c35f80351a7e 0x1ac006880300e6))))) (q (q (q (q (w 0xc9c4bd40d1804e 0x3440d5837d0266 0x9c148828d046a 0xbd4035800d08fa) (w 0x1cc02f86bf0c76 0x2ec4fc40d180a6 0x14c1b68637185a 0x1afc318807300d6)) (q (w 0xa9c1b640bb80be 0x54405d40eb851a 0x6ba05dc06b08fa 0x2e14130864307be) (w 0x28fc12181ff0176 0x3423e807300a6 0x9c01a8d3f00d6 0x17c35f80d10c76))) (q (q (w 0x14c075809080a7 0x59c35f8291046a 0x1ac006847d00be 0x98461f4053804e) (w 0x1cfc06a82a70d1a 0x186c25a80670b32 0x1e7c09e8bdd0b9a 0xa3410382350956)) (q (w 0x3401380350522 0x36029806f00d6 0x3411b82330d49 0xa2a01ac06b004e) (w 0x1ac02f86bf10f2 0x9c006823302f2 0x1afc01a836d006a 0x42c006c01700be)))) (q (q (q (w 0x9e00680b6802f 0x3e201ac00d022d 0x340574053801a 0x1c61f839680bf) (w 0x35b408a844f00cf 0xa1c107888102be 0x59406d84ad03e2 0x25e42d3406b812e)) (q (w 0x34c040406f83c6 0x6844bc85a7095e 0x1be04b806f0212 0x802039c1150521) (w 0x17f42f08249026e 0xcc3984081801a 0xa9c00380b90102 0x41c14482930546))) (q (q (w 0x1bc002806b0cb2 0x2984337842100e6 0x359a019c1151ada 0x19f42f0406f895e) (w 0x1ce03586590192 0x2bcc23286250db1 0x17f4149866f00e6 0xf240da818313f6)) (q (w 0x12b42588477012a 0x19646b68689028a 0x7ec0fe811500d6 0x25c6b3806f0066) (w 0x6c43e4073801a 0x6e36c806b0006 0xdfc00d83430cdd 0x35b434488b3171a))))))) (q (q (q (q (q (q (w 0xcc0be81fd016a 0xc04b8d6700de 0x6e6b384ad00e6 0x6c1f58db1016d) (w 0x3406c89ff088a 0x1ae287818c8067 0x9a037c00d0941 0xf243c44073812e)) (q (w 0xd3c13e4081800a 0x3444d409185e6 0x13044b286d8815f 0xa4c04085e10016) (w 0x434148828b033e 0x2e600684f5001a 0x2e605c8d6d004d 0x28416a829300d5))) (q (q (w 0x1e446b686db025a 0x35b405b406b821a 0x2e433787910143 0x6a205bc00d021a) (w 0x4c00280b709ea 0xe9a05bc00d0016 0x9146bb806b0c16 0x4420582d3111a)) (q (w 0x27c0388daf0db6 0x4b433785c30162 0x4dc09a8b05025e 0x2042f086b7016e) (w 0x1962008c5fd021a 0x1aa4294852109ba 0x30c4050406b960a 0x34009806b0022)))) (q (q (q (w 0x201c3aa838a8023 0x10a42d08c5f03f2 0x1ae1fe826f19a2 0x2866b6801b0161) (w 0x6ca058c00d036d 0x3416140b7801a 0x2ee00681bc8173 0x13f2068c00d0461)) (q (w 0x3423b40d5801a 0x3e600687ec81d7 0x11d207ec00d0f4d 0x340b9410b801a) (w 0x45e0068128822b 0x30a000c00d0001 0x3428540c3801a 0x3600681188253))) (q (q (w 0x89a08ccab7004d 0x44a09ec2bf144e 0x9a09fc3c90d12 0xa7c09f4149849a) (w 0xe25680030186 0x462061c01b004d 0xc2d34153811e 0xfac06640038022)) (q (w 0x36c409f829b1aee 0xf2421b808f0006 0xc00d81528007 0x33655b80c28007) (w 0xe04780030066 0x30a09fc0d90259 0x2f8413e40c39722 0x90c221823f0e1a))))) (q (q (q (q (w 0xc6d8851d03e2 0xcc2d380270db2 0x4400d80c3087a 0x462001c3ed07d6) (w 0x462019c01b0056 0x44019801b044e 0x36c2019c00307b2 0x2d4195802701e2)) (q (w 0x3b409e86cf0d36 0x6c35b8033095a 0xe00183d905e2 0x12cc1a681bb0199) (w 0xfac6d880268067 0x36c01983d10036 0x3a45b540038006 0xce28d84e08037))) (q (q (w 0x274a061c37909c5 0x146405740cd9a3e 0x3a60478b60815f 0x262076c3790705) (w 0xe9401340998016 0x466037811c81e3 0x9a09ec4d3004d 0x361409e41539b0a)) (q (w 0x57628f802682af 0x9a0b1c0d70261 0x91405b41678a36 0x5be05e80d082d3) (w 0x257c14e86170519 0x5bc3d04171820e 0x134c0378c1a82df 0x5ce0a184bd0326)))) (q (q (q (w 0x5cc25a84ad0335 0x5ac238845482e7 0x12d4253819b02a2 0xb641718147095a) (w 0x1ca0a8c1730286 0x51c0a884810a46 0x5cc3af814305ba 0x122c2af861a82a3)) (q (w 0x129c30986210b4e 0x54439f84b3095a 0x2f409941518312 0x1ec40ad806501a2) (w 0x72c2d340bd8a4e 0x12dc25586210c26 0x186c05e80eb0962 0x73402e882881a3))) (q (q (w 0x127c22c856d016a 0x12c425584b70b4e 0x62c27b827f05ca 0x1a44240868d0a4e) (w 0x4240fe828501a2 0x5442cc84bd0ebe 0x50c0a382dd0312 0x34405e80ea81a3)) (q (w 0x4243af81fd050a 0xb740a38189097a 0x2f60a885990286 0x166405e851f00e5) (w 0x12c412a40bd82a2 0x54669d802681a3 0x2f20b5c527004d 0x10fc01341738026)))))) (q (q (q (q (q (w 0x6165cc804682ff 0x48649d8e350241 0x13245cf83eb06a5 0xb9c4fd808f0106) (w 0xa440968b051166 0x20e4e18b05017a 0x3462094c54b0251 0x2d4084804705ba)) (q (w 0xda414482990252 0x186c0a38a610e7e 0x20c0838b05017a 0x84c4a440479386) (w 0xa0416882cf03da 0xc46d78083008e 0x9a023c41d011e 0x4d42fe40838cc2))) (q (q (w 0x10b403e41298b86 0x16dc09a85f08317 0x172409a8602831b 0xc428e80528323) (w 0xa7c0c88089011e 0x6c429581a7053a 0x2d2044c0e7008e 0x3c3b987d500e6)) (q (w 0x64604780310a3a 0x4fe09f807d025d 0x356a0c5c1b10315 0x4c406c8015026a) (w 0x2c140d8813f0316 0x41c0c687d5016a 0x2240c884a9027e 0x22602381b101ce)))) (q (q (q (w 0x4fe30081350b8d 0x30c10180ab0715 0x10942d08429064a 0x11c073813f07d6) (w 0x70404c40ab8112 0x18c167807d0096 0x2acc083829d03d6 0x11e02381b10156)) (q (w 0xb94031c5610441 0x11e1df8089008e 0x18e17283bf00c5 0x11c044c11b01d5) (w 0x26602c8026808f 0x109405a80cb1115 0x32e02380ab87da 0x26a07ec7f701f9))) (q (q (w 0x296023872b014a 0x26c26782cd0849 0x32c023872b014a 0x641f68972808f) (w 0x33a052c0d9025a 0x6406c80a507da 0xf6426783da8033 0x36400c8130814b)) (q (w 0x36400280a48033 0x18409440cb860e 0x41c07387d513ea 0x208c098812d016a) (w 0x2400280471386 0x32c00cc01901b2 0x1094166812c8197 0x1ca067c0d907ae))))) (q (q (q (q (w 0x9406783eb0756 0x4d42f740cb8196 0x4c2067c05b0b6a 0x6600c80d90196) (w 0x1e8404d813b160d 0xb7400786630b6e 0x26e00c8047077e 0x32e02380cf01cd)) (q (w 0x4a639587d5061d 0x4d606483ed0939 0x2c40e98423004d 0x4bc032811b01d6) (w 0x4a209fc12d01b6 0x19842918c77016a 0x32c0978043001e 0x36c018879b0192))) (q (q (w 0x4fa065c10f025a 0x18433741298276 0x39c065812900c3 0x4bc096834b0192) (w 0x2c14023810f0f36 0x31f2065c11b01d6 0x52c0a6813b0e52 0x26c00a807d029e)) (q (w 0x11c58287410236 0x1fe44fa409b8032 0x11c5828741026a 0x45403140e78032) (w 0x2c1416580e700c7 0x152c57d40e78032 0x2aac0da810501ce 0x2f404d813513ea)))) (q (q (q (w 0x6402380cb0e82 0x35408240bd960a 0x105c05a861d1556 0x4d46838c7713ea) (w 0x11c3a0809b0712 0x26e05e8b050032 0x12c06d84c90169 0x43c3ea812f025a)) (q (w 0x2c1405e809b001e 0x32ec45a88548137 0x26c3b987411556 0x2f600c8047160a) (w 0x27d42f48135009d 0x26c3b98741017a 0x665828019008e 0x349a023c4950419))) (q (q (w 0x9a027c24d00ba 0x2f5432c409b8202 0x32e02787ba817b 0x19d4335854b002d) (w 0xbd401940d58cd2 0x4162a8802681cf 0x15ac08ac2930171 0x4a601a811c8237)) (q (w 0x12209ac19d0d29 0x9646d3413f806a 0x63625a80ea8317 0x3aa0c8c0330ba5) (w 0x40428441938962 0x11c5128276832b 0x65e1f781c2808f 0x3d209fc019027d)))))))) (q (q (q (q (q (q (q (w 0x1da42ee40ed81da 0x67625b80ea81eb 0x2c60ec80690161 0x5d61fe81750849) (w 0x6862d0838b0851 0xd2423f81e71095 0x11b440384190876 0x38dc02a80b5135a)) (q (w 0x1ae0358d171a32 0x22e20d1c3eb07a1 0x3aa0d2c7d5186a 0x6c403e407780ee) (w 0x66e0d8819a80fb 0x7da0d7c1b10971 0x2cfc07541b38362 0x6de0d8899a836b))) (q (q (w 0x1bd20dcc1b10819 0x6c43ca41bd8362 0x70e2ce80ea8383 0xa5a0e2c1b11091) (w 0x6c449b41c78362 0x7360d887148397 0x30aa0e7caa301d5 0x136c07541d18362)) (q (w 0x77e0d884e483bb 0x69a0f0c1b109d9 0x141407541a78362 0x34606880ea8363) (w 0x3ae004800f02e5 0x25c2024c0190091 0xdcc1a841738032 0x79e05a87d483c7)))) (q (q (q (w 0x6420f4c0530cd1 0x2d4023419197c6 0x7a60f48674808f 0xcc20f5c3fd0e4d) (w 0xe421241ed87c2 0x17da0f7c3e109a2 0x7b40f741f39bea 0xb6c075848683db)) (q (w 0x3bc0d140eb85be 0x170409c85fa81df 0x16fc39085b883df 0x17cc39085f883eb) (w 0x7d602481f50272 0x16c3f584171149 0x4dc2fe41f78032 0xfdc3e241f98bc2))) (q (q (w 0x154c25d8275174e 0x7d40f941fb8cc6 0x45608a837e83eb 0x8065578b6b04ed) (w 0xaec05688671255 0x72411785af0902 0x81e1318b88815b 0x3ea053c0a70401)) (q (w 0x9a07dc41f016a 0x5a4705420d8e16 0x31dc0ed84248423 0x7b40fb41db87d6) (w 0x7e60fc866e83db 0x33e02d80cf0ba5 0x1202109c0190135 0xa9c03342018402))))) (q (q (q (q (w 0x2e614a80b8842b 0x80210bcd27004d 0x1ee04b824d00f6 0x6c60ee84670361) (w 0x5420eec42b0f39 0x1ec69342018112 0xa64561407b804e 0x17b405c865e8433)) (q (w 0x2ca05cc6470046 0x24aa10ec2b105ee 0xac4059821d0762 0xc5412340b387d6) (w 0x181449682eb0592 0x1ca059c3eb0166 0xc2210ec0891a76 0x92c0d8821f81ce))) (q (q (w 0x32c6cc8d49152e 0x22408e82011b2e 0x6c60ce8193043a 0x2b4c39084091299) (w 0x1e7431086130b32 0x3fc044811d036a 0xc22100c10d021e 0x1f0454b80e7036a)) (q (w 0x8346cb8d991a92 0x64c0ce8089023a 0x19ca0d8c1b1021e 0x73c04c41918322) (w 0x4b4097807715da 0x1de0448d3b0386 0x1dc0ce81930401 0x11602283c28133)))) (q (q (q (w 0x64c04c820d0196 0x1de0d88077020e 0x1dc0448d3b00f5 0x96a03bc1930b5e) (w 0x3c422f407b82f6 0x2240c985af02ca 0x19d203bc18d00ee 0x19b43378665154a)) (q (w 0x18ac0c38b3a8113 0x2f944d1409998fe 0x32e47485c90d42 0x14220bdc3750a81) (w 0x10fc28441879b0a 0x64e21c8076831b 0x586130816104b5 0x135a0cec2a309d1))) (q (q (w 0x442d341b18932 0x7440ff8358836b 0x36bc59d41c380a2 0x176c2de82191582) (w 0x7460a184c8839f 0x4bc096802100f9 0x80618380a483ff 0x13240df81550335)) (q (w 0x163c2e54155838a 0xae412485e70bc2 0x2df425981bc8337 0x6f603b80db1206) (w 0x2aec1e48cc1088d 0x84404d41bf9b82 0x2a605484488423 0x10ca0e8c2fb03a1)))))) (q (q (q (q (q (w 0x129c078421d81b6 0x36408682008443 0x36c10082ca8447 0x806114810d021e) (w 0x147c1db81ad1b45 0x12e02584c8835b 0x552036c06d025d 0x2c140e8404b8096)) (q (w 0x2fd4148415586ca 0x8963cd812d17ba 0x89e04b84ad01e1 0x89a114c1430521) (w 0x29d44e3415582aa 0x34742d942278ba6 0x4f429186470c9a 0x484264818900ee))) (q (q (w 0xad4146412182aa 0x1e6c0a68143029e 0x8145c7892c8457 0x34e2102c3eb0592) (w 0x194432b865f169a 0x9c29186470bda 0x134c059843d040a 0x2cc25381528167)) (q (w 0x484115815509a6 0x2ce0aa84d302fe 0xe445ea87f90b85 0x8c0d280610492) (w 0x1dc03a80b31566 0x2ce0aa84d30232 0x134c0598b050231 0x78c35d40b382aa)))) (q (q (q (w 0x37741e08de50da6 0x129c0b080270002 0x2e2c269801d043a 0x1c4458280db0fc2) (w 0x8142268e1e8003 0x11bc0cb830a8233 0xfac46b83d90232 0x4663888b8b01b6)) (q (w 0x18040ea8295073d 0x9c28b8ddd0dc2 0x2aac5c580010232 0x36c388816d160a) (w 0x1bc397400189a6 0x554059800109a6 0x6c440b411980ee 0x1edc234817708a6))) (q (q (w 0x9840d7825b00ae 0x26c02bc07702c2 0x16ea00ec4d3003a 0x1aa435386af18ba) (w 0x22401385210d26 0x134c11084d30696 0x1e6c00e80770113 0x55405980010232)) (q (w 0x605989ed00ee 0x40aa84b302ad 0x134c25980f0803b 0x554000801d037a) (w 0x761f587588003 0x406c8133001a 0x47429080728137 0x37da04dc09b0167))))) (q (q (q (q (w 0xe9401385470196 0x4cc03284ad094a 0x24c00e80510112 0x35c099884300da) (w 0x294080807280db 0x35c0998025000a 0x1dc000809b00da 0x1b60e8804a8003)) (q (w 0x4bc3c5812d018a 0x4044c077180a 0x74458280b28003 0x23c096812f0042) (w 0x1dc069804a8137 0x26c096812f011e 0x2c7404f81c48097 0x1dc04d804b01be))) (q (q (w 0x4b40978021011e 0x12c3c5806c8097 0x23c096812f0042 0x4dc2fc404b80ee) (w 0x12b43d8866b0bba 0x22403280771a2e 0xa440c482250062 0x4bc010879b15da)) (q (w 0x1b60258001025a 0x89c2528bc90369 0x894148818900da 0x224032804900ee) (w 0x4bc010879b15da 0x1b60258001025a 0x1b4044c4d30a11 0x4024852100ee)))) (q (q (q (w 0xbb44ce406d8096 0x7b402d8b010946 0x7c25281ab00c2 0x10c0268c0506fa) (w 0x2c17d819912f2 0x4bc010807700fa 0x4089806d025a 0x148409e84af0096)) (q (w 0x602580010092 0x50c0a782b50511 0x41c0878145029a 0x54a005c001021a) (w 0x12b468d800b1bfa 0x3a40df400b812e 0x4340878077094a 0x37f40c6401f8002))) (q (q (w 0x2c04b8077003e 0x111c09b85cc803f 0x10e086810f1ab6 0x25c0058213003d) (w 0x12b40ae85988017 0x404b810d021e 0x12b404b8186803f 0x74078404b80ee)) (q (w 0x25c02580d70262 0x19ba00ec4ad003e 0x199433585b504b2 0x12e03d823e803f) (w 0x25c1a580b70e01 0x13619c8107019e 0x1dc25683ab0a11 0x132036c01d012e))))))) (q (q (q (q (q (q (w 0x844201404d894a 0x41c06780970696 0x2c00e804d094a 0x2aea005c00100ee) (w 0x3614291811d0446 0x136284801d8a42 0x14840ee407b812e 0x37f45be873f0e5e)) (q (w 0x43c03b8d1b00f6 0x26e0008097021a 0x27e08183eb1231 0x1ee000807b00ed) (w 0x173400a80dd0921 0x30fc04984470282 0x434087805700a2 0x26c03b800b0002))) (q (q (w 0x2d341e4405780f6 0x356c22386210e7e 0x24e086810f0f3a 0x4340878dfb0095) (w 0x91415c404b8002 0x35c04f804b0167 0x41c07f84ff0126 0x12e03b8001021a)) (q (w 0x129c0ee840b0359 0x3fc3ce8d5b0e7e 0x12c04b810d021e 0x41c067807b00ae) (w 0x24e005809b0002 0xfac195840b0895 0x368c35985f90d9a 0x22428f83a5076e)))) (q (q (q (w 0x12c04980d7094e 0x26c067807b00ae 0x2c0008097020e 0x25c0c6404b80ee) (w 0x5406e839080af 0x1dc22381450282 0x41c067810d021e 0x8041d540158002)) (q (w 0x12c006813d0202 0x40a005c0010016 0x76c18e870702d2 0x1d2c01c834b033a) (w 0x25ac2128275081e 0x408380ff07fa 0x2c268807700da 0x9d423988e28073))) (q (q (w 0x3601c800c8097 0xa0c03e823b00cd 0x70c0288a870502 0x134401c804b001a) (w 0x2c000810f00ee 0x81c026400d80da 0x1dc0058001012e 0x43c0ee873e8073)) (q (w 0x2f1c6ff8101021a 0x652025c097021a 0x12c03e8025014a 0xe402b80c7150e) (w 0x43c03b800b001a 0x2e0008097021a 0x4047801d00e5 0x4f4257800b8016))))) (q (q (q (q (w 0x2a2a006c001003a 0x334c55e837b0052 0x940548014804b 0x360058001001a) (w 0x1f0a00ac2830b21 0x52c1e480990366 0x434083810f029a 0x2002012c00100ee)) (q (w 0xb4c0c0896d02f6 0xe8414d8b83000e 0x2c1b484af004a 0x544b6808f020e) (w 0x7401340078002 0x404b800d011e 0x1e3c6288620801b 0x7ac00383c9095e))) (q (q (w 0x1d24086873f0816 0x1c743ce8d5b021e 0x1e000800b001a 0x1cfc2058d530f1d) (w 0x356c0878749021a 0x1c740038dc10f3a 0x1e000800b001a 0x274398810b0239)) (q (w 0xda433c8055007e 0x52c0a78007011e 0x343a4871d0f3a 0x43c083810d0016) (w 0x11ac14740018002 0x15a40be83670906 0x139c13b82d704e6 0x1e19e81c9071a)))) (q (q (q (w 0xa005c60d102d 0x2c24001400d97aa 0x7602f8674802b 0x3102012cb9908bd) (w 0x110410781b902be 0x24b443983cb030a 0x1e400d84530542 0x129c5cc81230412)) (q (w 0x40f8807709ba 0xd2c6a688328037 0x129403b80fb0073 0xfe256866b0002) (w 0x47400f8d1b01a9 0x1dc25284ad007e 0xd2c0f2401f8c8e 0x24b43cd848b06d6))) (q (q (w 0x2d422387410cea 0x19bc0d78a19060a 0xfac22d866d00ee 0x80c150403f8002) (w 0x33407984a70f72 0x12e00083eb007e 0xd2c2da837303c9 0x1d2c4b08a7b0912)) (q (w 0x724117830507f2 0x40d7866f0cca 0x19b400e804d80ee 0x15c374801c80af) (w 0x7c336804b0eba 0x184223812e803b 0xcb458289c3003f 0x1dc256866b02b6)))))) (q (q (q (q (q (w 0x47425681908097 0x7432386650096 0x74303404b894a 0x264c0f0401d8096) (w 0x113c16284ad18e6 0x40f8897900ee 0xe1c04880a28097 0x83c11f800502be)) (q (w 0x7c421a80db02da 0x140b38666800b 0x58c3a0400582ca 0x7c4252897900c2) (w 0xfa02bc00109ba 0x34c201fc0570036 0xcec06b8257088e 0x2acc22f8451041e))) (q (q (w 0x1dc02681af00c2 0x15c00084dd03e2 0x401f8025007e 0x37fc0ac832c807f) (w 0x1dc06d81cd041e 0x425284ad0cca 0x264c0e58130809b 0x25e4256804d08be)) (q (w 0x1400081f100ee 0x400e803f0ce6 0xa440328a8c800b 0x1b6200ec0770266) (w 0x46a019c7cb0066 0x75c00c81c9016a 0xfe03b80010006 0x36646cb821f1a91)))) (q (q (q (w 0x177412c85aa809b 0x15e0c780bf0bae 0x1400ac01500e9 0x17e0008077094a) (w 0x40e4800b000d 0x35b45848462800f 0x17c69d8007004e 0x1dc25284ad000a)) (q (w 0x369c68b85f68017 0x47c09b813b0a96 0x34ec003802708c6 0x12b4002800b0032) (w 0x402380b88017 0x1c05c40478062 0xc432c81d7008e 0x1403b84a50016))) (q (q (w 0x40068076800f 0xce400284a50017 0x2f540194047800e 0x2f542f0403380ee) (w 0x47425280770066 0xce400284ad008e 0x1ff42f94033800e 0x3d402481370bf2)) (q (w 0x24ec0fc803707ba 0x1dc00281f71862 0x1a5407386ba808f 0x12408f83330a96) (w 0x177202fc661004e 0x175c2f285e10ffa 0x12419c804700be 0xcc25684a500ee))))) (q (q (q (q (w 0x2c3403b4033800e 0x11e32e85d10062 0xcc02384a50cb1 0x9a003c005000e) (w 0x1d2c1bf82930bfe 0xc1408e83f90a52 0x403b81af007e 0x400a80768067)) (q (w 0x2c740ff4015800a 0x66c0838aab1a2e 0x1c0028033002a 0x30c4067401580ee) (w 0x12429482171a36 0x45200ac007002a 0x418283f90e96 0x1dc32c81d70062))) (q (q (w 0xcc5a6865e8067 0x8c2f686590ca2 0x140d780150cae 0x3b200ac077000e) (w 0x34ec10b40238002 0x129c37480230067 0xc2200ac007002a 0x2f40138d671612)) (q (w 0x1403b800b0e12 0x2e00a8339000e 0x146188045004d 0x2c00c8709000e) (w 0x41c0b94023802a 0x85a008c01103f2 0x2c00c87090046 0x522005c015000e)))) (q (q (q (w 0x2c25380150e16 0x13454b4023800e 0x1c011811d004e 0x5400584a70e16) (w 0x1dc2d6800c800f 0x242005c00103e2 0x8fc086838702f2 0x10d406d81c5041e)) (q (w 0x400381f100ee 0x28c29d8776801b 0x5041c3802b0652 0x714107823f021a) (w 0x7c403b843501b6 0x381c01340158002 0x57c10a40239a3a 0x35c242820f065e))) (q (q (w 0x12c00580e908be 0x426e81f112f2 0xbcc63980e48057 0x62468e403f83e2) (w 0x43c013847d1c0e 0x83c1e7899314f6 0x117c1d1845106ba 0x340d781df007e)) (q (w 0x13740158165045e 0x1c0dd800500a2 0x8fa006c0770002 0x117c4c98aab0166) (w 0x1dc0f889790016 0xa94698400b8002 0x264c10d8c73021e 0x83c19d80d7098a))))))))) (q (q (q (q (q (q (q (w 0x8a015c1f108a2 0x11f40e281890f36 0x1dc00081bb03e2 0xe1c107402382ca) (w 0x8c087810d1326 0x5422f85af0056 0x14000800d0016 0x6c012400b800e)) (q (w 0x4c2006c001000e 0x51c4c98015867e 0x25e425681c108be 0x6e00081f100ee) (w 0x126c097819f036d 0x8e000807708fa 0x41c0218dfd00b5 0x2c00c801b0046))) (q (q (w 0x160028007001a 0x25407c4007895e 0x2e32c85e10db2 0x191c33580af0ce5) (w 0xce45ea800d8ba6 0x12cc002401b823a 0x191c0b5866a8047 0x4002834d0376)) (q (w 0x8c0568004804b 0x92015c001000e 0x2f54003866d1af2 0xc011802b0672) (w 0x141a681bb00ee 0xe00284a90002 0x16bc17980a70901 0xc0008023000e)))) (q (q (q (w 0x9400d800a804b 0xc08e80770046 0x4002834d0376 0xc25480048007) (w 0x2e58480768007 0x6e335852703d1 0x9600084a90159 0xd340dd801b0c8d)) (q (w 0x8c00380250002 0x9410b401b800a 0xae00380050046 0x2adc6d9800b0035) (w 0x6ec011802b0952 0x2e40008005069a 0x940158ab703ae 0x1dc00384a90036))) (q (q (w 0x4002834d0376 0x2bc016400b8046 0x349a00dc33308c6 0x2c10680070006) (w 0x41a681bb0046 0x12cc0064003800a 0xd340dd80770e8e 0xc0248001000a)) (q (w 0xc4024852903d2 0x141a681bb0006 0xa409840078002 0x1c44798abd06f6) (w 0x1c618874500b6 0x16a005c0050006 0x1c67e800d86d2 0x8e00580050006))))) (q (q (q (q (w 0xc0038cb70019 0x42005c00b000a 0x2c14981170952 0xc00380230672) (w 0x1dc002834d0376 0x106c3f740038002 0x4001829f011a 0x17400d811c800b)) (q (w 0x2e25781a2800f 0xccc09a818b0141 0x2c02e811d00d6 0x23c03b84af094a) (w 0x360018001095a 0x28409280b11b4d 0x129430880b5026a 0x23c03b8005095e))) (q (q (w 0x1c0018001095a 0x23c03b84ad001a 0x16001804f0006 0xf741e2805317c9) (w 0x15c02a80fd0342 0x17408e8d3b00d6 0x12b425784a50016 0xc0b8808f00ee)) (q (w 0x407740078002 0x2c7401081c68017 0x403b812d025e 0x4a2006c003011e) (w 0x46001808f0016 0x9e421287550169 0x54400083eb18ee 0x23c00380110b5e)))) (q (q (q (w 0x1600280830006 0xdac0ec829f06dd 0x49421385b3034e 0x196403b800b016a) (w 0x12cc2568657094e 0x14001808f0002 0x3fc2668650800f 0x1c02e800d0cbe)) (q (w 0x12b425986570c9a 0x23c0b880050bda 0x30c21240078006 0x41f58c770346) (w 0x11641ee8e188017 0x2d432c8425084e 0x1c2c32e865503ce 0x1c00080050016))) (q (q (w 0x1df2005c003011e 0x2c14005834d109a 0x2e0018005011e 0x1c32a8a95002d) (w 0x2c02e865f023a 0xe0028003011e 0x137c16b8497068d 0xc000804109ce)) (q (w 0x1e660802c800b 0xff400080050679 0x6bc03b40058006 0x41fe83048017) (w 0xd2c05b400d8006 0x2aec043812e8023 0x1e2c5e381930a52 0x1e6c2d340178006)))))) (q (q (q (q (q (w 0x6e0408bc70792 0x43c0d48147071d 0xe433540218002 0x3040a140238c8e) (w 0x6a4001801d0522 0x9a45ea401d8002 0xaa46968a96804b 0xa014c0591b2e)) (q (w 0xc5c42f401b8036 0x1d8c1f983e507b2 0x1e2c5e380010192 0x1e6c00e402b8006) (w 0x1e2c5e3802b0042 0x6c0eb84af0006 0xc5e3878b003e 0x6a4114401d80ee))) (q (q (w 0x369c641802c8057 0x1ba400281ae805b 0x8a002c077001a 0x1d24268807703f6) (w 0x234212400d8006 0x8e001800107da 0x1a7a012c0250b85 0xe636586d904b2)) (q (w 0x4c409780c50041 0xe201fc0030f16 0x1962020c0771906 0x940208775005e) (w 0x1403b84d10aa6 0x19408e84ad001a 0xc3a48023007e 0x1841af4023894a)))) (q (q (q (w 0xf4200fc78b003e 0x96001800107da 0x9c6cb8825152d 0x1dc253834b003e) (w 0x134401287090046 0xbe0018749000a 0xbc04580290255 0x1d240028023004a)) (q (w 0x8e001807709a2 0x7c00e82450021 0x12b400184a51712 0x1c05c401d80ee) (w 0x8c03b801b03ae 0x2e2003c003003e 0x4ac003834b005a 0x7403b8003003e))) (q (q (w 0x1e2528023095a 0x49c00880170035 0x91405a801f023a 0xff45c48425094e) (w 0x403b80230006 0x9c01287088023 0x460088023024e 0x2e00880070015)) (q (w 0x4400581e70065 0x1e0118001000e 0xa4414481070569 0x6a40a1814d029e) (w 0x1c005c71d0ee6 0xc3c580010046 0x7bc08281f2800f 0x14a425384ad003e))))) (q (q (q (q (w 0x134400380310092 0x2ea008c0031862 0x1dc03e81830526 0x16e427985be802f) (w 0x17ca00dc5c303a6 0x4e42fe85f904b2 0x6e00d801d8092 0x3400184d10092)) (q (w 0x30c401b80770022 0xc1b88007000a 0xc4093813e800b 0xaa006c005000e) (w 0x45e380210f36 0x4600c80030f16 0x1f340628aab0039 0x10a4122836b002e))) (q (q (w 0xc03b83fd1712 0x6401f80650092 0x12400d803c803b 0x9a412580388037) (w 0x6c55580c5002e 0x12400c803f003a 0x34001801f0062 0x1dc00380110696)) (q (w 0xc40248529042e 0x1294006c007000a 0xff4557820a802f 0x7d41b5842912ba) (w 0x5c04585af03de 0x440068085094e 0x1e2c0008077000a 0x1600380190006)))) (q (q (q (w 0x1e2c00287490015 0x3a2002c0030002 0x1dbc087810d002a 0x140f880c70986) (w 0x442002c0030002 0x1e03b8da700d2 0x36bc0e7854b0c55 0x38403f803b1582)) (q (w 0x2e00180050432 0x13c2568373000d 0x35b46d3808f023a 0x400580ab00ba) (w 0x4d2003c0050006 0x1740278007095e 0x1400180010156 0x1e002804f094a))) (q (q (w 0x2b046d780e308fd 0x1400080030432 0x1c2400380268017 0x5d404780010156) (w 0x600280030016 0x24000400385be 0x1e16e8000800b 0x2004c00f0001)) (q (w 0x3dc000400b8026 0x34031867a801b 0x822007c0350002 0xb2c325867b00de) (w 0x44006800e8023 0x40038003001a 0x36004800b000a 0x147c29382090c95))))))) (q (q (w 0x3e0008003000e 0x20f40b7805d0cc5 0x12040ad81fd0d1a 0x1a4432584890212) (w 0x9542a5820901d6 0x1a0400785a7012e 0xc000867f001a 0x140058009000e)) (q (w 0x34340800f004e 0x34401340038002 0x34340800f0006 0x129412a40038002) (w 0x1a02002c0010006 0x4001800f094e 0x5004e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h112 h114 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2576914 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1265,(R Z2297 u173 173),Z3959⟩,⟨(R Z378 u136 136),(R u93 Z1479 93),(R u119 Z2730 119),Z4092⟩,⟨(R (R Z639 u15 15) u29 29),Z1782,Z2994,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z1009 82),Z2053,(R u63 Z3246 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1331 82),(R u112 Z2472 112),Z4008⟩,⟨(R u65 Z447 65),(R u93 Z1532 93),(R Z2804 u114 114),Z4113⟩,⟨(R Z720 u80 80),(R u98 Z1840 98),(R u63 Z3030 63),(R Z720 u80 80)⟩,⟨(R u82 Z1109 82),(R Z2111 u109 109),Z3632,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u179 179),Z4031⟩,⟨(R u79 Z539 79),(R Z1629 u160 160),(R (R Z2882 u55 55) u184 184),Z4145⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,(R Z2191 u171 171),Z3913,Z1161⟩⟩,⟨⟨(R Z296 u66 66),Z1429,Z2678,Z4065⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R Z2938 u185 185),Z4167⟩,⟨Z952,(R u119 Z1994 119),Z3221,Z952⟩,⟨Z1213,Z2243,Z3936,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u93 Z1274 93),Z2329,Z3983⟩,⟨Z398,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2753,Z4096⟩,⟨(R u93 Z650 93),Z1794,Z3003,(R u93 Z650 93)⟩,⟨Z1023,(R u112 Z2057 112),(R u63 Z3268 63),Z1023⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z4014⟩,⟨Z455,(R u93 Z1536 93),(R u127 (R u119 Z2840 119) 127),Z4120⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1854,(R u63 Z3037 63),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1119 82),Z2117,Z3866,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1400,(R u119 Z2621 119),Z4036⟩,⟨(R u79 Z545 79),Z1643,(R u119 Z2889 119),Z4155⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u63 Z3126 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u119 Z1168 119),Z2198,Z3917,(R u119 Z1168 119)⟩⟩,⟨⟨Z310,Z1436,Z2691,(R Z4069 u109 109)⟩,⟨Z594,(R u98 Z1735 98),Z2958,Z594⟩,⟨Z963,(R Z2006 u111 111),(R (R Z3225 u125 125) u128 128),Z963⟩,⟨Z1223,(R u112 Z2254 112),Z3942,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R u112 Z2368 112),Z3992⟩,⟨(R Z404 u80 80),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2781,Z4102⟩,⟨Z671,(R u98 Z1826 98),(R Z3015 u114 114),Z671⟩,⟨(R u93 Z1057 93),Z2068,Z3317,(R u93 Z1057 93)⟩⟩,⟨⟨Z172,(R Z1367 u155 155),Z2525,Z4021⟩,⟨Z491,Z1541,(R u127 (R u119 Z2847 119) 127),(R Z4125 u109 109)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1882,(R Z3093 u188 188),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1129,(R u98 Z2151 98),Z3900,Z1129⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R u119 Z2633 119),(R Z4040 u109 109)⟩,⟨(R u79 Z550 79),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2897,Z4159⟩,⟨(R u82 Z906 82),(R (R Z1979 u55 55) u167 167),(R u63 Z3138 63),(R u82 Z906 82)⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3923,Z1182⟩⟩,⟨⟨(R u79 Z335 79),Z1440,(R Z2699 u114 114),Z4076⟩,⟨Z607,Z1746,(R Z2962 u123 123),Z607⟩,⟨Z969,Z2018,(R u63 Z3233 63),Z969⟩,⟨Z1227,Z2258,Z3948,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1323 82),(R Z2380 u109 109),(R Z3997 u109 109)⟩,⟨(R u65 Z437 65),(R u93 Z1527 93),Z2793,Z4109⟩,⟨Z707,(R u98 Z1836 98),(R u63 Z3023 63),Z707⟩,⟨(R u93 Z1069 93),Z2083,Z3475,(R u93 Z1069 93)⟩⟩,⟨⟨Z186,Z1381,(R u34 (R u18 Z2557 18) 34),Z4026⟩,⟨(R Z510 u66 66),(R u63 Z1562 63),(R u119 Z2855 119),(R Z4130 u109 109)⟩,⟨Z791,(R Z1904 u109 109),Z3112,Z791⟩,⟨(R (R Z1155 u55 55) u151 151),(R u98 Z2160 98),Z3906,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z276,Z1425,Z2652,Z4046⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1689 65) 98),Z2912,Z4163⟩,⟨Z917,Z1985,(R Z3199 u190 190),Z917⟩,⟨Z1192,(R (R Z2221 u111 111) u123 123),Z3929,Z1192⟩⟩,⟨⟨(R u79 Z344 79),Z1444,(R (R Z2722 u55 55) u181 181),Z4081⟩,⟨(R Z614 u80 80),Z1777,Z2966,(R Z614 u80 80)⟩,⟨(R u82 Z998 82),(R u112 Z2045 112),(R u63 Z3239 63),(R u82 Z998 82)⟩,⟨Z1232,(R u112 Z2266 112),Z3955,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u93 Z1267 93),(R Z2299 u173 173),Z3960⟩,⟨Z382,(R u93 Z1481 93),Z2733,Z4093⟩,⟨(R u79 Z645 79),Z1789,Z2995,(R u79 Z645 79)⟩,⟨(R u82 Z1010 82),(R u112 Z2054 112),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1332 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4009⟩,⟨(R u65 Z449 65),(R u93 Z1533 93),(R Z2805 u114 114),(R Z4114 u109 109)⟩,⟨(R Z721 u80 80),(R u98 Z1841 98),(R u63 Z3031 63),(R Z721 u80 80)⟩,⟨(R u82 Z1113 82),(R Z2112 u109 109),Z3641,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u179 179),Z4032⟩,⟨Z542,(R Z1630 u160 160),(R (R Z2883 u55 55) u184 184),Z4151⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1162 119),(R Z2193 u171 171),Z3914,(R u119 Z1162 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1430,Z2681,Z4066⟩,⟨Z579,(R u98 Z1730 98),Z2946,Z579⟩,⟨Z960,(R u119 Z1996 119),Z3222,Z960⟩,⟨Z1216,(R u112 Z2250 112),Z3937,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1277,Z2339,Z3984⟩,⟨(R Z400 u80 80),(R (R (R u93 Z1496 93) u95 95) u125 125),Z2755,Z4098⟩,⟨(R u93 Z652 93),Z1795,Z3004,(R u93 Z652 93)⟩,⟨Z1027,Z2060,(R u63 Z3269 63),Z1027⟩⟩,⟨⟨(R u65 Z130 65),(R Z1363 u155 155),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4016⟩,⟨Z460,Z1538,(R u127 (R u119 Z2841 119) 127),Z4121⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1866,Z3071,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1120 82),(R Z2140 u170 170),Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1401,Z2623,Z4037⟩,⟨Z546,(R (R Z1653 u80 80) u95 95),(R u119 Z2891 119),Z4156⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R u63 Z3127 63),(R u82 Z901 82)⟩,⟨(R u119 Z1171 119),Z2200,Z3918,(R u119 Z1171 119)⟩⟩,⟨⟨(R u79 Z328 79),Z1437,Z2693,Z4073⟩,⟨Z595,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z595⟩,⟨Z964,Z2011,(R (R Z3226 u125 125) u128 128),Z964⟩,⟨Z1224,(R u112 Z2255 112),Z3943,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1316 82),(R u112 Z2369 112),Z3994⟩,⟨(R Z405 u80 80),Z1500,Z2782,Z4103⟩,⟨(R Z695 u142 142),(R u98 Z1827 98),(R Z3016 u114 114),(R Z695 u142 142)⟩,⟨(R u93 Z1058 93),Z2070,Z3321,(R u93 Z1058 93)⟩⟩,⟨⟨Z175,Z1369,(R Z2537 u114 114),Z4022⟩,⟨Z498,Z1542,(R u127 (R u119 Z2849 119) 127),(R Z4127 u109 109)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1899 u109 109),(R Z3094 u188 188),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u98 Z2154 98),Z3901,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1421,(R u119 Z2639 119),Z4042⟩,⟨(R u79 Z551 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2901,Z4160⟩,⟨(R u82 Z907 82),(R (R Z1982 u55 55) u167 167),Z3177,(R u82 Z907 82)⟩,⟨Z1189,(R Z2218 u111 111),Z3925,Z1189⟩⟩,⟨⟨(R u79 Z340 79),Z1441,Z2700,Z4077⟩,⟨Z611,Z1752,(R Z2963 u125 125),Z611⟩,⟨Z970,Z2021,(R u63 Z3235 63),Z970⟩,⟨Z1228,Z2259,Z3949,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1325 82),(R u63 Z2394 63),(R Z3998 u109 109)⟩,⟨(R u65 Z441 65),(R u93 Z1528 93),Z2794,Z4110⟩,⟨Z716,(R u98 Z1837 98),(R u63 Z3024 63),Z716⟩,⟨Z1072,Z2093,Z3488,Z1072⟩⟩,⟨⟨Z187,(R Z1388 u95 95),(R u34 (R u18 Z2560 18) 34),Z4028⟩,⟨(R Z511 u66 66),(R u63 Z1571 63),Z2859,(R Z4131 u109 109)⟩,⟨Z794,Z1905,Z3113,Z794⟩,⟨Z1156,(R u98 Z2161 98),Z3907,Z1156⟩⟩,⟨⟨Z281,Z1426,Z2664,Z4047⟩,⟨(R u79 Z557 79),(R u98 (R u65 Z1692 65) 98),(R Z2933 u185 185),Z4164⟩,⟨Z935,(R u119 Z1987 119),(R Z3200 u190 190),Z935⟩,⟨Z1200,(R (R Z2222 u111 111) u123 123),(R Z3930 u109 109),Z1200⟩⟩,⟨⟨(R u79 Z346 79),Z1445,(R (R Z2724 u55 55) u181 181),Z4082⟩,⟨(R Z616 u80 80),Z1779,Z2977,(R Z616 u80 80)⟩,⟨(R u82 Z1000 82),(R u112 Z2046 112),(R u63 Z3240 63),(R u82 Z1000 82)⟩,⟨Z1233,(R u112 Z2267 112),Z3956,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u93 Z1268 93),(R Z2300 u173 173),Z3981⟩,⟨Z385,(R u93 Z1490 93),(R u119 Z2739 119),Z4094⟩,⟨(R u79 Z646 79),Z1790,Z2997,(R u79 Z646 79)⟩,⟨(R u82 Z1011 82),(R u112 Z2055 112),(R u63 Z3265 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1334 82),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z4010⟩,⟨(R u65 Z450 65),(R u93 Z1534 93),(R u127 (R u119 Z2834 119) 127),Z4118⟩,⟨(R Z723 u80 80),Z1850,(R u63 Z3035 63),(R Z723 u80 80)⟩,⟨(R u82 Z1114 82),(R Z2115 u109 109),Z3800,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R (R Z2619 u55 55) u179 179),Z4033⟩,⟨(R u79 Z543 79),(R Z1631 u160 160),(R (R Z2884 u55 55) u184 184),Z4153⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u119 Z1165 119),(R Z2195 u171 171),Z3915,(R u119 Z1165 119)⟩⟩,⟨⟨Z300,Z1432,Z2682,Z4067⟩,⟨(R Z588 u140 140),(R u98 Z1731 98),Z2947,(R Z588 u140 140)⟩,⟨Z961,(R u119 Z2000 119),Z3223,Z961⟩,⟨Z1217,Z2252,Z3938,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u93 Z1280 93),Z2348,Z3987⟩,⟨(R Z401 u80 80),(R (R (R u93 Z1497 93) u95 95) u125 125),Z2767,Z4100⟩,⟨(R u93 (R u79 Z656 79) 93),Z1796,Z3007,(R u93 (R u79 Z656 79) 93)⟩,⟨Z1039,Z2064,(R u63 Z3271 63),Z1039⟩⟩,⟨⟨Z146,(R Z1364 u155 155),Z2488,Z4017⟩,⟨Z472,Z1539,(R u127 (R u119 Z2843 119) 127),Z4122⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1867,Z3086,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),(R u98 Z2145 98),Z3896,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R u119 Z2626 119),Z4038⟩,⟨Z547,(R (R Z1654 u95 95) u128 128),(R u119 Z2892 119),Z4157⟩,⟨(R u82 Z902 82),Z1958,(R u63 Z3135 63),(R u82 Z902 82)⟩,⟨(R u119 Z1174 119),Z2205,Z3921,(R u119 Z1174 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1438,(R Z2696 u114 114),Z4074⟩,⟨Z599,(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),Z599⟩,⟨Z966,Z2014,(R (R Z3227 u125 125) u128 128),Z966⟩,⟨Z1225,(R u112 Z2256 112),Z3944,Z1225⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1319 82),(R u112 Z2370 112),Z3995⟩,⟨(R u1 Z423 1),Z1516,Z2787,(R Z4104 u109 109)⟩,⟨Z703,(R u98 Z1828 98),(R Z3017 u114 114),Z703⟩,⟨(R u93 Z1063 93),Z2076,Z3328,(R u93 Z1063 93)⟩⟩,⟨⟨Z176,Z1370,(R Z2538 u114 114),Z4023⟩,⟨(R Z507 u66 66),Z1552,(R u127 (R u119 Z2850 119) 127),(R Z4128 u109 109)⟩,⟨Z788,(R Z1900 u109 109),(R Z3096 u188 188),Z788⟩,⟨(R (R Z1153 u55 55) u151 151),(R u98 Z2157 98),Z3903,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z249,Z1423,(R Z2644 u123 123),Z4044⟩,⟨Z554,(R u34 (R u1 Z1666 1) 34),Z2904,Z4161⟩,⟨(R u82 Z910 82),(R (R Z1983 u55 55) u167 167),Z3191,(R u82 Z910 82)⟩,⟨Z1190,(R (R Z2219 u111 111) u123 123),Z3927,Z1190⟩⟩,⟨⟨(R u79 Z341 79),Z1442,Z2710,Z4078⟩,⟨(R Z612 u80 80),Z1763,(R (R Z2964 u123 123) u125 125),(R Z612 u80 80)⟩,⟨(R u18 Z985 18),(R u112 Z2039 112),(R u63 Z3236 63),(R u18 Z985 18)⟩,⟨Z1229,(R u112 Z2261 112),Z3950,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1328 82),(R u63 Z2396 63),Z4006⟩,⟨(R u65 Z443 65),(R u93 Z1529 93),Z2799,Z4111⟩,⟨(R Z718 u80 80),(R u98 Z1838 98),(R u63 Z3025 63),(R Z718 u80 80)⟩,⟨(R u82 Z1103 82),Z2094,Z3496,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1389 u95 95) u123 123),Z2594,Z4029⟩,⟨Z512,Z1606,(R (R Z2880 u55 55) u184 184),(R Z4132 u109 109)⟩,⟨(R (R Z802 u15 15) u48 48),(R u98 Z1932 98),Z3117,(R (R Z802 u15 15) u48 48)⟩,⟨Z1158,(R u98 Z2163 98),(R Z3908 u109 109),Z1158⟩⟩,⟨⟨Z287,Z1427,Z2665,Z4048⟩,⟨Z558,(R u98 (R u65 Z1694 65) 98),(R Z2934 u185 185),Z4165⟩,⟨Z948,(R u119 Z1990 119),(R Z3201 u190 190),Z948⟩,⟨Z1202,Z2223,Z3934,Z1202⟩⟩,⟨⟨Z349,Z1446,(R (R Z2726 u55 55) u181 181),(R Z4083 u109 109)⟩,⟨(R Z617 u80 80),Z1780,Z2978,(R Z617 u80 80)⟩,⟨(R u82 Z1007 82),(R u112 Z2051 112),(R u63 Z3242 63),(R u82 Z1007 82)⟩,⟨Z1235,(R u112 Z2268 112),Z3957,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u93 Z1273 93),(R Z2302 u173 173),Z3982⟩,⟨Z386,(R (R u93 Z1494 93) u95 95),(R Z2751 u125 125),Z4095⟩,⟨(R u93 (R u79 Z647 79) 93),Z1792,Z2998,(R u93 (R u79 Z647 79) 93)⟩,⟨(R u82 Z1012 82),Z2056,(R u63 Z3266 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1337,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z4012⟩,⟨(R u65 Z452 65),(R u93 Z1535 93),(R u127 (R u119 Z2837 119) 127),Z4119⟩,⟨(R u79 Z761 79),Z1852,(R u63 Z3036 63),(R u79 Z761 79)⟩,⟨(R u82 Z1115 82),(R Z2116 u109 109),Z3854,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1397,(R (R Z2620 u55 55) u179 179),Z4035⟩,⟨(R u79 Z544 79),(R Z1632 u160 160),(R u119 Z2888 119),Z4154⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R u63 Z3125 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1167,(R Z2196 u171 171),Z3916,Z1167⟩⟩,⟨⟨Z307,Z1433,Z2690,Z4068⟩,⟨(R Z590 u140 140),(R u98 Z1732 98),Z2948,(R Z590 u140 140)⟩,⟨Z962,(R u119 Z2003 119),(R (R Z3224 u125 125) u128 128),Z962⟩,⟨Z1222,Z2253,Z3939,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1285,(R u112 Z2367 112),Z3988⟩,⟨(R Z403 u80 80),(R (R u93 Z1498 93) u125 125),Z2768,Z4101⟩,⟨(R u93 (R u79 Z658 79) 93),Z1799,(R Z3013 u114 114),(R u93 (R u79 Z658 79) 93)⟩,⟨(R u93 Z1051 93),Z2065,(R u63 Z3273 63),(R u93 Z1051 93)⟩⟩,⟨⟨Z159,(R Z1366 u155 155),Z2499,Z4019⟩,⟨Z486,Z1540,(R u127 (R u119 Z2846 119) 127),Z4123⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1881,(R Z3092 u188 188),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1126,(R u98 Z2148 98),Z3899,Z1126⟩⟩,⟨⟨(R u65 Z237 65),Z1412,(R u119 Z2632 119),Z4039⟩,⟨Z548,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u119 Z2895 119),Z4158⟩,⟨(R u82 Z903 82),Z1959,(R u63 Z3136 63),(R u82 Z903 82)⟩,⟨(R Z1176 u95 95),Z2211,Z3922,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),Z1439,(R Z2697 u114 114),Z4075⟩,⟨Z601,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2961 u123 123) u125 125),Z601⟩,⟨Z967,Z2017,(R u63 Z3232 63),Z967⟩,⟨Z1226,Z2257,Z3946,Z1226⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),(R u112 Z2371 112),Z3996⟩,⟨(R u65 Z434 65),Z1520,Z2788,Z4108⟩,⟨Z704,(R u98 Z1829 98),(R u63 Z3019 63),Z704⟩,⟨(R u93 Z1064 93),Z2077,Z3445,(R u93 Z1064 93)⟩⟩,⟨⟨Z184,Z1375,(R Z2539 u114 114),(R Z4024 u109 109)⟩,⟨(R Z509 u66 66),(R u63 Z1560 63),(R u127 (R u119 Z2852 119) 127),(R Z4129 u109 109)⟩,⟨Z789,(R Z1903 u109 109),Z3111,Z789⟩,⟨(R (R Z1154 u55 55) u151 151),(R u98 Z2158 98),Z3905,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z261,Z1424,Z2647,Z4045⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),Z4162⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1984 u55 55) u167 167),(R Z3198 u190 190),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1191,(R Z2220 u123 123),Z3928,Z1191⟩⟩,⟨⟨(R u79 Z343 79),Z1443,(R (R Z2721 u55 55) u181 181),Z4080⟩,⟨(R Z613 u80 80),Z1765,Z2965,(R Z613 u80 80)⟩,⟨(R u82 Z997 82),(R u112 Z2042 112),(R u63 Z3237 63),(R u82 Z997 82)⟩,⟨Z1231,(R u112 Z2262 112),(R Z3951 u109 109),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1329 82),(R u63 Z2399 63),Z4007⟩,⟨(R u65 Z446 65),(R u93 Z1530 93),(R Z2802 u114 114),Z4112⟩,⟨(R Z719 u80 80),(R u98 Z1839 98),(R u63 Z3029 63),(R Z719 u80 80)⟩,⟨(R u82 Z1107 82),Z2106,Z3613,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1390 u95 95) u123 123),Z2604,Z4030⟩,⟨Z522,(R Z1628 u160 160),(R (R Z2881 u55 55) u184 184),Z4143⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u119 Z1159 119),Z2170,Z3912,(R u119 Z1159 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1428,Z2671,Z4049⟩,⟨Z562,(R u98 (R u65 Z1695 65) 98),(R Z2935 u185 185),Z4166⟩,⟨Z951,Z1991,Z3220,Z951⟩,⟨Z1210,Z2233,Z3935,Z1210⟩⟩,⟨⟨Z353,(R u93 Z1478 93),(R u119 Z2727 119),(R Z4084 u109 109)⟩,⟨Z618,Z1781,Z2992,Z618⟩,⟨(R u82 Z1008 82),(R u112 Z2052 112),(R u63 Z3243 63),(R u82 Z1008 82)⟩,⟨(R u93 Z1262 93),Z2273,Z3958,(R u93 Z1262 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
