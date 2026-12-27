import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2088310 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436529718) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 6241787981) (lf 1693419988130267192)) (node (node (lf 918828891648401546) (lf 15436873824) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 16443449557) (lf 3309867)) (node (lf 47832446984211) (lf 35737953542169) (lf 121510733455517) (lf 3285391)) (node (lf 85837127537679366701088780) (lf 1441187618913452080) (lf 15638012073) (lf 10940022812))) (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 663623) (lf 139104664527037)) (node (node (lf 44533509398541) (lf 16242229362) (lf 44533509398541) (lf 44533509398541)) (lf 35737416605713) (lf 66526426882073) (lf 3359035)) (node (lf 1253401) (lf 136901614182553) (lf 1843359) (lf 3219847)) (node (lf 1302559) (lf 1728707) (lf 15906726061) (lf 10603487262))) (node (node (node (lf 9740205152083657170950) (lf 14631329882) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875298439) (lf 14027432081) (lf 3449251)) (node (lf 1812127763) (lf 837769598262853778) (lf 1794139) (lf 3342661)) (node (lf 17044376608779) (lf 103366643826842) (lf 1013430876934635680) (lf 13087408144)) (node (lf 35736342749213) (lf 5839052807) (lf 1666395641519816786) (lf 138549069316126))) (node (node (node (lf 10403029131) (lf 1876054) (lf 10403029131) (lf 10403029131)) (lf 12550774955) (lf 133605361361107) (lf 3490077)) (node (lf 1220629) (lf 101717107957927) (lf 53332555817037) (lf 3244381)) (node (lf 120407060603019) (lf 68723570745373) (lf 128108608413863) (lf 102264782405656)) (node (lf 53330676293657) (lf 15638077641) (lf 68727329415221) (lf 1884323)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 6241755149) (lf 136905641238713)) (node (node (lf 17043571204103) (lf 138553498501216) (lf 17043571204103) (lf 17043571204103)) (lf 12684992683) (lf 16443416725) (lf 3309875)) (node (lf 47832446984199) (lf 66524816023577) (lf 139103322218709) (lf 3506547)) (node (lf 121506840682651) (lf 106115490054304) (lf 130307900334251) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 12885606464) (lf 4765048839) (lf 4765048839)) (lf 125355869667490) (lf 5033746447) (lf 139104597409980)) (node (node (lf 114908697059465) (lf 16644915320) (lf 114908697059465) (lf 114908697059465)) (lf 63225878454323) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 1116998273120665752) (lf 1585320401323098192) (lf 3441021)) (node (lf 1288047087694561294) (lf 1646787) (lf 16980484269) (lf 105563719991326))) (node (node (node (lf 110512261177481) (lf 1884227) (lf 110512261177481) (lf 110512261177481)) (lf 3825541159) (lf 1008921229187940496) (lf 3211529)) (node (lf 5570256915) (lf 7852171315) (lf 1558296054712582170) (lf 3359063)) (node (lf 32437539397643) (lf 35738222026805) (lf 8634112179769926238370) (lf 9664503824)) (node (lf 53328528793625) (lf 126457193447558) (lf 134706483716307) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 16643981398) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 1089990970752647314) (lf 3440927)) (node (lf 86321931657363) (lf 101167352135846) (lf 68725718605901) (lf 3440993)) (node (lf 120409073868947) (lf 103916399599773) (lf 1044962122311188646) (lf 10201251864)) (node (lf 106113677910173) (lf 15638012041) (lf 139104933028083) (lf 16643981347)))) (node (node (node (node (lf 1597579) (lf 12482953274) (lf 1597579) (lf 1597579)) (lf 811043) (lf 15906480331) (lf 136905573990584)) (node (node (lf 2080497671) (lf 1917157) (lf 2080497671) (lf 2080497671)) (lf 15906349229) (lf 1540279456911474710) (lf 3424567)) (node (lf 100615985504407) (lf 106115288719513) (lf 139103322218653) (lf 3252619)) (node (lf 121508719730837) (lf 12953518240) (lf 129758144512170) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 15436611648) (lf 11208351879) (lf 11208351879)) (lf 11342766215) (lf 1712209) (lf 3162371)) (node (lf 936836693155233932) (lf 63225878437907) (lf 136904298930377) (lf 3440961)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 83572547584016)) (node (lf 10805829783) (lf 1745097) (lf 15906709713) (lf 119857371365406))) (node (node (node (lf 1006739467) (lf 16241942642) (lf 1006739467) (lf 1006739467)) (lf 12416524455) (lf 63228026200147) (lf 3277077)) (node (lf 12013707411) (lf 4094074901) (lf 14832853147) (lf 3539287)) (node (lf 50029859659787) (lf 33539064504349) (lf 860261) (lf 133050571571216)) (node (lf 18143888220177) (lf 7047094345) (lf 134156727894226) (lf 1597603))) (node (node (node (lf 7453250302387237781643) (lf 15369715802) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167022219) (lf 7852433491) (lf 3195173)) (node (lf 1237015) (lf 1515577) (lf 53332555702301) (lf 3162467)) (node (lf 8043618172539944263818) (lf 139101174472877) (lf 1621353596925313064) (lf 15369175064)) (node (lf 123708011454623) (lf 6107521035) (lf 9298276040563618513108) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 15369453626) (lf 1105927) (lf 1105927)) (lf 1859747) (lf 15906611405) (lf 1711436585663037500)) (node (node (lf 10671497359) (lf 16644874360) (lf 10671497359) (lf 10671497359)) (lf 1392806) (lf 53332287348821) (lf 3211577)) (node (lf 711652314142883974) (lf 136901614297241) (lf 8265136760400524181660) (lf 3449251)) (node (lf 8117414157133615939732) (lf 680003) (lf 68726792233005) (lf 15704752156))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 6510223377) (lf 3293443)) (node (lf 1543675923) (lf 102816619585683) (lf 1117015867454554312) (lf 3178821)) (node (lf 7969822190145161576584) (lf 103916399648923) (lf 15101272273) (lf 10939924496)) (node (lf 720663361889681550) (lf 1876181) (lf 1900752) (lf 15436333086))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 63228026183699) (lf 3490073)) (node (lf 12013756563) (lf 1396146674501828646) (lf 14698504347) (lf 3440987)) (node (lf 102815008792731) (lf 68723570860061) (lf 1908965) (lf 86871619387416)) (node (lf 53328528777233) (lf 14027399367) (lf 2007157) (lf 14631067738))) (node (node (node (lf 95118293049483) (lf 136354072559706) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 14564368595) (lf 3326245)) (node (lf 47830836387863) (lf 35737953558553) (lf 123709890978005) (lf 3309929)) (node (lf 51129237069837) (lf 1135012671898730668) (lf 136904835915977) (lf 136349643374616)) (node (lf 106113677893777) (lf 981896882577490058) (lf 1135043461982748884) (lf 119858981978166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704965174) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454617) (lf 7315529805) (lf 1693419988130136120)) (node (node (lf 918828892453707914) (lf 15705309280) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 14564368533) (lf 3326251)) (node (lf 30238650327047) (lf 66524816023605) (lf 139103053766861) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 136904835670185) (lf 100066027552796))) (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 5436399631) (lf 139104664395965)) (node (node (lf 44533509398537) (lf 16644882552) (lf 44533509398537) (lf 44533509398537)) (lf 35737416572945) (lf 66526963769429) (lf 3391803)) (node (lf 31338296188951) (lf 864792845495894168) (lf 1794207) (lf 3375485)) (node (lf 17044242358287) (lf 1859779) (lf 139104127639757) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (lf 8486322021408760414342) (lf 15101206729) (lf 3514795)) (node (lf 3422740499) (lf 1089973376620322978) (lf 51133398278171) (lf 3359055)) (node (lf 32437673631771) (lf 103366643761306) (lf 1859683) (lf 9664380944)) (node (lf 53328528793629) (lf 127007083520135) (lf 1666395641519816754) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 1884246) (lf 11476770955) (lf 11476770955)) (lf 11611234443) (lf 120410819158163) (lf 3522845)) (node (lf 46731190542357) (lf 101717107957911) (lf 68725987057755) (lf 3318163)) (node (lf 120409073885339) (lf 106115557187757) (lf 127008828350631) (lf 105563317338136)) (node (lf 53330676293649) (lf 14027399305) (lf 112434528969722038816768052) (lf 1916963)))) (node (node (node (node (lf 1597575) (lf 105565599039546) (lf 1597575) (lf 1597575)) (lf 319523) (lf 7315496973) (lf 136905641107641)) (node (node (lf 1140973575) (lf 1884261) (lf 1140973575) (lf 1140973575)) (lf 11611234445) (lf 9003002018649834406036) (lf 3326259)) (node (lf 87421443301523) (lf 66524279021593) (lf 123709890928797) (lf 3539315)) (node (lf 121506572230805) (lf 12953551032) (lf 130307900137643) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 119859653066816) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 614415) (lf 139104597278908)) (node (node (lf 114909770817679) (lf 16913350780) (lf 114909770817679) (lf 114909770817679)) (lf 32439284424723) (lf 136904298930389) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 1585320401323098144) (lf 3506557)) (node (lf 1288046537603203086) (lf 1679555) (lf 15906480301) (lf 10603749406))) (node (node (node (lf 110512261243017) (lf 1884355) (lf 110512261243017) (lf 110512261243017)) (lf 3825606697) (lf 1728595) (lf 3260681)) (node (lf 5570453523) (lf 4094107701) (lf 1558295504352788506) (lf 3408215)) (node (lf 50031738724379) (lf 35738222026797) (lf 8929260084949279064226) (lf 15369109520)) (node (lf 35736342749201) (lf 1646665) (lf 134706483716275) (lf 12886237248))) (node (node (node (lf 11476885643) (lf 16912449622) (lf 11476885643) (lf 11476885643)) (lf 12550758539) (lf 1744981) (lf 3490079)) (node (lf 117108525703317) (lf 101167352135830) (lf 68725718605853) (lf 3490145)) (node (lf 120409073868939) (lf 139100906021037) (lf 127558852591782) (lf 119856968712216)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 136905641320661) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 14832771277) (lf 136904768684216)) (node (node (lf 9731956875) (lf 16241279077) (lf 9731956875) (lf 9731956875)) (lf 15906218125) (lf 1540279456911376406) (lf 3506487)) (node (lf 100615582834823) (lf 136902151184567) (lf 139103053717661) (lf 3375481)) (node (lf 121508719730829) (lf 1597507) (lf 129758144315562) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 15705047104) (lf 13355835527) (lf 13355835527)) (lf 15503532199) (lf 5436448785) (lf 3187075)) (node (lf 936836693155233928) (lf 92484965266054652776169490) (lf 123709622395033) (lf 3506497)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 15101305049) (lf 85771570872336)) (node (lf 10805829775) (lf 1876169) (lf 15839592656) (lf 123155906297886))) (node (node (node (lf 2885787659) (lf 16643981379) (lf 2885787659) (lf 2885787659)) (lf 11342766217) (lf 63228026216531) (lf 3326229)) (node (lf 10403111059) (lf 7852171285) (lf 121510733439131) (lf 3293529)) (node (lf 50031738740763) (lf 68723570860085) (lf 893029) (lf 136349106503696)) (node (lf 35736342732825) (lf 5436416009) (lf 134156727894194) (lf 704547))) (node (node (node (lf 15944059559947) (lf 15436824666) (lf 15944059559947) (lf 15944059559947)) (lf 8633913990596238000266) (lf 6241853525) (lf 3227941)) (node (lf 17044108140563) (lf 35737953558581) (lf 68725987057693) (lf 3260771)) (node (lf 8043618171440365453450) (lf 139101174472861) (lf 16712016103) (lf 15436283928)) (node (lf 88521223381137) (lf 129207314784459) (lf 1135043461982863588) (lf 12214362166)))) (node (node (node (node (lf 1006706695) (lf 15436562490) (lf 1006706695) (lf 1006706695)) (lf 368681) (lf 14832738445) (lf 1711436585662906428)) (node (node (lf 10671480971) (lf 16912449637) (lf 10671480971) (lf 10671480971)) (lf 1392782) (lf 53332287348809) (lf 3277113)) (node (lf 819742003801809042) (lf 106115288604825) (lf 9298167940976811344028) (lf 3506553)) (node (lf 8117414157133615939724) (lf 811075) (lf 1639370194458083372) (lf 133051376877596))) (node (node (node (lf 7305658333200028598407) (lf 704579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12282290311) (lf 53331750395921) (lf 3326211)) (node (lf 1812111379) (lf 133603213631667) (lf 1008925627771322520) (lf 3227973)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 15101206689) (lf 100065222246416)) (node (lf 1318945) (lf 1026937276964864194) (lf 15839592656) (lf 15704768542))) (node (node (node (lf 2885902347) (lf 14630469718) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 102157552558725185994768402) (lf 3522841)) (node (lf 14161240211) (lf 1396146674501828630) (lf 990912328639266970) (lf 3490139)) (node (lf 102814874558611) (lf 68723839311925) (lf 1941733) (lf 10200834072)) (node (lf 53330676293661) (lf 14564270279) (lf 68727597867123) (lf 15033172003))) (node (node (node (lf 95118293082253) (lf 138553095848026) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 14832804051) (lf 3162407)) (node (lf 47832447000599) (lf 66524816023607) (lf 123709890977997) (lf 3244397)) (node (lf 51131384569883) (lf 1135011022429847708) (lf 136904835915945) (lf 138548666662936)) (node (lf 123705863938193) (lf 1053954476615417994) (lf 2039929) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 5436448781) (lf 1693419987324829752)) (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 16443482325) (lf 3162419)) (node (lf 47830836371463) (lf 35737953443865) (lf 121510733389981) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 9150634525732254580904) (lf 102265050841116))) (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (lf 1876137) (lf 663567) (lf 139104127525053)) (node (node (lf 82209907356971112272592904) (lf 16913318012) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1466419) (lf 66526963769417) (lf 3440955)) (node (lf 48932092846103) (lf 1116998273120780456) (lf 15034171550) (lf 3391869)) (node (lf 1288047087694594070) (lf 630857) (lf 139104127639725) (lf 100066161770526))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 14027399313) (lf 3547567)) (node (lf 5570224147) (lf 1089971177395601554) (lf 1558296054712647754) (lf 3162451)) (node (lf 50029859676187) (lf 102816283967642) (lf 1594329250314862626) (lf 119856431841296)) (node (lf 18144022437905) (lf 126457260597442) (lf 1666395641519685682) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 1917014) (lf 10403045515) (lf 10403045515)) (lf 15772000427) (lf 133605361344659) (lf 3359007)) (node (lf 10182981059645284720658) (lf 101717107859607) (lf 53332555816989) (lf 3375457)) (node (lf 102815008776339) (lf 106115557187741) (lf 127558852821190) (lf 10201096216)) (node (lf 88521357631641) (lf 15638143177) (lf 112434676543674628493180980) (lf 1917091)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 352291) (lf 14027432139) (lf 136905574121688)) (node (node (lf 2080514063) (lf 1884389) (lf 2080514063) (lf 2080514063)) (lf 15906218155) (lf 47834326425623) (lf 3359031)) (node (lf 100615582834835) (lf 94300641436780481642561560) (lf 139103322218701) (lf 3309941)) (node (lf 121506572230797) (lf 106115490054304) (lf 129207851638955) (lf 10469687324))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 1324080283297005574) (lf 581647) (lf 139104060407996)) (node (node (lf 720655664502898824) (lf 136355683172466) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225878470707) (lf 123709622493337) (lf 3375425)) (node (lf 119307280490633) (lf 33539064487963) (lf 1585320401323032608) (lf 3539325)) (node (lf 88521357615247) (lf 1745091) (lf 139104127393965) (lf 13087522846))) (node (node (node (lf 900812294115631238) (lf 1916995) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670217) (lf 50033618231379) (lf 3522833)) (node (lf 10134659219) (lf 3825639445) (lf 14832853203) (lf 3424599)) (node (lf 32437673615379) (lf 35738222026781) (lf 8929278099347788546210) (lf 15436218384)) (node (lf 53328528793617) (lf 5436416071) (lf 134706483585203) (lf 1597475))) (node (node (node (lf 13624369291) (lf 123159932829786) (lf 13624369291) (lf 13624369291)) (lf 15772115115) (lf 5973385299) (lf 3522847)) (node (lf 116558434312338) (lf 101167352037526) (lf 68725987057749) (lf 3514795)) (node (lf 8043492070650799079562) (lf 139100906021021) (lf 127008761233574) (lf 123155503644696)) (node (lf 106113677910169) (lf 1663051) (lf 139104664576213) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 1400995) (lf 15906513101) (lf 2072701)) (node (node (lf 87420906365063) (lf 16242221170) (lf 87420906365063) (lf 87420906365063)) (lf 1062952877763674252) (lf 1540278906820018198) (lf 3522871)) (node (lf 100615985488019) (lf 101717107875993) (lf 139103053652125) (lf 3408249)) (node (lf 6936696433977169445004) (lf 581699) (lf 129207784521898) (lf 15369207836))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 6510223433) (lf 3195139)) (node (lf 936836693155217544) (lf 92487031301390908245950482) (lf 136904298930329) (lf 3522881)) (node (lf 7969822190145161576596) (lf 1414162721943142426) (lf 15101305041) (lf 86871082516496)) (node (lf 10671579279) (lf 1745101) (lf 1933544) (lf 10604027934))) (node (node (node (lf 1812062219) (lf 16644595832) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 50033618214931) (lf 3375385)) (node (lf 12013723795) (lf 1499191) (lf 14698569931) (lf 3359067)) (node (lf 87421711769747) (lf 33539064438813) (lf 958565) (lf 138548129792016)) (node (lf 53328528777241) (lf 7047159881) (lf 134156727763122) (lf 1335382))) (node (node (node (lf 42333143965709) (lf 15705260122) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 6241820693) (lf 3260709)) (node (lf 17044108140551) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3309923)) (node (lf 8043618172539877081226) (lf 139100905906333) (lf 15638257865) (lf 15704719384)) (node (lf 106113677893785) (lf 129207314768011) (lf 1117027414004498644) (lf 13087719478)))) (node (node (node (node (lf 2617319431) (lf 15704997946) (lf 2617319431) (lf 2617319431)) (lf 10773348927599370633250) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 10671480967) (lf 16913309820) (lf 10671480967) (lf 10671480967)) (lf 1360014) (lf 66526963769431) (lf 3309881)) (node (lf 819742003801809030) (lf 136902151184553) (lf 9298167940976811278492) (lf 3539321)) (node (lf 8117414155484147122316) (lf 1630403) (lf 16980484331) (lf 136349911810076))) (node (node (node (lf 22541129293831) (lf 1597526) (lf 22541129293831) (lf 22541129293831)) (lf 15503646887) (lf 15101206733) (lf 3350935)) (node (lf 3422724115) (lf 133602945163411) (lf 1117015867454554264) (lf 3260741)) (node (lf 1269787) (lf 102816351084699) (lf 123709890896033) (lf 102264245534736)) (node (lf 18144022470681) (lf 1630279) (lf 1990771) (lf 133051511095326))) (node (node (node (lf 5033517067) (lf 15033172054) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 102158438002440724053245970) (lf 3375389)) (node (lf 14161436819) (lf 1396146674501730326) (lf 1810525) (lf 3539291)) (node (lf 120407060603027) (lf 68723839311917) (lf 2007269) (lf 10939990040)) (node (lf 35736342700049) (lf 15638012103) (lf 66528306159701) (lf 15033720928))) (node (node (node (lf 112710479126669) (lf 15033213024) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 16443416787) (lf 3211559)) (node (lf 30238650327059) (lf 66524279136297) (lf 139103322218715) (lf 3309933)) (node (lf 51131384569869) (lf 1135012671898615964) (lf 16712016073) (lf 86871887822876)) (node (lf 123708011454621) (lf 1679437) (lf 66528305946681) (lf 12214640694))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 7315628109) (lf 136905641238745)) (node (node (lf 1140973579) (lf 136354475212896) (lf 1140973579) (lf 1140973579)) (lf 7315234829) (lf 14832803989) (lf 3277107)) (node (lf 47832447049751) (lf 66524816023593) (lf 139103053766813) (lf 3424627)) (node (lf 85837127663781805736230924) (lf 1441187618644951072) (lf 130307900334283) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (lf 1876141) (lf 614471) (lf 139104597410012)) (node (node (lf 82209907429036952849072140) (lf 16242262130) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225610018867) (lf 66526963769369) (lf 3506491)) (node (lf 48932092911641) (lf 1116994424628641944) (lf 1843297) (lf 3416479)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 16980484301) (lf 102265185058846))) (node (node (node (lf 110511187435657) (lf 1876163) (lf 110511187435657) (lf 110511187435657)) (lf 3288670247) (lf 15101206673) (lf 3383707)) (node (lf 3422773267) (lf 1089973376418857106) (lf 1558296054712647706) (lf 3342675)) (node (lf 32437539397651) (lf 1548349) (lf 133606435250403) (lf 123154966773776)) (node (lf 35736342749209) (lf 109964519030918) (lf 1666395090623021106) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 16241279062) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 981901281160872082) (lf 3408159)) (node (lf 10182981059645553156114) (lf 100617327796375) (lf 68725718605909) (lf 3408225)) (node (lf 102815008776331) (lf 139101174472891) (lf 127558852821158) (lf 13087473688)) (node (lf 88521357631633) (lf 14564270217) (lf 112434676557187076642734132) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (lf 417827) (lf 14832738507) (lf 136905574121656)) (node (node (lf 2080497675) (lf 1917029) (lf 2080497675) (lf 2080497675)) (lf 12684992653) (lf 1540279456911474758) (lf 3408183)) (node (lf 87421443301511) (lf 106115288719529) (lf 123709890863261) (lf 3342709)) (node (lf 121506572181645) (lf 12953551008) (lf 129758144512202) (lf 119857237147676))) (node (node (node (lf 10134610055) (lf 15369502784) (lf 10134610055) (lf 10134610055)) (lf 12282306727) (lf 1504246260973486094) (lf 1139544861982818492)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225610002451) (lf 136903762026649) (lf 3408193)) (node (lf 119309428007049) (lf 1414163272303001642) (lf 1585320401054597152) (lf 3383707)) (node (lf 10805829787) (lf 1679561) (lf 9298226494919463764140) (lf 10603905054))) (node (node (node (lf 900812294652502150) (lf 1917123) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766601) (lf 63227757764691) (lf 3178773)) (node (lf 10403094675) (lf 7852204085) (lf 14832853195) (lf 3490135)) (node (lf 32437673615371) (lf 68723839311931) (lf 827491) (lf 15704653840)) (node (lf 53330676293663) (lf 5973352521) (lf 133605898215603) (lf 1335363))) (node (node (node (lf 13624500363) (lf 14630559834) (lf 13624500363) (lf 13624500363)) (lf 15771984011) (lf 6241820755) (lf 3178789)) (node (lf 116558702747794) (lf 100617260679318) (lf 68725987057741) (lf 3539297)) (node (lf 8043618172539944263826) (lf 106115557073053) (lf 1908841) (lf 10201374744)) (node (lf 106113677910161) (lf 6107537483) (lf 139104933028053) (lf 102266795671606)))) (node (node (node (node (lf 873787397950750854) (lf 12483076154) (lf 873787397950750854) (lf 873787397950750854)) (lf 1466531) (lf 14027432077) (lf 1711436585663037532)) (node (node (lf 9731956871) (lf 16643981413) (lf 9731956871) (lf 9731956871)) (lf 11476983951) (lf 1777753) (lf 3178809)) (node (lf 100615985488007) (lf 136901614297257) (lf 9298167940976811344076) (lf 3424633)) (node (lf 8117288054694580748428) (lf 614467) (lf 1941613) (lf 15436316700))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 5436416017) (lf 3285391)) (node (lf 1204243) (lf 92487031319405306755432466) (lf 136903761928345) (lf 3547567)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 15101304993) (lf 9663963152)) (node (lf 10671546511) (lf 1876173) (lf 1933520) (lf 15369224222))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 63227757748243) (lf 3424537)) (node (lf 14161207443) (lf 11437233557518980268054) (lf 14698569883) (lf 3391835)) (node (lf 87421711769739) (lf 68723570860077) (lf 1876195) (lf 85772107743256)) (node (lf 35736342732817) (lf 7047028745) (lf 133605831098546) (lf 14630469667))) (node (node (node (lf 86321394720907) (lf 133055537627226) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 7852433429) (lf 3309861)) (node (lf 30238650343447) (lf 35737953558569) (lf 105181121531399715324264476) (lf 3342691)) (node (lf 1286173) (lf 864795044787617948) (lf 15638257833) (lf 133051108442136)) (node (lf 123705863938201) (lf 1053962173263995074) (lf 1135041812513980628) (lf 12214517814)))) (node (node (node (node (lf 4764803079) (lf 133053390143546) (lf 4764803079) (lf 4764803079)) (lf 1384611) (lf 663627) (lf 139104664527069)) (node (node (lf 711647915559436422) (lf 1917158) (lf 711647915559436422) (lf 711647915559436422)) (lf 11409866894) (lf 53332287348761) (lf 3326265)) (node (lf 819742003734659206) (lf 136902151184537) (lf 1843419) (lf 3187075)) (node (lf 8117414157133615890572) (lf 1663171) (lf 15906726093) (lf 138548935098396))) (node (node (node (lf 9740205152083120300038) (lf 14630469699) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15503515783) (lf 123709085556881) (lf 3416479)) (node (lf 5570207763) (lf 133603213598867) (lf 1117015867454455960) (lf 3293509)) (node (lf 17044376608787) (lf 103366643826858) (lf 123709622460577) (lf 105562780467216)) (node (lf 18144022470673) (lf 5839069255) (lf 64329148424243) (lf 136350046027806))) (node (node (node (lf 9597722763) (lf 827478) (lf 9597722763) (lf 9597722763)) (lf 1342096881098178570) (lf 102158438020455122562727954) (lf 3391773)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 53332555817045) (lf 3178845)) (node (lf 102814874558603) (lf 68723839311901) (lf 128108608643239) (lf 100065759117336)) (node (lf 53328528744465) (lf 14564335817) (lf 68727329415253) (lf 1884195))) (node (node (node (lf 112711552868493) (lf 15369764960) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 14832836821) (lf 3309863)) (node (lf 47830836371475) (lf 66524279136281) (lf 139103053766869) (lf 3342701)) (node (lf 85835946946058649289785356) (lf 1581121) (lf 16712016041) (lf 10469269532)) (node (lf 106113677861009) (lf 5436448843) (lf 1693419988130267224) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1992458c3df0775 0x22ce35686658e5e 0x54c0d248b5834a 0x1efc41081cf116f) (w 0x191435a48b990f2 0xe1c32186b28d6b 0x4f41a048bb8cd6 0x22fe38c8716917b)) (q (w 0x151c2b248c18d62 0x231638c86e89187 0x180c29788c78e2e 0x232e0e7852e9193) (w 0x6a4466c6650dc9 0x23463978712919f 0x1a82469c72f0dc9 0x94417546a18e5e))) (q (q (w 0x234434648d585de 0x235e17882ea91a3 0x19b246cc6430e35 0x9b414f466d8c8a) (w 0x44c11d82ec91b7 0xe0c1a6878e91bb 0x238613687a691bf 0x238e1cf83a30b1d)) (q (w 0x1d1a472c153034d 0x5a473c1cf0396 0x1a12474c217057e 0xad433786858e3e) (w 0xbec16c48eb843a 0xe061a7838091db 0x164a477c02d009d 0x1684478c29b00d2)))) (q (q (q (w 0xd1c45e48f384ca 0x72407b81a8917b 0xa24146862891eb 0x23e635086ac91ef) (w 0x73c1a78383065e 0x23f62ce85b291f7 0x15cc47fc23d0acd 0x240e2f485d49203)) (q (w 0x241632887010d79 0x241e39287270dcd 0x5a484c36d0681 0x4ea485c83d0faa) (w 0x191c391490d85e2 0x1bae37686ea921f 0x244e29689118d66 0x14b2348c6410d21))) (q (q (w 0x1c9c3574915919a 0x1cbc36a49178e4a 0x1a9a48cc6e50dab 0x1c9c351491b8c86) (w 0x1b6a48fc667123b 0x1f6400b491b9236 0x1b5439147d99082 0x1fb442c80169243)) (q (w 0x209c3e580169247 0x1f7442280168f97 0x203c3e480168fbb 0xe9c48280e48f93) (w 0xe9c31e86c0920b 0x14241dd49258cf2 0xdc41c749278a1a 0x24ae18d82289253))))) (q (q (q (q (w 0x5ba496c23d0531 0x1a320b7c171001a 0x234416e41718e5e 0x236646c8602925f) (w 0x1ab2498c8c10c05 0x190c349493382e2 0x156c2ae8626926b 0x24e638c86cc926f)) (q (w 0x24f6249893b8cd2 0x1c4c364c72f0d91 0x25063488668927f 0x250e335893505bd) (w 0x1f1400b4945855a 0x236436747c58fea 0x1fdc17d886891b3 0x8f417749479052))) (q (q (w 0x252e28183ba9293 0x1fec3fb849d100d 0x253e36486e4929b 0x19aa392c7270e49) (w 0x95411446438c86 0x20b417d88868cd7 0x1c8433849518ff6 0x24aa338c21d0d32)) (q (w 0xd8c1b3889d0fda 0xadc31b86868d33 0x1f5411446378cea 0x1ae41d3467590c2) (w 0x85410b833e8fab 0x156c2ae862892a7 0x24ae4a9892b12ab 0x1fb644e87ed0451)))) (q (q (q (w 0x19e24a9c31b1256 0x184231ec21d0c7a 0xd8c1c546798bd2 0x184c2ae866a92af) (w 0x174a335c2130c22 0x256e2ab89598aba 0xcfa4aec3670681 0xa624afc34100d6)) (q (w 0x9b42c9496184da 0x259648e868e92c7 0x17a42e949678662 0x25ae2a3859092d3) (w 0x1b5a361c72f0d85 0x25be365896d8e4e 0x22924b8c5470bad 0x17a430649738ae6))) (q (q (w 0x25de2b9886292eb 0x15aa4bcc5a70b6d 0xe424bdc2330aee 0x25fe188897d8406) (w 0x646243819101dd 0x6424c0c93d0351 0x8f42b54983819a 0x261e11e829e930b)) (q (w 0x26261a7834d0f3d 0x262e3cd834d103d 0x26363cc835f1155 0x263e1ce83a30ad9) (w 0x1ee245dc8bb0351 0x62c07749918ae6 0x17420c5c0cf090e 0xa6a4c9c5570aba)))))) (q (q (q (q (q (w 0xf842c2499584d6 0xa724cbc5b70b6a 0x50c3cb4999845e 0x183a4cdc81b0f72) (w 0xbaa4cec5590aba 0x16e24cfc10d0572 0x15324d0c3df07ca 0x268e008806d0b26)) (q (w 0x1e4444484eb10d9 0xa241488592934b 0x26a61118326934f 0x1c1a351c6a3065d) (w 0x26ae35287078e32 0x26b603180670159 0x16ba397c72f0e05 0x9642dc85b5082a))) (q (q (w 0x88c19249af844a 0x245e48b83829363 0x1c0a4d9c7270d1d 0x231c298490f921e) (w 0x186c32087288a63 0x156c2d746418e2e 0x1c5639287148b5f 0xcc238bc6010c2e)) (q (w 0x26de1c189b591f2 0x19bc4dcc71f0c61 0x18024ddc21d0006 0x177430149bd8ade) (w 0x26fe25386028bbb 0x1c124e0c5db0f7d 0x1cbc38947058e4e 0xf9e1f3804c9387)))) (q (q (q (w 0xa4e0c9c10f81 0x1712318c6330c62 0x259416f46338bb6 0x234430249c5865e) (w 0xbec3bc48d185ba 0xdec1c549c785f2 0x191632286a89393 0x14c4354c2ff137d)) (q (w 0x155c2a54531894e 0x1a84391454b8432 0x1ac0368594937f 0x16dc1f084489397) (w 0x1a42ca49cd8b6a 0x231c30249cf80ce 0x274e2ce859093a3 0xa6a4eac0390539))) (q (q (w 0xd1c31549d784da 0x259416c49d98bb2 0x276e2ce862692cb 0x21524eec2fb0f51) (w 0x252a4efc82705f6 0x12042fa494b89fe 0x278e49982da93c3 0xcc24f2c2890535)) (q (w 0xc3c1c549e7855a 0x27ae2ba85b293d3 0x18b24f6c5970b65 0x1c7c36249ef890a) (w 0x180a4f8c6b90d8b 0x15bc30249f38bb2 0x27de1b3862a93eb 0xeea4fcc2ff106d))))) (q (q (q (q (w 0xd643c344fb89f6 0x24be497860093f7 0x1a3c12e863f0d45 0x12c625883ba8c7f) (w 0xca2351c9b30dad 0x1c0c2e049b38446 0x17dc30646478c8e 0x13e627c84fa8e07)) (q (w 0xd1227dc4a10c05 0x9bc14f49fd854a 0x1d9c3ae801693ff 0xc4dc86b88ebb) (w 0x188c2fc46b9874e 0x87e10f80168c47 0x1c0a4dcc4430775 0xd12500c60d0aba))) (q (q (w 0x249410e4a038576 0x28161a3862c924b 0xcc2503c4810c4d 0x52c3c64a098c8a) (w 0x155c2a44a0b90b6 0x89402483ba8a93 0x28361ed83c68093 0x146e28d83b50a39)) (q (w 0x174228ec2bb05dd 0x9643084a0f890a 0x18dc10e4a118c1a 0x102c14389248c6f) (w 0x1874181830708ee 0xe0c0c181850c36 0xa1e356865d0e46 0x692183c8cd0a55)))) (q (q (q (w 0xaec2eb4a1381f2 0x285e3938666942b 0x72c198891f034d 0x1a8c16d4a19869e) (w 0x1a8e22982ad098e 0x286e1f783f10d71 0x7041af8145050d 0xf841ec856a850f)) (q (w 0x284c48f8332943b 0xa443134a1f8286 0xb6c4a081a89443 0x28961af83829447) (w 0x1cea498c9310705 0x114c3fb4a27888e 0x16e2514c5230ff2 0x253c2974a2b8ae6))) (q (q (w 0x7d41c64a2d8926 0x1b5e50b86d6945f 0x285e0a984c9116e 0x12b625984ad0775) (w 0x1814518c56f0b71 0x12ac2584a338612 0x26e621e89b88963 0x8cc00b82630451)) (q (w 0x16ac1dd4a35847e 0x14ba51bc9a10b6a 0x28ee0d38a39919a 0x69251ec08d0872) (w 0x127c49e4a3f8286 0x1d5a520ca1301f2 0x1322521c731037e 0x24642954a4589c6))))))) (q (q (q (q (q (q (w 0xf642dc4a47898e 0x292e0f581b89493 0xb6c49ac9350d9d 0x293e4a082da949b) (w 0x23142954a51834a 0x24ec0d446cd8d9a 0x28e40d248c58922 0x24f649e81a49473)) (q (w 0x9c45014a53820e 0x295e2bb856694ab 0x10d42974a59846e 0x29761b9838c94b7) (w 0x8d452fc31505d9 0x28be1b28a2e94c3 0x295a360c6c1074d 0x159a11cc2290472))) (q (q (w 0x234c3464a638072 0x234e2d8860c8d1b 0x14a4532c9070c2d 0x3ec0f08a2c94cf) (w 0x29ae2bf860e94d3 0x23a2367c6ed0d9d 0x1ad45124a6d84e2 0x1adc34a4a6f8dde)) (q (w 0x29c61ac83308d2b 0x69a539c69505bd 0x184a53ac52d119a 0x167c1dd4a77862e) (w 0x29ee08381a494f3 0x179435f86e30e19 0x24e42484a7d874e 0x15b401b82ee94ff)))) (q (q (q (w 0x2a061288612806f 0x159a541c57b0ace 0x2a1e2bd8a85846e 0xf1a35dc6bb074d) (w 0xe62b285670072 0x189a544c5730c19 0x54c2644a8b8bd2 0x1afe35f83a6951b)) (q (w 0x17fa547c5f90ba1 0x11042db4a91918e 0x27c64f883a69527 0xb6a36dc6ed0db5) (w 0x3ac2454a95820e 0x2a6627f8626952f 0xfe2537ca6f0a55 0x2a6e2c8858f00de))) (q (q (w 0x189a460c8c10705 0xe2a54ec5ed0a12 0xd941a04a9f868e 0x15bc2da4aa182b2) (w 0x2a9649386269547 0x17fa553c5730071 0x10c42974aa98ade 0x16ca556c5b71557)) (q (w 0x2340d34aaf8ae6 0xbac01a82e89563 0x2ad618986109567 0x23ba2a5c3a30a95) (w 0x34407748ef84a6 0x152610c8548956f 0x17c2163c217058d 0xe8423345f18aba))))) (q (q (q (q (w 0x17d62ae85f488cf 0x15322fbc55d0bed 0xe741e4454d8432 0xf161ce83c48793) (w 0xb121e3c39d078d 0x85413942c5842e 0xfe61cf83f884e7 0x90a234c3a108d1)) (q (w 0x15742f942438426 0xb0e10b82c28be7 0x17e2160c2170581 0xe7c1fd45f98aba) (w 0xfde1cf83f687f7 0x27822c2c5590b09 0xe7450649e18aba 0x188e2428622941b))) (q (q (w 0x15c2106c20d04bd 0x15542f2425f8aa2 0x17962aa85e68ae3 0xada2f1c5550bc5) (w 0x83c15a42b7841e 0xace10782b2856b 0x117a2cdc5530b35 0xe6422d445f8732)) (q (w 0x11761cc845c88b7 0x1512116c20b0459 0x26c4ff42118422 0x179e0898a608a8b) (w 0x23aa34cc69912a5 0x85451a48eb841e 0x268e10c89a292a7 0x29a24ffc3971435)))) (q (q (q (w 0x2411c4a1b893e 0x18e631c80028473 0xa31dc63b0005 0x19bc10e40038c6a) (w 0x19be339821c8c6b 0xe9a10ec6770439 0x1c9c32f43a78d7a 0x195e38c86568cbf)) (q (w 0x198232cc6ed0cb1 0x1adc32646618dda 0x196e35b865a8c9b 0x1bc2331c6b70cc5) (w 0x1c7c33d46738e3e 0xe39080028cef 0x1aea337c7110cdd 0x1c04379467b8e22))) (q (q (w 0x192e380864a8d6f 0x1b4a1d3c701074d 0x1b8c31c46bb8dc6 0x1af637186be8c73) (w 0x1a0a329c6ab0ca5 0x1aac34546838d56 0x1a7e355869e8d17 0x5a31dc6ab0c75)) (q (w 0x86400b42138426 0x82610480168433 0x5a10ac215002d 0x88400b4217842e) (w 0x1aae3e780168443 0x5a35fc7a3002d 0x1f9c00b46d38fc2 0x1bb63c080168dc7)))))) (q (q (q (q (q (w 0x5a378c7eb002d 0x1ce400b46f38fca 0x260048228802f 0x8a2007c00f0451) (w 0x1f4411440138026 0x153c1cd82108453 0x15261d185488423 0x188a2a6c5570a99)) (q (w 0xe8c10c454f8aba 0x8263e682088433 0x8a2311c3930d55 0x1eb435f4229908e) (w 0x1afe42586d28d57 0x1bb2369c8510dc5 0x215437846e38f16 0x1bc642786f28ddb))) (q (q (w 0x24aa00bc741002d 0x1ac4d146f386ce 0x1c460de8a1e8e03 0x290238cc1cd1479) (w 0x156c11c471f8392 0x1c8606e84668473 0x29c2393c91d0661 0x2410b47398296)) (q (w 0xd341c14781801e 0x1f3620c85b68f47 0x1a223e7c6d7034d 0x24fc24846898c72) (w 0x2340d447d18c06 0x1c9e39386668fc3 0x1f9633488bf0c09 0x283a3f3c14514f5)))) (q (q (q (w 0x11f42eb47eb88f6 0x5641a048478ba6 0x18e03181969257 0x6a408280ff0c75) (w 0x283e1ae863c9347 0x86250fc5eb1511 0xe3a51ac117022a 0x18ec37b4a3d86de)) (q (w 0x298622585d49483 0x8ac2b54a69854a 0x2ae60a28a1294e3 0x2aee15e811505d5) (w 0x29fa55ec2a511ad 0x2a7a53fc6690942 0x12ac50f4abf85e2 0x116622c89fe9583))) (q (q (w 0x131a561c6b50705 0x25bc2484ac59242 0x114c25080f9098e 0x1f4607d87d092df) (w 0x186a563c6d7098d 0xd640a58ac5958a 0x2b2e1b6862a9593 0x124253fc0f914fd)) (q (w 0xc41094acd81f6 0x1f4617f87d0959f 0x27fa320c6410c05 0x7144624ad1877e) (w 0x1242569c4a101f2 0x27643014ad581f2 0x1b2435a87130706 0x1af437e4ad78da2))))) (q (q (q (q (w 0x290410846fd8b36 0x19a445f8a329483 0x2b262758ac895b3 0xe3a56dc34f1261) (w 0x17bc3134add86c6 0x2b862d085b495bf 0x2b8e0a284eb098d 0x3b2572c7070db1)) (q (w 0x2b9e0cf819b019e 0x22fc2ff856f0b65 0x139c35e4ae98db2 0xefc10884c50dea) (w 0x1cbc24785c1084e 0x15bc2ff87130d92 0xff42cf8ae90b66 0x189a574c4530bb6))) (q (q (w 0x103c2c74aeb8bea 0x2bbe2bb85b495db 0x14a222ec9f108b9 0x1b9c2478af18842) (w 0x2bce36c896d1272 0x109c294894f091d 0x2bce57984c5083e 0x2bca57ac4310b6d)) (q (w 0x14541dd4af788a6 0x2bd429645138a26 0x297e11b8a5e95f3 0x16da503c47f140d) (w 0x7841c14afb8826 0x1bee37d859a95fb 0x27b257fc5750ac9 0x27b62ff86170ade)))) (q (q (q (w 0x2c060a287cf0991 0xe3a581c59d0b69 0xf642d94b0586e6 0xf842da4b0787ba) (w 0x151c2c74b098b6e 0x181416785709617 0x31422f45718bfe 0xe3a062c48f0926)) (q (w 0x1b8427a4b0d83f2 0x32c22d44f58cf6 0x163a33dc5c30b82 0xe42370c59f07e6) (w 0x2c244a54b0f83f2 0x186c483852a9623 0xe0c488852a9627 0x2b0e56186ee962b))) (q (q (w 0x136a33dc9f10cf5 0x15924f8c16b07ea 0xf742b34b178b12 0xb141a243dd8ada) (w 0x2c6e48a81a49633 0x2c761ef83e511f9 0x16e258fc15f0685 0x342334b218aea)) (q (w 0x13ac1434b2387f2 0x4e44c1813a850f 0x99c1a14983871a 0x1c9445f89ec964b) (w 0x199c4b68ae293db 0x2ca62d38aea964f 0x23f454d85750a95 0xaec1744a9b8b3a)))))))) (q (q (q (q (q (q (q (w 0x2cb62ba88fc9657 0x4e409d80cd01dd 0x141428083ba965f 0xbc42ec860e9663) (w 0x1ad439283830c36 0x10c429686ef0dce 0xe2a599c5731456 0x241c30e4b358626)) (q (w 0x13cc1ac8b378a5a 0x2cee16382ee9673 0xeea59ec1170482 0xf6c01c4b3f8afa) (w 0x12bc1dd4b418aca 0x10c45154b43896e 0x2d1e18f8390968b 0x2a245a4c4850e05))) (q (q (w 0x104c4584b4b8ae6 0x15f438148b188fe 0x167c2d94b4d8762 0x2d462b985b4969f) (w 0x269c3164b538b3a 0xd3c1c14b558b4a 0x16941b5862c96af 0xd0c06c82c496b3)) (q (w 0x3e45164b5b867e 0xf843814b5d8392 0x15bc2b247038762 0x16941ba862c96bf) (w 0x2d8e2bd8a7696c3 0x16745b2c57f0b69 0x2da64dc88fc96cf 0x16d222cc45108b1)))) (q (q (q (w 0x26e45a74b6b8b3e 0x245e48b861a969f 0x2db615d8267067d 0x2cca5b7c4650bad) (w 0x3dc0d24b71869e 0x2dd615d834096e7 0x18a25bbc07b0159 0x1c842e94b798b52)) (q (w 0x91c49247218ba2 0x2df62d2862896f7 0x2b325bfc5a10b6d 0x2b7c1dd4acd893e) (w 0x3541a04adf9296 0x69c0a089a29703 0x1b9c4f686e89707 0x281c25c49ed8a56))) (q (q (w 0x191a5c2c59d163a 0x176c30d46478a86 0x231e463852a970f 0xb6a5c4c3b10a31) (w 0x41c0d44b8b8b7e 0x29560b58a54971b 0xeea5c7c5eb0ba1 0x281e2ce8b1d140e)) (q (w 0x13258ec107116d 0xa441c74b91805a 0xafc1a24b938b6e 0x1c3635e870c972b) (w 0x14ba5cbc49d0a5d 0x1b3c3844a919522 0x2ca61da8b289733 0x2e6e2bd83210c25))))) (q (q (q (q (w 0x123a5cec4530921 0x176c4984b9f88a6 0x2e8e47483409743 0x2e9607c84531189) (w 0x18325d3c91b0665 0x288a5d4c6271162 0x10642d94bab81ee 0x3ec3514bad8776)) (q (w 0x2ebe18e86128d47 0x169c31386070b65 0x2ece24085f69763 0x7645894bb58c1e) (w 0x52c2634bb789e6 0xd406b82129773 0x2ef60aa87c49777 0x201a537c4f314dd))) (q (q (w 0x9b41a24bbf8612 0x2f0e01a82149783 0x18725e2c5470b29 0x97414d4bc786b2) (w 0x2f2e21c852c9793 0xd125dec1571779 0xc2458a4bcd84e2 0x53c31d4b15894e)) (q (w 0xd6c1c14bcf829a 0xb3c30d4bd18606 0x2f4e1ad8383059f 0x2f56287850b0775) (w 0x2f5e1a483010705 0x1f124bcc44112f1 0x2f663ff8013001e 0x233a5edc5db0b81)))) (q (q (q (w 0x2f7629780f9011a 0x27b62ed84e313d9 0x2f625efc4e5148d 0xa4418d8be18012) (w 0x1fc41c785b70722 0x1ffc0e481cf0ebe 0x2bcc3fb4be38376 0x27b45f187a51452)) (q (w 0x150c5af49ed89c6 0x1c4c579c5c10bfe 0x124436586c90e0a 0x2004256875f01f2) (w 0x1fdc3d2845315d2 0x176c4f687fb0a42 0x1fcc3ff87f5100e 0x27b640184970ffa))) (q (q (w 0x12c45a785731001 0x2ba63ff87f50956 0x138c24b8af70fed 0x200c4f68ae90ff6) (w 0x28ac40049ed900a 0x1fbc2c589fc95d3 0x53c26d85b70b86 0x19cc4d1813d0422)) (q (w 0x10943ea86c1034e 0x14ac29784ef086a 0x1c6c336872f0dd6 0x15bc2ff871d0e26) (w 0x11ac23f84790b72 0x2ba440384b90bb6 0x1fec3fb87a517c6 0x27b43fc851f0a46)))))) (q (q (q (q (q (w 0x125c3fe87c30fe6 0x27b640288031342 0x20244fec59d0b6d 0x2bda4f6c80313da) (w 0x28c42ff4ae989c6 0x2e7c21384c495ef 0x17425afc6c90daa 0xeec5f1c48108f2)) (q (w 0x16da5f2c5470dc2 0x2f8c1dd8be78b3e 0x1fd44f688010a8e 0x27b640189a10ffe) (w 0x12e25f4c0970539 0x105421e85b50ae6 0x20044f689a1076a 0xa7404b8bd897d7))) (q (q (w 0x163c2da85770abe 0x16c458b4bed9002 0x2c5e400826517da 0x1fe43c1815d09b5) (w 0x176c53384e309e6 0x24c04b88050f8a 0x165414d85970a8e 0x20042188b170b26)) (q (w 0x8fc2d08bd894cf 0x15cc2b585b50466 0x11244048a67100e 0x125c29c89db0ff6) (w 0x120440089ed1162 0x26845f583bb08f2 0x2aa2533c7f50ffe 0x162c40385b50bb6)))) (q (q (q (w 0x2143af829b095e 0x162e24b81a71426 0x68e21681a31459 0x12bc40385db15e5) (w 0x10bc07c848d0ebe 0x22fc2c581a30352 0x1ba433686c30e5e 0xfb429786ef0dca)) (q (w 0x1fec29187a50fee 0x201424089db1012 0xeec533880117ca 0x1ffc45889a117d6) (w 0x125c4f684310fea 0x6641b78be08347 0x70c0e787830fe2 0x25ec3d281a30376))) (q (q (w 0x120c3fd84d90a46 0x2fac1dd880114ce 0x1ffc4f688b11342 0x27414e41a38fea) (w 0x147c0d1442f847e 0x1236137829a8347 0x2fac0d183f900d2 0x9b41a141a394ce)) (q (w 0x1b0e2a38be28b17 0x200a4f6c55f0539 0x11e423341a38346 0x299e271852888f3) (w 0x12c24c0c0f91301 0x2daa255c4ab169e 0xcc4ea4aa98ae6 0x68e0d189a1078e))))) (q (q (q (q (w 0x159a579c1bb071d 0x24642624b178466 0x10441fc49198a56 0x12fa5a7c5950b22) (w 0x15c225ec4bd0762 0x1ffc5f044bf8e1a 0x1c3618d83908ae3 0x90a5b5c36f0ae1)) (q (w 0x23a45b74bd984aa 0xe425f0c7f50f8a 0x8cc14c4be583de 0x2fb61b1857097d7) (w 0x2fbe1a180d9067d 0x65c0cc828f0101 0x2fce18d857097e3 0x1df25fac145034d))) (q (q (w 0x2d243064bf783b2 0x2fe615685c29693 0x15b42b7822b11a1 0x88c4cb4bfb8aca) (w 0x2ffe206844897fb 0x175a600c0d5042d 0x9ac58c4c038582 0x301e11e82ec980b)) (q (w 0x302610a8213053d 0x1daa605c28d0b69 0x75c1c24c0d83c2 0x25941984c0f869a) (w 0x30461f2856a92cb 0x1712609c5070f19 0x267444c4c15855a 0x306615682d8982f)))) (q (q (q (w 0x306e01880330ad9 0x242a60ec5db0c2d 0x300260fc117022a 0x308617682e9022e) (w 0x159a38ac7150c31 0x129c3204c238ae6 0x10c451846418bb6 0x16b62d6862c9463)) (q (w 0x16ca53cc9a114f1 0x13343154c258afa 0xb0426a8595066e 0x174c2e880dd0e42) (w 0x18a2613cbe30bd2 0x15643c085a506d6 0x309c508860d0582 0x174c2e883a101ba))) (q (q (w 0x10442ca4c278bd2 0x41c2484c298b22 0x1ea40e6873e9857 0x13cc2954c2d905a) (w 0x156c4d083ba985f 0x1c8437084d50b1e 0x30c62e883a117c6 0xfe2619c5a10b21)) (q (w 0xa442ca834300da 0x30a41dd84610b22 0xb04508878104ce 0x15641d085d301ba) (w 0x30d62e88c310c1a 0x1c8261bc1071445 0x30d41d885d109aa 0x1e0416082670b2a))))))) (q (q (q (q (q (q (w 0x30c430685591422 0x174c2e883a101ba 0x3c00486d29863 0x243e446d3912a) (w 0xa6261ac819001e 0x3c00482150426 0x1945674c398452 0x30d2567c29b0532)) (q (w 0x59c1a14c358026 0x30f65f78ace9877 0xd0a61cc0131871 0x30fe1308c3d987a) (w 0x31063d687b71872 0x1edc004800f0d55 0x1802621c7b70026 0x4c3e547158e2a))) (q (q (w 0x31164178009001e 0x311e11d811305dd 0x31262e988470bf1 0x16ba625c09d0f95) (w 0x16d42dc8c4d882a 0x312e04d8c4a989f 0xa74131809d0429 0x231c3014c518532)) (q (w 0xd141448340918f 0x944170832498a7 0x315e1ee83c698ab 0x159a62cc5470ad9) (w 0x94414c4c5b8a8e 0x317e1de856c98bb 0x17d2630c36b16b5 0x16a45fe49ef93de)))) (q (q (q (w 0x31962d2859098c7 0x27bc2f94c6784ca 0x138c272879e93df 0x89c2d0899698d3) (w 0x31b61da844898d7 0x31be43c84a70ed5 0x1e12638c9b90b71 0x90a639c81509ca)) (q (w 0xa6c14c809d04a2 0x26404d801698eb 0x13cc2984c77813a 0x10e42974c798872) (w 0x31f6162834098f7 0x31a43c784f310f5 0x1d542ed875098ff 0x32062f486288ea3))) (q (q (w 0x20a366c6cd1739 0x320e05680b3082e 0x1652642c26d169d 0x17645304c8784da) (w 0xd8c62e8c3894c3 0xecc2ac80389913 0x269663f89a49917 0xe42646c26d18b9)) (q (w 0x9b46274c8f863a 0x324e11f829c9923 0x8c45f44c959836 0x9ac10a8c43192f) (w 0x84a64cc7ad04c2 0xa6c14c80970126 0x1aaa64cc7ad1932 0xa7264dc0970126))))) (q (q (q (q (w 0x300464ec02f006a 0x328617682e9193f 0x104c493894b0a31 0x3102651c4850a26) (w 0x30ca620c2910446 0x4c2a58ca584ca 0xec46364ca7857a 0x32a6146829898db)) (q (w 0x32ae14e806704e5 0x32b6128822318ba 0x2c82657c3670715 0xec41d48cb19372) (w 0x18a4651862c9967 0x32d62d48b089947 0x30cc65bc55f0531 0x328c65cc5b50512))) (q (q (w 0x189c4dc85ef17fa 0x16a465a87ad124e 0x1eea65dc7bb0f6e 0x11245ff841316aa) (w 0x269a65dccb51976 0x1b543dd84c907da 0x13940a5852d0dca 0x12743d74cbd83b6)) (q (w 0x1efc2da856f1522 0x2b7c27f86270bb2 0xeec0ed8cbd0f62 0x32ec22384410f66) (w 0xdc43d3877d0f52 0x32d4651836b06ea 0x16a43db87ad0862 0x32f62ce86289977)))) (q (q (q (w 0x230a65fc4450775 0x310a660c3e507b6 0x15ec2b34cc38466 0x295e1198a56998b) (w 0x331e13285471886 0x2c8c23283f50d55 0x2c8c2ce8a8e9647 0x16443db83b10786)) (q (w 0x33262a38cc71852 0x8e2665c007078d 0xfd466586ab1866 0x151c6638cc90b22) (w 0xfe400283c68473 0x331c6148cc90472 0x306c14e42398a8e 0xf1c2b085471993))) (q (q (w 0x15862a387ad0072 0x8e4665c26f0b29 0x187c26d4ccd8a8e 0x17442eb8a8f01b2) (w 0x12843e84ccf88ca 0x17e42ce8b0a8fa3 0x33343558ccf0e42 0x2c2c2b083b10786)) (q (w 0x8e62a387b70472 0x159a1e1ca831885 0xa34621857b1986 0x158611c85471616) (w 0x15842068411155d 0x1edc3d683bb1852 0x10462a382390bd6 0xf6c1e185471949)))))) (q (q (q (q (q (w 0xf0e11c85470822 0x3743558c1b13a9 0x151c1e185d10ba6 0x18342bc83c68787) (w 0x3400285d108f2 0xf0c134859507ea 0x184a208c5470472 0x15862bc83dd05c2)) (q (w 0x10442f583bb07b6 0x2a1c62182691852 0x8e41e187b70f5a 0x310462144118a8e) (w 0x30a41dd83db1506 0x17ac1608a6d0b22 0x142a387b70f5a 0x104411c83c3001a))) (q (q (w 0x8e42a384111862 0x16546148b228823 0x211c2eb83c3000a 0x2a0a4eac5470822) (w 0x310c2cf83bb1342 0x275403782691616 0x8e41e18411108e 0x8e62a387b70f5a)) (q (w 0x9a62cf85750775 0x310a1e1ccbb0b6d 0x230c2b682551866 0x8e62a38cc70472) (w 0x104628983750c5d 0x18be41084a10ec1 0x275640384a10ebd 0x1db2536c3130c25)))) (q (q (q (w 0x221a543c49d0942 0x2a1e5438779093e 0x2c2e42e84a70ed1 0xb1a591c30f0721) (w 0x21a22e6c5cd01ba 0x1862585ca871616 0x127c3ba490f921e 0xdc41c54c419106)) (q (w 0x330e03382989977 0xbb417480d5058d 0xa6411e8996998f 0x333611182890522) (w 0x23c2667c36f1885 0x330c14e48f184de 0x334620e80809987 0x1ef2669c31d1885))) (q (q (w 0x120453c4cd58472 0x29e63098c4f0c1e 0x313a66bc2550539 0x6f45b94cd98afe) (w 0x336e04d899496e7 0x337624b86131615 0x322e1198c8b1871 0x155c2a482331871)) (q (w 0x156425d860c99bf 0x33861d9855d0772 0xd041a1826b1801 0xc7c1b2838c99c7) (w 0x1cd40f187b299cb 0x43c3e248e791ce 0xddc3164ce78216 0xebc1da84ba99d3))))) (q (q (q (q (w 0x15361d1854c99d7 0x2fca5ddc3a11775 0x239c6164bf38622 0x33b60ff870c985b) (w 0x339a672c1f519c9 0x17b454c4ce78222 0x1e0600987809533 0xa6a631c22718c5)) (q (w 0x155c3804cef84ca 0x2d361d98b4c8e03 0x9a255cc1bd1571 0x264c54742698ab6) (w 0x11761cc845c9327 0x2d72547c0071679 0x88c6354b3d893e 0x1046113841096bb))) (q (q (w 0x28da635c22319b1 0xea454d4a37844e 0x31e60e88c789537 0x46e08d80070239) (w 0x163c2c8806f07f1 0x476114878080df 0x30123c0c22717f9 0xebc54d4bfd801a)) (q (w 0x2c560f08b149537 0x301644481c30f3d 0x2cea40cc8191869 0xd7c48b4c358476) (w 0x2e7c2ed88d899b3 0x151c53183c691b3 0x26a41c54a639186 0x33ce21c875499e3)))) (q (q (q (w 0x9ca67ac4390e65 0x33de14c8cc3051a 0x33e600880150f95 0x1ba67dc40d07f1) (w 0x155c67ec3b70ab6 0x15642ad85b499ff 0x340e29787b29a03 0x341611e822f132d)) (q (w 0x341e08a82bd05dd 0xaf462282630441 0x7543c34cf999f2 0x342e0358ace9a13) (w 0x26c14d806b0371 0x38e07189249a1b 0x84a492c1e914b9 0x4c52ecc210476))) (q (q (w 0x3446667838c9a1f 0x3022689c359170d 0x4c3764d158026 0x345e44c8009001e) (w 0x217262bcc570ad9 0x2216442886d173a 0x346643385db10d5 0xa621e1c5a90785)) (q (w 0x248430d4d1b84ca 0x1074041492195c6 0x34761b18c3895c7 0x312268fc5890b69) (w 0x16a43164d218576 0x312411b85489a47 0x2de2692c2bb1656 0x25ba693c5a913de))))))))) (q (q (q (q (q (q (q (q (w 0x8724b7c14509d6 0x4c10c436186c2 0x34a62ab8009001e 0x17da695c0130425) (w 0x13ac43c45f788fa 0xed41fd4d2d8f3a 0x34be2ed880687f7 0x2fbc1a1806d02d9)) (q (w 0x2fbe07c8b9c80db 0x30f24eac9d50fed 0x6ec1c84d3184da 0xa7a699c1db0f52) (w 0xaec19f4d35812e 0x2cac01a82ea9a6f 0x27bc31440358576 0x34ee2508b9c9a73))) (q (q (w 0x34f6018802f05d9 0xf861f083df0c25 0x27925cccb990b89 0xa7a69fc34500ca) (w 0x34fc19f4d418476 0x350e4e788da9a7f 0xba26a2c51f0f61 0x8dc08e4d47847a)) (q (w 0x1eca11bc2eb05da 0x351627984eb1a8a 0x29862638a610c35 0x754699831b0eb1) (w 0xd8c62183650efa 0x35262bb87b89a67 0x16e42cb8431166d 0xd1c6998d490b6a)))) (q (q (q (w 0x1ecc27983631886 0xd943be83670f82 0x34ce0b48ace966f 0x1ef46a4c2390f75) (w 0x183c5d986129a97 0x2faa5d9c31d0af6 0xc6c4be4d4d84da 0x128407d88d09a9f)) (q (w 0xc7430748d185fe 0x354e11e8c569aa3 0x170a6aac2ad05b5 0x3174694490f921e) (w 0x356618b8d289aaf 0x1dc400780130eb9 0x18aa6adc7710012 0x243784a219442))) (q (q (w 0x22464488013001e 0x357618a822f05d9 0x357e00980090429 0x1e3a6b0cd291891) (w 0x69c4728d638286 0x8544e988909acb 0x4c00780091a52 0xdc411485fb182e)) (q (w 0x34040044d678716 0x35ae680800e9ad3 0x16d26b6c7070cd1 0x17a43074d6f8c42) (w 0x35ce22083ba9ae3 0x359c2bf8d6f0715 0x35466b3857f1aa2 0x22426b1c1531ac5))))) (q (q (q (q (w 0x354418e859d0b52 0x35be6808c389acf 0x35de6a88d75863a 0x35e611082431985) (w 0x35ee115825d0531 0x35442da860916f1 0x35466b38d7706e2 0x359e3b48bab0fed)) (q (w 0x35de08380f70ed1 0x3c00980090fb9 0x7640ea87309afb 0x66403080809aff) (w 0x54c3be4d81833e 0x5143c24d838296 0x1e9c07c88109b0b 0x3e43fb4d878ec2))) (q (q (w 0x1d1a6bbcd770ebe 0x5a6c4c1c50392 0x21fc6be4d8b801e 0x4c00486be90ff) (w 0x1b4a6bec88d001e 0x41c16e46d38026 0x363e0a18b729b1b 0x250a6c8c1ef071d)) (q (w 0x99c6324d93820e 0xbe40e3838298cb 0xcc402d820c9b2b 0x15ec5d74d97865e) (w 0x30562298c149b33 0xcc42e284c30c35 0x130e48e87050e4a 0x83434186ff0b35)))) (q (q (q (w 0x16c13e84070b37 0x1c8c198832f0c36 0x243c385872f0c8a 0x1c3a37fc34f0b86) (w 0xb2415a85e30d16 0xf8c054804c856b 0x15742ac860c8153 0x1dcc0e387b88bc7)) (q (w 0xcfc17082988d17 0xe841d689928e17 0x13ac4904d9b8746 0xaec2ea492186be) (w 0x30866618c209b3b 0x13226cfc0990535 0x8f46544ba7974e 0x368e27686bc9b43))) (q (q (w 0x283a6d2c30915f9 0xa4461e4a0f86b6 0x13bc27686c09b4f 0x36ae1fa85949b53) (w 0x368a52dc4a514b5 0x16f46634da389de 0x15941ec80389b5b 0x36c61ec83c69b5f)) (q (w 0x9c6cb821b0459 0x5c46aa82ad1832 0x9ac69f421b8d42 0x365e0ad890a9a7f) (w 0x2fe64338d1917f1 0xf1a33bc6770459 0x306e1ee856d1836 0x218a4cac0931329)))))) (q (q (q (q (q (w 0x1cbc33d4db38a8e 0x128c25284e309de 0xe0c5d089170d5a 0x21946d985d28947) (w 0x36ce0a786308cf7 0x2f9a6dac5730c1d 0x125c5a188cb0862 0x218447d89470c22)) (q (w 0x1da435386eb107a 0xcbc35086ad1b2a 0x36de3fb8829069e 0x13a414183d50df9) (w 0x1864301860109ce 0x251c68c8b870702 0x218c42d8db510d2 0x20ec6db885d0a3e))) (q (q (w 0x1a9445f861510be 0xcbc35087230d5a 0xd3c3fb8867055a 0x1842273c8651052) (w 0x8c0d44db9896a 0xccc5e7810305ba 0x36a433281710d42 0xe0c48b84a50d5a)) (q (w 0x20ec43489471262 0xd3c3fb87d310be 0x3312498c829039e 0x36ee2a38cc58466) (w 0x1764498867510c6 0x2194132825d0cf6 0x19be33786fa8cf7 0x186430d828309de)))) (q (q (q (w 0x1c8c6db83850bb2 0xbc417b82f30d5a 0xab419788fb0d42 0x217c0e7867b10ce) (w 0x20a41a787f70fa6 0x16da33dc86504ba 0x312237dc9b904d2 0x24c643185471b76)) (q (w 0x219413286150cea 0x21a42a18bf89b6f 0x139c12c83210ace 0x1a9438386150466) (w 0x1a843568d950ed2 0xd3c43382ad065e 0x139e33a87f71052 0x1bc1da89770be1))) (q (q (w 0xf2c41e851f0072 0x165c20386f50d7a 0x186c2a1821108de 0x17642e185c50c32) (w 0x1c1c391886309ce 0xab419786a50d42 0x19ec42e8db710ce 0x18543fb885f1076)) (q (w 0x9743d78829069e 0x313a273c86504ca 0x16da2f8cb51051a 0x139c408467b888e) (w 0x9a452488c289cf 0x151c2cf88470776 0x21844318a4992d6 0x16e26dbc865107a))))) (q (q (q (q (w 0x2f3c37b4dbd888e 0xcc45fc80270422 0x1a8439788ed1aaa 0x18543e9883b02e2) (w 0x1bde43382ad069e 0x11cc1ea84070df9 0x18045c386190506 0x1c4c39183810c06)) (q (w 0x251c68c86f70d5a 0x185442f883b10d2 0x1fdc4338829069e 0x1b1c22d85c68507) (w 0x3f42b38bcf0a86 0x3554198822b004e 0x5c4350872f05b2 0xe0c27684e30d5a))) (q (q (w 0xab41a781cf1666 0x150c37f43818ae6 0x2a245a685d90072 0x15cc1c0885d0956) (w 0x20f43e988611076 0x219c15688650c2a 0x19fc340821a8703 0x218a02dc05b0c72)) (q (w 0xfcc2c9421b8702 0x138c5a1885b0b3e 0x21842b98b330c26 0xe061a781cf107a) (w 0x217425a89770c25 0xbc417c87690702 0x20a443182830436 0x36dc3d787f710ca)))) (q (q (q (w 0x6e210dc81109ce 0x245c52481bb052e 0x1c06b84e318ae 0x176423380db10ba) (w 0x211c2eb852110b6 0x218c2a385230ba6 0xa0e1a7883d10c2 0x25dc1c0cb410c25)) (q (w 0xbc44a388630a8e 0xa0e414883d0506 0xcbc060802700b5 0x1a846aa8c190662) (w 0xab41c186ad02e2 0x21742718b32804f 0x251c291852110b6 0x1fdc3e9883b004e))) (q (q (w 0x306202dc829069e 0xcbc11586a50d22 0x367c04c825d053a 0x148442e81e30e86) (w 0xf5643382ad069e 0x25dc3098aa91685 0xbc44a382f90ed2 0x219c431805b07aa)) (q (w 0x20f443088650506 0x6e202dc8290fee 0x119a141c10b02aa 0xb7a1eac5d7108e) (w 0x16c40844078456 0x1764562405b8436 0x86e2eb85d30896 0x138c10d854710c9))))))) (q (q (q (q (q (q (w 0x1bec638421b82a6 0x21744328547108e 0x218442d88630436 0x242a10dc7af107a) (w 0x325423284d51996 0x218c43285470bae 0xe3a10dc8110436 0x139e292845b83fa)) (q (w 0x135462b89530b29 0x151c2eb8c9508ca 0x1e34273886310ca 0x218410d834706b2) (w 0x86e02d8811107a 0x139e6bb81f5071d 0x19fe5158ac11371 0x1bde392896d14c1))) (q (q (w 0x22da37dc36f0ce9 0x2145e444e789ce 0x19d237ec1a70666 0xe3c1c8836f0636) (w 0x21414e46ff83ea 0x298612886749493 0x7e41c7839106de 0x214046829d0e86)) (q (w 0x2b166558bea9553 0xb72599c22b0531 0x247434883331af6 0x1bf25e4c6670cd2) (w 0x29125fcc66d0c8a 0x190c36d88e50856 0x32ae0a983310d4e 0x1b94522841f0a59)))) (q (q (q (w 0x139c333866512da 0x32ac1a383590f1a 0x54c3fb82ad09c6 0x32ae4f2837a89cf) (w 0x80c665c38f0dfe 0x22dc4728d77010a 0x185419886a70c86 0x21740a987f7055a)) (q (w 0x1e326dbc81109ce 0x36dc1a3835908b6 0x116e40884e710ba 0x178420180b91209) (w 0x60c0d283cf0bbe 0x14b4295861b0c3a 0x1bbc39686610c86 0x13cc1988bf90d4e))) (q (q (w 0x48437f878d0286 0x1e32201c85f1076 0x139e51f88f51552 0x1a441978d7b05bd) (w 0x139c3338669123a 0xab420187691aee 0x147c42e44038fee 0x116c42d88110806)) (q (w 0x2346b3440390ce 0x1bfc0fc82f10e86 0x219c156838f0716 0xd643c688110fee) (w 0x1ebc4088403068e 0x97411589c48807 0x1bea22dc29b053a 0x7f41c78391195a))))) (q (q (q (q (w 0xb641448b3289cf 0xe3c1c882f106f6 0x16c10d84028bc3 0x1e3437f87688437) (w 0x24160e181c90807 0x90c4e2c96b10c9 0xa443a18299012e 0x1e341bd81bf0512)) (q (w 0x217437f8d4f1996 0x2aa60dd838f120a 0xccc48fc91f0355 0x1bec49884e69667) (w 0x2aa43b481bd0f1a 0x241442e81bb071e 0x17840a1896689cf 0xd1c40886150f1a))) (q (q (w 0x18fc6aa4931871e 0x1bfc37d8d7718ba 0x139c43382ad1262 0xd1c40886150fee) (w 0x1ebc1c882f1071e 0x86e02d821b0376 0xa2414889c5132d 0xe3c1c8837b0636)) (q (w 0x21840f686ff168e 0x19d4132886489cf 0x88c12889c88c7f 0x6cc14d829d0c7e) (w 0x2d4463a46fb83d2 0x19d431f83270522 0x16d42c48c488c7f 0xc746568c5d04b2)))) (q (q (q (w 0x1bec1c783910c7e 0x86c02d861509ce 0x14ac0928c1889cf 0x1a9c35286eb0d22) (w 0x116c12e822b065e 0xd640d9829b053a 0x21743c6876909e6 0xab40f881e903da)) (q (w 0x130c291885a824b 0x1784434868f1a32 0xab430a86ff168e 0xe3c1a3881110ce) (w 0x16246d8856888b7 0x317412c8aef0b72 0x218c432863f04a2 0x27945304569813a))) (q (q (w 0xe4422d8569053a 0x219c092845b871e 0x16c3fb881109ce 0x139c22d41258436) (w 0x6ec10d805b0fee 0x148442e405b824a 0x32546458c56824b 0x218c4328547194a)) (q (w 0x278c6ca421b907a 0x1fdc3b48d7705f2 0x16c10d82c288b7 0x841e786b880b7) (w 0x101402884770172 0x694295852d0c36 0x1c8c0c28183034e 0x1a8433086430dd6)))))) (q (q (q (q (q (w 0x50c27983310d4e 0x32ac1c7402186b2 0x86e1ba86748173 0xf3e33286a10df9) (w 0x2194202c5771605 0x167443244e790c6 0x178602d886b0ad3 0x16a43168b090a25)) (q (w 0x18fe41e88610c37 0x16e237dc5d91379 0x19d237ec3e907c6 0x21ac273821b0c7e) (w 0xc45ec44e780b6 0x167457d89da8c7f 0x15cc30885491686 0x251c6b885e912d2))) (q (q (w 0x24c641e886105e2 0x24c41c183cf0d59 0x50c1a6805b10d6 0x139c41488110f1a) (w 0x1ab46ca43cf8f5e 0xd340a18b730cca 0xf3c3b484e70f1a 0x1ebc41487f71022)) (q (w 0x24c602380b2879f 0x17924b3c4e51771 0x15a431345e588e2 0x27265a98864938b) (w 0x20ec4318027128e 0x20a402d886b0fa6 0x9e40888670fee 0x21ac2f0c5e10c59)))) (q (q (q (w 0x9c1a38a6180b6 0x15fc5a186129553 0x2aa25a9c3210b4e 0x16a433a4aa9879e) (w 0x20f44308b5318eb 0x322e6bd832e96a7 0x1ab40b886a111da 0x204443489470706)) (q (w 0x32ae15288290fee 0x9c6558b531515 0x9e554805b10d6 0x6740f9829319a1) (w 0x3406c80d10332 0x18b42e585cd1806 0xd343c682c30c56 0x20445548027068e))) (q (q (w 0x9e414805b10d6 0xa9415683cf10cd 0x1eba1e7c7f71022 0xd1c2f0445b88b6) (w 0x16c435802708b6 0x1ae2013c3cf1052 0x16422dc46d07fe 0x14ac29680fd0206)) (q (w 0x22dc4728a8d098e 0x1a9c32186db0dd6 0xf2c42e81530662 0x141c289851110b6) (w 0x1f4c430885f1076 0x172e26e87af107a 0x1bba2e6c1431369 0x14431845e19412))))) (q (q (q (q (w 0x28fc0d380fd0206 0x61414086350286 0xcc435386610c86 0xe141c182f705e6) (w 0x1fdc3e9885f1076 0x17340a184dd1052 0x1ebc3fb85cb0f1a 0x40c02b845a80a3)) (q (w 0x131c295852d01fa 0x6940d38335151a 0x199435086d50dd6 0x116e0a986ad0d66) (w 0x16419a891b1519 0x3f4081863100ae 0x15e0a981a5034e 0x131c29584510951))) (q (q (w 0x199c332896d0dca 0x1aec33c886700ae 0xbdc25b8635043a 0x20ec178894705f6) (w 0x4843fb87d310be 0x16641481530796 0x1d0c0f984451261 0x15c04286350546)) (q (w 0x1f4c42f883b034e 0x1a04106405782a6 0x17423683ff0d7a 0x2a34263852b0a5a) (w 0x24744b686e5066a 0xe1c02b86670cca 0x21740a9845b00b2 0x144c288885b0796)))) (q (q (q (w 0xd341a4878d0a0e 0x217c41d80510696 0x1fdc41e87d310c2 0x14626e87af1052) (w 0x14ac1a5846d16f5 0xe1c1ff84c705ae 0x1a443728d9517ae 0x199422d8b1b12da)) (q (w 0x22dc50b86670cd2 0x216c1e5885d02a6 0x20ec28385130a22 0x20f43e9886110be) (w 0x363a02bc2f909ba 0x1e341a681430e4e 0x1443b48d7700ae 0x1fdc40883cf004e))) (q (q (w 0x1ebc414805b10d6 0x2d842028674804f 0x1e34288886310ca 0x217402d886b0382) (w 0x20a43d78027039e 0x1462b4862c804f 0x276a02bc1e30249 0xfbc22e40598bb2)) (q (w 0x3f66458c1880bb 0x40e15681710d42 0x18aa092c28906ed 0x11b402e42d78bd2) (w 0x13242958a5b0556 0x40c375833112ce 0x1ab435986a10daa 0x217c43489470706)))))))) (q (q (q (q (q (q (q (w 0x76c272834d0fee 0x2724431405d9052 0x1e3402d886b00ba 0x148c42d84e71416) (w 0x9c290885d1022 0x9645818cac804f 0x15a43778af880bb 0x20440a184e517f2)) (q (w 0xaae02e8c748207 0x1bbc1a4c64513cd 0xf3e0f6870c8697 0x2c24081894b10b5) (w 0x216a081c83d10c2 0x19b445b8d8f1826 0x35dc585852b0dde 0x217426e87f70ed2))) (q (q (w 0x2c2465185b687ff 0x19d441e88610b52 0x2a8c30244518636 0x116e29586e9117e) (w 0x218a22ecb0310c9 0x271431084a995de 0x298443583710cea 0x363a273c05b004e)) (q (w 0x1da46bb82ff1792 0xdcc33a878d1a9e 0x15a63fb834706e2 0x14b4377866d1561) (w 0xd1c31281028b97 0x40e37f878d120a 0xffc08184510715 0x21ac01384e7120a)))) (q (q (q (w 0x40e42e881100b6 0xdc431284a90ce9 0x21942ec8cbc87ff 0x1d0c3b484390a62) (w 0xe3c6c881bb03da 0x217408187af07fe 0x139c26e88690fee 0x40e02d886b004e)) (q (w 0x1ebc5058569071d 0x148428f85110a6e 0x204443484e70206 0x3544013805b10d6) (w 0x9e013805b10d6 0x232c2ec84971511 0x16e42cb84310c32 0x16e431897716a2))) (q (q (w 0x29e43098481146d 0x21844bb8b511b6a 0xeea081c863107a 0xffe2db89a10832) (w 0x36ca228c8bf1379 0x2d0454444a9829a 0x170c2f285c689cf 0x18f4339870f0422)) (q (w 0x151c61345318c6a 0x174c37d85668ad3 0x28744f545cd8a8e 0x37606e82c08bcb) (w 0x1eba30cc44713f9 0x11fc1ff46359aee 0x218c11e85cc87ff 0x306c4c345cd804e))))) (q (q (q (q (w 0x974431823d0a8e 0x22fc2e682a511f6 0xd3c0e783830d62 0x2194013881110ba) (w 0x329433a45cd90d2 0x219443185470cc3 0x2c543b481111aba 0x1ebc291885b09c6)) (q (w 0x20441a7885d0b9a 0x1736435802710d2 0x12946d186f50421 0x73c48b8ba10946) (w 0x2c2c0f08ba08947 0x1296434885d0ed2 0x1e3459d80990505 0x15c0ed823d0e86))) (q (q (w 0x138c48b88630376 0x9c088852310b6 0xd3c43384a30f5e 0x20ec42f881110ba) (w 0x17344338d19094a 0x21a4408886b069e 0x12962a38c568947 0x8f460388650226)) (q (w 0x1da4178802710c6 0x173625188690612 0x9c0888c0710c5 0x2e1c5fc872c8ce7) (w 0x73c1a784e302a6 0x164c2cb890e8d03 0xfd462b826f0a86 0x219408982a51802)))) (q (q (q (w 0x218c11e8c071a8e 0x9c41e868110b6 0x219c408834f10ba 0x19cc3d7468190d2) (w 0x1da42e68d190d02 0x21a425182f10612 0x151c47f44a390d6 0x1736431897710ca)) (q (w 0x164a339c3170ce9 0x16ac59f468184ca 0x32fa35dc5b70b72 0x1bee35d86f58882) (w 0x16a387c15714b9 0x1abc35987250dd6 0x40a02dc34f10ba 0xd3c02d838305e2))) (q (q (w 0x16e251881110d6 0x16dc5848bff0b25 0x40e13285a11b3e 0x19cc610822f0ce9) (w 0x9c251883d0206 0x16e02d87af10ca 0x1c9e042825d130d 0x301c1748cc3193d)) (q (w 0x16c41447f7847a 0xa0c38781b880b7 0x1d0c18c81110132 0x78c3d7878d0ed2) (w 0x6ec0e781db03c2 0x9c41e84a300b6 0xcca02dc85d1052 0x128e0a988e50e4e)))))) (q (q (q (q (q (w 0x167468288f11941 0x2194013883d10c2 0x99468282988e1f 0x1c9e430859d0cea) (w 0xa6247dccc31941 0x2192482ccc304e6 0x1c3c013805d0e4e 0x1374510470f80b6)) (q (w 0xe0c35986eb0a5a 0x10c4208878d069a 0x16d42db8b090c12 0x20f417886730556) (w 0x2b7a155c0271022 0x19e442d854b0dc2 0x28e458d849709ca 0x329c0a182eb01e2))) (q (q (w 0x8ec10d890b0f1a 0x10c42bf8ca11946 0x27f458188f11612 0x20f4430859d0fee) (w 0x219415580271022 0x40c2bf8d0e8437 0x21842ce85b511e2 0x1ebc4328027107a)) (q (w 0x217438782ab0436 0x242a02dc05b1052 0x13744ed4103821a 0xaae12c8a848437) (w 0x10462ba84450b71 0x242c387c23b0539 0x26414181b902ae 0x1e343b487430222)))) (q (q (q (w 0x76c0f081e30f5e 0x9c02d81bb039e 0x198202dc82910ba 0x307a330c54714b2) (w 0xa943d782ef0a8a 0x8f440884c30946 0x1a8433286af004e 0xbc43fb44c38d5a)) (q (w 0x216a2a2c34f0706 0x147c4338d190986 0x9c434886b0cc2 0x20f4431854510ca) (w 0x2044435834f00b6 0x16d2261c0271052 0x1734261466184b2 0x1c62845cd804e))) (q (q (w 0x128c33983c70f5e 0x19943508b4d0c26 0x1ab442d84ab130a 0x8f42a2851f0ae6) (w 0x16c41e886110c6 0x20a4408886b069e 0x21942e680270986 0x12ae2c083ba8947)) (q (w 0x218c261c23d0539 0x9c33288e5010a 0x218a2a2c81110b6 0xbc4013883d0fee) (w 0x20a42a286ad0706 0x16c28f85210f5e 0x1e3428880508a8b 0x16c4148811069a))))) (q (q (q (q (w 0x1462a283470946 0x1612251c22f198d 0x2d412d812f0fee 0x12b4259807d0b72) (w 0x9c41e8861096a 0x1da40e0878d0376 0x72c3a18447038e 0x14441485210f5e)) (q (w 0x1044431412f80b6 0x1504285850f0776 0x1e343a18447025e 0x14843d781c10396) (w 0x6ec02d883d10c2 0x16d2028c82900a2 0xbec1c1405b94f2 0x12ce17d8782825f))) (q (q (w 0x21e22a2c689056d 0x22a22c0c8af09c6 0x9846274585893a 0x171622985c48b9b) (w 0x19ce005823b11f5 0x3632344c26b163d 0x84c17747279282 0x8a40098009001e)) (q (w 0x108c297490f823a 0x10b424949178926 0x19b43648b8d1263 0x14ac4a0c6ef0dca) (w 0x10945c64977820e 0xe541cc8494930f 0x26f62108492936b 0x83e10780c70a89)))) (q (q (q (w 0x15160838a4f14f5 0x26f24e4c1070f05 0x15fc02d49bd9272 0x22942a388aa9413) (w 0x1eec11c87b89417 0x285e212852e8473 0x227a51bc26d1a69 0x148c3c74a5d8ae6)) (q (w 0x31a42798a618efa 0x2a161488b5094f3 0xefc24d84351459 0x19a43488406886b) (w 0x2a360428b8c880f 0x2f2c295849d0ea5 0x1e7467a8b969553 0x22bc6798b9695f3))) (q (q (w 0x2aa65548af909e6 0x15aa57cc3e90099 0xf9425d4b1f8af6 0xf96308860f08fe) (w 0xa6a59fc2610535 0x2efc3af4b538126 0x27e43b14b7b938e 0x3ec3ac49c7938e)) (q (w 0x10e43a249f99aee 0x8a40078d5e977f 0x2f2e2f487209793 0xc1e3f384e5060d) (w 0x2fe6009800f02d9 0x243a609c59d1151 0x2e3260fc2eb062a 0x22543694c219276))))))) (q (q (q (q (q (q (w 0x34a45e48590912b 0x2c961b58b24984f 0x348a634c43113f9 0x84c1744c7586d6) (w 0x327e004800f1917 0xedc1dc8519126d 0x33c24480ee9943 0x1d542718744994f)) (q (w 0x32fe2448ab69957 0xd12665c06502d9 0xd12668c11d1792 0x18b25fccbc917f2) (w 0x47460f4b119622 0x343e1ba8d22983f 0x15462aa85510bfd 0x164c4fe8b0917fd))) (q (q (w 0x15cc30945558b3a 0x216c08387f89a47 0xe8c1ce85649a6b 0x29ce53986d08acb) (w 0x66a6afc15f1b2d 0x4745fc4d6780f6 0x240098d8a97f3 0x33461b58cd09af7)) (q (w 0x362e002800702e9 0x359a6c7c3470529 0x15fc3094d6786ea 0x140407581969b2f) (w 0xdd428a85ac8a03 0x19e412a8cc68a2b 0x47464f45ad8c26 0x322e10b8c8a993f)))) (q (q (q (w 0x2b2663c25305d9 0x4341ea4da380ee 0x9442b34db385d6 0x148c3fc4db784b2) (w 0x78c3994dbf8f4a 0x90410c4dc183b6 0x11642634dc38a92 0xc846cb44598992)) (q (w 0x2a4e2cf8a929b2f 0x371617d849d0c09 0x371e00880150d7d 0x2d3a6e4c3691885) (w 0x148c5e4800f1a52 0x12ce259879c9b97 0x1b8a6e6c0eb0275 0x373e00780090026))) (q (q (w 0x171a6e8c3751031 0x313a6e9c2ad08a6 0x21d26eac5b50522 0x65a6ebc8ab09c6) (w 0x174a6ecc379051e 0x4e206ec5d101ba 0x16422e9c315198e 0x19c41864cc78522)) (q (w 0x317e1158c5e8ce3 0x2aba6edc1c30f0d 0xa442da4ddd8b4e 0x37860e187849bbf) (w 0x32ba6f1c3711a4d 0x4c1ea46f38de6 0xdc46944caf823a 0x70c0e687329bcb))))) (q (q (q (q (w 0x37a61b88d169bcf 0x32ba6f5c11d07a9 0x23943e04caf8a46 0x34a46574ded9046) (w 0x358608e8d60995f 0x327a6f7c11105d9 0xe4264fc2290026 0x2fdc39a4df183fe)) (q (w 0x70c51f4bf79bce 0x2d3c67e8bc89bcf 0x6fc3c84cfd9a52 0x2acc08682129be7) (w 0xc1a6fac2eb05d2 0x257c0b643078386 0xf94315416d8682 0x73c0e4876292bf))) (q (q (w 0x73c0f087589bef 0x4c6948dea9bf3 0x3c00487d89bd7 0x70c3ab4dfb8026) (w 0x7543be4dfd8392 0x37ea6fecdfd0eb2 0x129c3984dfb90e2 0x14ac29684390ea6)) (q (w 0x1da40ef87429bff 0x1d2e3a58d7a9c03 0x35fc3ab81df0e65 0x35fe1b88d909af7) (w 0x22ba701c0d101d9 0x2c2a702c77b094e 0x13cc3ce4e078a4e 0x14ac2718cf29c13)))) (q (q (q (w 0x138c7024e0b8a5e 0x38244574e0d9bfe 0x382e7068e0a9c13 0x1d62706c1f9191d) (w 0x1cc2707c1cd03be 0x383e70787350392 0x1b4a708c49f0ee5 0x305c08e46d39ac2)) (q (w 0x25a608e89689c27 0x17a416b8a211bca 0x2f8c2c184ba9c2b 0x22da70bcd710cf2) (w 0x147270ccb9d1276 0x31bc63d4e1b805e 0x31be6ff8e0b1956 0x21ea655cded10f5))) (q (q (w 0x28f26f6c82302a6 0x246954dff83f2 0x2df2695c00f0452 0xdc42d289ef06e2) (w 0x2df6639881293df 0x38761118577189d 0x204a70fcdf10e9d 0x4c2710c785028a)) (q (w 0x22dc3c74e2381d2 0x1e546e74e25947e 0x33cc2798cf49b9f 0x310662088649c4f) (w 0x13a6efcddf071d 0x13e05680b107c6 0x2b8a1f1c6e518dd 0xac0544ae38526)))))) (q (q (q (q (q (w 0x27e616a89f88153 0x32ca6e8c36d1ba1 0x7941414cb38766 0x29e630a8a788507) (w 0x265a6f1cd511bc5 0xecc38149979a02 0x154e2a9866e8e07 0x822d6c3170b59)) (q (w 0x89c35d40218386 0x1aee11386fa8cdf 0x186a37dc2231af1 0x3544504461b844e) (w 0x16e680805a9413 0x174225fc551097d 0xf7c3814d798a8e 0xffe68083fe8e07))) (q (q (w 0x186a537c1db14dd 0x894504461b86ea 0x45c08a82149413 0x45e1468bc8822b) (w 0x14625efc14b17bd 0x18a42428afb95f6 0x16a42db4e298c5a 0x38b627e87209c57)) (q (w 0x1742717c0f9147d 0x18bc4084e318742 0x38d60e287329c67 0x345a521ca430eb1) (w 0x6f451f4e3786c6 0x290c0de8e349c73 0x38ee4da883a9c6b 0x3c009821318ad)))) (q (q (q (w 0x34a471ec2290012 0x219425087749c7f 0x1e5c0a588729c83 0xee471689369c87) (w 0x127440a4e2d8aba 0x263c3fb48119022 0x1c945e347f7847a 0x1bf637e804c9c8b)) (q (w 0x1eca723c08d0e99 0x37ce5fb87471be6 0xe3a724cb231add 0x3924725c227199a) (w 0x1e5c71787b89c9b 0x393e431881b0ee6 0x3946444849d10d5 0x2412729c4e30a55))) (q (q (w 0x6a46814e5584aa 0x1c7438d866d0dd6 0x395e0de87909a07 0x21ca72cc1c50ea5) (w 0x2343aa4e5b89c6 0x29a45dc4e5d8f82 0x29a635086d50662 0xcc272fc36f0715)) (q (w 0x398e1ac8e618286 0xe42689c4eb1a25 0xa441bd4e658622 0x1df40e887349ccf) (w 0x24120e8ce351486 0x127443f4a43845e 0x208271ac6751a2e 0x358c3d84e699022))))) (q (q (q (q (w 0x8bc6614e6b9b06 0x39be049848c9cdb 0x13e14d828b009d 0x39c66fb8df90f51) (w 0x31da739c1df0e7d 0x1b32625cc4b03c6 0x5643714e7589ca 0x39cc3b14e7782ca)) (q (w 0x3a40f981309ce7 0x376e6ed87a89cf3 0xd126d5c26f1b55 0x1df273dc26d0572) (w 0x376e6ed81db039e 0x39f641881cf0f71 0xf9e09a83e70261 0x39fe3e581cf0d55))) (q (q (w 0x2dba740c0451cf1 0x59c3764b6f857a 0x2d7c37246ed82ca 0x85a5afc4530a56) (w 0x9b41a28595073e 0x2e744504e839cf6 0x3a1e72381a89d0b 0xa62744c30909f5)) (q (w 0x176c5894e8b845e 0x3a3e1af87969d1b 0x1e1a1f1c66507c5 0x3a32748c83909e6) (w 0x36c2eb4e9386b2 0x7843984e9581b2 0x76439f4e9783c6 0x35ca6e0cdc10f0e)))) (q (q (q (w 0x26b428080b1008e 0x445a980770126 0xe0c55e83309ae7 0x2c1255ec6b30d4e) (w 0x9ac1a24e9983fa 0xbbc08883289d37 0x87c10982171916 0x15642ad85b29d3b)) (q (w 0x26ae4d589e69d3f 0x18d2750c2f11aa9 0x8ac60c463593f2 0xe3c4d4837a9d47) (w 0x546014ea58722 0x4ca601c3a30742 0x16740374ea781de 0x3aae4e387f09d53))) (q (q (w 0x16da1fbc40f07ed 0x2343994cf799ee 0x72c0e087329d5b 0x3ac60a984c69d5f) (w 0x1eca58ac34f1629 0x3ace707876d1b12 0x3ad644181cf1065 0x20aa75bc1cf1055)) (q (w 0x1d3a75cc74503c6 0x3adc3d84ebb83c6 0x3af675a87ba9d6f 0x3afe3d881c10f1d) (w 0x1e1c3b181bd0f51 0x3b0e0e387569d83 0x2e9e0a58359174d 0x1dd2606cc0d1055)))))))))) (q (q (q (q (q (q (w 0x23d2762c83303c2 0xbfc5fd4ec7811a 0x3b2e0e388269d93 0x22d66ca80f71169) (w 0x145e1d783b10a2d 0x1d1a6cacebb1105 0x3a5e74b876d03ba 0x172a766c23d19ed)) (q (w 0x104c3e645cb8872 0x2dac586873a8f9b 0x3b462bf8a769d9f 0xffa761c1c11d85) (w 0x1c3469443ff9162 0x220a769c1f5147a 0x7043d94ed59d8a 0x3b5e6ed882d0f22))) (q (q (w 0x2e2276cc59d1611 0x39cc4164b89875e 0x187c2ea4e739d2e 0x3b766c183309db7) (w 0x213a534c14b14d1 0x74c3be4edf8b1e 0x3b067608ec30eb2 0x472761c14516e5)) (q (w 0x1a245d14ee184c2 0xd0c77083409747 0x3b8e11f8be89dc3 0x57c0ad8215159d) (w 0x1ac0ad82149dcb 0x862773cd3716ea 0x8cc58f4ee982b6 0x56c10a833e963f)))) (q (q (q (w 0x2e8e3448ba311d2 0x8520afc15f1dd1 0xd1c61e4ee984d6 0x103c4b14eeb8706) (w 0x75c39a440f8832 0x73c3df4eed8efa 0x73c3d24eef910e 0x16744b14ef18ff6)) (q (w 0x25a669489689de7 0x3bd65ba806b1a6d 0x3b7e1d1839f1dbd 0x1ce2757ceaf1dd9) (w 0x29d24dfcd13137e 0x14b253ac42b083e 0x1b940d38d13884a 0x132436e86d50cda))) (q (q (w 0xa944db4a7594ea 0x8f460382ef05e2 0x8bc62e82ec936f 0xbc6a0490f921e) (w 0x3bb65d884b09a83 0x2eba77bc0850535 0xc745da8baf8afe 0x38c25dacd510afe)) (q (w 0x18d43d24e318746 0x155c4dc46359aee 0x13ac5d34d778746 0x3be649d8494974f) (w 0x218c3dc8c371001 0x3bf60fe8a3c9df7 0x1ba121c0310485 0x2ee277fc43d0b62))))) (q (q (q (q (w 0xc7461c4f019236 0xa6431f829a9e07 0x69445b8d848c7f 0x9b403685949b0b) (w 0xa56130829480db 0x3772782c5ef18e1 0x22cc5ab443d887a 0x9942a64ddd91ca)) (q (w 0x3c1e771829918ae 0x69a0cec2930339 0x1bac2974f098286 0x1400681189e17) (w 0x11bc06486b89e1b 0x11d405d86b88193 0x11d62f78a8888df 0x69235cc5a116a1))) (q (q (w 0x2ee07981290176 0x2ba079c9a10265 0x26c14d4f0f831a 0x2f360b38bcc9e23) (w 0x2d2685c00d1a15 0x4b603e8197025a 0x80610084ad0a81 0xe1c1c18247141d)) (q (w 0x1c0426883f8848f 0x31945928963081e 0x20aa207c5a516b2 0x24c59f4701973a) (w 0x2d662258d9c941f 0x319615c80d30689 0x13ea69fc2e11a7d 0x24fe69d85db127e)))) (q (q (q (w 0x15b25acc5d916b1 0x176c27d4d9d847a 0x5940b485249e27 0x3214344806c9e2b) (w 0xda036c51f0a42 0x3be40d540378482 0xb7c62f84949e2f 0x3bfa62fc6911272)) (q (w 0x2d442da85b70a96 0x15ac4404f198a3e 0x15fc2dc4f1b877a 0xab40a185449e3b) (w 0x3c865a18d969e3f 0x18362bf8f050c19 0x14cc776c5391dd9 0x12ac5b4460d8c1a))) (q (q (w 0x3c1622984ca96d3 0x132a4d5c9ab1829 0x32fc09a46d78dae 0x3c0048d14997f) (w 0xa6a677ccef1a2b 0xc845e44c0b9816 0x51436b87e69e47 0x3c9e2b985649e4b)) (q (w 0x3ca63b180fb0fe1 0x9f6142827d0665 0x2592142cb7b1d55 0xab419a4965855a) (w 0x3cae00683f89d57 0x3cb6557855d1371 0x15cc01cc5650071 0x2a0c5b3854c9e5f)))))) (q (q (q (q (w 0x3cb25b3c57f12ea 0x1e4223aca8908ea 0x3cb641688150f46 0x36167128d851025) (w 0x3cc62ce88e31945 0x10362c7840d00dd 0x23ea45ac1c71169 0x3cd618b8f33845e)) (q (w 0x236a775c26d1dd5 0x158c1ec83c70066 0x2b562508ad48ac7 0x350c4f28233001d) (w 0x2f145a7806d00d2 0x1b6136851f0a8e 0x284a6a1c4eb0ded 0xe0c45e8f37838e))) (q (q (w 0x22f60e386b50cda 0x27a663c265198d 0x3ce64cc822f1986 0x3cee3ab80f90fc1) (w 0x6ec10282030e66 0x3cfe1b28b0c9e7b 0x9b461e8c890721 0x3d06296885c9913)) (q (w 0x2fac2af8ae10ce9 0x2ca7a1c26d0532 0x39e27a2c0970086 0x242c5e4804504b2) (w 0x1a2461e8c3f19c6 0x357c2dc8861107a 0x1eba344c1bb1e8a 0x704671c85d0a42)))) (q (q (w 0x1a243c68d5f83b6 0x1a260dd838f1052 0x16ba73cc70d1a39 0x2d414c841d04da) (w 0xdb433a804504aa 0x39e44148d5f0f1a 0x6ec43086890522 0x9a20ec5b90b6e)) (w 0x344c0511cca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,125355869667463),(7,125355869667467),(9,125355869667475),(11,657604719695413264),(16,2535548817783202240660741470543901),(19,12483739734),(26,1094477526137757831),(27,1040455771018903687),(28,127558852821192),(36,7822338328240803946633),(39,52292240525000991210324102),(40,12886425686),(43,716119624114249745),(44,139103993299061),(45,9298280537013198717100),(46,139100704678057),(49,66497229585940075653529739),(54,8966176092744169824443),(55,1062978719844090060),(84,114910240563337),(92,9298028310143016599694),(93,708186330525489717430808944659),(98,846853145309220565352855535686),(100,16617236416925606785221221818539524102),(110,1099011914909302966),(113,136125575894832257351907518491613175422997),(121,7416311777694326096008),(126,777520040665260331767880409138),(129,6752197464743073595478),(138,7158160953350030549130),(139,130307430113448),(141,100066162573463),(142,125356339462312),(146,864795044787609756),(150,4462667441652123854000901881798801),(151,11806461178467179749408),(175,1022419930287661190),(182,65893393987040002270527634),(183,981886983952629915),(184,3383607),(197,14832328853),(200,121508719665298),(206,71636972226331059042861204),(209,14564114486),(232,711654513233231905),(256,564568668108990981562980049041),(260,80273610948643),(262,163830185680906),(263,282270278373146871828672757766),(264,2900067),(265,873790146729820294),(266,873792345753075846),(267,873796743799586950),(268,124804368777350),(269,139104597401693),(270,14905419600110310195234),(271,873791246241448070),(272,873793445264703622),(276,13087637672),(278,161630893957126),(283,8523422683936205406358),(284,16308748318),(289,1035927981128999055),(291,8296297847301297351307029557559328),(303,197919140020264),(308,8744815164959368052930),(313,1053944578930204810),(318,1414190210337841178),(321,716158662683549838),(322,1116998272919207993),(323,560806112327559904653583697038207839625245),(330,1062952878703222924),(341,1040455771153162409),(345,11289668611578937106450),(346,36272091640008663909163026),(347,11289920815357093109778),(352,102266796662930),(353,133053390700723),(354,133053122240658),(355,133053390676114),(359,14020088496554242416693),(363,1139547611231649980),(387,29319808829440772280672285),(420,15975398314778928013338),(421,13023919262985399754778),(432,1000293334364073782189368819741),(448,9187523510829667860664),(467,14794739153262386675778),(481,139099832041502),(482,15436677319),(483,13423403142),(484,15436669062),(487,106114214781081),(490,1094498968896159890),(494,127008761258150),(496,136903225057464),(497,710653754027010928281356345376),(498,9187577550176569983128),(499,455612715245090992391564951686),(507,128657693294795),(508,119860459298954),(509,128657156300938),(511,125359158403266),(513,106108643672088),(514,139103993389225),(515,1292624905967648790),(518,1062978719844090065),(519,1139543762403811501),(520,15503794321),(526,7674687791915862769697),(535,15503450247),(538,436896997509955606),(542,1139547610426384589),(552,1896143544348737592),(556,7017998479299053705291418459914246),(557,71331087906228706315010080),(558,16980443222),(559,12470512453668838203410),(563,119860996235410),(564,133055538421906),(567,16617236399593237087901235419493253126),(570,76473745632150523410579650),(572,119861331779730),(582,15771746443),(593,1089973376754573481),(594,1094503917570801798),(596,117570471193471488694116358),(597,8597209675625615868073),(598,8412728726838417309849),(600,9187505493132019597506),(601,9150404801458388541468),(606,136354476007576),(607,62476231120297846563851675032787419202),(609,15503646862),(627,9187577554575287926978),(634,2515266406971510306941989988876316),(636,8412728729038447247554),(637,13872496542762007986201),(640,66196547657538609962229900),(649,9335079443521531822237),(650,139101979648157),(651,1135030266232520905),(653,1135030266232520860),(654,1094477526070509718),(664,61479310120983581664321861974965420066),(674,26296202859679909463449626),(676,15705358563),(677,16242229475),(678,16242262243),(679,136355885326525),(680,206716307021912),(681,4021732510230617849890),(682,1139539913374777488),(688,75264155684704996470218931),(689,8671010170966008979643),(690,15571148995),(692,9335174031210683621558),(696,100067102228534),(704,9298276025712023183453),(706,1117021356958621783),(709,129205234262170),(717,490934143778381834),(726,9335174016363987919017),(727,1135037413930401964),(738,13651113095329869389874),(741,3579082699059637731345),(742,1135035764528603307),(745,7969817691493806317718),(750,13872496542212319518776),(752,1589803657770450970),(753,16711983320),(754,129757875871910),(755,100616656593031),(760,9298280538115260866731),(761,138555110105330),(762,136355885498580),(763,138554908754131),(764,138555110105300),(774,9335174022963675021481),(780,139103993340049),(781,139101241450653),(785,80273610948675),(791,9150422813659485626426),(792,14351864145614343323654),(793,13651153631026661179442),(794,100066162573335),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,128108541165738),(800,309521584070576447955929595929),(801,3514655),(802,3547451),(803,1860111448459337810),(805,3285257),(806,3547409),(809,3350805),(811,3449113),(812,3514649),(813,3547417),(815,3416349),(816,15839207593),(817,3547421),(818,3383583),(821,1121515066820493479),(822,3547423),(823,1121512869408030893),(824,2434136759790973803798492227059736),(825,12349530247),(826,11544100950),(827,213857696276486),(828,1139547611231617208),(829,15839535249),(831,9187573050425703407810),(832,129758144315565),(833,3350827),(834,3186995),(836,102265320054870),(837,1035914785914888225),(838,2892087),(840,3449143),(842,3547447),(844,7121285487298574753916),(847,3350841),(848,3383611),(849,2332704912893443004169322554933273),(852,13872496542762679066649),(853,711649014735487006),(858,3547457),(859,3285347),(860,136904970133677),(861,1121512868468334737),(862,14942313105852063088706),(863,126453636219014),(864,15052993570294320398402),(865,1094503917571219669),(866,3187027),(868,3383639),(870,284755528881373903497283764246),(871,3514711),(873,9298276031213071564914),(874,3383643),(875,1292583126337929242),(877,3514715),(880,129207784661197),(881,702641815480746012),(885,3514721),(886,9150427321111833264248),(888,128652659474566),(889,1139516821147582617),(890,1026937277300359313),(891,1032515441575152628765896966170),(893,8486376072301272776838),(894,92368641532038),(895,106113409425494),(896,846816880412436791966988501014),(897,1135044011537080521),(898,3416435),(899,3449203),(901,846779546699489450),(902,106114214789273),(903,12282085511),(904,26296350451642499535708185),(906,37783396497499936803749944),(907,37783396497499936804012088),(908,436897544447148049),(911,3579060201952221806617),(912,1099011914909565140),(914,3416445),(915,10588822942266880737311),(919,3383667),(924,11585118278274758623261),(933,94569275457552),(936,9298248963432396005392),(942,684627416971264024),(960,136355281420461),(977,11806208973589243494429),(994,819735405792378934),(996,837749804301860922),(997,864771402066083904),(998,1810637),(999,1562766664964194318),(1000,4464634531228745654297),(1002,14315123807345938333762),(1004,981864992377716826),(1006,1008886590141939808),(1008,1288047087694561297),(1010,1292599620488855608),(1011,86441553801710807428620317),(1013,133605831188693),(1014,138550009200764),(1019,15503655095),(1032,1008908579233275962),(1036,102266125484090),(1059,133605831123122),(1087,123156846411872),(1090,103372086810108639601950742),(1096,15704883368),(1098,133052451061874),(1112,1026942225639678146),(1113,2629919),(1114,2398346975798534291481),(1115,10551947470165694996502),(1116,5801383230797183359292692140400662),(1117,19647110820264355939139598),(1118,1072112597870639041122626953241),(1119,3449209),(1120,1697892797673570336),(1121,1094503917638443206),(1122,26599578134303431016497166),(1123,36574286124867380446691360),(1124,36574286124865180886564896),(1125,12986944725439260139551),(1126,2892063),(1127,1589788262728384526),(1128,4464580488031405129753),(1129,1121530463540412625),(1130,100617260703894),(1131,100617260548153),(1132,309521584070549424160954171448),(1133,129205166981262),(1134,101167351931015),(1135,792347517355601883927392223264),(1136,1058439931279917086),(1137,15839617219),(1138,10551947470165694996494),(1139,1008893187613794337),(1140,8965991420966902775942),(1141,282280554095039643588122443794),(1142,11437526296992653131814),(1143,109962371203209),(1144,15839617163),(1145,15772000395),(1146,10551974489564368805902),(1147,139104596893867),(1148,2629947),(1149,106664977424550),(1150,139103993397456),(1151,127558852821175),(1152,136904701657271),(1153,1139547611231568050),(1154,128655344107686),(1155,3121505),(1156,1139513522008596634),(1157,80273610948694),(1158,7969714099905478328377),(1159,1026921331898531990),(1160,2892097),(1161,1445708812874547232),(1162,1292586425543950368),(1163,871613154393549479221185921039),(1164,29319845736440270149992480),(1165,2842939),(1166,3416379),(1167,1418650926796947470),(1168,37783211917454912755327005),(1169,1134987379708313724),(1170,1139516820946149533),(1171,9335079445721964413122),(1172,139101174341792),(1173,846779546229530781),(1174,15503646890),(1175,36574286156372784414244886),(1176,1540279456910983183),(1177,2629943),(1178,2810167),(1179,16980418780),(1180,3449175),(1181,2810143),(1182,26599578080260235488083990),(1183,309521584070549423609117614102),(1184,106690950599791403847639062),(1185,1292563332980850710),(1186,10588949044705714552854),(1187,1116998272918667321),(1188,127005875388566),(1189,9335079443522806939842),(1190,1117015865104736310),(1191,2892119),(1192,9150593972441799458873),(1193,8523422689432958197906),(1194,16980418748),(1195,106115422945453),(1196,133606032556210),(1197,16309330098),(1198,1139516821147631770),(1199,76473745668175469655556248),(1200,15772115110),(1201,129758144315579),(1202,34758831188952601950732314),(1203,12765583798204147130397),(1204,9335174031210213376168),(1205,1094504467595583658),(1206,3416411),(1207,309521584070549423607439925273),(1208,1094503917571162290),(1209,138555177115772),(1210,1139547611231748312),(1211,29319845722928919699783711),(1212,16980222097),(1213,15503769769),(1214,123708011643033),(1215,123708011634841),(1216,26599578080260235488075790),(1217,66801121396443998319747208),(1218,127558852591799),(1219,10551929467863356932127),(1220,1134992872366907451),(1221,8929061886975671803965),(1222,1135035759427330109),(1223,15503745190),(1224,136904835317790),(1225,9298276039463033012434),(1226,12550545547),(1227,136355281420456),(1228,12282306702),(1229,1035930179481075739),(1230,16711983288),(1231,842274297670213779),(1232,1777865),(1233,8296213655892576140887563882840074),(1234,1135030266030686301),(1235,129206173802669),(1236,1116994424628682904),(1237,287236849089221411937397956634),(1238,770203506942501000),(1239,1135035761374363817),(1240,1116998273120780461),(1241,1116998273120706712),(1242,188022327369750),(1243,571983612040409045366091284506),(1244,1026944424327389378),(1245,2028404384168011861222355525255174),(1246,1896063827473735702),(1247,37783396492986988307562525),(1248,9298275992726473170974),(1249,3088755),(1250,139104597278806),(1251,1116998270905163831),(1252,6715317452202982998039),(1253,129207784136843),(1254,129757406134416),(1255,129207784038539),(1256,1589837195895308344),(1257,139103993348266),(1258,1116992773347287094),(1259,15772115086),(1260,139102985822269),(1261,139104597401820),(1262,7084261359569871495198),(1263,1116999922856960055),(1264,136355885498585),(1265,1445686270402904086),(1266,12684992654),(1267,11585073225236054728730),(1268,106115490046121),(1269,129757875929289),(1270,128108608643214),(1271,9335169527061300125869),(1272,8670960626972128403595),(1273,1693488158186602552),(1274,1693481561116835896),(1275,1139544860908855483),(1276,711652309847171095),(1277,7084252354570109820987),(1278,16980467920),(1279,247615514018863101733507317766),(1280,9298280542513307254996),(1281,1094477526070542490),(1282,139104060407869),(1283,9335110972568355045570),(1284,9187352353150288101545),(1285,138554774413436),(1286,14564253830),(1287,102815948218507),(1288,136905573990569),(1289,10551929440923711389721),(1290,1094498968359362743),(1291,1585320401054203919),(1292,309504657042854804172140847118),(1293,29319661219450040407744537),(1294,127007620407462),(1295,1121529913381945557),(1296,139104597278893),(1297,16926990841650492131688462),(1298,11806479192865420607517),(1299,1013424827337719824),(1300,819742551074037814),(1301,16711999696),(1302,29319698144468883111936022),(1303,869297544769020057),(1304,860241),(1305,13872888358678435471385),(1306,1022417731398590602),(1307,1058448727910523015),(1308,29319698112917294823981078),(1309,29319698112917294823981070),(1310,106114483224733),(1311,10551803340134145040406),(1312,3652752582862803386374),(1313,1053944579668410537),(1314,12765709902292852490266),(1315,29319845736440270149648410),(1316,1359887),(1317,5866758253904959512718),(1318,1544765462205054998),(1319,1292563883072307222),(1320,16926990841650492131721238),(1321,26599578080272879938953242),(1322,8966176086144348250251),(1323,15503999145),(1324,127008761110697),(1325,1585333595798052896),(1326,16712024297),(1327,1040432130579177622),(1328,85767947010076),(1329,1094503917638443208),(1330,1589839395724034140),(1331,12987070831177367224400),(1332,1022612225890252600466699935773),(1333,136905573728425),(1334,1121523865061171383),(1335,4612122915974116999197),(1336,127558852591655),(1337,1544764912113598486),(1338,3579082731495297900570),(1339,1121523865061089449),(1340,702630267856855070),(1341,10551929453568162258970),(1342,2515308503280075497729613917339700),(1343,10588976081698453446681),(1344,1121523865060974759),(1345,1121523315976634537),(1346,136904701354157),(1347,1117015863091470423),(1348,136905574113496),(1349,1139547611231781084),(1350,10552181672741024563231),(1351,8929264565456209174663),(1352,36574286156395326617550880),(1353,15772262545),(1354,11437373169657520209951),(1355,73752592536779443454320793),(1356,1139544312226996437),(1357,9335142501614104477897),(1358,1139544312227045589),(1359,12953518141),(1360,869297544366383261),(1361,1933417),(1362,76473561164708137047490754),(1363,1121523315976503490),(1364,871585959133831136440144814112),(1365,1585381974309797920),(1366,1585396817716772896),(1367,136905037242576),(1368,1288047087694594065),(1369,101167352135815),(1370,1121530462130938039),(1371,116560246309013),(1372,10551947485558790660121),(1373,1094475876803010707),(1374,1059731987518848873676346228762),(1375,12952510521),(1376,1121529913382019285),(1377,1589806406616678432),(1378,8634116660276118233254),(1379,1292583676697788442),(1380,4612208486017445355549),(1381,1139544860908806301),(1382,12618009843415447429145),(1383,106664037671058),(1384,2028466291749552949036331521163270),(1385,36573216146123571549315086),(1386,12618117929806504124441),(1387,849303339624973870246088081440),(1388,10589367913558135283737),(1389,309521584107429388863228280864),(1390,106115422855328),(1391,626472924218563573681246240962),(1392,15772483757),(1393,130302598029450),(1394,3039579),(1395,66498742345056558871937164),(1396,4612203985716957085783),(1397,9335169527061367455956),(1398,1062978719844114637),(1399,15839584425),(1400,1585320401323098183),(1401,12953550881),(1402,1933393),(1403,1693467817221718104),(1404,1049431081818857606),(1405,8707872130618105692316),(1406,11806353092076122865689),(1407,127008761258182),(1408,27808651491841852848709646),(1409,16980467944),(1410,139101174235293),(1411,15839338695),(1412,1933513),(1413,136354475475033),(1414,106115489833105),(1415,106115221397649),(1416,9335115476168116551868),(1417,37783211944482009621430304),(1418,37783396411922745173434393),(1419,127558852821161),(1420,8929066404872709161106),(1421,29319845686869884500394006),(1422,86441553801713007995387935),(1423,136904701427881),(1424,15503851721),(1425,106115154387104),(1426,1139539910891774106),(1427,10588994098295986184221),(1428,1139547061408727245),(1429,1094477526137757862),(1430,1139539913844850889),(1431,65289816507427531120648328),(1432,8412710713539151020189),(1433,18136064199188363872485390),(1434,136902151209143),(1435,8265010643666361106462),(1436,37782916796570231252451357),(1437,8929061901822569136274),(1438,3579060207452397232153),(1439,12550774926),(1440,1044962122311344322),(1441,9187505488733100589209),(1442,16711999569),(1443,136902150979737),(1444,76171514204269013838307544),(1445,76171514204268464082493656),(1446,1135044011537137865),(1447,1058470171877130378),(1448,16712040679),(1449,11409694859),(1450,1139539913106604205),(1451,11806479192865622130720),(1452,1094477526070108243),(1453,1089974476467519658),(1454,136355214311597),(1455,34760196396652087829258272),(1456,1139539913106366621),(1457,1121523315305275561),(1458,16712040617),(1459,1139547610426310825),(1460,626468692683033502652609085609),(1461,7121294492848293650486),(1462,8966176069101918019757),(1463,1094498968963309715),(1464,616563959642325039907743424544),(1465,10551785325185745502233),(1466,1094478076094898330),(1467,6383294111765278867592),(1468,139104597016749),(1469,1116992773347090489),(1470,8265123232005697019962),(1471,15772287149),(1472,846779544618852499),(1473,8296213655892576140887563882962958),(1474,1139547060938997977),(1475,14020088512500852293692),(1476,1008927827197239452),(1477,93696068076206599713513494),(1478,10551929453568162258958),(1479,1121529913046376658),(1480,900812295659192457),(1481,114362162716832),(1482,1094477525197996179),(1483,12987052816778589241376),(1484,1544798451580682290),(1485,1121523315305160857),(1486,12618090910408166268950),(1487,12618090910408166268998),(1488,309521584070535900715876286496),(1489,8965991421517195616390),(1490,284753715345052483775252078606),(1491,4612095886679368613917),(1492,626472924513747514806054297794),(1493,16926990841650492131713038),(1494,70126110248358183530201282),(1495,136903694753961),(1496,9335174018565091754189),(1497,9298280542513239957673),(1498,136905439584425),(1499,37783211944479808718872593),(1500,12765561280206010277917),(1501,116009685147786),(1502,6715331001493094449206),(1503,981863890114265169),(1504,129205167079578),(1505,7158106907954941935754),(1506,1094503917571096746),(1507,14020088505352482938909),(1508,125355869692072),(1509,9335174031210079535316),(1510,1058448728715944075),(1511,123615100291544634567647238),(1512,11806479223652350337056),(1513,114859759342597481028821024),(1514,8412728729037172129949),(1515,11806208973589042167833),(1516,1049465169229701254),(1517,13651153631026661310546),(1518,240186967199489069562191880209),(1519,29319808829438023770046493),(1520,601707171482019217629267410998),(1521,133605831155925),(1522,106115221414033),(1523,15772287181),(1524,11141259399),(1525,15503540393),(1526,7121294495598012334134),(1527,103367400738063698075312153),(1528,544755278406032920444406988938),(1529,869296444452053046),(1530,10551947455322220896270),(1531,711654512695975969),(1532,68916815340717699916611740),(1533,571996609764109550677930729494),(1534,1089973926375932043),(1535,1008921229120831632),(1536,873796744135131270),(1537,133603750527158),(1538,9298167905236373741599),(1539,127005942538390),(1540,873778601589293190),(1541,15570673806),(1542,8043645190835213647905),(1543,11806208973588706598929),(1544,1040450824424702118),(1545,139104865853560),(1546,111829918476942290041921591),(1547,15369437304),(1548,11437499272096421175334),(1549,127008760971407),(1550,14020088512500852424796),(1551,8412539550912639869078),(1552,12654858277971051143182),(1553,136904701657254),(1554,136905037054153),(1555,1062978719977930920),(1556,129207784546474),(1557,12617969311018801094687),(1558,1008911880251637793),(1559,12987070831177165439005),(1560,9187577560622870315190),(1561,129207784284330),(1562,8929061901821495361671),(1563,26296202859679909463449614),(1564,15302230184),(1565,846779545692659851),(1566,106665245892778),(1567,106665245892781),(1568,128657894080601),(1569,94569275572254),(1570,105564660367424),(1571,100617260572807),(1572,1135043461848514738),(1573,7084265876919165919265),(1574,1135037413930442924),(1575,138554170474668),(1576,873793446607052946),(1577,102816283992218),(1578,1116998273120755879),(1579,127008760971398),(1580,1094503917571063974),(1581,1094503917638443174),(1582,12416532649),(1583,1042415336882693115867868577814),(1584,9335142475223409205418),(1585,139104865796269),(1586,842273747041968275),(1587,139103993348269),(1588,16980467793),(1589,138555177124009),(1590,123159598211216),(1591,871585959134110364018242494496),(1592,1044960472976752834),(1593,8264979100320718872634),(1594,139102986395821),(1595,87420973473808),(1596,309521584107469915760302956561),(1597,1585320401054203921),(1598,8929070911221920907410),(1599,1135026963334570077),(1600,1139547611231781052),(1601,51989713904173907562283144),(1602,1058470171877269642),(1603,129207784521915),(1604,8670996642024111169696),(1605,7158165463545855164550),(1606,129205167136937),(1607,136902151053472),(1608,1135034661996953771),(1609,15503310983),(1610,15503999111),(1611,11342585991),(1612,842260001535959070),(1613,711649015205322782),(1614,1237127),(1615,1026921882392559784),(1616,1139536614840287388),(1617,76473265980763713637466300),(1618,15772434605),(1619,134700644655253),(1620,15906218150),(1621,708177872841491411418101317646),(1622,128655344214185),(1623,1094500065320698015),(1624,8523422706478140170434),(1625,15503990985),(1626,16980189357),(1627,128108608643242),(1628,1062978720179396781),(1629,139101174431917),(1630,139104597401788),(1631,606655908033303576105819775126),(1632,1094503917571219657),(1633,1360011),(1634,136904701657257),(1635,129207784415405),(1636,127008760971399),(1637,8043492070650799079567),(1638,1117018064598524077),(1639,7121294485151041167390),(1640,9335079425928473149594),(1641,9187347845151808798750),(1642,1058472916629209118),(1643,15637749902),(1644,37783211921949165929889821),(1645,12550660235),(1646,1044958271201542233),(1647,128658095571111),(1648,136904567423128),(1649,6443155486),(1650,1121502422637977753),(1651,716156463526002742),(1652,76473265944725569829961884),(1653,123159866613912),(1654,106114214731921),(1655,1058471269778129038),(1656,9150454358654328348824),(1657,1134986279256858705),(1658,702640713217220636),(1659,128656820617382),(1660,601696894284350885131875041344),(1661,119860794843274),(1662,1058465770743595146),(1663,15772459226),(1664,229),(1665,933474495296642634549762899982),(1666,1117022465262280871),(1667,1094475325906346131),(1668,7084252339176946802713),(1669,13020389515),(1670,87971601760395),(1671,139102986281117),(1672,58337459954917691727519774),(1673,1585320401322639375),(1674,1026927379212468366),(1675,136350985945208),(1676,1135040155125456982),(1677,15772000422),(1678,1026926830597660840),(1679,129208187379883),(1680,9298276039463032807607),(1681,136904701575352),(1682,623996742166819330510323900585),(1683,1139547061408465069),(1684,15235121320),(1685,125355869667495),(1686,9150566931049000927325),(1687,9150404784419448447030),(1688,129205636923579),(1689,986394983572783259),(1690,981884780364947479),(1691,1094478076094898346),(1692,1139547061408858300),(1693,103367622207080622914215958),(1694,101167351849095),(1695,6899915550115360989323),(1696,100616723685511),(1697,1032515441575152628214060523546),(1698,711637466842644509),(1699,127005942538418),(1700,133606166216734),(1701,127004197142558),(1702,129208119943337),(1703,123708011520153),(1704,16980582593),(1705,127008761110662),(1706,11437499272096421175318),(1707,124806986301610),(1708,1121521114201645228),(1709,94569275523096),(1710,100616656593046),(1712,9298276039463166902440),(1713,981870484633411611),(1714,86446239585456102966550542),(1715,76472675437228434505547921),(1716,11544100999),(1717,11544101003),(1718,3039519),(1719,1409192),(1720,1139547611231748280),(1721,564566852506422559702533677195),(1722,136902151184556),(1723,124809670983889),(1724,1099011915513651410),(1725,702645114417979425),(1726,15436447912),(1727,1139516820207952017),(1728,544755279439118145865691332752),(1729,711654509138894875),(1730,86446239720617418101612566),(1731,837756402310529047),(1732,1008885483583037465),(1733,981886983952621703),(1734,11437373169657520111647),(1735,1062944631224893501),(1736,106115489849489),(1737,10588822941716789379103),(1738,1053965467771215905),(1739,136903694557337),(1740,1121523315305357481),(1741,138555110088899),(1742,127008761233591),(1743,11409809553),(1744,130307631538349),(1745,5903665248452677296264),(1746,11806461196059701379097),(1747,1067459776865476778),(1748,123315045737123898500644930),(1749,129207784661131),(1750,837770698042949747),(1751,1044962122311278786),(1752,14027382918),(1753,73450582451795925199634585),(1754,136905574113464),(1755,127008761127081),(1756,1121530462734844057),(1757,1121529913650503849),(1758,15571099793),(1759,100061598367774),(1760,864776900026572833),(1761,8634098644228005576842),(1762,113643491624268673533354039),(1763,15436636294),(1764,6973711525362110013470),(1765,1058471268301734047),(1766,65289853400915678606860424),(1767,94569275555868),(1768,1139514620849135674),(1769,111829881506892948957519927),(1770,138554170474685),(1771,1135035763588341853),(1772,5111711971772919562675227693629588),(1773,864778000343506977),(1774,309512515282083774287235506190),(1775,127556302250144),(1776,6862891410292029530143),(1777,139104462839981),(1778,1139535513248047272),(1779,10551974491763392094230),(1780,9335169500120178032760),(1781,1094500068407738536),(1782,9298140900131283918875),(1783,828762947891486873),(1784,106115221364881),(1785,1008893188419747873),(1786,7158165463548002771082),(1787,864774697848676383),(1788,711652310518341665),(1789,119858311528538),(1790,711654513232846881),(1791,106114483200145),(1792,684626314707779617),(1793,116560246276245),(1794,9298275989428407902297),(1795,136349643186265),(1796,9298275991627162722397),(1797,871585959133813122041635364896),(1798,1121502421430018193),(1799,711652313672720417),(1800,1035911483689214039),(1801,828760749270958200),(1802,76473745663674071198998696),(1803,626472924476808986261361860760),(1804,284753715345052498618726211606),(1805,8965959893569615552647),(1806,138554170466473),(1807,1053948428026060816),(1808,8043618171433854951451),(1809,55616491367525793297227912),(1810,86446239585456102966550550),(1811,9297861653862831333457),(1812,9335115473969026138268),(1813,16980246701),(1814,1139544311757291745),(1815,86441406101644783734988825),(1816,16376553667),(1817,1116994972370542650),(1818,1117015864434294873),(1819,9150454359204419666040),(1820,10551803339584254976022),(1821,22951780374),(1822,1040456873416163496),(1823,127008895238312),(1824,128653061988441),(1825,1035947771532107803),(1826,15385147566806989758493),(1827,126453501124623),(1828,106115154411680),(1829,1116998822742302880),(1830,136352395354272),(1831,86446682442476294964969504),(1832,1135030259722166361),(1833,12987070831177367224352),(1834,1053970418392989865),(1835,8264843959342521901081),(1836,9150233644879191466009),(1837,1035947769452044381),(1838,1134993977180651535),(1839,106115221528733),(1840,11584825526706189361181),(1841,11585118260681968443421),(1842,106115154313369),(1843,1135037410910355612),(1844,1117015865373171770),(1845,981871590654828571),(1846,12282306699),(1847,15771771019),(1848,864778000075071521),(1849,1008911879848984609),(1850,284755528844466903997535723542),(1851,6899798441129537486876),(1852,8412584596256037535897),(1853,1058448729051447443),(1854,1035933478015475745),(1855,58034269170230913495998497),(1856,55616823408919120069157009),(1857,71032730672954526699438214),(1858,103372086837060417840930838),(1859,10552573517243143675926),(1860,13872496542762008059929),(1861,12282314921),(1862,309521584070576447957808676896),(1863,1035913684591321149),(1864,9298023790046486437952),(1865,2535600816706162261670368614023197),(1866,133605830647955),(1867,1008889889078911009),(1868,139103321989277),(1869,102816283836555),(1870,614076899472173896322188918918),(1871,1876176),(1872,11437814554856864014358),(1873,11437733490063571353655),(1874,623996740321928747606865051800),(1875,534854175943384603354314457224),(1876,1139539913509388492),(1877,11585073224686030372890),(1878,702640708787601423),(1879,711654512695713825),(1880,12765561280206010277919),(1881,1008893188151312417),(1882,1053965470992179231),(1883,8043645194133748531233),(1884,8043645186437167136801),(1885,1053921484151988257),(1886,1053965470993203233),(1887,8043492070646436339745),(1888,864778000343957537),(1889,10551947467966604615705),(1890,1053947876122304545),(1891,10551974489564368805905),(1892,571996609764109550677863374870),(1893,878307482668359705),(1894,1053969320357871799),(1895,7121262959953581621264),(1896,136903694672041),(1897,124807523049625),(1898,1053965470993154081),(1899,1008911880251736097),(1900,16980467913),(1901,9335147006313444819122),(1902,94906506713487256108621874),(1903,1933507),(1904,1026924081684218010),(1905,15503335559),(1906,873801142584434822),(1907,73449401725068868234485894),(1908,873801143523885190),(1909,96722736412686113875361824),(1910,76473745596118427521196226),(1911,9150593953745940783137),(1912,8264961087019841667105),(1913,139103993151675),(1914,1094478076094898315),(1915,1392655),(1916,1292580927314640918),(1917,69519949954283538628214798),(1918,123708011552925),(1919,8671019177616581804241),(1920,11621863147636018077725),(1921,1121521664494346412),(1922,12765664862997775466522),(1923,1089998115027861649),(1924,10551803340134145040398),(1925,1932097572362125344),(1926,86871620378763),(1927,547232367410423296172934414472),(1928,11409809547),(1929,113643639274792352479641625),(1930,123157852938387),(1931,26297162157915291007500302),(1932,1121529363961831649),(1933,1044958269993123911),(1934,16711811241),(1935,284752505349182113926925770781),(1936,9187505481585603715225),(1937,9187505471138766872729),(1938,225331384312115152915699851293),(1939,16711999683),(1940,7084369463005371957271),(1941,119860459298963),(1942,792349332072929274772731658272),(1943,136904701657288),(1944,9335110972567818141884),(1945,106664977424553),(1946,136902218277033),(1947,10551929459065653248025),(1948,824251651145728134),(1949,708148856186404516949664170001),(1950,708169711669759217893015543836),(1951,106115422724241),(1952,12987516684791362224160),(1953,1058472921260318806),(1954,936836693692129415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088310,get4 s2088310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e26afce79071d 0x336c141829d1786 0x1ebc0ac8d9f0132 0x20a40ed81cf0f1a) (w 0x1074223885d1abe 0x6ec430883d0d12 0x7840e38ce2883b 0x317412c8c908d13)) (q (w 0xd8c1b383911787 0x1a24414838f1a3a 0x10743b481bb10c2 0x39241898ccc883b) (w 0x144013838f0722 0x10760dd8861083a 0x20a40ec86ff0f19 0x2174700874303c6))) (q (q (w 0x7142014689883a 0x1d0c29087af037e 0x1eba201c689083a 0x100c41481cb00ae) (w 0x28ba02bc41d0e86 0xda433a44038636 0x1a262bb85b8883b 0x110603e84410169)) (q (w 0x3ba0cbc0e9032d 0x3d0c2c840ef890e 0x218c43285a104c2 0x3c7424b8aaa890f) (w 0x15c63a867512ea 0x9841b18c3c8dff 0x2aae01983c6945f 0x184a648c3630ce9)))) (q (q (q (w 0x2a1461f4ccd8646 0xa6c121829899c7 0x1a640ff8adc8487 0x39e613689d29c03) (w 0x32c649385091961 0x3d1e0138e7910c9 0x21a42b9883d09cd 0x182c5a68aa689cf)) (q (w 0x139c1c08869107a 0x21a42b98f47107a 0x32444a387148703 0x9c2b78c3d068e) (w 0x139e2cb85fb107a 0x139c41e8daf0b71 0x9c136859117d6 0x16d46d38c4e89cf))) (q (q (w 0x34642738864954f 0x218c7a3886b0702 0x15347a1854a8703 0x2d9a1c0c0270702) (w 0x16743168d391162 0x15342a5857711fa 0x114622886b089cf 0x19d41c5825908b9)) (q (w 0x30fa22ec02706ce 0x11740138367107a 0x23f6136886488bb 0x2d36013883d187a) (w 0x346650888b11e39 0xbc442e8ac30dfd 0x15fc6b8860d1a32 0x20a44308057107a))))) (q (q (q (q (w 0x10c45528f408dff 0x137431285b71612 0xe0c35986eb138a 0x15c41e86ff128e) (w 0x1174414838110c2 0xe0a37fc027068e 0x21a44a385b508a2 0x1bfc2ec85e90c42)) (q (w 0x15c5a683470cea 0x114622e88290702 0x114422ec36b187d 0x119a228c027107a) (w 0x119e23d84d301b6 0x18fa269c6b70d0d 0x9c648857711fa 0x151c663837c8d0f))) (q (q (w 0x11441c0841d10c6 0x10764328687004e 0x9b420e82550531 0x10765a6802710ca) (w 0x2a9a343c5471b5d 0x1a1c43145cd8b9a 0x114420e85b90b9a 0x9e013883d0702)) (q (w 0x25ec14e8a1d1555 0x30e21c0cc3919be 0x17f460a441d86d2 0x1a540838c2b1aaa) (w 0x1b6438389390dba 0x237c415445188a6 0x165c12e85928bfb 0x1a1e1ac8bc70666)))) (q (q (q (w 0x1ade24c849b0d81 0x2e7237fc7131465 0x127c46fc52f129e 0x251e2ce8ce891fb) (w 0x26ea4e2c5db1591 0x93400d827f05a2 0x4ac1c380bb0252 0x151c5a740bb8352)) (q (w 0xb460e087a284ff 0x285205dc0bb0705 0x2cac11e8bbb0a92 0x29fa4ddc26b04da) (w 0x3afc4154a3388a6 0x22ac275879894ff 0x208417d880a954b 0x1ef45298804954f))) (q (q (w 0x2b0e0a287989557 0x17f64098a7f0bf9 0x2b2641b81c10f39 0x3b0a595cdf71059) (w 0x93401f4b27964e 0x9841b1870a807f 0x24d46aa470b92ae 0x2d3607d89358926)) (q (w 0x50c48f4c918942 0x24cc5ab491f9cc6 0x3ec47e49339aaa 0x20543b0881f19d3) (w 0x11b422f4d199026 0x20a22fc493092a 0x34c5c0405f80be 0x40e08981028107)))))) (q (q (q (q (q (w 0x2eaa236c0d91995 0x24aa5c0c2f9038e 0x9c461d492b86da 0x332e18a8dfa9877) (w 0x3c3a6d3c6c91599 0x3be45c641898312 0x263c6e34df7820e 0xae615c821705ce)) (q (w 0x12426e3c7070b85 0x19cc15c4b999732 0x15f430942b985c6 0x7243b94e638962) (w 0x2caa75fc7b91102 0x39c43b687b3038e 0x3b0e24f87309ce3 0x20a2787c63b0d6d))) (q (q (w 0x3d0641a87018e02 0xae47a1c26b0531 0x274c44f42b985ce 0x3a7c29c844885cf) (w 0xede1d983b70bc6 0x243c11e88f3113d 0x9ac5a983b71e86 0xc6467043b78572)) (q (w 0x340468e490f933a 0xe2c19b8e8b1d3f 0x3d1e13685909e87 0x34a42ac85671119) (w 0x3d0c170830f023a 0x8bc64f42e18e16 0x3d0e17082e912ae 0xb847a18d471119)))) (q (q (q (w 0x156447f888c85c3 0x1c2c61c4f438aae 0xb861708f43061e 0x231a7a1ccbb193d) (w 0x2bcc7a182f10bb2 0x13747a183111616 0x25544f486290c5a 0x174426687209e87)) (q (w 0xc3c47d44cd8fd6 0x238c1394f49845e 0xc3c661829911f6 0xdc46b74f4b845e) (w 0xb847a183711e96 0x128c71888fa9e87 0x188461c822f061e 0x30e27a6c55b06e2))) (q (q (w 0x3d0c7a689e90ab6 0x169444f4f4f85c2 0x3d0e7a18f4f1b42 0x186c3e68b110a31) (w 0x16a4314862d090a 0x3d0c44c885506e2 0x37a47a68f4a9133 0x2c444f48d169623)) (q (w 0x22661708f431132 0x381c71788cd185d 0x1efc0e188690ef2 0x3992466c8790a46) (w 0x172c3a988cd03fe 0x1efc27981430386 0x345a466c8790a46 0x2f72588cb23147a))))) (q (q (q (q (w 0x1d4c3bc8e070872 0x2c440dd81f903ea 0x1efc43488cd0f3a 0x172a466c8790a46) (w 0x7a43a987bf02a6 0x138c58881bb03f2 0x22bc1708821119a 0x138c2e54b119132)) (q (w 0x2334588879d0296 0xb844108899115e 0x22b2591c7530376 0x1b9422985d914d2) (w 0x2c2c7058bdf176e 0x2c8c3df81ed10d2 0xd6446684e30ea6 0xb844108b110f3a))) (q (q (w 0x2c8e0dd8899115e 0x32c23885bf0569 0xd642718bdf1626 0x7bc53a87be8197) (w 0x52c27181bb1646 0x22bc4668b110f3a 0x11c617088211132 0x1782591ce651615)) (q (w 0xb545918c2f0196 0x1e740a588af06b2 0x2f92065c2e11042 0x1de43a987bf0622) (w 0x32c0ea81d90386 0x2334588879d08e2 0x22641708821115e 0x11c60dd8e648197)))) (q (q (q (w 0x35ec6fe80990171 0x392205cc1bb08e2 0x11c60dd80b9147a 0xc3c2518d9b11f5) (w 0x17866b7830f845e 0x1782466c5db0b89 0x206a2f0c2e11132 0x20741328299047a)) (q (w 0xe42588c2e10bc2 0x99444f4b2383da 0x2ede14e829b047a 0x346a5eece4b0366) (w 0x1ee43dd8de9847a 0x16dc6d0889e9c17 0x1b94296843116fe 0x21470588e50cca))) (q (q (w 0xf8a472cbb717ba 0x26946558dff03ea 0x226417088e509c6 0x2edc04284c117ba) (w 0x28f463f88e487c7 0x11c42f08b1107c6 0xf8e17088990982 0x8f414c826510e9)) (q (w 0xa444cb447190e6 0xb8444c830f0716 0x3e46ff8e86861f 0x19b43b987b91c9e) (w 0x2e2472c52b0dde 0x239205cc1bb147a 0x2e424e830f0622 0x226406584710a46))))))) (q (q (q (q (q (q (w 0x116a187c86305c2 0x23ec17883111c0e 0xc3c6d0823d131e 0xb8444c80b90196) (w 0x17e41fd84da861f 0xaf417785d501a6 0x1ba455643fb88ca 0x26142b78605117e)) (q (w 0x263c47d82f10066 0xfec783445b847a 0x88404f8dff18fe 0x330c6d084dd08b6) (w 0xe3c0d98265131e 0x8f414e82990512 0x23ec1888e070172 0x2d7205cc23d131e))) (q (q (w 0xc461328299047a 0xc3c05c8b5d113d 0x32c1f182e11132 0x2ffc4d3889e8173) (w 0xa4458485b70156 0x8f44f283130722 0x2e459a82890532 0x1e7c78487c08173)) (q (w 0x37a444140cb9046 0x2e9a05cc0b91102 0x16442c7825d07da 0x21147a4887e861f) (w 0x127461743e38172 0xc4c4878c9e87f7 0x2e4724445b8172 0xf8c05c85e088cb)))) (q (q (q (w 0x540fa811887c7 0xdec33982ed036e 0x26647a58f491e9a 0xc4c22d89e9045e) (w 0xb8405c846507c6 0x36d425783228173 0x88c35d85eb143e 0x116e113867e87c7)) (q (w 0x2f22232c08d0e75 0x12d4309447184a2 0x332462b45e18632 0x8141c84673847a) (w 0x26844dc84ba8cff 0x36d46918a2b0902 0x1fdc3fa86bb9a02 0x226617c82f10242))) (q (q (w 0xbc444c87f7100d 0x124a44cc2f90612 0x27a624f88e581f6 0x287e1308f030715) (w 0x30e2556c29b1a3a 0x15fc02d4a439486 0x2e9e72286669623 0x386a15cc2b905d9)) (q (w 0x34a44ac4bb78062 0x280c144847112b3 0x1f025eec2510576 0x69c3d8877d1a86) (w 0x1abe35686af0cca 0x20e40d38d430ccd 0xe0c3d487871056 0xe8450a46af8d5e))))) (q (q (q (q (w 0x2dd2655c2150432 0xaec17582ef17ba 0x332619d8d3297bb 0xf72255c4ab18e1) (w 0x12742954e07847e 0xae615c82e89c17 0x45a11ac235062e 0x2343a941178ab6)) (q (w 0x25664ac8bc88ab7 0x386e368866d0355 0x1cfa1c4c31b0711 0x3abc3c387a9037e) (w 0x59e0b38e769c5f 0x30ca2e8c5e90ba1 0x7fc1c44e4584ce 0x39262818b288713))) (q (q (w 0x3c42685c0111a15 0x3c9c22d4e4b84c6 0x38b62ab8e2c88b7 0x11d2732c2251e41) (w 0x3c9c67144759e4e 0xffe68083fe99c7 0x2d0273bc3671e99 0x178c5a44b418aca)) (q (w 0x328e4aa8ca29693 0x172a18ec31d1411 0x8945b445cb839a 0x2da62b28dae9413) (w 0x324268ac2291a29 0x3c9c1f14c9185fe 0x3261cc80c887c7 0x139a096c1f30259)))) (q (q (q (w 0x88c02744e78aae 0x7ce0f98d72809f 0xc72123c20b048d 0x894306431d8446) (w 0x5860b081f28c1b 0x12520f9c31b0011 0x15cc02d4d73877a 0x28ac1f18c4c9b5f)) (q (w 0x15ec2a443e396a2 0x3a1e56b8490989b 0xd044fb84670ba9 0x1274463446786ce) (w 0x3c461b58d2893ef 0x320274dc16b1d35 0x3c441dd862b0832 0x10662f4857b0af2))) (q (q (w 0x382a4eec9dd0f49 0x2f431b4f219222 0x3d2e0a587909e87 0x310a7a6c51f0171) (w 0x1eb42db85a11e92 0x1eec05c81f10a76 0x1e327a7c0b903e2 0x6ec5fa81fd1e7a)) (q (w 0x3d246808d609e7b 0x25bc4504f519b36 0x1e5c43988a30ee6 0x30e24b7c863114a) (w 0x25bc11e898f1e92 0x7f41018f4d1ea2 0x25be05c8d011e9e 0x1c2c1888ecd113d)))))) (q (q (q (q (q (w 0xc4605c853b12de 0x1c2e05c853b13fa 0x22fc3ba84a115ed 0x3e43b5496f8cd2) (w 0x80c0dd81a91e7a 0x189c73b862a95ef 0x3d3457b896f0bb2 0x14dc29d8f4f0406)) (q (w 0x219438583110172 0xc4638588a90e16 0x128407c842d1279 0x1cc43a981bb0e86) (w 0x7f439981450406 0x3d3c188808d0e8a 0xc4605c82051e9a 0x1c2e3a5808d1885))) (q (q (w 0xbba4b7c9e5071d 0x34ac004811d0232 0x33fc0074af78026 0xc447264cfd99fa) (w 0x1ec446687be8623 0x384c69582e8919b 0xc4418985fb182e 0x36be5428dae9c27)) (q (w 0x14fc4dc85eb1569 0xb1c70982910b6e 0xe2c05c85fb182e 0xc44189839105c2) (w 0xb1c08c82ea858f 0x3ce404f8011001a 0x25fc33f839103e2 0xc441898d3d0172)))) (q (q (q (w 0xc441898390858f 0xa24163829a85c3 0x36ba163c311166a 0x14fc2dc43139e4e) (w 0xc4405c82e114da 0x2e42bf8e128173 0x1db205cc2c70622 0x1e92163cdfd1cae)) (q (w 0x2b0c53a42e18172 0x273c4eb431190ea 0x295c67e453f990a 0x29b62a3897f994a) (w 0x23cc2db8cfb0b25 0x1e6255ac5a104ca 0x6ec75a81c3147a 0x20741b48c3e9587))) (q (q (w 0x21d453a831102a6 0x186c3cc4311909e 0x2b0c1888dd709ca 0xc46441884f10ea) (w 0x131a4e8c9d11ca5 0x10342db47cf8f9e 0x1aa4404459f8b3e 0x2b0e44488af0ef6)) (q (w 0x5d40b78061033d 0x5d66ec819880c3 0x2cd63b083091041 0x90a60bc1f51479) (w 0x38840d34daf84ca 0x3404f4d659aca 0x3bbc41b4dd9800e 0x27764ee87be9c27))))) (q (q (q (q (w 0x3aa2553caa70fdd 0xf64224459f8b3e 0x16d42dc85a70dea 0x12042fc4e21873a) (w 0x39360dd8a3c8903 0x395e16b82911515 0x16dc2dc85890c7d 0x23ec2c486609cef)) (q (w 0x19861d1822f1d16 0x88c2a48cdf1589 0x2b1604288f491f7 0x36266c487e10e8d) (w 0x1d4c377866d1d8d 0x31be3bc81c918de 0xae016802b0539 0x26243c2835f1045))) (q (q (w 0x1860308198805b 0x16521b0c2cb06c1 0xcd24c4c58f022e 0x114c15684cb1236) (w 0x171c15289489d8f 0x3b362de85430a96 0x3bbe40081070f71 0x2eb2025c04b165d)) (q (w 0x9a23fc47f1162 0x1d1a028c0510172 0x37043c8882d03ae 0x16944d38c8083af) (w 0x151c5418988975b 0x43c04e803a9507 0x36c06c89029b83 0x1d6418487be9e73)))) (q (q (q (w 0x1df41a68edc9e7b 0xd9c1b68ec09e93 0xd042448e029e9b 0x56c64c4e038332) (w 0x3b042888acb1c06 0x6ec7a6838f1ce2 0xcec571862c9c07 0x14cc29c8c5d016a)) (q (w 0x34c06781330262 0xcee006804502b6 0x1eb4571cd310f75 0xcdc62e81309e9f) (w 0x1eea19bc0d501a2 0x3d3c19b8f519782 0xcee0228c990676 0x3b5c3d6836d15c5))) (q (q (w 0x1bcc0dd8e030676 0x3d4219dc2231c06 0x3d3c1be833702b6 0x326438680450446) (w 0x37f219bc33b0376 0xcee3d98e7106ca 0xd8c33f8bc31885 0x23845f587b88cff)) (q (w 0x3b046e487bb0656 0x3d3c7a6833b0cfe 0xe3c1b18c428677 0xa4433d467f8e1a) (w 0xcec33f8ed71886 0xcea33fcf4f0376 0x8fc14f4337866e 0x19fe19b867e853f)))))))) (q (q (q (q (q (q (q (w 0xcdc33f8dc91e9d 0x25c0218b76866f 0x80428584aa8cff 0x110602284470882) (w 0x11fe2b9847f1695 0x1edc3d689271a92 0x84426982b28de7 0x271426385c1018e)) (q (w 0x1efc3d88453119a 0x1b5416a83030f5e 0x1efc5c387230e5e 0x84605c87a906be) (w 0xe0c2b78dbd1d5d 0x22fc10882b38c02 0x2e1c39687290d6a 0x2e43d4835f1382))) (q (q (w 0x352c3df87c10efa 0x13e44938bd50de6 0x84626e87b70f5a 0xc0e5dc891b13cd) (w 0x1eea269c2ad137d 0x1edc2dc853d1912 0x18043d4856f0f5a 0x134c3d389c10566)) (q (w 0x2f543be82110f4a 0x1cb435a84f90f62 0x1ef45c38729117e 0x352423f87bf09ba) (w 0x1edc3d689270f82 0xbfc4be87588567 0x1efc3d282f113ba 0x15bc2cb871689f3)))) (q (q (q (w 0x1f422e0c5b90b6e 0x14f42e046f388a6 0xd1c1af87a9071e 0x1efc4e084f90566) (w 0x8446a487bd08fe 0x1df449387c109ba 0x1ee43db87ad17aa 0xace6bb89fc8423)) (q (w 0x1434284889f1d52 0x2c043dc447f89fa 0x249a27cc8730f2e 0x89418d84ad0096) (w 0x12e28685090a22 0x37ea27ec34d0f31 0x37ea2e0ca211422 0x21c430689b90cde))) (q (q (w 0x17062e085ef1082 0x11fa306c2031251 0x147c42088711962 0x2d42d4805e8cdf) (w 0x14d4286867b0166 0x164a02fc5110a6e 0xfb43de825d1db6 0x114c3dd8333054a)) (q (w 0xd347a484c90896 0x1e9c3d48bb90296 0x1b5435084dd0efa 0x13242158bf48cf7) (w 0x132628887988857 0x5b238bca9b0f75 0x11b419f416d8106 0x3aa4427446d8686))))) (q (q (q (q (w 0x62c1a047298746 0x47a0c5c133156e 0x20c0b682e3193a 0x16da041cb2f0316) (w 0x20e041816d8c4a 0x60c1c180e11219 0x52c1a686ad0cba 0x1ea404187a70cf6)) (q (w 0x137428f87af0efa 0x14cc29b85350a12 0x148402f8e2f0cde 0x142459740838a22) (w 0x38628885330a6e 0x944695828d0b6d 0x255429a829d0536 0x384288829b024a))) (q (q (w 0x13243858bf481c3 0x9444eb8e2f0cca 0x2cbc14d8261053a 0x144428485370a66) (w 0x17c04180e10a42 0x255423840838cde 0x31120c5cb2f024b 0x1ab40c583470706)) (q (w 0xa6c12882610106 0x38459782f1053a 0x38bc29985370a12 0x20e288852100be) (w 0x11fa070ccfd1121 0x47c09d8ab71a8e 0x20c6ec8ea7005e 0x142429b853300be)))) (q (q (q (w 0xa620c5c5210a22 0x27c033818b05ca 0x3764753802f023e 0x1424288805f0106) (w 0x17e29085330a6e 0x19e0a28d830f09 0x16e2041c989109d 0x17c1f4818b8a6a)) (q (w 0x1564394892680bf 0x249a171c50d0a3e 0xb8c23f8d010aca 0x1594425405f80be) (w 0x7cc08f8ea685c7 0x260c49480b90026 0x1444290818b07d2 0x17c02585330a12))) (q (q (w 0x204a025c9270a6e 0x12a0c5cd6300ce 0xc6c041404b9a02 0xe7c08f80ef026a) (w 0x12c1d1800b002a 0x14cc29b85110a42 0xe3a025c05f0172 0x17e29a853702da)) (q (w 0x1e6c40f88990f45 0x131c22988350eee 0x19944b686ad08fe 0x1440338d850cce) (w 0x148402f8ec109ba 0x19e28f85110096 0x20e44a840f114d 0x1e620b6cac70349)))))) (q (q (q (q (q (w 0x4f40a28dcf164a 0x20e041845302da 0x19c04184870ce9 0x148402f8ec109ba) (w 0x2cfa033c5110096 0x1b7433681a7010a 0x51407a83cb08b2 0x19d44338769124e)) (q (w 0x1e3442f87d300a2 0x3b0426e883d10c2 0x1444025852100be 0x2a6c3ba405f80ce) (w 0x3e43b88767124e 0x12c29a806700be 0x1c5c108404b8a3e 0x148429a851f0096))) (q (q (w 0x249c54d88748097 0x14d402588711082 0x28242a6404b8a3e 0x8cc4c7892707ba) (w 0x894286850908fe 0x14d4715404b8096 0x147c0258e2d1bd6 0x187c71884aa80bf)) (q (w 0x14d428685090b6e 0x12e02f804b1c5a 0x322a02fc5e91421 0xa944758ab3016e) (w 0xe1476e82771e1a 0x1e741a68711157a 0x2cd444b885510f2 0x199c48e8643050a)))) (q (q (q (w 0x14450986650d5a 0xbe41788ec10316 0x19e18483050602 0x2dc481889311d5) (w 0x2acc17481191776 0x3b7413b8f0d054a 0xd343888abd070a 0x1ab4333891d0c86)) (q (w 0x20e0288a130cca 0x207c05bceed0cf1 0x3d60258937101e 0x20c3c580b70f35) (w 0x62c025893701ea 0xc1418082f91d82 0xbc4290851f00ce 0x20143fa80b68107))) (q (q (w 0xb5a05bc04b126e 0x20c43b8e5706ee 0xbc417c8067016e 0x19e290851f0096) (w 0x13ec3ce82d11041 0x262c31582d70bb2 0x12c0338383068e 0x19943568669117e)) (q (w 0x147c0c580511426 0x1252033c5211d82 0x2de2658083884e 0x1fdc3fc40f588a6) (w 0x17f417882f910e6 0x25b407c806701ea 0x1ab433489390cce 0x62c0288a130cca))))) (q (q (q (q (w 0x19e2908ec10a3e 0x199c4b680f901e9 0x14450986691272 0x20cc2a3859e8233) (w 0x20ac08c88351062 0x3b0428f818b00ce 0x2ad44a340678a42 0x12c03387750233)) (q (w 0x295c44840678a3e 0x16742a681f3913e 0x18b42d4804b0c5a 0x152c2cf42258096) (w 0x12d469142d1913e 0xba655a837685cb 0x279c1568c5f0d49 0x44c62b4301820e))) (q (q (w 0x704401823d136e 0x229c22987990602 0xb44174854d10ea 0x147c0c5834700a2) (w 0x19e11280670a42 0x147c03382e91039 0xba44194067844a 0x19e28f822500ce)) (q (w 0x35940d581c11391 0x1e2c0e08826844b 0x2c5c1c085b885d3 0xc16111889f0aee) (w 0x88c1bb862d0b3a 0x8021c0c04b126e 0x16a46f54201888e 0x19c28f804b126e)))) (q (q (q (w 0x341460143cb8702 0x16dc4cb89b9131e 0xe041e58a8b153a 0x19e025893700ce) (w 0x147c29081190f75 0x1bfa033c0670096 0x2bbc67e41198942 0x1eec3dc8de30b3a)) (q (w 0x19c290851f0472 0x2a744dc89fc8703 0xf2e02589370b3a 0x33c21eec9b90b6d) (w 0x16e21f4c0b90c1a 0xe2c29d840f84b2 0x17a41f48deb071e 0x12c03389370a3e))) (q (q (w 0xfa431083dc87d3 0x2e460189370bda 0x23ea1f4c04b00ce 0x116605c80dd0a8e) (w 0x300c22c83cb0a91 0x28846f580b901ba 0x19c49b851f07d2 0x2afc4f343cb8096)) (q (w 0x1a44333891d1aaa 0x34ec40343e98cd2 0x24e405c83e90ff2 0x15dc53844598cd2) (w 0x2aac7428d8d077a 0x201445684a105fe 0x1a4449c845910ee 0x2e40de8e390cd2))))))) (q (q (q (q (q (q (w 0x132c21481aa88e3 0x114c22c84511922 0x1e3c3cd879d0f06 0x74222cc0b908e2) (w 0xfa46c287750c32 0x14422c875f0eee 0x147c1e583810316 0x353c29080b90c6a)) (q (w 0x3c9222cc0671aa2 0x6f45d28a530852 0x1e1431787ef08a6 0x11643b08813103e) (w 0x62c05c80511aa2 0x147c1e585210702 0x382214c0671a9e 0x10a428f80670c1a))) (q (q (w 0x19a462f889e88b3 0x21d45b982ad08a6 0x62c3ba88a70f32 0x18d4028851f0702) (w 0x116429080670172 0x2e440183cb0a9a 0x2d5467e447180ce 0x199c4b684cb07da)) (q (w 0x1fe43c18ab908a6 0x3052263c75f100a 0x1c1448e89e713b2 0x14262ce862c8993) (w 0x132428483711129 0x29240d5450d8cce 0x169467e45338316 0x21dc4f383470c5a)))) (q (q (q (w 0x12c23884c70a1a 0x10a41e5818b00a2 0x18d42998667123a 0x19c1c084590172) (w 0x2072238c5210a3e 0x3c941f6881916aa 0x1e143f781bd08a6 0x11c43b08813103e)) (q (w 0xf2c1c080510096 0x19c05c84290a3e 0x2d54695447188b2 0x114c79283ed103a) (w 0x207c3c287ef037a 0x12c49b87611026 0x1441e5851f0702 0x116403380b90852))) (q (q (w 0x1a3c16f453388e2 0x229a29bc2ad0992 0x1ddc3cd8e390a1a 0xe040c5804b0a6e) (w 0x10a402883cb0a3e 0x148403380b90c6a 0x14cc238822b08b2 0x21dc4a28e388a1b)) (q (w 0x147c286878f0ed6 0x116431a83cb0702 0x8ac29080670172 0x200a238c53308e2) (w 0x10a422c8471098e 0x2e41c0818b0796 0x144025851f00ce 0x3d443a40678a42))))) (q (q (q (q (w 0x25b4028851f114e 0xe0633489390cce 0xf2e2cf86611129 0x10a62cf86611bf5) (w 0x14428f83cb01ea 0x19a449c866712da 0xf2e033804b16c2 0xf2c3fc80f51009)) (q (w 0x199c4b680510a3e 0x3d61c086691272 0x1fe443a8b610851 0x19c02580f502a6) (w 0x359c6fd40f58a3e 0x1d1404281fb1332 0x20ac0e387e10352 0x4f40a987f90172))) (q (q (w 0x7ee033804b0a3e 0xe0662280b90ae1 0xf2e4948b611065 0x2c1404289990fe1) (w 0x6ac0dd83cb0702 0x3d40fd8f37034a 0x3d603380510096 0x356c6b38d8b009d)) (q (w 0x72c04287311332 0x54c45b81ab0376 0x7ee05c87630ed6 0x19a44b68939016d) (w 0x54c22981fb0cce 0x3d43b5875f0eee 0x147c03385210096 0x3b342cf40b780a2)))) (q (q (q (w 0x2e7a07ac7090eea 0x1b7c27b8473084e 0x3ac41f783f10c62 0x3d436786db0996) (w 0x1d943bb815308a6 0x3e407f876b0eb6 0x2dc0788635020a 0x5dc29085270c2a)) (q (w 0x2de028851f00ce 0x167c687866119f9 0x147c05b87a50f76 0x2de03385210096) (w 0x276c2f682b30b3d 0x24dc182804b0a3e 0x343c6f540f58096 0x147c05b81fb81ea))) (q (q (w 0x2de033804b126e 0xace2ce8a9d1411 0x7ea07ac0f51bd5 0x19c02589370a3e) (w 0x20cc30c873e8703 0x1a3a1e5c1c7038a 0x1ddc0a98d550992 0x324443c43ef8ed6)) (q (w 0x15145d58153085a 0x281445a4429855a 0x20d445381530b3a 0x147c1e5842910ee) (w 0x271c02583ef0096 0x2dc02889f90702 0x1bca1e5c5210a3e 0x1ef43df87bb00b2)))))) (q (q (q (q (q (w 0x147c1e587b10eb2 0x148402880b70096 0x1660338e990702 0xf2e16a805d0645) (w 0x20aa1f7c04b0a11 0x227a214c76b05f2 0xfbc22cc54d1e5e 0x398a1f7c0590702)) (q (w 0xf2c1f783a9075e 0x3a6405b804b126e 0x11d21f7c05900ce 0xb4421e8f270962) (w 0x24dc28f83ef0c42 0xfbe02c83810096 0xfbc1e58db505a1 0xe0403380591d32))) (q (q (w 0x11d202cc51f016e 0x207421e859d140e 0x203c02589371036 0x29b440e40b780b2) (w 0x2e7440f881b0a3e 0x18bc4108b3515ae 0x12c40581c7016e 0x204c3d3876100a2)) (q (w 0x148402c8d870a3e 0x4a02cc0671d32 0xa4c0408133008a 0x6640cf800d01a6) (w 0x27841da80eb00c2 0x7dc31681fb0bea 0x147c49b806700b2 0x186025862b0a42)))) (q (q (q (w 0x12c49b851f01e9 0x2de033806106ea 0x3d63f881cb0e75 0x7ee41581cb0e89) (w 0x384149c4050609 0x12c49b851f05a2 0x19c030837505a3 0x35c2344061816e)) (q (w 0x2de07581330916 0x24dc4dc8d970451 0x1640fb84b50a82 0x12c31585ef00ce) (w 0x19c0258d0f00c2 0x17bc02680b68703 0x26e422384430012 0x150449b851f1b2e))) (q (q (w 0x7dc0258061096a 0x19c1c0837500b2 0xf2e02f8968809b 0x54c2ec89ab0fe9) (w 0x21444078a110b5a 0xf2c02687ad0452 0x17041c0834706ea 0x19c02c8061096a)) (q (w 0x24dc28f852100a2 0x374419f404d8096 0x24dc5fc811d1792 0x3a243b540598656) (w 0x18642d882b10f2 0x147c15983a31d51 0x1641688937060a 0x1484026851f0096))))) (q (q (q (q (w 0xeac2d383dc80b3 0x12c49b8059076a 0x200c0e087e680b3 0x162033cd490f32) (w 0x136025804d18ea 0x1663df84a10eb1 0x24e424984211195 0x8a633286e50cd2)) (q (w 0xace2da8cb70b21 0xb4644381e30ea5 0x16521c0cd5d183d 0xf2e13683a3073e) (w 0x2e2c24843dd9dd6 0xb721f7c6c902e2 0x10545154247848e 0x178c4b4443d96a2))) (q (q (w 0x3c9c6cd447180be 0x74e0e9879088e7 0x2f0223ac3d308dd 0x268c35b44b191d2) (w 0x13266528c44898f 0x3aa2238ce5708e1 0x2be227bc59d15da 0x3d43d2450984b6)) (q (w 0x1436074813281eb 0x14ce3618cc10775 0x132a29bcc9711d1 0x3cdc3ba44cb82a6) (w 0x22922d2c8650f76 0x127424745a79d1e 0x170635a8eea8b5b 0x4720fdc1fb0f61)))) (q (q (q (w 0x156417682ef04b2 0xbb605c82ed1366 0x21e43bc8bef0f7d 0x1efa2f7c869115a) (w 0x22da2fec779038e 0x30d2306cb571166 0x37b45094619800e 0xe0a30fc77b0f82)) (q (w 0x198461346219b1e 0x36c06b8bdc8c4b 0x18be15d8a1507aa 0x19be11d82610531) (w 0x20bc3db81c10f29 0x19ee1be858a8ceb 0x18622c9c5a10b25 0x13a436046198226))) (q (q (w 0x1b0e4888b5689d3 0x1b7e6958d291845 0x2202385c36f0025 0x2a1431f47119c22) (w 0x338c12147178512 0x11b2394c22304c2 0x1ca44d481ed03ea 0x2b744ab83630536)) (q (w 0x11b605c8c4f04c2 0xc404f80650685 0xd8c14c829b03da 0x227a394c26115ba) (w 0x1ca46b787779c3a 0x129c4e847298c2a 0x1e3663788068f17 0x18543c6878b0ee9))))))))) (q (q (q (q (q (q (q (q (w 0x1d623c6c8830982 0x1e343d987bf0f16 0x81c1b2838b05e2 0x1304236856f0172) (w 0x1ca630a81bb0e52 0x387468e81af1dc1 0x3404394889f0c2a 0x347450f82428e53)) (q (w 0x2e43948c6b0ae6 0x1854260846d1a02 0x2b7412c8c388e53 0x35ba3c6cd010722) (w 0x1854260846d04b2 0x26a42b9863e8f2b 0x7fc05c879504c2 0x1304236878d0e52))) (q (q (w 0x1ddc68e446d8c2a 0x340430a846d0716 0x69404484a888db 0xdb469b44a98352) (w 0x2dcc17f8a4e8e53 0x30045e0477781ee 0x1e6e17f82dc8f2b 0x9ec02980750b35)) (q (w 0x2392029c1850c3a 0x9ee21680758942 0x39522cdced91e61 0xc6417547b78446) (w 0x1f4e2d082b28f7b 0x201645382651142 0x207e4508beb1129 0x295c41ac5771a3d)))) (q (q (q (w 0x229c402881f112a 0x20d45f548059142 0x108451c481f94ae 0x20f640f80e0906b) (w 0x15cc5b448518a3e 0x444603485f9456 0x17c62b985f090c3 0x1c32433c4890339)) (q (w 0x166c4fe487783ea 0x3772449c3470b37 0x9943e94895811a 0x117e363845e8fa7) (w 0x386a363c26d1259 0x22664158f4102a6 0x20b473888cf1c15 0x20dc26d84dd0a3e))) (q (q (w 0x351c62b8d590b1a 0x8f4414826501e2 0x1f2c08680d301ae 0x209c13781150f52) (w 0x34e05c8949125a 0x128441b8d591835 0x228605c8829047a 0x34c45089711131)) (q (w 0x3c46a386c71016 0x4543d480d704ca 0x1f2c0868763104e 0x2e44a4892d04de) (w 0x327411e829d010a 0x162431240d39292 0xa64132811d0556 0x8f441780d30fee))))) (q (q (q (q (w 0x2e441980d38172 0xaae0e287e081af 0x9cc110810d1365 0x52c3c346258172) (w 0x37546788c4e9133 0x11ec2ea48a18172 0x191407e48a7890a 0x1ba07ec2ad0d2a)) (q (w 0xe2456c5b113da 0x23bc05988ad1a3e 0x10446cf829d1526 0x148c3ba87730132) (w 0x125c6668a86915b 0x232e62c88049167 0x233626f84e10fa9 0x3a5c3b688ad1bf1))) (q (q (w 0x38346ad48ad8376 0x38346ff8d5a919f 0x274474895c91c3 0x25ec44f41ad835a) (w 0xc9c12c8c711c42 0x3c0c05c84670bda 0xcf41c58955145e 0x119e1b38d31187a)) (q (w 0x6ec152897b1df5 0xd9c1c582f1071e 0x3b8447480330172 0x9ac042846712ba) (w 0xce1b38955187a 0xca092c3670249 0x9ac092829d035a 0xe3c1c58a2f187a)))) (q (q (q (w 0x1854517869906ce 0x212a019c3670716 0x472092c1250ada 0x2554092833f18ba) (w 0xe8c1ce83670716 0x15143d641258066 0xcfc0f6813d054a 0x88c13089a91dc2)) (q (w 0x2e43fa81bb05e2 0xe8c1d085d1024a 0x9c1c5838f0066 0xce1b389550172) (w 0x81c6ec816318f9 0xa740d980ab0a4a 0x30e412c82510b72 0xe2c1c78699009a))) (q (q (w 0xd9c4aa86150172 0x98463040ab8066 0xce05c80330156 0x2ae3b680fb1109) (w 0x2012092c55d0239 0xfa40d241ad8bae 0x16dc5848ca284d7 0x52c1ac830286cf)) (q (w 0xd4415483308607 0x374c6b681aa86a3 0x2e32233c10702a6 0x1e346ea45d19286) (w 0x157c2dd4699871e 0x269c4788f4719f6 0xd0c14882991152 0x27f2442c8a31a2e)))))) (q (q (q (q (q (w 0x23961be8ef319f6 0x21546998d31156a 0x353445148eb84da 0x23ac6988e3711df) (w 0x2fac44248eb90aa 0x27a442c26d1146 0x279414c80310a46 0x9b444283431a2e)) (q (w 0x364c5c6488591de 0x201c3df8ac910d2 0x2214115823d0132 0x269c1b480690532) (w 0xd0c4518d171c6e 0x2141368345054a 0x9b44518beb13ae 0x1bb604e86ec910b))) (q (q (w 0x215404b8ee511d5 0x2b3a475c88500ca 0x9b442a88eb1bb2 0x22a4376c8850dda) (w 0x23be5ca880491d7 0x2a4c13487eb0401 0x151c20880390b6e 0x19d422388331062)) (q (w 0x209c76b8ec11c5e 0x1fc4269883691e3 0x20e441880d71456 0x147c4158447009a) (w 0x20143c38ed71c5e 0x1fac1dd44d391e2 0x10442a38a930402 0xba40e087990f2e)))) (q (q (q (w 0x38bc7608ed70472 0x1b441842e98cea 0x134c40587eb9066 0xba633a8ed705d2) (w 0x1fc458e8597174d 0x151c069880b00de 0x20a441788310fd6 0x20e428f882b09d6)) (q (w 0x1be3d48833009a 0x20dc3b18b9b0991 0x151c414849d093e 0x134e08389408993) (w 0x14ac2978c691d21 0x1324418467589a6 0x20a43f88675092e 0x34c41844c9905a))) (q (q (w 0x1bc264c8330992 0x1be3c387a905d2 0x13263d482e90991 0x151c5318269061d) (w 0x209c3f588311016 0x20e428f882b105e 0xed42648833009a 0x1be3c3806f075e)) (q (w 0x19c134c0850985 0x154a033c79917ea 0x28941c282810496 0x1ab40c28bd30c3a) (w 0x199c332865f0e4a 0x2634552814500ce 0x2194187c7e30f32 0xff444f88ab10ea))))) (q (q (q (q (w 0x13428f806f05d2 0xe94332828687fb 0x1f8c426879900ce 0x2b04454830f111e) (w 0x21942398cb30776 0x340444f88ab10ea 0x147c174806f07fa 0x1f0a033c239009a)) (q (w 0x102c4cb85531e66 0x92c17d82810b2e 0x2f440c2861d05e2 0x19743918a25070a) (w 0x10aa0c2c35f0d5a 0x228c0c286650daa 0x280a0c2c4eb028a 0x614439424b84da))) (q (q (w 0x8e428f806f05d2 0x6163cb804d1b36 0xa0604289991bd5 0x350c34382bb1035) (w 0x199c1f6891d0e4a 0x2ad41408bf509f2 0x21cc1af84eb19fe 0x147c03782e90f2e)) (q (w 0x472140c23900ce 0x1dcc6a184b51b2e 0x5143f388b50cce 0x21cc2d38801156a) (w 0x1bc17481850f2e 0x147c0338cff009a 0x13445280270472 0x4f4125818a830b)))) (q (q (q (w 0x61411c80670a3e 0x13414088a48497 0x32520c2c24b030a 0x147c536424b8a8e) (w 0x2e320c2c067030a 0x41c0428c1b080e 0x34a47888c3e8503 0x265429b42878746)) (q (w 0x2d1c6168c45104e 0x233c398430f8376 0x6841878b2b058e 0x2cac51e82c6861f) (w 0x357a1c2c1a10376 0x19fc47443a5844e 0x30b46ed8827141e 0x6ec1878385074a))) (q (q (w 0x7240e781a10a4e 0x22b43b1430f839a 0x325c59f8cae870b 0x7840ef87cb0e7e) (w 0x39c41c28cdb1896 0x323c69543ed8a4e 0x3aca1fec29d12de 0x77c3ae433b8676)) (q (w 0xcec66d8c77013a 0x6ec67083ed07fa 0xcf414d433b8a4e 0xcf60dd810f0372) (w 0xcf44278cdb11d1 0xc3c19d8b471896 0x30b219ec1bb057e 0xcec5a3833d066e))))))) (q (q (q (q (q (q (w 0x149c0dd82bf061e 0x30b475a8336857f 0xc144ac430f8a4e 0x256c78a8b9518a6) (w 0x152464982188677 0x336c19d83d51896 0xafc293830f0a46 0x3aca187c1bb168e)) (q (w 0xcee2938dfd1e7e 0x35ec04c8c8f1559 0xcee0dd833b1542 0x2cfc1a28c6b12b1) (w 0x1e1c39f81590132 0xe140f081d503be 0x149c187833b1ce2 0x344215fc2bf12b6))) (q (q (w 0x383447081c919a6 0x6ec6fe8eb31c9a 0x377c627430f8a4e 0x3b1419dc89f0ae6) (w 0x1354038433d8376 0x36cc13180931a16 0x1ee2049c5d71bea 0xfb619e83190fee)) (q (w 0xff618c8861113d 0xaf467c8b531cfd 0x3cd403d80930172 0x2374293890f1486) (w 0x2e44138ddb0632 0xfb40e780d70a92 0x24e19e82bf07fa 0x55c3e581e3002d)))) (q (q (q (w 0x44455d8c4b0372 0x23740498c2d03ae 0x149c0dd80b90632 0xcec4194093867a) (w 0x227a15fc1bb1d76 0x24c15f8b4707c6 0x67a049c1bb067a 0x67e14d89e50516)) (q (w 0x4ec0178319023d 0xa2e6ec80a90266 0x11620cfc19f1871 0xa2c0cf42bf8762) (w 0x148415f806701d6 0x14e46cb85e30a6a 0x33f20cfc53b168e 0x147c0cf828b956a))) (q (q (w 0x3b7a0cfc5391b2e 0x14e42f189b90b62 0x14e40268a01057f 0x26e415f82e2867b) (w 0x67e0cf85390bc6 0x541cf89890de1 0xfb61d1800b0022 0x37aa0cfc447033d)) (q (w 0x178c28f8a11156a 0x3407643fd8a72 0x2b9c20b8d810102 0x14846ec88da801b) (w 0x35dc1ea440784a2 0x14d428f8bf10672 0x4463843398a76 0x101c07683388857))))) (q (q (q (q (w 0x67c00683790856 0x323c0c2804d0a6a 0x147c6f585210a76 0x17ac304844715c2) (w 0x3b629c85e307fa 0x33ec076841512c5 0x61400683790856 0x18245708deb191e)) (q (w 0x13428f83fd0bd6 0x178c29d85350a42 0x36223819f0a72 0x3b60068ac1113d) (w 0x14e42f1884f1371 0xcf4006c00d01da 0xce678c889e81db 0x3429c8a8911a6))) (q (q (w 0x227c2d0840c867b 0xff6006851f0a96 0xff45b48ab50a99 0x3428f833d0c12) (w 0x148457b8322867b 0x101e661821e87fb 0x1ee4332818b0449 0x20c401683830d5a)) (q (w 0x1341e2803b010a 0x207c028851f0a42 0x7440b780df080e 0x122408d82c31b02) (w 0x284453b8c6b0bee 0xff412c825104ae 0xeb41da833d06f2 0x14ec29a852101da)))) (q (q (q (w 0xbc40cf85390bc6 0x13400687030a3e 0x1341118bc2801b 0x16842a6403b801a) (w 0x27a076cf2f16a2 0x19bc14d82991a7e 0xc8c1fe82610a42 0x14e42f1800d0076)) (q (w 0xa241c7400d833e 0x323c19e80e08077 0x3629d851f001a 0x3208dc51f01c1) (w 0x17ac19c400d888e 0x16c46918611057e 0x3600685390c26 0x5be39a81c70e61))) (q (q (w 0x5bc0ee81cb0eb1 0x213c77f82e282df 0x34044dc419f8a3e 0x3c5a0cfcd77033e) (w 0x310a0e8cf05084e 0x1ee43dd881f156a 0x896290851f03bb 0x391c3a682ad1431)) (q (w 0xe4440f88311002 0xd3c18042bf860a 0x227c419854d1006 0xafc08d8e5f156a) (w 0x26c215fc8050a3e 0x24fc3b943019dfa 0x207c05b8eef1146 0xc040708257195a)))))) (q (q (q (q (q (w 0x147c2f982bf05e2 0x3429d85390a6a 0x8940a9819f0772 0x20142298521009a) (w 0x2340e840b780a2 0x1e0c3998451020e 0x7462298153138a 0x156c08382ad123d)) (q (w 0x2dc0e888070f3a 0x894028800d100a 0x32dc16083d4816f 0x377c1448dd9113e) (w 0xe3c1bd89e5156a 0x13428f8521030a 0xbec44a41d18a76 0x200c3a782bf8396))) (q (q (w 0x3bf455a88331152 0xc146b043018a3e 0x67c1dc800d009a 0x200415f88308673) (w 0x14ec6b0881f0722 0x67c18083390772 0x2dc02681d1001a 0xb0442342bf844a)) (q (w 0x16d414e85891bb2 0x358412c825118ba 0xee4006804d0a42 0x3bfc531433d833e) (w 0xafc3a6437b8a8e 0xce419e837b1146 0x147c05b81d10602 0x8940cf83b1001a)))) (q (q (q (w 0x2ad440f8dfa816f 0xafe43a81d190e6 0x317a05bc51f016e 0x114c15684670a86) (w 0x2340d588050cd2 0x21ec6f6837b020e 0x229440487551156 0x144026851f016e)) (q (w 0x2de112819f0762 0x207455a881f1031 0xc0628f881b0357 0x25b449c80831e09) (w 0x20f2041c6670cd2 0xcf628f8339956a 0x22541788f33193d 0xff63a688310396))) (q (q (w 0xee428f8ab5067a 0x2e4112819f075a 0x19ca203c301016e 0x2dc203889f0a9a) (w 0xbc444a44078602 0x1d3c41987f70396 0xff2206c0b9113e 0x101c206837b156a)) (q (w 0xeb41dc83b10a3e 0x2dc05c8225033e 0x2de28f82bf0602 0x67e40f8ab50235) (w 0x147c05b88a51156 0x2e4417740b7809a 0x313a099c5d30266 0xbbe56e8c890f1a))))) (q (q (q (q (w 0x1d3c40f8ab50e95 0x3732180c51f0e9a 0xa643b9837d04a6 0x38440f8c5d187a) (w 0x147c4dc82ef156a 0x340429d8539009a 0x2dc1bdc26d0796 0xc040138ad30773)) (q (w 0x131412384e887fb 0xefc4b686910d5a 0x199c3348665084e 0x72c17d8b8d1bee) (w 0xbbc083846b1066 0x223c426884f1372 0x14ec1fe88ab1006 0xc040468027016e))) (q (q (w 0x18da123c04d1a02 0xa8415186ad17a2 0x2e3445d8c370cca 0x41c41981cb05f6) (w 0x200c3f1888f05de 0x9c195804d1156 0x1ab477543bf9a02 0x71415582f90cca)) (q (w 0x2004177837b0fd6 0x366c1df806d1dde 0x91c2298455100a 0x9c05b800d0a76) (w 0x1346808301011a 0x2ad468a42478a42 0x228c47588a9103e 0x3428f8d01048e)))) (q (q (q (w 0x147c43a4247816e 0x74628f81d08557 0xdea123c2470556 0x8e440289c10de6) (w 0x1343d8800d0f7e 0x9c05b85210a3e 0x1eec29082470f4a 0x13ea123c521048e)) (q (w 0x1b4438e8ad516b2 0x24fc40282bb117a 0x11a2155c0f90612 0x3ac54b819901b6) (w 0x14e429a83691372 0x17cc28f80b70a76 0x1e6206dc04d001a 0xbbe28f8921156a))) (q (q (w 0x1e7469681450f9d 0xbbc2ed81458ab6 0x88c1f680db1c5e 0x3428f82470172) (w 0x148440284531a02 0x24841dc879881b7 0x2e471781450bb6 0x114c006851f048e)) (q (w 0x11a20a2c521100a 0x17cc24585d3021a 0x13428f80eb0236 0x3429d85390a6a) (w 0x321442742ef848e 0xbbc4dc8d770022 0x147c09080b7028a 0x22aa06dc0db1a02)))))))) (q (q (q (q (q (q (q (w 0x48402680db0772 0x57c0318a0281b7 0x4cc089810d0432 0x14d422189b901d6) (w 0x346cd853b0a72 0x148405c8185009a 0x147c31785570576 0x21d2031c247016e)) (q (w 0x18c28f80db03a2 0x18c1dc886480c7 0x35c41840638242 0x91c05c806301b7) (w 0x4ce05c80da80c7 0x18c05b837b0ee9 0x15ac2b1854c828b 0x3428e82ed11fe))) (q (q (w 0x746123823d016e 0xaac45488eb13ad 0x91c09980b7028a 0x1b44554145801a) (w 0x12845d288a5100a 0x51444e88af0ef6 0x91c099816f016e 0x18c290804d001a)) (q (w 0x1ab41ee406d811a 0x1f8443281458cca 0xc2443181d101e2 0x2dc03688690ed2) (w 0x34123813302de 0x1cc2036c0630a42 0x1d0c3a987550556 0x4cc05b806d009a)))) (q (q (q (w 0x1b6031800d048e 0xa7464e8dd90fb1 0x21cc11e81d11986 0x148428f806300da) (w 0x17043dd4063848e 0x1b63d68f130e3a 0x1b40e8c2391009 0x1efc3ac8f3d02de)) (q (w 0x1ea43d7804d0f82 0x1eea036c5210172 0x1b4090852106f6 0x3405b824700c6) (w 0x1443178026801b 0x36223800c80c7 0xa944008eef05bd 0x33245e08e7b10c6))) (q (q (w 0x273c11583f90426 0x34c44eb82990062 0x212c2a58c871852 0x1b644f826d0d26) (w 0x273c1fc8cc90961 0xc46988c871852 0x2de136829913ae 0xffc0c881370ee5)) (q (w 0x27c41298b81023e 0xa942e78c391002 0x2f045ca8a030962 0x34c444681a11992) (w 0xa644eb8031010a 0x9b442580b71aae 0x16c4514191913e 0x200431f88ed1606))))) (q (q (q (q (w 0x8ac5e08a03054a 0x212c05b8d570532 0x239202dc89f04da 0x64402d8ee51a16) (w 0x275c0188d3106fe 0x227c425826d0532 0x23a463288d680b7 0x90c17486210432)) (q (w 0xa441b4828f11e6 0xc405b805b0446 0x212c69889d70532 0x9b41bf86930d66) (w 0x16e0d0806d113e 0x1b644f8ab51af9 0x109451640b7845e 0x64611481a9085a))) (q (q (w 0x1ef211cc0f9093e 0x16843c0854b057a 0x1dcc0868d7d194a 0x147c43188810472) (w 0x2e4418889f016e 0x212c11d8213045e 0x91e18a8f32816f 0x227c05b8d1b1afa)) (q (w 0x220411c87731096 0x39b46be40b790c6 0x2de44f80b711e6 0xa3e21c89150fc1) (w 0x2012155c96b1009 0x151c40242ed8baa 0xc062de85f485df 0x15321bdc8e91009)))) (q (q (q (w 0x173c40243b98b7a 0xfb62e48804877f 0x2012162c5bd0589 0x17b440243f98bd2) (w 0x101e230880487fb 0xb0a15dc2bb1009 0x17ac40242c38b7a 0xaf615e8804881b)) (q (w 0x2802215c5bd0a95 0x285440244438b7a 0x11564c9880488a3 0x2baa22cc51d1009) (w 0x230c40244618b7a 0x11a6423880488cf 0x2d2a239ca991009 0x16f4547448b8b7a))) (q (q (w 0x13262de87028987 0x2ca2274c7211009 0x2f8c40244eb8b7a 0x14762de8b3a89f3) (w 0x2ff229acc311009 0x2f8440245378b7a 0x14ee2de8b488a73 0x1d422a3cc491009)) (q (w 0x3484402454b8b7a 0x154e53188048a9b 0x20122b1c5bd1a4d 0x34dc4024035806a) (w 0x16c669288048b4f 0x20122e4cc811009 0x16f469c45cf9b36 0x17562de8bb28ba7)))))) (q (q (q (q (q (w 0x20122ebcd711009 0xb5c40245e996da 0x17ae33c880485af 0x20121eac3d51009) (w 0x15a440245ed8dee 0x17ce5e288048ad3 0x20122facdbb1009 0x240c40245f79416)) (q (w 0x37606e88048c13 0x27ba310ccaf1009 0x35e440246378b7a 0x19762de8de28c7f) (w 0x2012337ce151009 0x16f425146759c2e 0x19e65b788048947 0x2012343c5bd1c91))) (q (q (w 0x2e8c40246f79d2a 0x1c8677a88048e07 0x2012391cee71009 0x300c402474394d2) (w 0x1d762de8bb48ea3 0x20123c6ca031009 0x16f45ad47cf9bd6 0x20a65e588048fcf)) (q (w 0x2012417ce311009 0x16f4783483d92ea 0x9fe13f8804908f 0x3462434c9bb1009) (w 0x316c402488d8b7a 0x22765ba8804912b 0x2012273c5bd09cd 0x133440243e387c6)))) (q (q (q (w 0x116e22d8804899b 0x201220cc4191009 0x2f7440248b59956 0x22f62de8b189177) (w 0x2012357c6af1009 0x2e3c40248c3976e 0x234e72b8804919f 0x201246bcf391009)) (q (w 0x2a0c40248e1975a 0x23a6536880491cb 0x201202fc05f1009 0x14cc40247298e52) (w 0x17be2de85ee8a67 0x201230cc5bd0c31 0x12c4402447188e2 0x23b652a88048963))) (q (q (w 0x2012317c62f1009 0x129440248f19a0e 0x229e4538804894b 0x2012055c5bd0155) (w 0xba440247eb8fd6 0x1be037880485d3 0x2012033c0671009 0x614402424b8496)) (q (w 0x24e0498804830b 0x2012076c5bd01d9 0x15642b3406380c6 0x20522b3c11d1a52) (w 0x1a84375832f1552 0xb41c186ad0d66 0x3a5c1d7851717e2 0x14840d98051078e))))) (q (q (q (q (w 0xe2a1d7c25d1bb2 0x26ba189cd510626 0x11b445545178446 0x3814444446d90ea) (w 0xf2c45e84b08b7b 0x3c0439c44b184da 0x123604d848c8e73 0x315a402c9530535)) (q (w 0xf5247fc26f0772 0x3c4a481c2c119be 0x253c5cf490d917e 0x139424e8e0b121f) (w 0x24560f088ac9223 0x246e3cc81c30f75 0xc9248fca331425 0x3642490c5711252))) (q (q (w 0x1e943f88e0d16d6 0xa7249bc1c903c2 0x250e11989418132 0xdcc1c68dff17e5) (w 0x1fc45828782928b 0x251e0dd81e103aa 0x6f44a7c5210f49 0x251c3fd85110f06)) (q (w 0x2fcc5f249478ebe 0x12c3fd49599afe 0x251c4ac873b03b2 0x256e02687fa8097) (w 0x70c4ad495d83b6 0x258c02587a492c7 0x2482025c95d0fe2 0x1fc4492831f0636)))) (q (q (q (w 0x6ec0e681e30f4a 0x1e0c28887fb128e 0x1dc67349218096 0x11140c480af0372) (w 0x1fd428980470132 0x25143f840af8ffe 0x1cec05781899de2 0x12c3c185111242)) (q (w 0x622025c1bb128e 0x15c2057c04d0376 0x10c0228bbd1ace 0x6e46d18ce68087) (w 0x2ddc2b841898132 0x2640c48bbd192e 0x12c0dd80af0086 0x1fc44ac87a48087))) (q (q (w 0x10c3c1895d12c6 0x12e29087fa8087 0x1e0c0de81d50f4a 0x3642057c0430ebe) (w 0x784025418986e6 0x10c3af81890fe2 0x7244ad40af815e 0x10c3af80af0f4a)) (q (w 0x1e940e6895a8087 0x2c12057c0430e76 0x78c02541898376 0x1cec05781890fe2) (w 0x7644ad40af8086 0x10c39d80af0f06 0x2be0d185408087 0x1e940df873b087e))))))) (w 0x6263c181bb0a42 0x33b404c896f1a29 0x87f 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,125355869667463),(6,1843409),(7,125355869667467),(9,125355869667475),(11,657604719695413264),(16,2535548817783202240660741470543901),(19,1491030),(21,1122439),(22,1135009371148263485),(25,16980123835),(26,842274297670066290),(27,1040455771018903687),(28,127558852821192),(29,106114483314848),(31,9740205157030922625030),(33,139100435169313),(36,7822338328240803946633),(37,100066229223478),(38,2072801),(39,6383294109016499798150),(40,1523798),(41,63144090313623758366330402801736433681),(43,704545),(44,9150296712869919252510),(45,1927667096901656607),(46,139100704678057),(47,1139547609419292786),(48,113648177610725984444514394),(49,124259444605014),(51,8634089641975949262962),(54,15436824744),(55,864778000343646272),(58,12618117929805699014681),(65,86744670718361996831703062),(73,9298280538107340922913),(84,114910240563337),(85,6937138747478536632515552084680759),(87,8302025739448744149046),(91,8486511180832601014303),(92,1581239),(93,239478555724302879372056982676053456799775627191435274),(98,846853145309220565352855535686),(100,2028471242300489109506482273075206),(101,708177871660773688811612012558),(105,129208119910464),(107,15503646784),(109,12886401088),(110,1099002566376079474),(112,14631141544),(113,136125575894832257351907518491613175422997),(118,1121523314231451763),(119,121506505072786),(121,7416311777694326096008),(122,7084369466307731963937),(126,15975398314778928021559),(129,824242854582894678),(138,7158160953350030549130),(139,15906201768),(140,15201053931985456078873),(141,15100903592),(142,125356339462312),(146,134702188298408),(150,544759209186050273497125691537),(151,11806461178467179749408),(153,1499200),(162,10589489547030414426144),(175,1022419930287661190),(176,8412701672251881300107),(179,842260551895662620),(182,27808651527870649867649046),(183,711652313672458273),(184,3383607),(186,623988277804297944960393756820),(194,1013415479879106674),(196,68010194844053312918437921),(197,8043618172539943247899),(200,29319698144460634224582678),(203,66496823744058005826723980),(206,71636972226331059042861204),(207,129208120254682),(209,14564114486),(213,127008224264250),(214,124258908258418),(232,10604134430),(233,8264843959344669401113),(235,1008911880117420065),(238,14631026718),(249,15705325740),(253,8043645194136902647841),(256,68917073743771113484394641),(260,80273610948643),(262,163830185680906),(263,282270278373146871828672757766),(264,1013431425616298014),(265,873790146729820294),(266,873792345753075846),(267,873796743799586950),(268,124804368777350),(269,139104597401693),(270,14905419600110310195234),(271,873791246241448070),(272,873793445264703622),(274,1843230),(276,86744006622064543264923670),(278,161630893957126),(282,1121499123834757255),(283,8523422683936205406358),(284,3579060199203509887001),(289,126456052400296),(291,106664910200985),(293,129208119517298),(303,197919140020264),(308,15503646735),(309,477879613958434222971333853206),(313,1053944578930204810),(317,12618117929804692135951),(318,1414190210337841178),(319,8671010166015588909170),(320,571996607734814562040204754975),(321,716158662683549838),(322,1116998272919207993),(323,139103456157864),(325,15772369064),(327,3579082699059637698577),(329,139103724929193),(330,1062952878703222924),(335,127005002678407),(341,1062978720179241074),(345,129758144553130),(346,36272091640008663909163026),(347,11289920815357093109778),(348,102816686727334),(349,102816619585650),(350,100617327632498),(351,1785946),(352,102266796662930),(353,102266796662899),(354,100067571810419),(355,8264852999535111446559),(359,14020088496554242416693),(360,9150593946049359388705),(363,1139547609687883890),(368,106113475723294),(369,1900739),(370,1121523315909263513),(371,139103657803946),(372,864778000343646241),(374,134154512908402),(375,129208120270962),(384,136355885252723),(385,309519769833269771526138683421),(386,15705342121),(387,29319808829440772280672285),(391,9187347830307059146785),(392,1053965472738156575),(393,136904701386936),(398,136902218358953),(411,842260001467932702),(412,15772475610),(413,1135044011000078496),(414,15772475617),(420,15975398314778928013338),(421,13023919262985399754778),(424,11585073224685896048666),(432,1000293334364073784938147889181),(435,139104060195004),(445,7158178972145177116786),(448,1026921331898392726),(450,1008911879848075288),(452,869298093518168209),(466,869297544030847129),(467,14794739153262386675778),(471,103679242217564025936141421557754420314450929234017663922970492978),(475,1121499123834839179),(476,15705333875),(479,124808731189362),(481,139099832041502),(482,15436677319),(483,13423403142),(484,15436669062),(485,15772180667),(487,106114214781081),(490,1017933374499733618),(494,11806974655895244832800),(496,136903225057464),(497,623997044066219332790608076914),(498,9187577550176569983128),(499,455612715245090992391564951686),(500,86747548518508491603918870),(502,134705409843314),(503,1022573837773095336522956595222),(507,128657693294795),(508,139104933027954),(509,106390084357094681826557981),(510,139104664330354),(511,14832836802),(513,869297543762387097),(514,139103993389225),(515,120410819158130),(518,136905641074802),(519,13960159401),(520,15503794321),(524,42041886263639155932326145372989120626),(526,1026924631440031901),(532,8043645190834743615543),(533,15436898419),(535,15503450247),(538,436896997509955606),(542,16711999693),(543,8412584580311239827601),(544,564568667149584625152877076625),(545,9298280537014675341427),(552,1017928977057505394),(554,9298276030116244635762),(556,842273746773524594),(557,1121523315909173362),(558,139101241565357),(559,1010262439420710375717817466898),(560,9335169523761758765171),(562,819734300642762767),(563,1058473471284658290),(564,124259109585010),(566,9298212978622352335035),(567,16617236399593237087901235419493253126),(568,1139547609688113266),(569,1139540462795399282),(570,136128400686889749762659555718424179056646),(572,119861331779730),(575,139103657795805),(576,138555110105305),(579,12550774870),(581,76171514154727218444173427),(582,15771885707),(593,837770698042974323),(594,1058472917166243954),(596,7890565457472423925014783756255249),(597,8412728724089638240425),(598,8412728726838417309849),(600,71031291804382835762086022),(601,9150404801458388541468),(606,136354476007576),(607,62476231120297846563851675032787419202),(609,8523233532200489115763),(611,3189142692455342283396361881810283811928391690),(612,1135044009322422387),(613,12765556771658043711519),(614,134155587002482),(617,13023797680638599102495),(627,9335074925077691965555),(628,1099002568523808882),(629,1139547059932209267),(634,2515266406971510306941989988876316),(635,1139539913509413082),(636,124259378307186),(637,13872496542762007986201),(638,1053928079074238523),(640,66196547657538609962229900),(644,128102769434758),(646,65287897924442826694877320),(649,9335079443521531822237),(650,139101979648157),(651,138554170089641),(653,1135030266232520860),(654,6863013045421294633075),(664,61479310120983581664321861974965420066),(665,71032915325061543570718834),(666,9187577556224219463794),(667,842273196212314227),(668,559615093345517799776568885302),(669,9298280537015010918515),(671,129207784652987),(674,26296202859679909463449626),(675,1135043460707270770),(676,15705358563),(677,9297807598024261525520),(678,9298276030114566692978),(679,136355885326525),(680,206716307021912),(681,1058473471284674674),(682,1139539913374777488),(685,1116971880478400527),(688,75264155684704996470218931),(689,1139547057784463475),(690,15571148995),(691,1040429931757371558),(692,9335174026812368273522),(696,100067102228534),(704,9298276025712023183453),(706,1117021356958621783),(709,129205234262170),(713,129206173671594),(717,139103993364668),(719,139103993348314),(722,10552591539346287894554),(723,846779546565165170),(726,12618117935304398225478),(727,1135037413930401964),(728,623996741834566266351730892914),(734,9298276029012705771609),(736,130874890816799388060811296),(738,13651113095329869389874),(740,1139547610761625714),(741,436899743470403601),(742,1135035764528660667),(743,138555109695602),(744,215418191410521430734661664782),(745,1139547061005811827),(746,9298280536463375671411),(747,1139547610493157490),(750,13872496542212319518776),(752,1121523865665069209),(753,16711983320),(754,129757875871910),(755,100616656593031),(756,8670816494190054449266),(757,1139547609419415666),(758,1032495794575179479632694444058),(759,846825948315508283489259511896),(760,1135044011000389803),(761,1058472919582457970),(762,1121525515335049330),(763,138553699827826),(764,138555110105300),(766,9150296712871999447073),(772,1139547609016713330),(774,309512515282083774287235506198),(780,837770146273615987),(781,139101241450653),(783,5801393134317497642352485331558432),(784,1026915284316053618),(785,80273610948675),(786,41210814433556603670356409465697288326),(791,1017933375104016498),(792,14351864145614343323654),(793,13651153631026661179442),(794,100066162573335),(795,9335169523210190692467),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,1099007517198532722),(800,309521584070576447955929595929),(801,3514655),(802,3547451),(803,1860111448459337810),(805,3285257),(806,3547409),(809,3350805),(811,3449113),(812,3514649),(813,3547417),(814,139101174341747),(815,3416349),(816,129207851475113),(817,3547421),(818,3383583),(821,1121515066820493479),(822,3547423),(823,76473745596115676929785970),(824,2434136759790973803798492227059736),(825,15503999159),(826,626472923849610658564743037042),(827,213857696276486),(828,1017933924591100018),(829,76170997470230225832083610),(831,6383294111765815763079),(832,129758144315565),(833,3350827),(834,3186995),(835,1139547059865100403),(836,15503851689),(837,1035914785914888225),(838,2892087),(840,3449143),(842,3547447),(844,1135035761911357600),(847,3350841),(848,3383611),(849,2332704912893443004169322554933273),(852,13872496542762679066649),(853,711649014735487006),(855,2810190653143896133157276239311239086921170958),(858,3547457),(859,123314123386405015691821122),(860,136904970133677),(861,1121523313828888728),(862,14942313105852063088706),(863,126453636219014),(864,15052993570294320398402),(865,13023964301730452537376),(866,3187027),(867,129208119943351),(868,3383639),(870,284755528881373903497283764246),(871,3514711),(873,9298276031213071564914),(874,3383643),(875,1292583126337929242),(877,3514715),(879,1121523316110491816),(880,129207784661197),(881,702641815480746012),(885,3514721),(886,1117021912754675832),(888,128652659474566),(889,36574286205931623916429337),(890,1026937277300359313),(891,124255217016946),(893,8486376072301272776838),(894,92368641532038),(895,15201053931985523187737),(896,103371201222221288081719318),(897,7158183480144126066802),(898,3416435),(899,3449203),(901,8412584596254762442899),(902,106114214789273),(903,12282085511),(904,1035951069798801495),(906,37783396497499936803749944),(907,1121524413004955821),(908,436897544447148049),(911,3579060201952221806617),(912,846779546564911218),(913,58639839069354975934070898),(914,3416445),(915,10588822942266880737311),(916,9334894775044075135090),(919,3383667),(924,37782326473739374294351901),(929,1022612221130992629449635618845),(933,94569275457552),(936,107214867447922),(942,136902151053427),(955,36572035410387666330664985),(960,136355281420461),(965,309521583664748077784295014425),(966,842273747041992818),(970,71031550081317866168205446),(973,11437526291493953937430),(977,11806208973589243494429),(987,128658498338985),(990,1121496924475826326),(994,819735405792378934),(996,837749804301860922),(997,864771402066083904),(998,1810637),(999,1026940573352001650),(1000,4464634531228745654297),(1001,15772475565),(1002,14315123807345938333762),(1004,981864992377716826),(1006,1008886590141939808),(1008,1288047087694561297),(1010,1292599620488855608),(1011,846779546498056307),(1013,8412728713093380456512),(1014,138550009200764),(1019,15503655095),(1026,8523422689432689590414),(1032,1008908579233275962),(1036,102266125484090),(1039,15772475561),(1044,9335174021863693779058),(1047,16376160370),(1050,29319698072384898177646614),(1054,1139547610493419634),(1059,1040426632819646579),(1064,129208120254636),(1071,16711999714),(1072,1040432681274564761),(1075,606662256222175263997708968090),(1076,6899911046515599270002),(1083,106114214764697),(1087,123156846411872),(1090,1117021912754765944),(1094,37222805907830878543908830464879026208),(1096,15704883368),(1097,139103993364541),(1098,1058473471284396146),(1100,7084252335878412132379),(1102,846779546565034098),(1104,9298276034515633184920),(1107,121510330515570),(1110,1008889883777048600),(1112,1026942225639678146),(1113,574471885158684338592804446295),(1114,56524034345510701504708722),(1115,10551947470165694996502),(1116,5801383230797183359292692140400662),(1117,842273745968218226),(1118,6899902032168378056819),(1119,3449209),(1120,1697892797673570336),(1121,842273745229897842),(1122,26599578134303431016497166),(1123,36574286124867380446691360),(1124,36574286124865180886564896),(1125,1058472919313989746),(1126,117269494288334069109948482),(1127,1121520566325100658),(1128,4464580488031405129753),(1129,1139547609687761010),(1130,100617260703894),(1131,1139547605325471858),(1132,309521584070549424160954171448),(1133,129205166981262),(1134,101167351931015),(1135,284755528844466904000756973590),(1136,9335174026810422042738),(1137,15839617219),(1138,9187537021627878948978),(1139,1008893187613794337),(1140,129208120197234),(1141,136351992373368),(1142,8670956105778502656114),(1143,842266599142613106),(1144,824250001945419890),(1145,15772000395),(1146,10551974489564368805902),(1147,139104596893867),(1148,2629947),(1149,128658095685801),(1150,284755528844462396549617623062),(1151,8523165968858887536755),(1152,136904701657271),(1153,579421831705735511064154620018),(1154,128655344107686),(1155,3121505),(1156,1139513522008596634),(1157,80273610948694),(1158,127244054745456930695086105),(1159,13023919280029776404550),(1160,299616249703454172813558284317),(1161,1445708812874547232),(1162,1008889885924794401),(1163,871613154393549479221185921039),(1164,29319845736440270149992480),(1165,1053929184693067809),(1166,3416379),(1167,299616249482075199291347124249),(1169,1134987379708313724),(1171,9335079445721964413122),(1172,139101174341792),(1173,1139513522008613021),(1174,15503646890),(1175,36574286156372784414244886),(1176,1540279456910983183),(1177,309519768837001462063827255318),(1178,284752808613717738307371589654),(1179,616549151481842556947919020057),(1180,3449175),(1181,2810143),(1182,26599578080260235488083990),(1183,309521584070549423609117614102),(1184,11141374097),(1185,127004935708817),(1188,127005875388566),(1189,9335079443522806939842),(1190,1117015865104736310),(1191,123707272380446),(1192,9150593972441799458873),(1193,8523422689432958197906),(1194,16980418748),(1195,106115422945453),(1199,76473745668175469655556248),(1200,15772115110),(1202,34758831188952601950732314),(1203,12765583798204147130397),(1207,106114483224718),(1209,138555177115772),(1211,29319845722928919699783711),(1212,16980222097),(1213,15503769769),(1215,129208120262874),(1216,26599578080260235488075790),(1218,127558852591799),(1219,10551929467863356932127),(1220,129207784521896),(1223,15503745190),(1224,136904835317790),(1227,136355281420456),(1228,12282306702),(1229,1035930179481075739),(1230,16711983288),(1231,842274297670213779),(1232,1777865),(1234,1135030266030686301),(1236,1116994424628682904),(1237,287236849089221411937397956634),(1238,770203506942501000),(1240,1116998273120780461),(1242,188022327369750),(1243,571983612040409045366091284506),(1244,1026944424327389378),(1246,1896063827473735702),(1248,9298275992726473170974),(1249,3088755),(1253,129207784136843),(1254,129757406134416),(1257,139103993348266),(1258,1116992773347287094),(1259,15772115086),(1261,139104597401820),(1262,9150449851754554531870),(1263,1116999922856960055),(1265,1445686270402904086),(1266,12684992654),(1267,11585073225236054728730),(1268,12618009843414642122777),(1269,129757875929289),(1270,128108608643214),(1272,8670960626972128403595),(1273,1693488158186602552),(1274,1693481561116835896),(1275,36574286124867380379582496),(1277,7084252354570109820987),(1279,247615514018863101733507317766),(1283,9335110972568355045570),(1286,14564253830),(1287,102815948218507),(1288,136905573990569),(1289,10551929440923711389721),(1291,1585320401054203919),(1292,309504657042854804172140847118),(1293,29319661219450040407744537),(1294,127007620407462),(1296,139104597278893),(1297,16926990841650492131688462),(1299,1013424827337719824),(1300,819742551074037814),(1301,16711999696),(1302,29319698144468883111936022),(1303,106665581437101),(1304,860241),(1306,1022417731398590602),(1307,1058448727910523015),(1308,29319698112917294823981078),(1309,29319698112917294823981070),(1310,106114483224733),(1311,10551803340134145040406),(1312,3652752582862803386374),(1313,1053967669614010540),(1314,12765709902292852490266),(1315,29319845736440270149648410),(1316,1359887),(1317,5866758253904959512718),(1318,1544765462205054998),(1320,16926990841650492131721238),(1321,26599578080272879938953242),(1323,15503999145),(1324,127008761110697),(1325,1585333595798052896),(1326,16712024297),(1327,1040432130579177622),(1328,85767947010076),(1330,1589839395724034140),(1331,12987070831177367224400),(1333,136905573728425),(1335,4612122915974116999197),(1337,1544764912113598486),(1338,3579082731495297900570),(1339,1121523865061089449),(1340,702630267856855070),(1341,10551929453568162258970),(1342,2515308503280075497729613917339700),(1343,8043645194137707954209),(1344,1121523865060974759),(1346,136904701354157),(1348,136905574113496),(1350,10552181672741024563231),(1352,36574286156395326617550880),(1353,15772262545),(1354,11437373169657520209951),(1359,12953518141),(1361,1933417),(1363,9150449853955188408377),(1364,871585959133831136440144814112),(1367,136905037242576),(1368,1288047087694594065),(1370,15772369069),(1375,12952510521),(1377,931007081019835655304376189044),(1378,10552181678238582693913),(1381,1139544860908806301),(1382,12618009843415447429145),(1383,106664037671058),(1384,2028466291749552949036331521163270),(1388,10589367913558135283737),(1389,309521584107429388863228280864),(1390,106115422855328),(1391,626472924218563573681246240962),(1394,3039579),(1396,4612203985716957085783),(1399,15839584425),(1400,1585320401323098183),(1401,12953550881),(1402,1933393),(1405,8707872130618105692316),(1406,11806353092076122865689),(1407,127008761258182),(1409,16980467944),(1411,15839338695),(1412,1933513),(1413,136354475475033),(1414,106115489833105),(1415,106115221397649),(1416,9298280516121806602409),(1417,37783211944482009621430304),(1418,37783396411922745173434393),(1421,29319845686869884500394006),(1423,136904701427881),(1424,15503851721),(1425,106115221414041),(1427,37782289539703984942719001),(1430,1139539913844850889),(1431,65289816507427531120648328),(1432,8412710713539151020189),(1433,18136064199188363872485390),(1435,8265010643666361106462),(1436,37782916796570231252451357),(1438,3579060207452397232153),(1439,12550774926),(1440,127558852821209),(1441,9187505488733100589209),(1442,16711999569),(1443,136902150979737),(1446,284752808613717738307371589657),(1447,1058470171877130378),(1448,16712040679),(1451,11806479192865622130720),(1454,136355214311597),(1455,34760196396652087829258272),(1456,1139539913106366621),(1457,1121523315305275561),(1458,16712040617),(1459,1139547610426310825),(1460,127558852821201),(1461,7121294492848293650486),(1464,616563959642325039907743424544),(1467,6383294111765278867592),(1468,139104597016749),(1469,1116992773347090489),(1470,8265123232005697019962),(1471,15772287149),(1473,8296213655892576140887563882962958),(1474,1139547060938997977),(1475,14020088512500852293692),(1476,1008927827197239452),(1478,10551929453568162258958),(1481,114362162716832),(1483,12987052816778589241376),(1484,35063091916325800731099158),(1485,1121523315305160857),(1486,12618090910408166268950),(1487,12618090910408166268998),(1488,309521584070535900715876286496),(1490,284753715345052483775252078606),(1492,626472924513747514806054297794),(1493,16926990841650492131713038),(1495,136903694753961),(1496,9335174018565091754189),(1502,6715331001493094449206),(1503,981863890114265169),(1504,129205167079578),(1507,14020088505352482938909),(1508,125355869692072),(1510,1058448728715944075),(1511,123615100291544634567647238),(1514,8412728729037172129949),(1515,11806208973589042167833),(1516,1049465169229701254),(1517,13651153631026661310546),(1519,29319808829438023770046493),(1523,15772287181),(1524,11141259399),(1525,15503540393),(1526,7121294495598012334134),(1529,869296444452053046),(1531,711654512695975969),(1533,571996609764109550677930729494),(1535,1008921229120831632),(1538,9298167905236373741599),(1539,127005942538390),(1540,873778601589293190),(1541,15570673806),(1542,8043645190835213647905),(1543,11806208973588706598929),(1544,1040450824424702118),(1545,139104865853560),(1547,106114483200153),(1548,11437499272096421175334),(1549,127008760971407),(1550,14020088512500852424796),(1552,12654858277971051143182),(1554,136905037054153),(1555,1062978719977930920),(1557,12617969311018801094687),(1558,1008911880251637793),(1559,12987070831177165439005),(1561,129207784284330),(1563,26296202859679909463449614),(1564,15302230184),(1565,1058449279075737739),(1567,106665245892781),(1568,128657894080601),(1569,94569275572254),(1571,100617260572807),(1573,7084265876919165919265),(1574,1121524965713928361),(1576,873793446607052946),(1577,102816283992218),(1578,1116998273120755879),(1579,127008760971398),(1582,12416532649),(1585,139104865796269),(1586,842273747041968275),(1587,139103993348269),(1588,16980467793),(1589,138555177124009),(1590,123159598211216),(1593,8264979100320718872634),(1594,139102986395821),(1596,309521584107469915760302956561),(1597,1585320401054203921),(1599,1135026963334570077),(1601,51989713904173907562283144),(1602,1058470171877269642),(1603,129207784521915),(1606,129205167136937),(1607,136902151053472),(1611,11342585991),(1613,711649015205322782),(1614,1237127),(1615,1026921882392559784),(1616,1139536614840287388),(1617,9335115465721481019580),(1618,15772434605),(1619,134700644655253),(1620,15906218150),(1622,128655344214185),(1624,9335092958170382573762),(1625,15503990985),(1626,16980189357),(1628,1062978720179396781),(1629,139101174431917),(1630,139104597401788),(1631,606655908033303576105819775126),(1633,1360011),(1634,136904701657257),(1635,129207784415405),(1636,986394983707140251),(1637,8043613682685285965914),(1638,75264192533143952200892568),(1639,7121294485151041167390),(1640,9335079425928473149594),(1642,1058472916629209118),(1643,15637749902),(1644,37783211921949165929889821),(1645,12550660235),(1646,1044958271201542233),(1648,136904567423128),(1649,136904701337773),(1650,1121502422637977753),(1652,284755528844462396551161184281),(1653,123159866613912),(1654,106114214731921),(1655,1058471269778129038),(1657,1134986279256858705),(1658,702640713217220636),(1659,128656820617382),(1661,119860794843274),(1662,129207247405224),(1664,229),(1665,933474495296642634549762899982),(1668,7084252339176946802713),(1670,87971601760395),(1671,139102986281117),(1673,1585320401322639375),(1674,125355869667470),(1677,15772000422),(1681,136904701575352),(1684,15235121320),(1685,125355869667495),(1687,9150404784419448447030),(1688,129205636923579),(1689,986394983572783259),(1690,981884780364947479),(1694,101167351849095),(1696,100616723685511),(1698,711637466842644509),(1699,127005942538418),(1701,127004197142558),(1702,129208119943337),(1703,123708011520153),(1704,16980582593),(1705,127008761110662),(1706,11437499272096421175318),(1707,124806986301610),(1708,1121521114201645228),(1709,94569275523096),(1710,100616656593046),(1711,1026926830463221913),(1716,11544100999),(1717,11544101003),(1719,1409192),(1721,1540340479806816278),(1722,136902151184556),(1725,702645114417979425),(1726,15436447912),(1731,837756402310529047),(1732,86446460892362132850679830),(1734,11437373169657520111647),(1736,106115489849489),(1738,1053965467771215905),(1739,136903694557337),(1740,1121523315305357481),(1742,127008761233591),(1743,11409809553),(1744,130307631538349),(1746,11806461196059701379097),(1747,15237447501882203758617),(1748,123315045737123898500644930),(1749,129207784661131),(1750,837770698042949747),(1751,1058472368484491432),(1752,14027382918),(1755,127008761127081),(1756,1121530462734844057),(1759,100061598367774),(1760,7305658338148569120903),(1761,8634098644228005576842),(1762,113643491624268673533354039),(1763,1896079222515712050),(1765,1058471268301734047),(1767,94569275555868),(1769,111829881506892948957519927),(1771,1135035763588341853),(1772,86871284777103),(1775,127556302250144),(1776,6862891410292029530143),(1778,1139535513248047272),(1779,10551974491763392094230),(1780,129208119910573),(1783,828762947891486873),(1784,106115221364881),(1785,1008893188419747873),(1786,7158165463548002771082),(1787,26297162157928485549760526),(1790,711654513232846881),(1791,106114483200145),(1792,7121285487297299619964),(1795,127008761258119),(1796,9298275991627162722397),(1797,12987052816778924843040),(1798,1121502421430018193),(1799,711652313672720417),(1801,9150593972440189042721),(1804,284753715345052498618726211606),(1806,138554170466473),(1807,1053948428026060816),(1809,55616491367525793297227912),(1810,86446239585456102966550550),(1811,9297861653862831333457),(1812,9335115473969026138268),(1813,16980246701),(1817,1116994972370542650),(1818,1117015864434294873),(1821,22951780374),(1822,1040456873416163496),(1823,127008895238312),(1824,128653061988441),(1825,1035947771532107803),(1826,129207784399021),(1829,11611136139),(1830,106114483200033),(1831,86446682442476294964969504),(1832,1135030259722166361),(1833,12987070831177367224352),(1836,9150233644879191466009),(1837,1035947769452044381),(1838,1134993977180651535),(1840,11584825526706189361181),(1842,1121508470421790873),(1843,1135037410910355612),(1844,1117015865373171770),(1845,981871590654828571),(1846,12282306699),(1847,15771771019),(1848,1008911880251703329),(1849,1008911879848984609),(1850,284755528844466903997535723542),(1851,1058472371504677046),(1852,139103993348283),(1854,1035933478015475745),(1855,58034269170230913495998497),(1856,55616823408919120069157009),(1857,71032730672954526699438214),(1859,42041297796418856933272514776873041942),(1861,12282314921),(1862,309521584070576447957808676896),(1865,2535600816706162261670368614023197),(1869,120409074057355),(1870,614076899472173896322188918918),(1871,106115557187752),(1872,11437814554856864014358),(1873,11437733490063571353655),(1874,623996740321928747606865051800),(1876,1139539913509388492),(1877,11585073224686030372890),(1878,702640708787601423),(1881,1008893188151312417),(1883,8043645194133748531233),(1884,8043645186437167136801),(1886,1053965470993203233),(1887,1035951070201970721),(1889,5608458770086332391440),(1891,284753715308100463677694885914),(1892,571996609764109550677863374870),(1893,878307482668359705),(1894,13651613032275862511698),(1895,7121262959953581621264),(1896,136903694672041),(1897,124807523049625),(1898,1053965470993154081),(1899,1008911880251736097),(1903,1933507),(1904,1026924081684218010),(1905,15503335559),(1908,873801143523885190),(1909,96722736412686113875361824),(1911,1035927980457254935),(1912,8264961087019841667105),(1915,1392655),(1916,1292580927314640918),(1918,123708011552925),(1924,10551803340134145040398),(1925,1932097572362125344),(1927,16617317561422626556905373725637033990),(1928,1139535512979595432),(1929,113643639274792352479641625),(1930,123157852938387),(1933,1044958269993123911),(1934,16711811241),(1935,284752505349182113926925770781),(1936,11843354684208932642848),(1937,9187505471138766872729),(1939,16711999683),(1940,7084369463005371957271),(1941,119860459298963),(1942,792349332072929274772731658272),(1943,136904701657288),(1946,136902218277033),(1947,10551929459065653248025),(1949,708148856186404516949664170001),(1950,9150296712868308394014),(1953,2312442300355490579888528234397717),(1954,936836693692129415),(1957,8264843959346414444571),(1959,103366643662878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088310 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fcc03f80990161 0x1cec0e187a51be2 0x1fec0ea875f03b2 0x1bd40dd87830312) (w 0x6243fd81d90e76 0x1e0c3fa87ff076a 0x2fcc1448d9e80ff 0x6260dd83911b22)) (q (w 0x6243af81d50095 0x76402541898f06 0x12e3c181890e76 0x1d7c3fd82010e75) (w 0x1e940de81c3037e 0x1fd43ff807f0096 0x13046df407f8f06 0x10c3fd851b0386))) (q (q (w 0x289a03fc78300fe 0x2dfc61c4189837e 0x1ffc0c48ced1006 0x6f43af81bf0e76) (w 0x12c3d2878300fe 0x1fec0e0894e8097 0x1e0c02587f103b6 0x28f438685708097)) (q (w 0x1bea03fc04b0376 0x19fc14e829b12a6 0x6ec3fa87ff1a2a 0x78c39d80990506) (w 0x1fc3f88ef10ff6 0x26b43e241898096 0x6240228c970536 0x3bc439d80990506)))) (q (q (q (w 0x1fec03f87f103c6 0x11040c4c04b0376 0x1ffc3fa81bb0096 0x6fc38680f4837f) (w 0x6fe0c485210376 0x624290807f01e9 0x11c5ea80ae81eb 0x3d42b8807b016a)) (q (w 0x1ffc0c4800d037e 0x2be02581bb0fea 0x143c28584ab1d9d 0x1fc439d84470a82) (w 0x1fd43ff81c7038a 0x2bc3af804b0376 0x200207ac1a3129e 0x9440218517112a))) (q (q (w 0xe3c5b5839104b2 0x7843f8804b0376 0x2bc3af80f50ff6 0x19042718dbe8313) (w 0x201c1a382f10312 0x1cec49b838f0722 0x7840ef81c90fe2 0x20240dd80f50ff6)) (q (w 0x2bc3af804b0086 0x12e7a287028087 0x2be400833d1005 0x345c98d4f01c1) (w 0x224c1c140f58a3e 0x6fe17788008313 0x1ba417d88bf0c01 0x70629688a91066))))) (q (q (q (q (w 0xed643a84e50f31 0x15bc0eb88830382 0x1bd42da89d31372 0x38ac14487510862) (w 0x18b46878c7506e2 0xfe41fe855d0bb2 0xfe42a783668383 0x110402688448883)) (q (w 0xa540c68ee08883 0x4741d587510a32 0x11042938367031b 0x4740e0854f07fa) (w 0x6b41fc855d15de 0x89c65a894a8383 0x2a4214ac5a91dbe 0x9c44188a9093a))) (q (q (w 0x1bd44dc856f03ae 0xaac71585b50862 0xa242ec875118c6 0x343c63a8a2106e2) (w 0x89c16a82950c5a 0x16ea220c5a908e6 0x20bc56f857d1752 0x110446983f90a06)) (q (w 0xb9a220c5a9044e 0x18b454282890856 0xa5622085a9052a 0x367c76b42e798c6) (w 0x111e026844583ae 0xf0c4f28281004d 0x197416a84470a46 0x158c173828906ea)))) (q (q (q (w 0x110415683b9052a 0xa542b1836b103a 0x16a465c42818882 0xa542b1828105ce) (w 0xdd42b142818882 0xb9e1b585d2852b 0x11061ba82890889 0x6ec494804d0ac6)) (q (w 0x24a40268440888b 0x24ac3a844418376 0xd9c2928519031a 0x134113822312f2) (w 0x16a431483fd0c5a 0x75c28a89cc831b 0x1344948441031a 0x6ec14085a905aa))) (q (q (w 0xb461688836831b 0x16d20c6c4450319 0x2052220c5a90e2e 0x1116405878503b6) (w 0x11060c682d50881 0x166c223cb51113d 0x140e2d48ede8957 0x11042d482270955)) (q (w 0x3c9c425418d831a 0x16a45b084468883 0x10ac27b889e888f 0x2d441ba85a90b92) (w 0x111e22385a90502 0x2bfa220c4411161 0x111c14a44ab960e 0x111e2238c62852b)))))) (q (q (q (q (q (w 0xb541d183a10381 0xdd414a86290502 0x706223861b0b52 0xeac2db853d0a31) (w 0x2e2465185b6852b 0xa5465d83270406 0x88c3168629090a 0xdc44948d510b52)) (q (w 0x204418387a6852b 0x9c3c28813102a 0xb5414a430785aa 0x22a214ac1c10502) (w 0x2f7a1b8c71d0c0a 0x90a1bac453093a 0x1172223c22304c2 0x14c222ec81b1096))) (q (q (w 0x1e8c17982f705f6 0x1a9435087070d5a 0x1f7c445834d13ce 0x185472187971062) (w 0xa540e0818d04ea 0x9d622e82ad0502 0x20aa179c9511e59 0x16a45a842f79132)) (q (w 0x32c4296881488bb 0x18042ec862709ba 0x1ac435988bf0dd6 0x2a9c407880b0706) (w 0x13de2da856f1042 0x14b4288cf4b10d9 0x1acc35086eb13ce 0x52c1a545178d5a)))) (q (q (q (w 0x3cb441587870a5a 0x21e21a5c5170706 0xbdc25982fb0296 0x14b4377864513ce) (w 0xd2e16a834b12a2 0x13741a58edf1961 0xd1c715843109ee 0x70422e82e70ac6)) (q (w 0x63414a82750502 0xd2e16a82270b52 0x371a259c8c10c01 0x279c75486a50a86) (w 0x367c1e18e6b0622 0x13dc156828918da 0x158c1a38e2b0862 0x89c0c6829505ce))) (q (q (w 0x117427585a908c2 0xb5414081c104ea 0x1341a58a210bb2 0xb9e17d84b284eb) (w 0xa540c688a91066 0xa2415585b50ade 0xcac16a875106ce 0xc4613a85a918c6)) (q (w 0x229c4708f2b0581 0x104c06e85190a92 0x2d4446983f91c56 0xa042d482d50622) (w 0xc4619582750382 0x31d44108aa305cd 0x22a21a5c18d0b52 0x104c2d9856f05ce))))) (q (q (q (q (w 0xdac31484850a32 0x63414085a9103a 0xb9e188834b0382 0xff423d863f18c5) (w 0xd2c17387cd0a32 0xc4413a81c10502 0x202c1b58e2885cf 0x70414085a905ce)) (q (w 0x206a173c311052a 0x17241a5ca8506d6 0x9d42d4831105ce 0xe0c218891285cf) (w 0x20541a58aa70b6e 0xc461b585a91016 0x22fc1988dc505ed 0x1bbc37488a90c8a))) (q (q (w 0xa5426e83110a5a 0xbb41528431031a 0xaac2da856f08f6 0x1464631802711ee) (w 0x2de40e085b70826 0x176414085a90c4e 0x220c16a827505ce 0x16a447b8c630556)) (q (w 0xbde13a82e70bb2 0x110479682f10bd5 0x1e443a18e2b0d5a 0x1374188822710da) (w 0x2de41b585a90c4e 0x10c4372852c8697 0x1e5c4398e2b0e86 0xc4417b8a850696)))) (q (q (q (w 0x17643138b7909ba 0xa042d482d505ce 0x9d414a81c1031a 0x26e44f5847e831b) (w 0x1340c64295924e 0x89c2818294831b 0xd1c3168629090a 0x121457d85a9031a)) (q (w 0x6341a3862d0c52 0x6362d482810382 0x21120e0c5990c39 0x89e00580111cfe) (w 0x5a140c59d132d 0x20f214ac7dd039a 0x1c3462142e78af2 0xc461ed8c1085ef))) (q (q (w 0x20b20e9c1e103a5 0x74e1c281d31a12 0x1eca1a5c0990165 0x7646e743679bfa) (w 0x76439e43c38e96 0x24a417b43db8f0a 0x104e653813487fb 0x23c062893b034d)) (q (w 0x1f545e7863b0d8a 0x31607f81050d82 0x13b41dd8b2d1011 0x100421880c508d6) (w 0x1ff47058a5b0a5e 0x1fd402187f30f86 0x1b8401384c10ffe 0x12ac1dd40c585de))))))) (q (q (q (q (q (q (w 0xbbc370859d08e6 0x15bc1d8855288bb 0x176422e85ff08aa 0x22fc247844b0c7e) (w 0x31437286e90d92 0xbbc42f8807129a 0x149c01387ff0fea 0x1fea062c7ef1002)) (q (w 0x492062c0c50a3e 0x101c234863f194a 0x95437085750776 0x200417788cb08ce) (w 0x1ffc3fa80c5077a 0x2c403b8212818b 0x345203bc29d1e8a 0x344162440799ae))) (q (q (w 0x1f7222ac3410332 0x118604d809d1896 0x11c5ec855f1e5d 0x34545bb829d0cfe) (w 0x11e309809919ae 0x11a60888cbf0f79 0x104e0f584131495 0xa743098d2317b1)) (q (w 0x18442348413021e 0x2f22209c1eb0132 0x156401c403b8076 0x201414e43b38766) (w 0xeb423e848901be 0x6c40d781b30602 0x35440f485231942 0x2e401982c30a42)))) (q (q (q (w 0x8cc47b8d14835f 0x6cc0d7829d0536 0x14840f485231942 0x1d842ed8c78835f) (w 0x208c3c288150e7a 0x2aa405544699042 0xcba235c6cf0dd6 0x1a4c3538c19157e)) (q (w 0x9c23482ad08d6 0x2f7c3c144698172 0x11ae6df8a290ff6 0x8ac12e84690fde) (w 0x148c0d0829d0536 0x7a40dd80b90a42 0x7be0d981ed03de 0x148c0f789d708d9))) (q (q (w 0x7be0d781b30a42 0x345414d828d16a1 0x7bc67085d5051b 0x6bc0d981ed0a42) (w 0x178c6cc828c835f 0x7b40d784971616 0x1a620d7c5210366 0xe4475283271a9a)) (q (w 0x30e20f7c1af0172 0x1754670833b156a 0x148c29081af03de 0xa362ed87d083df) (w 0xcee38683a501c1 0x1e6440183031039 0xcec43a84531156 0x6bc29089a503de))))) (q (q (q (q (w 0xc0e29180b9004e 0x1d5467981d90a59 0x148c14543a59112 0x7bc386830308d3) (w 0x387444841ef835e 0xc0e0d781ef147a 0x28f41818cfd103e 0x7be29181af03de)) (q (w 0x24a40708d010525 0x6be0f781af0a46 0x1fec40a80fb1aa9 0x6ae29181aa83df) (w 0x24e43728af1173d 0x299a149c6d90daa 0x131420f8427121e 0x3022149c4530526))) (q (q (w 0x2647718e6f0506 0xb4642a8b5705a2 0x1314080810913fd 0x114c0b886d51aaa) (w 0x22a416888970d5a 0x1fa415687390f3a 0x127424d8499129a 0x114c29081af0526)) (q (w 0x20dc24e829285a3 0x21fa168c1af05a2 0xc0e4418ab5103e 0x315c2b38de90771) (w 0xc54088823d1292 0xb44181441f8986 0x217a168c5210a46 0xc84234846d8772)))) (q (q (q (w 0x144178841f05a2 0xb44271830285a3 0x1fb2168c5210a46 0xb444558ab5103e) (w 0x3f438e42d18a46 0x2ad440f8dca81fb 0x148c168887110ea 0xa4c5b88b0a85a3)) (q (w 0x1dec3b6876b09c6 0x148416883850ec6 0x6ac02881af0a46 0x2ad402e8cfc8357) (w 0xee45b442d18eea 0x107e2b9859b1456 0x11a63fa8ea3131d 0xa6460d82650771))) (q (q (w 0x2a1436f447b853a 0xc8420fcd01083e 0x11f60d5852305a2 0x11fe11e847b1871) (w 0x16242e94489862a 0xc946db8beb195a 0x1432255c9550912 0x2740db8215141a)) (q (w 0xe8c14e8cc30ad6 0x96412b8beb03ca 0xc941bb8db704a2 0x11ec2b342579362) (w 0xc54088823d1292 0xb440d784ab04ae 0x6ae0d5852308fa 0x36dc5f5826d0771)))))) (q (q (q (q (q (w 0x984136889084af 0xb4612b81b50536 0xdf223ecca119a1 0xd0c291847d19c6) (w 0x14840d78257064a 0xecc009437d85a2 0xb141be83691a52 0xb441a1834504ae)) (q (w 0xecc5e442c5925a 0x95c16282611a52 0x99c67d8592858b 0x217c54283b91876) (w 0x6aa168c5231456 0x31fc74641ab858a 0xd1c1b583690ef6 0xb445858779187e))) (q (q (w 0x14843b681af070a 0x2c2a162c7670a46 0x1dec57484971a46 0xb463b4876b0eda) (w 0x33741a1c57b1ab5 0xd0e1a18612868b 0x181c6ad84e71681 0xdae3b3834312be)) (q (w 0xdac2e9859d0ee9 0x14840d582d1058a 0xa142ee436b8a46 0xf0411b88bf15a2) (w 0x244407880c10dd2 0x39d4523852b1232 0x1dc41c28b0b0ef2 0x1da4229876f0eb6)))) (q (q (q (w 0x191a11bc76d09ca 0x183c5a086e50bb2 0xd141a1857b0a56 0x1d5c6ad84e5046e) (w 0xb14168836b06da 0x1db43b5876908a6 0x6bc2918521070a 0x25cc2dc42378356)) (q (w 0x11c20942c58862 0x295a023c99d03d6 0x3142168c81f0772 0x1c0058009047e) (w 0x22f406881308013 0x6d40d981b718a6 0x9846cf829b0dfa 0xecc0048c571a56))) (q (q (w 0xd0e16888610772 0xd0a1a2c23f11b5 0x8dc29182d10516 0x78c3e543438356) (w 0xa5c14180170fba 0x404520436b847e 0x1c1c24a8dd30212 0x1a941f884270d9e)) (q (w 0x114c19a8ec70d4e 0xce443a4101855a 0x4021b6c5230213 0x210c40a87fb0a22) (w 0xd343f8437d8fb6 0x191419a8333055a 0xf060a589670dba 0x20621f8c3390f31))))) (q (q (q (q (w 0xf0440e826505a2 0x974028845307e2 0x148c12e83f186fa 0x6bc0d5852110c2) (w 0x4841a1805106da 0x6cc14d81e50827 0x10c4a688de88fb 0x263c47f8c08892b)) (q (w 0x3e131800e8957 0xeac22481170b6d 0x42c00782130752 0x6dc14e8233021e) (w 0xab4539400f8a42 0xeae24b81a3173a 0x1e621d9c5570765 0xdf41e086e304de))) (q (q (w 0x220a259c25d08a6 0x99467e44c38b0a 0x1a4c3678b9d0986 0x1da262c2ad05be) (w 0x1fd43fd84950862 0x12cc0078047098a 0x6bc1d985230756 0x6c4078836d00a2)) (q (w 0x4840d588610686 0x43c25582330456 0x3e290810b036e 0x3c3e4826f1039) (w 0x4841a1810b021e 0x4e40158508801f 0x2184023861308fa 0x1f22015c1210356)))) (q (q (q (w 0x33c0b98bbd1d56 0x292c09a813d00d6 0x97429181eb0132 0x85407483f0808f) (w 0x4e4686850905c6 0x2184291847d026a 0x1440d781ab0a42 0x9741b681210686)) (q (w 0x11a203bc00f085e 0x8543e4869113be 0x33c0b98bbd0d4a 0x292c023813500d6) (w 0x10bc03b81eb0132 0xd0c0d785230056 0x3c09081ab10c2 0x82431181008057))) (q (q (w 0x1dfc08040478f92 0x114c76383c1072e 0x11145be8a4680ef 0x11c0aa837d00ee) (w 0x974229813d00d6 0x4c4284856a80d7 0xa0c0748099052e 0x2df45af407783ca)) (q (w 0x292a067c815088a 0x1dc10c410f8132 0xa5c60d84131a1a 0x2834035847d0372) (w 0xd0c02881af0a46 0x68c24b800f06da 0x6ac29088610056 0xa7a007c42f0242)))))))) (q (q (q (q (q (q (q (w 0x3c14d402b813a 0x3c9c21e83ba80d7 0x120c4d080778972 0x1bf409c41738766) (w 0x6dc5f583e702e6 0xac03580990366 0x148409081ab001e 0xd344f18afc801f)) (q (w 0x10a43c782ad01f6 0xae3fc882b0ed6 0x1d5c3c18cf519d1 0xae015845317be) (w 0x14441a683490da1 0x20b43fd80ab0f22 0xae0138e730056 0x22cc6368b670885))) (q (q (w 0x9c58585731456 0x1cf421c888c80d7 0x1ac01588150fde 0x2efa015c0271ce6) (w 0x21d2104ccf51cea 0x210441584290b82 0x82429788fd0dde 0x9b42aa420981f6)) (q (w 0x36fc57488091006 0x1b42104ce730412 0x2ac44182f90b82 0x39cc41688450ff6) (w 0x9c104829f804e 0x684015823700d6 0x148400781af0a46 0x82676187468057)))) (q (q (q (w 0xeba11bc3b308fd 0x3444c283770ba6 0x162412c8257054a 0x30e446a8e9d0772) (w 0x45404e81b51836 0xa744c7847b05e2 0x8f43fb892d1986 0x35c00783b30a46)) (q (w 0x8da08ac02b035e 0xae015811516c6 0x306a08ac2d1046d 0xa6414e826d0772) (w 0x10742c58a5c8687 0x5641a18233199a 0x454015800f0766 0x15cc666402b835e))) (q (q (w 0x16245a843498466 0xa6414e82731836 0xac1a4847b1986 0xae0d78115001e) (w 0xb443bd82751ab5 0x9c3b5875f15d2 0x3ca40c4880284e7 0x2ba447e8acd1012)) (q (w 0x1b2437786b508a6 0x62621c852f0dca 0x1fe403080fb07dd 0x22fc3728285004e) (w 0x10e429781890dd2 0x3a1a030c027050a 0x3ec3aa86cd09ba 0x1cec39f845315d2))))) (q (q (q (q (w 0x9cc03087450ea6 0xac14280270766 0x3c739852300d6 0xae0d781150a42) (w 0x1b4414f869503dd 0x1fec41682f90156 0x1ac030c76d004e 0x6bc00785230056)) (q (w 0x204a015c1150a42 0x10a443a8d551dd6 0x3ec47e87011082 0x1b2437786950d6a) (w 0x1aea035c52f0dca 0x18403581ab0ece 0x39cc29180270346 0x12f45a28497035e))) (q (q (w 0x186290800f0056 0x26845158c6d00ed 0x1fdc18b823680d7 0xac25e80610313) (w 0x1f62015c521001e 0x5640aa8bbd008e 0x79c0dc8d0d027a 0xa6c12e80270a46)) (q (w 0x14ac05540478132 0x204a030c6cf0dd6 0x31a41da40cf819e 0x184055852f134a) (w 0x306434986cf0dd6 0x9c5858285019e 0x45c5a8406183a6 0x11ac06741ab8536)))) (q (q (q (w 0x148c0d08b0b00c2 0x26414e822b004e 0x3b8c023852103a6 0x11e0d7800f0056) (w 0x6ac0238b3f1791 0x250c04c83b30536 0x13c5e440478056 0x11c0d88ee30536)) (q (w 0x3c1d980991286 0x1604443402b8056 0x13e79386ba808f 0xecc18b8d591c79) (w 0x33e08a802a80c3 0xa720d5c3cb1a61 0x27ec41c41af8466 0x28ac45441b1805a))) (q (q (w 0x74e790812e8373 0x79e45b81530dad 0x202a0f7ce51115d 0x20da016c1b1005a) (w 0xa5435541b19172 0x340460b8c38846f 0x9d668083ba84e7 0x254a14acd011295)) (q (w 0x3404256429f9a02 0x4e68080128693 0x281a1b6cd010915 0x3404598437d9a02) (w 0xebe6808b428757 0x4721d9cd010a25 0x3404613411d9a02 0xf066808bc88777)))))) (q (q (q (q (q (w 0x372a1f8cd010da5 0x340464f44139a02 0x11a66808620888b 0x582235cd010cdd) (w 0x340477041619a02 0x11fe6808bd488fb 0x3c8a241cd0119dd 0x340437a448b9a02)) (q (w 0x12ae68087ce892b 0x1072100cd010401 0x3404521441d9a02 0x12ce6808d2a895b) (w 0xe0220ccd010831 0x340418243819a02 0x12e66808532860b 0x1b7a25ecd011abd))) (q (q (w 0x340438544c59a02 0x139e6808e3e89cb 0x1faa275cd010b35 0x340421f44f79a02) (w 0x11066808440887f 0x101a22ecd0108b9 0x340401d44079a02 0x122668084888077)) (q (w 0x1da004cd010011 0x340403540779a02 0x22a4261860480d7 0x1e6a281c6e9117e) (w 0x32b46b7450d81f6 0x7a60f48a3d0722 0xa72288c5d905d9 0x1ab43328513951a)))) (q (q (q (w 0x8ac1a08347025e 0x145e54a8d8d054a 0x4aa20cc4190a91 0x1006200812908ea) (w 0xbde0fa8c1705ed 0x2f6a19bc33711cd 0x9ca23ac3990736 0x72441287650e1a)) (q (w 0x9ca28cc1bb039e 0x16246db427390ee 0x146e2bb85b517d6 0x207c6fb80850905) (w 0xe4c1ca85191076 0xe4e421884d0732 0x19b451f89d71019 0x37dc4da80850da2))) (q (q (w 0x20ec1cc8395020e 0x21341c987890386 0xe4e426833d1086 0xc4e18986b91ae9) (w 0x1466097834709d5 0x132a298ce9f0355 0x25fa1cbc399072e 0x2134265c2ef0a46)) (q (w 0x1eac06783930f56 0x28c430243938726 0x1b2437287130a5e 0xe641ca849d091e) (w 0xe4e1c988488a67 0x14f61cc83950b59 0x24022a7c5a10d01 0xe4c3f9884905de))))) (q (q (q (q (w 0x1fdc4244553909a 0x20ec0e7853305e2 0x147c42185230f56 0xe4c3f980b9104a) (w 0x14cc2a988528a67 0x14cc474884c8a67 0x154e6ab854c8a67 0x15242aac4f909d1)) (q (w 0x155e41e83f906fa 0x2122299c5331091 0x301a2acc533019e 0x214c3b2855d8632) (w 0x123c29e80f1093e 0xe641ca883b1c76 0x39821cac3930fe6 0x1b3c1ca448f869a))) (q (q (w 0xe6c15285c70e12 0x212442185330732 0x19b452481a88733 0xe6c36883948737) (w 0x73c1cc894901e2 0x2e441285590f56 0xe4c3f9823d1086 0x258442643959092)) (q (w 0x21241c987f3047a 0xe5c57284748727 0x1343d5883f10ae 0x14cc1ca80cf0a3e) (w 0x214c4248393101a 0xe5e0068a2a8727 0xe4e4248393072a 0xf2c74181690425)))) (q (q (q (w 0x20b21cac23b1b56 0x117a1ccc8890066 0x24410580c70c76 0x2a54083842d011e) (w 0x74453d8b8d1b1a 0x126415a40918726 0x13cc66c8a3f0186 0x1fec3c18021185e)) (q (w 0x1ff43e188090fde 0x1bac1c981d10122 0x1acc33281710d92 0x1bc17483830d5a) (w 0x372048c051005a 0xbbc6528547024a 0x200c22e8313103e 0x30e05c87511002))) (q (q (w 0x8fc1c781ff013d 0xa6414d829107ea 0x99412182ab0be6 0x2e429182231352) (w 0x82e24a85b6818f 0xd42a982351ad1 0x56c0af83d4846b 0xda411a82bb02c6)) (q (w 0xf0211ac5a70e52 0xad61c782430512 0xf5605c8313191e 0x2ccc12e831d0485) (w 0xc4c05c814306b2 0xc7474f43f581ee 0x2341fa881b0356 0x1d3442587730f2e))))))) (q (q (q (q (q (q (w 0x2e445287b91002 0x8140f883131aa2 0x17420d5c1fd0406 0x11ec14d822b010a) (w 0x88c6d741f184ca 0xd6c1ae8f42840b 0x4a416d887b069e 0x196c34a855715fa)) (q (w 0xef43778b1f0d6a 0x127c50d80fb0a5e 0x21b4732876b0852 0x1fe4218800d082a) (w 0x20ac79a8f1d0b6a 0x1f5c122831d0afe 0xd7642d886f1082 0x3ae46cb84af0929))) (q (q (w 0x21b4420831d181a 0x14843d843f5801a 0x1dac60681c710da 0x160c23f44299056) (w 0x61425a86130a82 0xd2a22fc3210a42 0x21b475b8eb9008a 0x323c21483f508be)) (q (w 0xd2e1ae81bb1082 0x1ea21aec1bb191d 0x5bc3b1873f038a 0xf8420684ba82df) (w 0x94c12880b30c1e 0x39cc04c8cd7053a 0x1d9a1f0c1bb1ce2 0x20c21fac7ad1d96)))) (q (q (q (w 0x283458f84758d16 0xf84290816f192e 0x1c0c47d43e186ba 0xf240c985f5198a) (w 0x1242c183eb016a 0xfd4287847f192e 0x340c2854102de 0x284420681bb0a42)) (q (w 0x335c540829c8093 0x1247388e730132 0x1492024c35d07c2 0x5a0b7c29d08c2) (w 0x4441380b50396 0x117c108818f0016 0x5bc290800d0a82 0x4ec5978139019a))) (q (q (w 0x184c206858304b6 0x88c5088c8f0cd6 0x2d602483210376 0x31aa066c015044d) (w 0xebc1d187510a7e 0x2cc05685d7082e 0x11404c8cd71332 0x12d40dd85250642)) (q (w 0x1d02056c049016a 0x2ce422882703c6 0x6ec23081b71c45 0x302413789028277) (w 0xa6c14182311dd2 0x6520b7c223053a 0x88c1bc81750836 0x25840498882831f))))) (q (q (q (q (w 0x142412985d7031e 0x2740da813b01d2 0x9d479a816f08c2 0xc8405681d70166) (w 0x6ec6478525096e 0x12405a84af096a 0x6d447782128093 0x275c4b0826d013a)) (q (w 0x320a059c3cb015b 0x11404c81eb02de 0x1d4458840458446 0xc84111848d0166) (w 0x4ee1178dee816b 0x4c431480e906ed 0x6dc0d985a3043e 0xebc1e780b31b82))) (q (q (w 0x96c12a8cd7078a 0xfe42eb84b7105e 0x17d424680b500be 0x2d6190813b0446) (w 0x20bc27484190f6d 0x17c1fc85d7095e 0x149405a8c6b0642 0x4ee0068f1c816b)) (q (w 0xeb425d40b5816a 0x64e5d789a1063a 0x7ae33a8c4d0bad 0x3c7429289430891) (w 0x94402f8ceb0622 0x7ae05a813b03d6 0x1522108c4f91051 0xdf402f821103d6)))) (q (q (q (w 0x17c1fc8ceb105e 0xa6202fc13b016a 0x96429a85b50b12 0x7ae182860b04a2) (w 0x165c108c3df1849 0x176420686170976 0x394c373872514d6 0x4ec0f5849709c6)) (q (w 0x89e1a58049016a 0x16bc20682110975 0x8462bd84b90c1e 0x88c11388451102) (w 0x4ec02f81eb19d6 0x88c1084227816a 0x7ac113885919d6 0x229405a813b00be))) (q (q (w 0x3c720f5c05f044e 0x2d420684bb07be 0x7ac18b860f0276 0x84676881eb8afe) (w 0x89e78e841516c9 0x22042718a651ca5 0x287445280270e22 0x2d9413a82510b2e)) (q (w 0x15fc78e82270c26 0x284420685d90ea2 0x2d9464685ae84b7 0x88c2bf82270c26) (w 0x17c0f5821104b6 0xd2c02480b50276 0x138426f8a7c8093 0xf44169805f8726)))))) (q (q (q (q (q (w 0x14ac29786050252 0x226c44485bd1586 0x370a05ac5fb0242 0x18bc22c815b05de) (w 0x56e0898721113a 0x7ae1778db70825 0x122c309857f0781 0x228c2468b4f04ca)) (q (w 0x33c2158773113e 0x127c24e84970a46 0x132c4544227804e 0x89c013849d1146) (w 0x17345b8881c84b7 0x20f404988ab1bae 0x125c2918a5d0aca 0x227c113825b1066))) (q (q (w 0xc7655a84688623 0x89c12d80490622 0x132c44042278a46 0x96e29088830a42) (w 0x1484188c3031101 0x2202113c2270a46 0x6740484321819e 0x331c17880d10b22)) (q (w 0x184c1bd822104ca 0x6b42bc8e07024a 0x135426c840d04ea 0x36ac1cf83f3099e) (w 0x15a417788e50a6a 0x1c41fb819a8123 0x26c0f2815713ca 0x1c613180790a4a)))) (q (q (q (w 0x1e639183690955 0xd7c3cc81590b49 0x1b9c271813d0bda 0x351a092c6ef0cda) (w 0x22741a3838305e2 0x1bbc35a82bb024a 0x49629380d7122a 0x20745ab82f10fed)) (q (w 0x149c06b8915024a 0x2c2a092c6ef0d6a 0x494296852b168a 0x138c29380d7122a) (w 0x66e3888862824b 0xaf413a840d05d9 0x84c4cb8b090856 0xfcc26a823d0476))) (q (q (w 0x153c6528d1b156a 0x1684471822311e6 0x1ee40108796833b 0x2204452888b0fbe) (w 0x1ac30942638726 0xc4c2b98f2d05e2 0x199435688811106 0x1e4440a81431562)) (q (w 0x147c3a385230f66 0xbbc663887e8697 0xbcc083838b07d2 0x50c02887f70ff6) (w 0x148c3d98791102a 0x220440f86650d5a 0x31a179c51f1106 0x34c3fd887f1e3e))))) (q (q (q (q (w 0x14417887a31e5a 0x1e4440a85230f66 0x147c4418881103e 0x2ac433286ad05e6) (w 0x1ecc3c888150286 0x1d1c1a5851f0a46 0x34e28f85231be6 0x228c4cd849d1475)) (q (w 0xd2e24484a285e7 0xeec1808c6d1c55 0x304c4ed845d103e 0xbcc42a851f0986) (w 0x172c38c84dd1c12 0x1d4c2ad81430872 0x14441087bf0f3a 0x34c28f85231be6))) (q (q (w 0x1a1c4e08a9086bb 0x148c2da89cd0ade 0x2ce43e0435f8a3e 0x7441af85970b3a) (w 0x37cc3d3877d0f76 0x14424e851f0a46 0x159c4a4436981a6 0xdf611e819d14be)) (q (w 0x1fba1ddc7830f32 0xeec784881d06fa 0x2343f082f301e2 0x26da179c0510a46) (w 0xdf606b80f1069a 0x1d3439d8de70286 0x134c179873d0e66 0x14bc377866d06d2)))) (q (q (q (w 0x127428f85231be6 0xbce028835d01a6 0x294c49e837d0e75 0x1cd40a184210e9a) (w 0xda667a84390e7a 0x1441ae849d05e6 0x34c28f85231be6 0x13cc7568a7885e7)) (q (w 0x1ae46b7435d9cba 0x365c45588a506fb 0x1e5c1be87988777 0x125c6cb83bb09e6) (w 0x227a1e0ce270a5e 0x35f41e2c42b194a 0xf266cb8471083e 0xf2424b83690a5d))) (q (q (w 0x147c2918df300a2 0x13741e082f301a6 0xbcc28f85231be6 0x38ac3a5436981a6) (w 0x2abc3a643c19b2e 0xf041d28bc70b2e 0x10c467a84390e7a 0xda4295852d092e)) (q (w 0x147c2918df30e5a 0x11921b4c2f301a6 0xa9453d80f10f7a 0x840a18de71e12) (w 0x1cf439a87370e92 0xe4c67a843919e6 0x53c263852e874b 0x1e4c3c2877f034e))))))))) (q (q (q (q (q (q (q (q (w 0x32c2798a7909de 0x1441d2852d06ba 0x34c28f85231be6 0xe4c1b4866d05e6) (w 0x93432480408197 0x41405380a50006 0x1f8420480c1029e 0x1ccc27a808d1562)) (q (w 0x29843c987850efe 0x193433681210982 0x14b4065861506d2 0x37cc29784990936) (w 0x144069851f0a46 0x1d2478740418726 0x41407f808f0e6e 0x50c6f38f091562))) (q (q (w 0x2345c1408f8726 0x205c39e87c70d6e 0x1ea2047c393011e 0x1e9431e80b90542) (w 0x1ed43d082ad0552 0xcbc13b820c8183 0x29c052803d0182 0x5240bc817b0c76)) (q (w 0x1e9c26e8471028e 0xe4c34185230f42 0xcc413c8334807b 0x1ed43d080c10c7a) (w 0x310c32e87a8814b 0x29605282450546 0x5f43d489e705c1 0xd4405280a7181e)))) (q (q (q (w 0x1e9c26e8471007a 0xd54106403d8a46 0x51c1588331066a 0xf4043808b0c76) (w 0x1ed439a86b70d06 0x13c404787a70f42 0x125c26e84710082 0x37cc028852f0a5a)) (q (w 0xbcc069851f0a46 0x1914326866d0d6a 0xf61c980cb06d2 0x12dc1d782951761) (w 0x10c421c83c10e82 0xbcc06980cb007a 0x1cfc152848e807b 0x3c423280b90f7a))) (q (q (w 0x50c6f38f0914f6 0x10639e87350e66 0x3c43f7855d1335 0x2ac43f08b8d1e12) (w 0x31b42214087811a 0x744581806b1456 0x147c29187bb1322 0x191402080870f72)) (q (w 0xbcc01e86ef0cda 0x14428f8df301a6 0x15743c140878a46 0x1f845c6899b01e2) (w 0x21c530808d1562 0x1bbc33686450082 0x130406982f3007a 0x147c2918df300a2))))) (q (q (q (q (w 0x10679d8a60807b 0x2343f08f091b0d 0x22e17886ba810f 0x1eea047c7ad0f46) (w 0x393c04787a907aa 0x127c29786ef0d6a 0x1ecc3d387590872 0x1442608041010e)) (q (w 0x147c01e82071be6 0x127c297408f8a46 0x1ecc3ac8439014b 0x3061898882814f) (w 0x2204060808b1e59 0x22e02880a5108a 0xa8415180e302fd 0xd346078bd70142))) (q (q (w 0x199435686670cbe 0x30444040a18726 0x20540a180a1105a 0x10dc21987db10fa) (w 0x1b94356808b0872 0x184191408b8cca 0x348c189881f0d72 0x14bc24b819b0eea)) (q (w 0x29c045876d0872 0xf404786650dca 0x148c28f80511be6 0x33d405287568117) (w 0x1994372808b0f22 0x148c6f98051011e 0x3cb2045c03d0a3e 0x13ea047c82d0612)))) (q (q (q (w 0xbfc15282ad0a22 0x23c05c87fb0eee 0x231468186ad0896 0x221c04681430cca) (w 0x29440a87911b12 0x29c07c808b1616 0x148c28f8df3007a 0x108449e408d80a2)) (q (w 0x20543c88143011f 0x23421c805101f2 0x148c6f98051014e 0x147c01e808b1616) (w 0x7442ce835e811b 0x1ecc21c87bf0f76 0x3a4a050c51f0a46 0x2843e040a789e6))) (q (q (w 0x147c3d981d1014e 0x21c3d385230f7e 0x1304377866d0082 0x2c2c2918df300a2) (w 0x10628f803d0116 0x1040468c7b0ed9 0x148c6f9808b1616 0x142020c03d0a3e)) (q (w 0x50c07c8a39011e 0x1cc439e87350e66 0xf402087470412 0x14428f85231be6) (w 0x21e515881a8083 0x2d1a045ca2b0ee5 0x272c29b408d83fe 0x95415c408f990a)))))) (q (q (q (q (q (w 0x227a050c31714ee 0x89a060c42b011e 0x390c149819b04e6 0x218c5a7825d0202) (w 0x149c40087df091a 0x229427180c11036 0x21cc215889f0b3e 0x9cc73e40cb8726)) (q (w 0x1ee40a98a751d7e 0x229427180cb04c6 0x30440d82ad0b3e 0x21cc2158801113e) (w 0x19e448540cb8a4e 0x2144eb40d38a72 0x382a07fcb8d01c7 0x734147410189a6))) (q (q (w 0x10946108492820b 0x8f447841478842 0xb241e8805e8293 0x180c302852b1ca6) (w 0x19a433288bf0dca 0x5e60d28a3914a2 0x18ea0bdc3930c71 0xe4c1d3417d8726)) (q (w 0x69e1c986bc82ff 0x18c2103c3930fa9 0xe4c00142098726 0x8361c98bce8007) (w 0x36a2122c393097d 0xe4c010424d8726 0x83e1c9820e8043 0x2ea12ac39308dd)))) (q (q (q (w 0xe4c35b40bb8726 0x9de1c984a884c7 0x100213cc3931199 0x8d43c6428f8726) (w 0xa4e15282da846b 0x2fb214ac0b916d5 0x121c02842a18172 0xaa60d082c68547)) (q (w 0x6120c5c1a10315 0xaa41b341858a42 0xac605c8ece8553 0x132a11cc1c90471) (w 0x39dc2a442c7819e 0x2ae055885c85c3 0x29ea0f5c0cf03d5 0x124a179c1071df2))) (q (q (w 0x4640d486c90846 0x10c407c88af15b2 0xcc618c87f6865f 0xd3643584d31011) (w 0x14bc1a683311149 0x147c44485230f82 0x84c1db8e9a86bb 0xc6446e82b9133e)) (q (w 0xeec24b835c8573 0xc4c41c82390ef6 0x1f0443588ab058a 0xb1628f88890a46) (w 0x1d543bd808d1071 0x7360e681c9039e 0x22240e682c51149 0x73629187c10a3e))))) (q (q (q (q (w 0xb161368d970485 0x2294377823d0735 0x2e441c81cf014a 0x21ac3bd832f01f2) (w 0xcbe05c8839039e 0x4340898cc31245 0x1fb468d88aa8227 0x229411e81131aba)) (q (w 0x222429187c1065e 0x44e28f81cd03de 0xd342978229130d 0x20240e7886b020e) (w 0x147c0e681ef1112 0xcbe29187c10226 0x399a1a6c34d0a5d 0x37c40ff838f1c02))) (q (q (w 0xd342188cf30b6e 0xd764448273180a 0x1c74115866d0a25 0x16e42b7860511a2) (w 0x72417f834d0862 0xcbc41c835d0ef6 0x222429187c110d6 0x147c0e681ef115e)) (q (w 0xa3a089c1131012 0x82410341cd85fe 0x7be16d85dd055e 0x8d415d886905d5) (w 0x1c8c0b1815a865f 0x99c1448549113a 0xc6418a85470fda 0xba43bd8235065e)))) (q (q (q (w 0xaec0d08859038e 0x1aba0adc0b91072 0x332409e89e5010a 0x2f0411a8553068e) (w 0x21640d0826d067e 0xbc441182bb0172 0x8ec491432f9156 0x28d422c88bb02ca)) (q (w 0x22ac19787c1179a 0xcbe41182bb0a9a 0x17a414882ab1149 0x275c455426784ce) (w 0x1e34632892300ca 0xaec01a82eb10d2 0x1fb413388aa806b 0xcac01a832f062e))) (q (q (w 0x14840f08888806b 0x20e445d81110ef6 0xd40ad87c10172 0x76c290888880cb) (w 0x1f0403281590f3e 0x2e441c803502b6 0x1960068cf6806b 0x12aa0adc19d0062)) (q (w 0x34f428e815b081e 0x340038031005e 0xd0c003c70f0a3e 0x327422c402f8482) (w 0xbe01780070482 0x10ac4614031913e 0x8ec0188c8511b6 0x1428f8007005e))))))) (q (q (q (q (q (q (w 0xd5c13e861c800b 0x6c2708254800f 0x4a4295852f07a6 0x1a4c32c86eb0256) (w 0x2eac16d8a5100aa 0xa3a017c0f70392 0x14ac297801b02a2 0x1bac09581a511ea)) (q (w 0x3dc0e486590c86 0x13842df8a468037 0x8240bf82b702a2 0x39c32786510d0a) (w 0xf5c00e80bd08ee 0xb240e4812b0252 0xf440f7820e8063 0x14bc0a8802309c2))) (q (q (w 0x1bbc0d288f50a56 0xc432a865b0cca 0x1aa430282dd0592 0xbc00d871b0d26) (w 0x6e25381c901ee 0xbe1e980a3007d 0xc63a681df0ee5 0x1dcc1c8851b064d)) (q (w 0x964193403f8eea 0x383a051c3910b72 0x1d2a05ecc97013a 0x35ec0188233147a) (w 0x48429381bb1ce6 0x250c24140f783be 0x7844198831104e 0x944587415b8132)))) (q (q (q (w 0x69451e8d6e834b 0x56e07b81bb02b6 0x1e641c8896f03d5 0x6ec0ad87870f2e) (w 0x3dc04c81e103aa 0x2f46d8897a81ef 0xc4c051829d1ade 0x2e43a780311a36)) (q (w 0x6ec07b89411ce6 0xc60ef81210a4e 0x1eec586881f09c9 0x2f614e8c9b0f72) (w 0x1ee45868233199d 0x39c475982a9017a 0x72409085270062 0x1dcc189803e8063))) (q (q (w 0xc40dd82730eea 0x270c300403f8172 0xbbc156854b0b86 0x1d4c3a78c330a86) (w 0xa246ef856f1252 0x3f430040bd871e 0x1e7c3cc82ab0bb6 0x265c05e81d90f3a)) (q (w 0xf6c1a382910512 0x377c56e838f0ade 0xbc418f83c31252 0x35ec38680b90086) (w 0x35ec59181bb007e 0x129201fc03f17ee 0xa0c007827f052e 0x123421780170a46))))) (q (q (q (q (w 0x75c616874f0e9a 0x149c01f8031070a 0x30b406782ee802f 0xdac1258c56817b) (w 0x1234291800f04fe 0x20cc05e81d7185a 0xe1400b81e31062 0x5e0188527007e)) (q (w 0xec47978b1f1a51 0x2f66948988807f 0x42c07480f304e9 0x8c410a40f3802a) (w 0xa6c14e828304de 0x3f63a8821481ef 0xdb44918c1d10a9 0x136c03b84dd0a0e))) (q (q (w 0x50c42086e30a3e 0x1c9419a813d02a6 0x165c16f868f123a 0x1bc4355858f020e) (w 0x97414e822b0056 0xeb41d083a90432 0x3f41568215073e 0x263a015c7c90f8a)) (q (w 0xb5410a802b052e 0x36743fa402b80a2 0x8541ce82190056 0xac13686f08057) (w 0x2ad43dd402b8d7e 0x3f62ce87ba80ef 0x4ba0adce5b1149 0xb62097c9e711f2)))) (q (q (q (w 0xe2c14c82f10456 0x279c19a834704ba 0x69615686930d4e 0x72641581531015) (w 0x25920efcde10f4d 0xa6411581df1cd6 0x35bc178836f0512 0x1c341a384bd0722)) (q (w 0x1fe05c807f0376 0x1efa0efcdff10fd 0x70c43f41e19cb2 0x8da0e1cdcf1886) (w 0x22020f1cd691ad6 0x72c3a741eb9cfa 0x92433841cb9a96 0x83e2fe883683df))) (q (q (w 0x224210acced1121 0x1bc444f894300e2 0x1c6087810b0a46 0x1c40ab81550de1) (w 0xa7411f889e80e3 0x76c3cc8071012a 0x20cc75e8ed51b2a 0xdbc10a40718a4e)) (q (w 0x37fc448409580e2 0x25603880950712 0x5c04a80310ee9 0x1d3c21f8774802f) (w 0x1e6448d81d903aa 0x5e0dd8071002e 0x2242038c1ed087d 0x1c3405c8803031a)))))) (q (q (q (q (q (w 0xcca0aac1ed012b 0x1e641ac814b00a6 0x198c322872504e6 0x375c72986ef0dce) (w 0x1d3c00b852310ea 0x14e0aa88ab00e2 0x22a2038cc8f1121 0x7b4432849d168e)) (q (w 0x7b425e405380a6 0x1492029c053103a 0x279a0a5c0530a4e 0x199c178891d153e) (w 0x219400b8a7b0a8a 0x207415680530f76 0xc020aac0b91006 0x66431580eb1aa2))) (q (q (w 0x50c3cc81f506e6 0x14c3dd8155027a 0xd540f740eb903a 0x279c1a882df1c16) (w 0x199448e86910dca 0x379c78f86670cd2 0x137428387990286 0x5c44787e301d6)) (q (w 0x2194083812106fe 0xab40a580530f76 0x3ae05c8803103a 0xb7c705835303dd) (w 0x1a4437289e7000e 0x19a4332891d0e4a 0x41c53d85450cce 0x7040bf4007855a)))) (q (q (q (w 0xc34338869b06ae 0x55416582ce82ab 0x92424c849b02ab 0x355416f8e0b0a56) (w 0x199439286910dca 0x55e15686670cd2 0x113c2ef84991731 0x41c00b84348333)) (q (w 0x1eec05c880310ca 0x1bac68941c180a6 0x1a4a0ecc72b03ab 0x92416f81d583aa) (w 0x2e340ec81c102aa 0x6641bf812102ae 0x207415680eb1156 0x14c3dd8865020e))) (q (q (w 0x223c00b80b91006 0x8c0bd41558fc6 0xd5c34a821d05be 0xbf417a8b870dde) (w 0x2e340ec81551c16 0x1c0a6814f02ae 0x3ac455837f0242 0x2194083881d055a)) (q (w 0x2e440180530f76 0x1e3f1888f002e 0x2e3400381d51529 0x5c44787e302ae) (w 0x3ac455812106fe 0x200c083881d055a 0x219402987bb0172 0x556046874e800f))))) (q (q (q (q (w 0x1f8c24d820704ee 0x21940838017111e 0x14c3dd80b91006 0xf3401280c882af) (w 0x24d461580c98a5e 0x151461b8055020e 0x2a5434986eb0d9e 0x55c45441c1855a)) (q (w 0x190c0e08157893a 0x223c3f18a950d26 0x20741568199002e 0x1eec05c8803020e) (w 0x1c277886500a6 0x21920e0c0eb1156 0x8340d2415782ae 0x190c34882df0046))) (q (q (w 0x1f8c13181570cd2 0x20741568199111e 0x1eec05c8803020e 0x1c277886500a6) (w 0x245a0abc0eb1156 0x19a433289390dca 0x19f41164199802e 0xb7c12480230006)) (q (w 0x32424940038d26 0xc36786eb1856 0x66453d814d029e 0x2194083801702ae) (w 0x223c3f180530f76 0x2e4401881d055a 0x3ac455800709de 0xf3429740038382)))) (q (q (q (w 0x13bc12682630926 0x22a460b80708047 0x41c0148493093a 0x1eec05c880310ca) (w 0x18f2014c1f500a6 0x8344f3835706a6 0xb7c12480230052 0x247434889390dca)) (q (w 0x2e3433386690cca 0x1e6400381c10006 0xab407588ab0042 0x5c44787e3103a) (w 0x2e44018865020e 0x382a001c0530f76 0x58c454845509ba 0x5c0fa8ce506ca))) (q (q (w 0x52c00188650172 0xb341658182800f 0x151416f8249061a 0x1a44333865f020e) (w 0x1d3a010ca7b0cd2 0xd1c039838d03fe 0x5f407281830302 0x1a7c01082af054e)) (q (w 0x4841bf87e30ca6 0x200c53d86670cbe 0x8e454831f0172 0x3ba2014c43b1c3d) (w 0xd1c1a0833f02d2 0xa9415380e50306 0x8c01080190002 0x5fc131869d0ca2)))))))) (q (q (q (q (q (w 0x126418f8029034e 0x13cc24d88a91636 0x1c3cc8c2f07f6 0x199c332865f0dca) (w 0x5c427888f14f6 0x2194083812106fe 0x14c3dd80b91006 0xc01988ab0296)) (q (w 0x22445cd889e8003 0xb3a003c8a912ae 0xb7c124830d06c2 0x55200cc107152a) (w 0x127400340218112 0x1e0018865092e 0x15422b802502f9 0x1b245c68c2b0926))) (q (q (w 0x14ac37786e50cda 0xc7c4544023820e 0x1f8c011849d000e 0x1eec05c8803002e) (w 0x1e000886500a6 0xc7c45485db13ed 0x22ac432801705e2 0x402011c0030066)) (q (w 0x2e44018017093a 0x9643280530f76 0x2e4401801712ed 0x15602987bb10ca) (w 0xd1c0c3840b0c39 0xa94153834101ca 0x5ec32786970032 0x1c945c680210412)))) (q (q (q (w 0x1b9c33686630d2a 0x98c014852d0dde 0x50409f80550932 0x944548ce50f32) (w 0x223c3f180070046 0x2e4401837f002e 0x219402987bb0242 0x4f400180331156)) (q (w 0xd9422a40078002 0x1374279879903ea 0x22ac000813d000e 0x605c80030066) (w 0xe27982730f31 0xc45581f50129 0x127417889f2800f 0x22444548cbb1442))) (q (q (w 0x22fc26e800108d6 0x1c3cc8de70cd2 0xc4558033103a 0x2e44018865020e) (w 0xf200cc0530f76 0x52c00c831b1be2 0xc4558033000e 0x234082874e8007)) (q (w 0x2194083849d1152 0x14c3dd80b91006 0x25bc44840078006 0x4143a781ff19da) (w 0x1bbc3368b8d010a 0x41c00b80070a56 0x1eec05c880310ca 0x292001c00300a6))))) (q (q (q (q (w 0x5e21880078dd6 0x28bc74f8d750715 0x1a5414982ec8033 0x14ac4fb86ef0bb2) (w 0x108421289808043 0x1432011c4d3014a 0xed4115852b0d1a 0xcc0c681e9120a)) (q (w 0x93c33b8278804b 0x382c30283d3003a 0x1b94389812b0a1a 0x1b44364865b0d2a) (w 0xbfc07d8075145a 0x14e518852e8053 0xee444f8cb30071 0x15608b85a68073))) (q (q (w 0x11c41fc82870999 0x1ce40f837c80e3 0x226585819b1882 0x54c0f3842705e5) (w 0x218a04ac87908a6 0x57a064c8650d8e 0x23c44286ed068a 0x228c2298b270f3a)) (q (w 0x128443c88af1152 0xb4407040e5804e 0x3ae28f82a310c6 0x228c080c19d10a1) (w 0x40472041059152 0x3ac08284a10ee6 0x25471941058112 0x13428f84a101ca)))) (q (q (w 0x18d44ea80eb00b2 0x2560448521020a 0x1de43b983391c81 0x256044851f012a) (w 0x21a072c0eb0111 0x20c509408782a6 0x3422980f9010e 0x20c51588728107)) (w 0x41c00d0a3e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1053948425945374817),(1,128655813714017),(2,15100993671),(3,15827743312240775004185),(4,127004868599943),(6,1843409),(7,127004264570995),(9,11544101011),(11,15828247720897068400665),(12,1121502972796690600),(13,164713282907300581937537245383196120678425),(16,285857295099459439154265002365190611927062),(17,29319698144455136666443801),(18,2821362808134939609700038467002122927455076377),(19,1491030),(20,20106601917395091675491291283084017689),(21,94018043199622),(22,1135012671697158205),(23,1188994835135143942),(24,6509830169),(25,16980123835),(26,1135009922716500082),(27,1040455771018903687),(28,128658431549555),(29,106114349072544),(30,986390583445758096),(31,1121523315104071852),(32,120409006768272),(33,12214255649),(34,4422045669343667388086166041477234),(35,9298276029017134923869),(36,136903828775026),(37,4219221575121203500561090022088818),(38,2072801),(39,136904701313176),(40,1523798),(41,1585324799705153568),(42,8744603470484892614770),(43,704545),(44,9150296712869919252510),(45,1927667096901656607),(46,139100704678057),(47,2515308503280075556285756197109812),(48,1121523313224900780),(49,124259444605014),(50,128657961468070),(51,8634089641975949262962),(53,1121523315842424976),(54,15436824744),(55,864778000343646272),(56,9335174016364054904946),(57,16712032487),(58,12618117929805699014681),(59,119858378555422),(60,539800496930583644039686439026),(63,539800194772803118437390622753),(65,616562148504179456998845440025),(68,15033630809),(69,136903157547032),(70,136902150922385),(71,8670987648018593267827),(72,22747239882981133873975644872485454700356066754650),(73,9298280538107340922913),(74,1116976278189842464),(80,1121515067021910185),(81,9150521915397517869208),(82,12986944724889504055321),(83,309521584070576445756839034909),(84,114910240563337),(85,846818694760563553773871104055),(86,8670843515786207772786),(87,15100985398),(89,1058448727440703602),(90,281388759364315432095647388939581475090411104866869270),(91,8486511180832601014303),(92,1581239),(93,29233222134314316329594321042099601097795785900042),(94,129206173663400),(96,1035947773613490291),(97,986394433749401654),(98,581898014015761143377825095703),(99,74962071772216086003818610),(100,12550856790),(101,1035947773277397089),(102,1008913531800895521),(103,15503450227),(105,559615093345319639192598921270),(107,15503646784),(109,12886401088),(110,1099002566376079474),(112,14631141544),(113,15772114959),(114,83570601959510),(118,1121523314231451763),(119,121506505072786),(121,524948237777475844894878752904),(122,123708011446425),(123,71031550000255822057382030),(126,139104127008798),(127,86446866914381592246091807),(128,129208120254647),(129,824242854582894678),(132,15503933530),(135,716157013416132753),(137,16913227900),(138,15503646835),(139,15906201768),(140,15201053931985456078873),(141,15100903592),(142,12013895848),(146,579425760603833660335813566555),(150,544759209186050273497125691537),(151,299616248522722925113529073690),(153,1499200),(157,16711950505),(162,10589489547030414426144),(163,26599578129812475840028694),(164,1040432129908039794),(173,1135033564565086301),(175,1022419930287661190),(176,986374640325763211),(179,842260551895662620),(182,27808651527870649867649046),(183,4422045669343667388088365601636466),(184,3383607),(185,127008627171477),(186,623988277804297944960393756820),(188,1349350269887736214376938461898709597021224982),(194,123707944304754),(196,136904701304947),(197,981886983817388059),(198,16979959863),(199,5111674833571630244241344797294740),(200,29319698144460634224582678),(201,1121519465470959768),(203,66496823744058005826723980),(206,15772082349),(207,129208120254682),(209,14564114486),(210,15791282185049337159706),(211,1824012830304206920),(213,1121525514932592801),(214,124258908258418),(215,15503532174),(216,5801383230797404846343258486087702),(220,128658364301432),(223,1058470719216566326),(225,8264916056527368060961),(228,8043645209524696244251),(229,70730683554865774145839137),(230,209531928449054416897175884165599798392596960473333766),(232,10604134430),(233,299610809352780439751368302624),(235,1008911880117420065),(238,14631026718),(239,8265010632119475642464),(240,9150296708473952673817),(241,67706192335072198485213217),(245,1035951072483721249),(248,39050758041162360722453954209557766166),(249,15705325740),(253,8043645194136902647841),(256,8302025737250526142609),(258,129208052793517),(261,129756600746129),(263,9150449838560012861473),(264,1121516166264987762),(265,873790146729820294),(267,873796743799586950),(268,124804368777350),(269,139104597401693),(271,873791246241448070),(272,873793445264703622),(274,1843230),(275,105565331382361),(276,86744006622064543264923670),(282,842273747042017394),(284,436896996973076505),(289,126456052400296),(290,7626493056676983223126425174900808),(291,106664910200985),(293,129208119517298),(299,1040434330676306035),(301,10671243360),(303,197919140020264),(308,15503646735),(309,477879613958434222971333853206),(313,12953297049),(314,116561924391106),(317,12618117929804692135951),(320,1139547060939047080),(321,716158662683549838),(322,1116998272919207993),(325,15772369064),(326,37783396492984790827851801),(330,869298643206905910),(335,1040438178027462802),(336,869298644482064438),(340,1008893188419813409),(344,869287097595772944),(345,129758144553130),(346,1035934029382484128),(348,9187464943690929594521),(349,102816619585650),(350,100617327632498),(351,1785946),(352,102266796662930),(353,102266796662899),(354,75264303276671983716581529),(355,15772475551),(360,15503532147),(363,1139547609687883890),(368,126459072610486),(369,1900739),(370,1121523315909263513),(371,9335174024612338540658),(372,864778000343646241),(375,129208120270962),(379,869281600038445086),(385,127008627179616),(386,1917097),(387,554663030919919810375934492727),(391,9187347830307059146785),(392,15034171488),(393,136904970133697),(398,1058465770475085938),(400,123155973562464),(408,136904701304985),(411,8264983605017978347550),(412,15772475610),(413,981890834189516953),(414,15772475617),(417,127006143725683),(420,1013429226861772953),(421,8523233532201160351859),(438,9298280536465255104627),(440,15939103901042480971832),(442,299616249703454172812820086813),(445,7158178972145177116786),(448,100616857919638),(458,8670987648568349089959),(459,16711999713),(460,1008909129190473792),(461,1950149900264267798),(469,995415927595483293),(471,1121515617918664857),(473,1139532215182966941),(474,1053962170041901149),(476,15705333875),(479,124808731189362),(482,15436456051),(483,13423403142),(485,15772180667),(487,106114214781081),(490,136904969822368),(494,11806974655895244832800),(497,623997044066219332790608076914),(498,9187577550176569983128),(499,455612715245090992391564951686),(502,134705409843314),(503,1022573837773095336522956595222),(504,1135043457083310194),(508,139104933027954),(509,106390084357094681826557981),(510,9334921783996650299422),(511,14832836802),(513,869297543762387097),(514,139103993389225),(515,15637774478),(520,15503794321),(521,129204160364703),(526,103916399558813),(532,981890282084319265),(533,15436898419),(542,16711999693),(544,136904030494929),(546,101167352086696),(547,126456388042925),(552,1017928977057505394),(556,842273746773524594),(557,1121523315909173362),(558,9335110974217756622962),(563,1058473471284658290),(564,94569275580530),(566,136904903024755),(569,1139540462795399282),(570,1035933478015926305),(572,119861331779730),(574,103366643744922),(575,1013431425616593053),(576,138555110105305),(577,129205636759694),(582,15771885707),(586,116562259886225),(593,837770698042974323),(594,1058472917166243954),(597,119858311528562),(598,128655344197804),(600,71031291804382835762086022),(601,11544101031),(604,8671010165468115255410),(606,106115422748825),(609,1117021365481447511),(610,136904701214888),(612,1135044009322422387),(614,134155587002482),(617,13023797680638599102495),(627,15503556776),(629,16980467900),(635,1013415481824919616),(637,13872496542762007986201),(638,1053928079074238523),(640,66196547657538609962229900),(641,106696854220017049692463160),(646,11437526309087280939033),(650,139101979648157),(651,51511378028583478253358502514576850975),(652,96723400680084068257685536),(664,129205569806504),(669,9298280537015010918515),(671,129207784652987),(675,1135043460707270770),(676,15705358563),(680,206716307021912),(682,1099002568523849842),(688,75264155684704996470218931),(689,1139547057784463475),(696,100067102228534),(719,139103993348314),(728,623996741834566266351730892914),(736,130874890816799388060811296),(738,13651113095329869389874),(743,138555109695602),(752,1121523865665069209),(754,129757875871910),(755,100616656593031),(759,846825948315508283489259511896),(760,1135044011000389803),(762,1121525515335049330),(763,138553699827826),(764,138555110105300),(772,1139547609016713330),(774,309512515282083774287235506198),(780,837770146273615987),(781,139101241450653),(783,5801393134317497642352485331558432),(786,41210814433556603670356409465697288326),(791,1017933375104016498),(793,13651153631026661179442),(794,100066162573335),(795,9335169523210190692467),(801,3514655),(805,3285257),(811,3449113),(812,3514649),(813,3547417),(814,139101174341747),(816,129207851475113),(818,3383583),(822,3547423),(825,15503999159),(829,76170997470230225832083610),(831,6383294111765815763079),(836,15503851689),(840,3449143),(842,3547447),(849,2332704912893443004169322554933273),(853,711649014735487006),(858,3547457),(860,136904970133677),(861,1121523313828888728),(865,13023964301730452537376),(868,3383639),(870,284755528881373903497283764246),(874,3383643),(877,3514715),(880,129207784661197),(885,3514721),(889,36574286205931623916429337),(891,124255217016946),(894,92368641532038),(895,15201053931985523187737),(898,3416435),(902,106114214789273),(906,37783396497499936803749944),(911,3579060201952221806617),(914,3416445),(915,10588822942266880737311),(919,3383667),(936,107214867447922),(942,136902151053427),(960,136355281420461),(965,309521583664748077784295014425),(966,842273747041992818),(970,71031550081317866168205446),(997,864771402066083904),(1001,15772475565),(1006,1008886590141939808),(1010,1292599620488855608),(1011,846779546498056307),(1019,15503655095),(1036,102266125484090),(1039,15772475561),(1050,29319698072384898177646614),(1054,1139547610493419634),(1059,1040426632819646579),(1071,16711999714),(1075,606662256222175263997708968090),(1087,123156846411872),(1090,1117021912754765944),(1104,9298276034515633184920),(1110,1008889883777048600),(1114,56524034345510701504708722),(1115,10551947470165694996502),(1117,842273745968218226),(1118,6899902032168378056819),(1119,3449209),(1123,36574286124867380446691360),(1124,36574286124865180886564896),(1127,1121520566325100658),(1128,4464580488031405129753),(1129,1139547609687761010),(1131,1139547605325471858),(1132,309521584070549424160954171448),(1133,129205166981262),(1134,101167351931015),(1140,129208120197234),(1141,136351992373368),(1142,8670956105778502656114),(1147,139104596893867),(1149,128658095685801),(1154,128655344107686),(1155,3121505),(1156,1139513522008596634),(1158,127244054745456930695086105),(1167,299616249482075199291347124249),(1174,15503646890),(1175,36574286156372784414244886),(1176,1540279456910983183),(1177,309519768837001462063827255318),(1180,3449175),(1182,26599578080260235488083990),(1183,309521584070549423609117614102),(1185,127004935708817),(1188,127005875388566),(1190,1117015865104736310),(1192,9150593972441799458873),(1195,106115422945453),(1200,15772115110),(1203,12765583798204147130397),(1207,106114483224718),(1213,15503769769),(1220,129207784521896),(1223,15503745190),(1224,136904835317790),(1227,136355281420456),(1234,1135030266030686301),(1237,287236849089221411937397956634),(1246,1896063827473735702),(1248,9298275992726473170974),(1254,129757406134416),(1259,15772115086),(1262,9150449851754554531870),(1267,11585073225236054728730),(1268,12618009843414642122777),(1270,128108608643214),(1272,8670960626972128403595),(1274,1693481561116835896),(1287,102815948218507),(1289,10551929440923711389721),(1291,1585320401054203919),(1292,309504657042854804172140847118),(1297,16926990841650492131688462),(1301,16711999696),(1302,29319698144468883111936022),(1303,106665581437101),(1306,1022417731398590602),(1307,1058448727910523015),(1308,29319698112917294823981078),(1314,12765709902292852490266),(1315,29319845736440270149648410),(1318,1544765462205054998),(1320,16926990841650492131721238),(1321,26599578080272879938953242),(1323,15503999145),(1324,127008761110697),(1326,16712024297),(1330,1589839395724034140),(1335,4612122915974116999197),(1339,1121523865061089449),(1343,8043645194137707954209),(1346,136904701354157),(1348,136905574113496),(1353,15772262545),(1370,15772369069),(1378,10552181678238582693913),(1381,1139544860908806301),(1383,106664037671058),(1388,10589367913558135283737),(1389,309521584107429388863228280864),(1396,4612203985716957085783),(1401,12953550881),(1402,1933393),(1409,16980467944),(1417,37783211944482009621430304),(1418,37783396411922745173434393),(1424,15503851721),(1435,8265010643666361106462),(1438,3579060207452397232153),(1439,12550774926),(1443,136902150979737),(1446,284752808613717738307371589657),(1448,16712040679),(1451,11806479192865622130720),(1454,136355214311597),(1468,139104597016749),(1469,1116992773347090489),(1474,1139547060938997977),(1475,14020088512500852293692),(1478,10551929453568162258958),(1483,12987052816778589241376),(1486,12618090910408166268950),(1488,309521584070535900715876286496),(1490,284753715345052483775252078606),(1504,129205167079578),(1510,1058448728715944075),(1523,15772287181),(1524,11141259399),(1533,571996609764109550677930729494),(1535,1008921229120831632),(1539,127005942538390),(1540,873778601589293190),(1541,15570673806),(1547,106114483200153),(1558,1008911880251637793),(1569,94569275572254),(1571,100617260572807),(1576,873793446607052946),(1577,102816283992218),(1578,1116998273120755879),(1579,127008760971398),(1582,12416532649),(1585,139104865796269),(1587,139103993348269),(1590,123159598211216),(1593,8264979100320718872634),(1599,1135026963334570077),(1603,129207784521915),(1607,136902151053472),(1611,11342585991),(1618,15772434605),(1620,15906218150),(1630,139104597401788),(1633,1360011),(1635,129207784415405),(1637,8043613682685285965914),(1642,1058472916629209118),(1645,12550660235),(1649,136904701337773),(1654,106114214731921),(1659,128656820617382),(1662,129207247405224),(1684,15235121320),(1687,9150404784419448447030),(1688,129205636923579),(1689,986394983572783259),(1690,981884780364947479),(1696,100616723685511),(1698,711637466842644509),(1699,127005942538418),(1704,16980582593),(1705,127008761110662),(1706,11437499272096421175318),(1709,94569275523096),(1710,100616656593046),(1716,11544100999),(1719,1409192),(1721,1540340479806816278),(1726,15436447912),(1739,136903694557337),(1742,127008761233591),(1743,11409809553),(1744,130307631538349),(1746,11806461196059701379097),(1747,15237447501882203758617),(1749,129207784661131),(1750,837770698042949747),(1752,14027382918),(1756,1121530462734844057),(1772,86871284777103),(1775,127556302250144),(1778,1139535513248047272),(1785,1008893188419747873),(1786,7158165463548002771082),(1791,106114483200145),(1797,12987052816778924843040),(1798,1121502421430018193),(1801,9150593972440189042721),(1804,284753715345052498618726211606),(1810,86446239585456102966550550),(1818,1117015864434294873),(1826,129207784399021),(1829,11611136139),(1830,106114483200033),(1833,12987070831177367224352),(1842,1121508470421790873),(1844,1117015865373171770),(1845,981871590654828571),(1846,12282306699),(1847,15771771019),(1848,1008911880251703329),(1850,284755528844466903997535723542),(1852,139103993348283),(1854,1035933478015475745),(1855,58034269170230913495998497),(1856,55616823408919120069157009),(1861,12282314921),(1869,120409074057355),(1871,106115557187752),(1872,11437814554856864014358),(1881,1008893188151312417),(1886,1053965470993203233),(1892,571996609764109550677863374870),(1894,13651613032275862511698),(1897,124807523049625),(1899,1008911880251736097),(1905,15503335559),(1909,96722736412686113875361824),(1911,1035927980457254935),(1915,1392655),(1918,123708011552925),(1925,1932097572362125344),(1928,1139535512979595432),(1929,113643639274792352479641625),(1930,123157852938387),(1933,1044958269993123911),(1934,16711811241),(1939,16711999683),(1946,136902218277033),(1947,10551929459065653248025),(1950,9150296712868308394014),(1959,103366643662878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088310 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264403b8a770235 0xe2043c5210a3e 0x4160ce80eb94ba 0x21c04180a101c2) (w 0x254044851f092e 0x15cc40d408781ca 0x3c7426240a182a6 0xc8a03bc0770f72)) (q (w 0x15cc30982570032 0x1dc04180c11e4e 0x21c28f800d0a42 0x125c044809501ca) (w 0x22400680950116 0x1e74208847e8033 0x228c42a81e1037a 0x206a02cc4a100b2))) (q (q (w 0x137405086a306da 0x21e1b688308107 0x1f9a045cefd0f1d 0x384045808306c6) (w 0x2e464780430076 0x1dc0e381bd010e 0x147c09380590a76 0x150402b8521009a)) (q (w 0x125c00680190376 0x67c3ba40198112 0x22428f80190ee6 0xee47488a28033) (w 0x23a443140599152 0x2ad4255407790ca 0x16409d8a2b113e 0x147c03b800d0942)))) (q (q (q (w 0x1dcc474877480ef 0x64044851f00ee 0x284c09e88848033 0x20e064805080ef) (w 0x1712043c0cf1145 0x242456582a50bb2 0x4f426e80470f3a 0x1c143668e750362)) (q (w 0x1b2c07c866d1426 0x21c2f787bf0da2 0x20c05c888710f2 0x196c05d40478032) (w 0x2292043c6b50cda 0x167c044c15b162a 0x10ac44f881b1062 0x11c05c8525019e))) (q (q (w 0x10ac29f889e8117 0x22e0458525019e 0x12440a880870da1 0x114c07c891f0612) (w 0x21b419087b3105a 0x11c04587db10fa 0x11e00c80830172 0x21e41b82390f7d)) (q (w 0xee444f83bd1b39 0x16dc364859d0926 0x1254020408b8232 0x18ac17184ff0a0e) (w 0x369430283470ade 0x1ba42ec86b5117e 0x10c405288c90dde 0x1e9a04ac3090116))))) (q (q (q (q (w 0x44c5d0834f0472 0x2561848523012a 0x1344182811d0681 0xd1c2b1862b197a) (w 0x1bbc2ec86b51b4a 0x22c21880a51192 0x148c04380950612 0x192c328408b8172)) (q (w 0x2fc073801f005e 0x4a409584910926 0x196c36484ed070e 0x231c464835b0d6a) (w 0x2e84537871d0e26 0x22c0898f130bb6 0x2e429180870612 0x6741688c42803f))) (q (q (w 0x3e43dd87b9005f 0x20c0238523003e 0x15bc78d401f8032 0x1b4438e84930c0a) (w 0x3e4184823d0736 0x7c3d988871102 0x20c02385230266 0x1b2408c401f8032)) (q (w 0x20ac0e4891e808f 0x149406780ca810f 0x2ec1cc408b803e 0x205435686550cda) (w 0x54c0a883ef0da2 0x18d417f80ab051a 0x1fec229891f0de6 0x21b419087b3110e)))) (q (q (q (w 0x6404587db10fa 0x1efa045c01f004e 0x1c7a04ac8070046 0x1e0c3f78143106a) (w 0xb441c582950542 0xbfc14287a51002 0x148c04a863505e2 0x6400f80270116)) (q (w 0x2ae11c80268143 0x15c205fc0230fdd 0x10e415840c18cba 0x34bc05388c90f06) (w 0x200416880c10226 0x2ac05f80230fe2 0x9c0458523012a 0x29e0508019003e))) (q (q (w 0x14642db80170d65 0x11c4f440178b3a 0x2aa023c3bd07b2 0x3a7c69840ab803e) (w 0x1fc4400880305a2 0x29c05580230fea 0x29e00f80270032 0x355421080070d25)) (q (w 0x24343584007969a 0x2ae00b8eeb0226 0x2ac3d48b371a61 0x1eb43dd80070f4e) (w 0x25405080a70f4a 0x148c31a80270032 0x288a003c01f0116 0x2565a682ad085a)))))) (q (q (q (q (q (w 0x1ab478983dd0731 0x3fc3348665117e 0x220c17f8095102a 0x1c3d988870ff6) (w 0x9c04585230c6a 0x77a003c019003e 0x3acc4418881103e 0xc41908e710552)) (q (w 0x394a003c007003f 0x19844cb408b8d86 0x2562cf859d05de 0xc1444f83290fed) (w 0x206a04ac0b9012a 0x49445540898112 0x22447488750143 0x8ec0b340a7812a))) (q (q (w 0x2f3451a84591176 0x49443a40ab8576 0xd453780ab113e 0xc24053862f012a) (w 0x6402c85250266 0x6741f84035800e 0x34a04ac2ef14b2 0xaec16a82ef006e)) (q (w 0x2194431805111da 0x148c09981d10472 0x119a01ac007006a 0x19a41de88bf13ea) (w 0x3e40a988b7127a 0x22044748882806f 0x252053c035000e 0x29c441888108ba)))) (q (q (q (w 0xd60038035108a 0x167a053c2ef17f5 0x22bc45488a305de 0x6443c88210116) (w 0x2ae01a8b7b000e 0xc1c3d381770035 0x6e3f787c7102e 0xa676483bd0051)) (q (w 0x205c40d80fb05de 0x167a05fc0270fde 0x5e0138017037e 0x17dc44d80fb0051) (w 0x22c00b88090112 0xa60138019017e 0xbbc7648047078d 0x1fe407d88730496))) (q (q (w 0x9c00380190052 0xa6055803516f6 0x84372844b1b4d 0x63425540218a56) (w 0x207404588ab1006 0x2dec0148875060a 0xa601a80070032 0x69c12286f904bd)) (q (w 0x14ac729844d09c2 0x24e437283cd0922 0x199438f8a39117e 0x1e9445b81530cd2) (w 0xc2c3fe87f90fde 0xdc400404785fe 0x11c3fc87ef0f4a 0x5e445f8550806f))))) (q (q (q (q (w 0x22645b81530cd2 0x6c0448cd50f71 0x6e0138037008e 0xb74295801d0399) (w 0x196c34a86e50256 0x2cf436886c9029e 0x21ca00ec9e914a6 0x204c00e83bd014e)) (q (w 0x6c3eb886f0f62 0x6431a8047006e 0x207c2b8401b804e 0xbfc00ec801156a) (w 0xf4c02f4037806a 0x394c2a884fb05a6 0x1c4c094812b0a56 0x1b44364865b0dca))) (q (q (w 0x11e07d89e9145a 0x101c12c81b30721 0x167c2758b031bca 0xcb4522405f956a) (w 0x165c21382db0c3a 0x16d434a86d50e4a 0x15bc37786e50dce 0x22940ad878b1ca6)) (q (w 0xef4053883100be 0x9c07d80bf008e 0x6c01b801d057e 0xd400380190076) (w 0x138c455401b8052 0x3ec17f8021004a 0x21d445488031066 0x64014801b0a4a)))) (q (q (q (w 0x6e01a8027000e 0x195c3758e530169 0x7635886b3117e 0x228c012c2ef0a7d) (w 0xde01288008053 0x5c2e7801d1dd5 0x3ec0148b7b0032 0x9c003801b006e)) (q (w 0x944394017806a 0x5e00d8007002e 0x5644558f1108f9 0xef41da84e317f6) (w 0x200c02380fb0042 0x21d4454889f060a 0x645bd80170a4a 0x6c01a8027000e))) (q (q (w 0xa9452689e8802f 0xbbc0538547077a 0x2ca00ec2ff01f6 0x6c0038525091a) (w 0x20cc01988aa804b 0x22a417f802109c6 0x64012880301f6 0x6c01a8027000e)) (q (w 0x744394021802e 0x21e401380070032 0x21d401980350ff2 0x6c00b80211056) (w 0x92c11584a4802f 0x1d436886950a1a 0x3ec44080a7077a 0x220c3fd82ff004e))))))) (q (q (q (q (q (q (w 0x1c00c8017110e 0x1a442864017806a 0x3fc14c86690456 0x32942b8401b84da) (w 0x200c400881f05de 0x1c00c81d10046 0xd400b8523004e 0x295c652887e802f)) (q (w 0x5c441888105de 0x5e0188007800e 0x207c6b7401d8622 0x39c41548e4d1102) (w 0x1c00b801d0a46 0x9a003c0171106 0x1dc41040178106 0x1b4407c866d116e))) (q (q (w 0x7643c85ef0f7e 0xa12010c0870f51 0x21ea011c30901b6 0x1b4438e8b9d1e26) (w 0xa649f8812804b 0x841c1861f069e 0xf2c77580da8043 0x9435a866d0042)) (q (w 0x5c00e804d0046 0x64003851f0a42 0x3bac3d340218172 0x2e8438e834f0d6a) (w 0x1eb43d48f3d1e26 0x2e401080f90f82 0x13428f801d015e 0x6400380170a42)))) (q (q (q (w 0x6a436489308043 0x20c40e88ad90dfe 0x3400c88010172 0xd628f88e90a42) (w 0x228c01a80f903a1 0x148428f802111d2 0x187a010c007002e 0x143411589610052)) (q (w 0x9433686951aaa 0x13428f801d05fe 0x5c01080fb0a42 0x9ea00ec019000e) (w 0x2b6437f81a90d92 0x1484006801903a2 0x15bc3f2402581f6 0x206c0fe85b91c4a))) (q (q (w 0x20c40e8801b0146 0x23a445182ff004a 0x8416a80fb003a 0x3428f8019002e) (w 0x28a00dc0070a42 0x1484006820f0172 0x1f0200ec1bb000e 0x24fa010c839038e)) (q (w 0x3b346ce40258046 0xa638983bd0e5e 0x3e478988d90f72 0x8401280f10246) (w 0x6405c842908a6 0x147c02b8521009a 0x8201ac01d000e 0x13428f8429004a))))) (q (q (q (q (w 0xd431a801d00ae 0xd405180070a42 0x760dd8007001a 0x7447480b908e9) (w 0x1c28f85210036 0x28c29084748043 0x6ec00e88e90042 0x1c006851f0036)) (q (w 0x21d401288aa8037 0x3e43dd401d9152 0x24fa00ec01d0043 0x2bc43a88ab05fe) (w 0x22a400e80b90c6a 0x2194290804d0a3e 0x16200ec0070036 0x9600e80070a3e))) (q (q (w 0x20cc03c860d1039 0x21d43dd83051156 0x19c28f804d000a 0x4f428b40358a42) (w 0x183479b8171103a 0x7444198ad90232 0xd405788751156 0x173c28f800d0046)) (q (w 0x644328025009a 0x6c0038521003a 0x7440e388328047 0x6c00e85210046) (w 0x6c4328021000e 0xe6a00ec0070a42 0x15bc46883710456 0x13440182ff1142)))) (q (q (q (w 0x6400d8865004a 0x148400e80b90c6a 0x6ec0514021800e 0x7405c87bb0042) (w 0x1c00685210036 0xbc46a38b7a800f 0x1c4c3198603054a 0x176c36586c90e0a)) (q (w 0x1dcc4748453173a 0x180a00dc76b0ef2 0x301c17888d90052 0x6422985db0ee6) (w 0x1c3bd87690ef2 0x864748772803b 0x6c0788635003a 0x1dac292804d0ef6))) (q (q (w 0x1c3b187690032 0x8a413481a88037 0x1db43b48019016e 0x6a200ec007115a) (w 0x8e11484d3142e 0x64011801d0ebd 0x22b43b687590ed2 0x1c3b1801b0a3e)) (q (w 0x1d6460380b6803b 0x147c456863501e2 0x101405b4025800e 0x22b43ac80250652) (w 0x1c3b1801b0a3e 0x301a012c01d0c6a 0x1d82014c0b705e2 0x180c1a7871d0b82)))))) (q (q (q (q (q (w 0x642ed80291742 0x1c45687790ece 0xa404a80b68053 0x3c431a80250226) (w 0x6c28f88ad003a 0x6e00387630eb2 0x8200ec0cf0ee5 0x1c00d801d0a46)) (q (w 0x1acc2188f0a8037 0x149200ec5190b6e 0x86026801b00be 0x117431b84051ab5) (w 0x6c3b380210ee6 0xce43b94021800e 0x7e43984025800e 0x10c421c87570146))) (q (q (w 0x1de4269852f07f6 0xa63ac80b90ebe 0x39343b9881f1ab5 0x147c3b680290552) (w 0x1c3b480210ef6 0x6c01285230032 0x1492003c0070eea 0x844273401b8342)) (q (w 0x182446b84788043 0x184222402580e2 0xd62b082748053 0x1a01bc6bb000d) (w 0xc5c251403b809e 0x1a023c00701c2 0x341e2804f9456 0x227a023c0470036)))) (q (q (q (w 0x6c22d805f956a 0x11c030c0490956 0x54405d4047800e 0x19b432d82f91426) (w 0x202c3e388170d6a 0x2e7470c86d10fde 0x1ab405d406781f2 0x5c40a786590c86)) (q (w 0xab46aa8a510d26 0x20ac3fc881305f2 0x3e403387d710de 0xe6c11582dc80cf) (w 0x11c033806080e3 0x11e003801900a2 0x340038f1d01c1 0x19e003801b020a))) (q (q (w 0x6408480e31749 0x3ac0338027008e 0x23a03ac0070036 0x6c07580750856) (w 0x184023800700ce 0xc8c01b4047800e 0x1c0c482d11e4e 0x18667184c4806f)) (q (w 0x218c44082391061 0x11c28f803700cf 0x20cc11c8882806f 0x6b401a809080eb) (w 0xfcc26a84b9119e 0x17d41778989073e 0xd628f84c10bf6 0x147c0d0800700ea))))) (q (q (q (q (w 0x684003803510ca 0x147c0338037008e 0x1ae46214037808e 0x33c00387bb05a2) (w 0x2ba44394047806e 0x148c190859f114a 0x1ee4431889f0a42 0x11c21580370032)) (q (w 0x494012886a808f 0xa415d82ef18a6 0x14442d806310ba 0x960038049004e) (w 0x1c1fc88f71259 0xe0c1a38b7880c7 0x14ac17886ef0d6a 0xfe446984dd07ca))) (q (q (w 0x6643680070032 0x2d5c409805516a1 0xbc405286ef0d6a 0x28ac01d8a850862) (w 0x21b401280070092 0x66290801910f6 0x28441e844105ad 0x15cc5158a851106)) (q (w 0xa400c867305de 0x148c024852101ae 0xea00cc00703a2 0x148c02480190646) (w 0x11c01b800703a2 0x148c024831c8033 0x1c00c87b9113e 0x220a00cc047006e)))) (q (q (q (w 0x640188e71058e 0x20c2012c007072e 0x220429087b9038e 0x6600c80250062) (w 0xbbc2f881b30535 0x35442b9885f1bbe 0x33c02480e1019e 0x9600c80070a4a)) (q (w 0x3b2014c193000d 0x13146a88a2b0992 0xa600c80070052 0x2b1201bc5f50609) (w 0x2943778c0b0cda 0x10c417788831006 0x9c2b98a2b10be 0xa40e88037098a))) (q (q (w 0x2e400380250a46 0x8146b740258032 0x1c012889f0326 0xf52012c0190172) (w 0x1c07580298356 0x6e2023c0250032 0xa444f405591d2 0x147c006804700aa)) (q (w 0x6400385fb004a 0x3934706887e804b 0x1c18782a91d66 0x92014c0250032) (w 0xf54075401f803e 0x940dd8007003e 0x377c255401f8032 0x6400380490ae6)))))))) (q (q (q (q (q (q (q (w 0x148c00f80250376 0xc444040298052 0x152014c0250052 0x147c00f800d0bf6) (w 0x1e5a018c0070052 0x714255874d1bfe 0x4ec01887b9037a 0x7c014851f0a42)) (q (w 0x660038019004a 0x1dd416886b91ab5 0x643b98019000e 0x494031877a803f) (w 0x217c01d82ef0646 0x1dac3b6852508d2 0x1c00f80490032 0x1dd2012c0190ee6))) (q (q (w 0x942918007006a 0x643b98019003e 0x1c1898774803f 0x643b98019003e) (w 0x1dcc006804e800f 0x84a003c019000e 0x236c0b4816b047e 0x661e588eb110a)) (q (w 0x7e1368ef70351 0x8f41a588471885 0x62012c0cf000e 0x15c200cc4c3093a) (w 0x45440182d10fa6 0x39a4011880a8053 0x41c0114031820e 0x2e5a023c0270077)))) (q (q (q (w 0x7c2698669137a 0x6402388371066 0xa408380cf0a4a 0x38d2027c115004e) (w 0x41c26182d103e2 0x9c0278031055a 0x2e5a018c029022a 0x11c41b84d3028e)) (q (w 0x9c01481070062 0x51400f4031822a 0x5c43568518803f 0x20544998d550226) (w 0x20b44a88883003e 0xa40838031110e 0x33c2928115004e 0xa6039846c803f))) (q (q (w 0x7a011c0230345 0x674621401f8052 0x176410d89c08053 0x22fc37586031c16) (w 0x27741ee86b10d66 0x1efc24e87a90052 0xba014c0cf0f5e 0x3f400e402f819e)) (q (w 0x763d7849d0f76 0x744e08adb0225 0x1e9c01789dd0f4a 0x1ea43df849d0052) (w 0x33c16887af0f76 0x7c3dd87b300e6 0xe0200ec0cf0a4a 0x206200fc0070206))))) (q (q (q (q (w 0xa60038dad062a 0xaca017c14501fd 0x35ba018c5870b1a 0x9d40ae850100f6) (w 0x3b8c54987cb009f 0x73c168841102c2 0x3b5c29281bb000e 0x33c00e80cd185a)) (q (w 0x2a4c02787dc80ab 0xb4420881611dc6 0x6ec003852500aa 0x33c0668c2d1dae) (w 0x33c00e8ebd003a 0x3c424e8bfa809f 0xfc06f8e1313ba 0x136c03d82c30062))) (q (q (w 0x3a40ae84630a02 0xf1c1d586ab04ea 0x5840218ee31526 0x6ec29280250822) (w 0x3346168ed700ae 0x1ea400e83370f66 0x1eec00380cf009e 0x9a00ec0cf009e)) (q (w 0x8bc014401f803e 0x27c46d40259032 0x9b41ca83811a82 0x966d58007004a) (w 0x13644eb8dd91179 0x206c014c26d190e 0x68401281a10856 0x4346ae40318856)))) (q (q (q (w 0xfe0038c090906 0x541cf802b0b29 0x186404f803f002b 0x200201fcdab000e) (w 0x20c4451849d008e 0x7c018832b007e 0x6842928dab16ba 0xa2018c01d0856)) (q (w 0xc44404025804a 0x31547404031803a 0x19ec258824301aa 0x34cc04b83951782) (w 0xf2c73c89d712c2 0x2d746d5800704da 0x1c1238d6e808f 0x1c30c8015009f))) (q (q (w 0x3bbc0c840559b56 0x7441888a3093a 0x1546d5801f0342 0x14940188b5d008e) (w 0x220400e842b0342 0x28dc3ca401f803a 0x321c1ca838109b2 0x36ac00383cb1c8a)) (q (w 0xb12018cca500aa 0x1c1e583af0572 0xfa02ac42b0dc2 0x39946b740318062) (w 0x2c00a403f800e 0x3294370803e8017 0x14946d5800b003e 0x5600e842b0342)))))) (q (q (q (q (q (w 0x14940888d5d19f9 0x1c00e842b194a 0x7c2918030803f 0x74065801d0856) (w 0x1ee200fc01d1102 0x5400e801f0a46 0x23c0888380802b 0x9200fc0070a4a)) (q (w 0x11a012c5230656 0x5400f802500aa 0x5600e842b194a 0x7e00383150945) (w 0x5600a801d113d 0x742158ca50825 0x1ee400381111aba 0x7444f8831039e))) (q (q (w 0x9600e8881002a 0x7473e85230195 0x744408025002a 0x7628f853e802b) (w 0x1044549847f0401 0xcf400a4025800e 0xfe0028d528063 0x24bc40e822b0685)) (q (w 0x200c08382fb1266 0xe42ed856f007e 0x3ac45588331152 0x5402680310772) (w 0x7c67e4047802e 0x227c55a842b003a 0x7600a80470a3e 0x7e1a7812f015d)))) (q (q (q (w 0x7c4518f1d19f9 0x74047881b02a6 0x227c4528831156a 0x3428f80470856) (w 0x1fda00ec015009a 0x2ad443980071996 0x7e00a851f10ea 0xbe499802f1025)) (q (w 0xbc417d82e510f1 0x7c3fc8d35005e 0x20ac43a887b10e6 0x13428f8007003a) (w 0x5200ec017002a 0xee401f401f8202 0x13a00fc015003e 0x7c44f8ab51096))) (q (q (w 0x2a00fc0150a3e 0x35cc2b6400b8022 0x24bc389822b0d92 0x176c17d856f0c02) (w 0x22ac41988a90072 0x13401883b901d6 0x7c0218107002a 0x4600b8453003a)) (q (w 0x228c3488ea11b71 0x279c2ec85db0d4a 0x206c0a9834f1356 0x227c4528831011e) (w 0x147c00380110856 0x10c0838015009a 0x4600b801d003e 0x7ec43a802510e5))))) (q (q (q (q (w 0x74008884114fe 0x77400a85210a3e 0x4600a851f0a42 0x35bc14882650565) (w 0x207c00381ff071e 0x30463f8a46802b 0x9c22987fb129a 0x5b200bc0110172)) (q (w 0x5c083826b18e6 0x4405c802708a6 0x9ac40940178316 0x62c00b87f91a6a) (w 0x207c00a8531007a 0x2e400382730626 0x12cc62b40178022 0x3b4c386801d9ad2))) (q (q (w 0x7e0038c1703ea 0x1c13980151be5 0x305c00981e2802b 0x1c0dd870d1be6) (w 0x4400a80168027 0x80c07a40158342 0x960088017800e 0x44414015802a)) (q (w 0x5c00a8011000e 0xc7c1c540018022 0x35bc08b8289132e 0x5600380b90486) (w 0x6a017c00719da 0x44139802f0082 0xad2018c0070002 0xe605c81bb0e1a)))) (q (q (q (w 0xa444f403f800e 0x6c21580b9005e 0x440d080010062 0x1b6c0d24001804a) (w 0x1df42298e6b12ce 0x1ec43d282f70f4e 0x2e401380cf0f66 0x6e00380010022)) (q (w 0x1e9c3be83750f7d 0xf3c3ae87b30f62 0x4405c8027002a 0x9600d80070002) (w 0x794014c70d1af9 0x6c0128c1705ee 0x6e00380010022 0x1f0424e8d45118d))) (q (q (w 0xff43df89c105e2 0xf40ff808d0722 0x148c3d982f70efa 0x4405c80270036) (w 0x2bca00dc0070002 0x400887b300fe 0xe40084025800e 0x1c00d8025001e)) (q (w 0x2bd44838528801f 0xa4424e8d45170e 0xd1c6b787bf0f82 0x4c579808d07fa) (w 0x148c3d982f70efa 0x6c0dd870d001e 0x400880b9004e 0x7b419d400f800e))))))) (q (q (q (q (q (q (w 0x1494008800f000e 0x148c59b8f4e8037 0x4008800f0036 0xaa000c011002e) (w 0x179c7368e8b021a 0x1c2007c0071aba 0xebc17340118d2a 0x1c46985150766)) (q (w 0x3144255401b8002 0x8f40078149131e 0x13f40e940258002 0x200c40e88a9076a) (w 0xce401280511066 0x43a015c3030a4a 0xa7c4f6810b0dee 0xa6c234829d1816))) (q (q (w 0xac0eb89430132 0x1c29280250ea2 0x23ec52b402b8002 0x3a404c83e6805f) (w 0x392c110810b0506 0xbc23483250012 0x1d4401581e50672 0x14940038001004a)) (q (w 0x228c0e988008057 0x269401681d71062 0x1d4424684eb008a 0x2ad42098377001e) (w 0x149402880070002 0x8ec10b402f8056 0x173c2a38ca9057a 0x11a47258c630f02)))) (q (q (q (w 0x227a018c001001e 0xac440802b005e 0x94c5c28904805f 0x87c0748131026a) (w 0x5bc04e809b036e 0x12ac007805d0ea2 0x14940f2800118c6 0x63c0404039800e)) (q (w 0x26410f80e9032a 0xde404e809b036a 0x79455a841301ee 0x12140ba4041800e) (w 0x17e416080d901a2 0x152401880dd0a8e 0x79401c85cf0082 0x14940038001005e))) (q (q (w 0xc441402b8056 0x1c0158339005f 0xac0f6870d002a 0x22aa00ac525000e) (w 0x2694016825b1626 0x2a2407985d903ae 0x2642d483af18da 0x884054843d0366)) (q (w 0x28ac60585b5044e 0xce47258f270012 0x11a40038573004a 0x400a80490a4a) (w 0x124292846900be 0x2d1a015c001002a 0x149400a802b03da 0x5cc0984015800e))))) (q (q (q (q (w 0x1bf40d981b70272 0x241308d9f0536 0x5400083250956 0x36c2004c007004a) (w 0x6bc4bd8689013a 0x12aa004c5250012 0x24000804919c6 0x59410c4009802a)) (q (w 0x18bc15d8c470f1a 0x9841218001000e 0x9666d80010956 0x41d180ad0a91) (w 0xac29f81f28057 0x1494012822319b6 0x173a004c0150012 0x1c4ab8a2f063e))) (q (q (w 0x12aa012c0330002 0x9429281ed0e1a 0x1c00080150012 0xbbc652801c8013) (w 0xaf44a440158002 0x330c49682210c4a 0x43fb8be9095a 0x82a015c23d131e)) (q (w 0x2400085a908e6 0xc601d8802805b 0x1bc17481d10986 0x14400485230002) (w 0x1c01e80150056 0xb41f140338012 0xb600383310002 0xcc01a83310ea2)))) (q (q (q (w 0x4003803d09ce 0x2412019c0090a46 0x88c1198c97094a 0x5444140398002) (w 0x1c01e80390066 0x219c2fc40158012 0x319c2c884d9099e 0x99433980dd198e)) (q (w 0x139c00082ef1312 0x28643a940338012 0x2e5a01cc8210f7e 0x136c09e80390a06) (w 0x27c62382a5077e 0x15bc2188bff0226 0xbc430d8cc30a0a 0x27342da85b70bca))) (q (q (w 0x14429180010fee 0x3684004867301ae 0x8f414e8085131e 0x148c0158c2d000e) (w 0x54019800909ce 0x14b42188b208057 0x20ca01cc4dd0756 0xc60e884c30062)) (q (w 0xc201dc15d032d 0x2402880010a46 0x39fc1d5803a8063 0x19fc03d81610822) (w 0x1c01881bb185a 0x1d4400a80090a46 0xcc273802b0002 0x540198883002a)))))) (q (q (q (q (q (w 0xc619880068057 0x136c26e8a650071 0x17641f6809f00d2 0x32a45448acf047e) (w 0x1ac2f88dd90b2e 0x217c2b98c0b0b6a 0x24c00481130a46 0x148c01a801b0002)) (q (w 0x5400080310ea2 0xb4015800909ce 0xc43a88523006a 0x2401584e70002) (w 0x401580351106 0xc1200ac0090a46 0x6b200ac015103e 0x34a408e80bd09aa))) (q (q (w 0x54140401b8002 0x2d74027402b801e 0x148c00081d0805b 0x173c00a802c8063) (w 0x312015c0010056 0x12740c84033820e 0xcc41880511146 0xac00a80510002)) (q (w 0x148c00081d10012 0x5429181eb0012 0xae00a88810012 0xd600a80b70265) (w 0x39bc11082bd1be9 0xe600388dd0002 0x2401c8f350035 0x2a01cc0070632)))) (q (q (q (w 0xd4018400b8746 0xac2918039185a 0x20c2005c0090016 0xcc00a84970046) (w 0x2400080510016 0x365c102801a8047 0x2c01180070012 0x148c0f580150056)) (q (w 0x40e880150012 0x5444080090a46 0x1e32005c015113e 0x86445a845109ae) (w 0x3c5445d40158002 0x3a6c6238015021a 0x2400380010576 0x207c722801a802b))) (q (q (w 0x24000883305de 0x391400e40238016 0x7600082ef103e 0x44377805306e1) (w 0x200c454810705f6 0x9c00480190046 0xc4005801d002a 0x2c00e88830012)) (q (w 0x34cc1bd8c528023 0x9845078b3f012e 0x18200cc0090002 0x2c0088001006e) (w 0x2c00a88008023 0x16c41840238022 0x8c00880ff0c86 0x227c0058015004e))))) (q (q (q (q (w 0x4600480310022 0x139c11989611d79 0x440668c2d0032 0x7ac00580090a46) (w 0x2e00485230022 0x8ac0e887271719 0xa2404282990186 0xe446b782f112de)) (q (w 0xf467681ff071e 0x2429180070002 0x4600580b9004e 0x2c00381ff0979) (w 0x4400e8002802b 0xe0058007003e 0x7fc1c78cc71add 0xbbc40f801d007a))) (q (q (w 0x7c00080031106 0xe0058009000e 0x1c60b81f50051 0x46008800b0006) (w 0x27c407783ff026d 0x27c08f8dab077e 0x34cc11882531782 0x31742018dd912c2)) (q (w 0x4136801b13ae 0x9405c80090a46 0x4400a80070016 0xc44f80110796) (w 0x70c063802e8007 0x1c34046801f0722 0xc0dd8013007e 0x1c00485230016)))) (q (q (q (w 0x23a403240038002 0x8f400080030a3e 0x2e11280028013 0x22a445582fb0c19) (w 0x41c40e88751066 0x13400480af0016 0xc28f88e900a2 0xc0068a2b0002)) (q (w 0x147c007828a8023 0x3e008889f0006 0x229417d860d10e5 0x41c418881b1146) (w 0x147c00780af0016 0x440288003009a 0x12ac008805e8017 0x147c000800b0092))) (q (q (w 0x5c001400b8006 0x16c2005c00b001f 0x314c03c8021062a 0x18bc15d83a302be) (w 0x23a40268007000a 0x4600080030a3e 0x9c403c83151be9 0xaec11a83a30a92)) (q (w 0x400380050c5e 0xb82002c0030a3e 0x12009c003001a 0x16ac25540058022) (w 0x11fc2a083490b6e 0x2c841cb83050b9e 0x7dc026800d11d2 0x147c0078185000e))))))))) (q (q (q (q (w 0x14fa008c0010006 0x14008889f0026 0x147c000800f030a 0x2f9a005c00b0006) (w 0x1342e78349001a 0x4600380030002 0x428585f90999 0x155200ac003009a)) (q (w 0x5600a85410902 0x173c004802d113d 0x260008003009a 0x1784070819d14b9) (w 0x400380090092 0x2b3a004c0030a3e 0x2c42af82970dee 0x1f42dc8cf7025a))) (q (q (w 0x11fc0e585410402 0x1c4748b211066 0x2c0dd8521001a 0xc28f8001030a) (w 0x13342ec8714802f 0x16dc170856f0b2e 0x441a785410b72 0x227c40d88a505f6)) (q (w 0x6ec00680171062 0x1d44057804d0016 0x147c00080590012 0x28ac03640098006) (w 0x147c00080090092 0x52004c003001a 0x134006851f0002 0x4600581bb0006)))) (q (q (w 0x72c182841d0095 0x1484006800711d2 0x147c000800b0376 0x173c00880130006) (w 0xc0008005009a 0xe5c22380e0800f 0x400280070092 0x2427b80030a3e)) (q (w 0x3c0008003030a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h87 h88 h90 h95 h107 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have good : Claims4 f s2088310 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u51 51),(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z296 u66 66),(R Z4135 u51 51),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R u98 Z2157 98),Z3524⟩,⟨Z528,Z1406,Z2362,Z3823⟩,⟨Z693,(R (R Z1628 u31 31) u64 64),(R u120 Z2692 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),(R u55 (R u39 Z1964 39) 55),Z3221⟩,⟨⟨Z369,(R Z4155 u51 51),Z369,Z369⟩,Z1196,Z2233,Z3589⟩,⟨Z565,Z1440,(R u127 (R u111 Z2418 111) 127),Z3868⟩,⟨Z724,(R u98 (R u65 Z1694 65) 98),(R u120 Z2783 120),Z3961⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4084,(R Z165 u2 2),(R Z165 u2 2)⟩,Z963,(R u120 Z2053 120),Z3333⟩,⟨(R u1 Z417 1),(R Z1282 u90 90),Z2276,Z3641⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),(R Z2487 u128 128),Z3905⟩,⟨Z780,(R u39 Z1764 39),(R (R Z2933 u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4117 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u87 Z1051 87),Z2096,Z3456⟩,⟨Z459,Z1369,Z2331,Z3745⟩,⟨Z653,Z1520,Z2630,Z3924⟩,⟨Z796,(R u98 Z1837 98),Z2972,(R Z4006 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,(R u34 Z1923 34),Z3112⟩,⟨⟨Z305,Z4140,Z305,Z305⟩,(R u82 Z1107 82),(R u98 Z2163 98),Z3560⟩,⟨Z532,Z1413,Z2367,Z3840⟩,⟨Z701,(R (R Z1653 u88 88) u95 95),Z2733,Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4068 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u82 (R Z916 u66 66) 82) u90 90),(R u39 Z1971 39),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z386,(R Z4160 u53 53),Z386,Z386⟩,Z1242,Z2247,Z3596⟩,⟨Z588,(R Z1446 u90 90),(R (R Z2456 u47 47) u64 64),Z3876⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1730 98),(R u120 Z2794 120),Z3966⟩⟩,⟨⟨⟨Z186,(R Z4091 u51 51),Z186,Z186⟩,(R u18 Z972 18),(R Z2059 u103 103),Z3352⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨Z626,Z1501,Z2537,Z3910⟩,⟨Z784,(R (R Z1798 u103 103) u107 107),Z2946,Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4122 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,(R Z2116 u107 107),Z3463⟩,⟨Z486,(R (R Z1389 u95 95) u123 123),Z2337,Z3760⟩,⟨Z663,Z1534,(R Z2643 u119 119),(R Z3929 u107 107)⟩,⟨Z806,(R u98 Z1841 98),Z2992,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4054 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u39 Z318 39),(R Z4144 u53 53),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1120 82),(R (R Z2193 u47 47) u59 59),Z3575⟩,⟨Z544,Z1426,Z2371,Z3854⟩,⟨Z716,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4073 u51 51),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z949 87),Z2011,Z3317⟩,⟨(R Z403 u88 88),Z1254,Z2266,Z3616⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),(R Z2461 u64 64),Z3895⟩,⟨(R u111 Z757 111),(R u98 Z1736 98),(R u120 Z2897 120),Z3971⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4098,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z998 82),Z2070,Z3417⟩,⟨(R u65 Z440 65),(R u18 Z1305 18),(R u111 Z2306 111),Z3724⟩,⟨Z633,Z1506,(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z788,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨Z244,Z4126,Z244,Z244⟩,Z1069,(R u34 Z2125 34),Z3489⟩,⟨Z512,Z1394,Z2344,Z3765⟩,⟨Z668,Z1541,(R (R Z2670 u51 51) u56 56),Z3933⟩,⟨Z813,(R u39 Z1867 39),Z3012,Z4035⟩⟩⟩,⟨⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u87 Z334 87),Z4150,(R u87 Z334 87),(R u87 Z334 87)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2224,Z3582⟩,⟨(R Z560 u107 107),Z1430,Z2377,Z3861⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),Z2773,(R Z3956 u53 53)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R u39 Z2020 39),Z3325⟩,⟨(R u1 Z408 1),Z1273,(R Z2270 u107 107),Z3632⟩,⟨Z616,Z1479,(R u111 Z2466 111),Z3899⟩,⟨(R Z771 u95 95),(R u98 Z1742 98),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),Z2083,Z3437⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),(R u111 Z2317 111),Z3737⟩,⟨Z647,Z1510,(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨Z792,(R u98 Z1826 98),Z2965,Z3998⟩⟩,⟨⟨⟨Z281,Z4131,Z281,Z281⟩,(R u18 Z1081 18),(R u98 Z2145 98),Z3496⟩,⟨Z519,Z1400,Z2356,Z3799⟩,⟨Z680,(R Z1548 u90 90),Z2681,Z3938⟩,⟨Z817,(R Z1900 u103 103),(R Z3017 u90 90),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4045 u53 53),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z822,(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z298 u66 66),(R Z4136 u53 53),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u98 Z2158 98),Z3525⟩,⟨Z529,Z1407,Z2363,Z3833⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2693,Z3944⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),(R u39 Z1965 39),Z3222⟩,⟨⟨Z372,(R Z4156 u51 51),Z372,Z372⟩,Z1199,Z2235,Z3591⟩,⟨Z571,(R Z1441 u90 90),(R u127 (R u111 Z2424 111) 127),Z3873⟩,⟨Z735,(R u98 (R u65 Z1695 65) 98),Z2787,Z3962⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,Z967,(R u120 Z2054 120),Z3337⟩,⟨(R u1 Z420 1),(R Z1283 u90 90),Z2283,Z3680⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2488,(R Z3907 u107 107)⟩,⟨Z781,Z1782,(R (R Z2934 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4118 u51 51) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1052 87),Z2097,Z3458⟩,⟨Z472,Z1370,Z2332,Z3756⟩,⟨Z654,Z1528,Z2636,Z3925⟩,⟨Z797,(R u98 Z1838 98),Z2989,(R Z4007 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1924 34),Z3113⟩,⟨⟨(R u39 Z307 39),(R Z4141 u51 51),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1108 82),Z2166,Z3561⟩,⟨Z539,Z1414,Z2368,Z3841⟩,⟨Z704,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2736,Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4069,(R u65 Z115 65),(R u65 Z115 65)⟩,Z917,(R u55 (R u39 Z1974 39) 55),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z388,(R Z4161 u53 53),Z388,Z388⟩,Z1247,Z2261,Z3613⟩,⟨Z590,Z1447,(R (R Z2458 u47 47) u64 64),Z3878⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1731 98),(R u120 Z2795 120),Z3967⟩⟩,⟨⟨⟨Z187,(R Z4092 u51 51),Z187,Z187⟩,(R u18 Z981 18),Z2064,Z3355⟩,⟨(R u1 Z426 1),(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3718⟩,⟨Z628,Z1502,Z2538,Z3911⟩,⟨Z785,Z1799,Z2947,Z3988⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4123 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u87 Z1063 87),Z2117,Z3465⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),Z2339,Z3762⟩,⟨Z664,Z1535,(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z808,Z1850,Z2994,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u87 Z329 87),Z4147,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u82 Z1121 82),(R (R Z2195 u47 47) u59 59),Z3578⟩,⟨Z546,Z1427,Z2374,Z3858⟩,⟨Z717,Z1659,(R (R Z2750 u119 119) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4074 u53 53),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z950 87),(R u39 Z2015 39),Z3318⟩,⟨(R Z404 u88 88),Z1256,Z2267,Z3618⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),(R u111 Z2462 111),Z3896⟩,⟨(R u111 Z759 111),(R u98 Z1737 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3972⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4099,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z999 82),Z2076,Z3420⟩,⟨(R u65 Z443 65),(R u18 Z1308 18),Z2309,Z3730⟩,⟨Z634,Z1507,(R u34 (R u18 Z2560 18) 34),Z3916⟩,⟨Z789,(R u34 Z1812 34),(R (R Z2960 u123 123) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z249,(R Z4127 u51 51),Z249,Z249⟩,Z1074,(R u34 Z2128 34),Z3491⟩,⟨Z513,Z1395,Z2345,Z3771⟩,⟨Z669,Z1542,(R u120 Z2678 120),(R Z3934 u51 51)⟩,⟨Z814,Z1886,(R Z3013 u90 90),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4059 u51 51),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z890 18),(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u87 Z340 87),Z4151,(R u87 Z340 87),(R u87 Z340 87)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2228,Z3585⟩,⟨(R Z561 u107 107),Z1437,Z2378,Z3863⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R (R Z2776 u53 53) u56 56),Z3958⟩⟩,⟨⟨⟨Z139,(R Z4081 u107 107),Z139,Z139⟩,(R u87 Z960 87),Z2026,Z3327⟩,⟨(R u1 Z411 1),Z1274,(R Z2271 u107 107),Z3635⟩,⟨Z617,Z1481,(R u111 Z2470 111),Z3901⟩,⟨Z777,(R u98 (R Z1745 u66 66) 98),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z3976 u53 53)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4114 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),Z2086,Z3439⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3739⟩,⟨Z650,Z1513,(R u98 (R u82 Z2586 82) 98),Z3920⟩,⟨Z793,(R u98 Z1827 98),Z2966,Z3999⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,(R u18 Z1082 18),(R u98 Z2148 98),Z3498⟩,⟨Z522,Z1401,Z2357,Z3813⟩,⟨Z681,(R Z1551 u90 90),Z2682,Z3939⟩,⟨Z818,(R Z1901 u103 103),Z3071,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,(R u18 Z1094 18),(R u98 Z2160 98),Z3553⟩,⟨Z530,Z1411,Z2364,Z3835⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),Z2697,Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4065,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z909 82),(R u55 (R u39 Z1968 39) 55),Z3223⟩,⟨⟨Z375,(R Z4157 u51 51),Z375,Z375⟩,Z1235,Z2240,Z3593⟩,⟨Z575,(R Z1442 u90 90),(R u111 (R (R Z2430 u103 103) u107 107) 111),Z3874⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),Z2788,Z3964⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,Z970,(R u120 Z2056 120),Z3339⟩,⟨(R u1 Z421 1),(R Z1285 u90 90),(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R (R Z2511 u51 51) u53 53),Z3908⟩,⟨Z782,(R (R Z1793 u103 103) u107 107),(R (R Z2935 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4119 u53 53) u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u87 Z1053 87),Z2109,Z3460⟩,⟨(R Z483 u2 2),Z1375,Z2333,Z3758⟩,⟨Z656,Z1529,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z804,(R u98 Z1839 98),Z2990,(R Z4008 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u39 Z309 39),(R Z4142 u51 51),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1109 82),Z2185,Z3572⟩,⟨Z541,Z1420,Z2369,Z3848⟩,⟨Z706,(R (R Z1655 u95 95) u128 128),Z2745,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z940 u23 23) u51 51),(R u55 (R u39 Z1977 39) 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z400 u88 88),Z4165,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1248,Z2262,Z3614⟩,⟨Z606,Z1453,(R (R Z2459 u47 47) u64 64),Z3879⟩,⟨Z752,(R u98 Z1732 98),Z2799,Z3968⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4093 u53 53),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z982 18),Z2065,Z3399⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),(R u111 Z2303 111),Z3719⟩,⟨Z630,Z1503,Z2539,(R Z3912 u51 51)⟩,⟨Z786,(R u34 Z1800 34),Z2948,Z3990⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u87 Z1064 87),(R u34 Z2119 34),Z3467⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1392 u95 95) u123 123),Z2341,Z3763⟩,⟨Z666,Z1536,(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨Z809,Z1852,Z2997,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z3177⟩,⟨⟨Z331,Z4148,Z331,Z331⟩,(R Z1126 u88 88),(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z550,Z1428,Z2375,Z3859⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,(R u39 Z2016 39),Z3319⟩,⟨(R Z405 u88 88),Z1259,Z2268,Z3619⟩,⟨Z614,(R (R Z1473 u31 31) u61 61),(R u111 Z2463 111),Z3897⟩,⟨(R u111 Z765 111),(R u98 Z1739 98),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3973⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),Z2077,Z3432⟩,⟨(R u65 Z446 65),Z1341,(R u111 Z2313 111),Z3733⟩,⟨Z645,Z1508,(R u34 (R u18 Z2561 18) 34),Z3917⟩,⟨Z790,(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z262,(R Z4128 u53 53),Z262,Z262⟩,Z1076,(R u34 Z2135 34),Z3493⟩,⟨Z517,Z1398,Z2354,Z3773⟩,⟨Z670,Z1546,(R u120 Z2679 120),(R Z3935 u53 53)⟩,⟨Z815,Z1898,(R Z3015 u90 90),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4060 u53 53),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u87 Z343 87),Z4152,(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2229,Z3586⟩,⟨(R Z563 u107 107),Z1438,Z2379,Z3864⟩,⟨Z722,(R u98 (R u65 Z1689 65) 98),(R u120 Z2781 120),Z3959⟩⟩,⟨⟨⟨Z147,(R Z4082 u107 107),Z147,Z147⟩,(R u87 Z961 87),(R u120 Z2051 120),Z3328⟩,⟨(R u1 Z414 1),Z1277,(R Z2272 u107 107),Z3637⟩,⟨Z618,Z1490,Z2476,Z3902⟩,⟨Z778,Z1746,Z2912,Z3978⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4115 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,Z2088,Z3451⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2329,Z3741⟩,⟨Z651,Z1515,(R u98 (R u82 Z2587 82) 98),Z3921⟩,⟨Z794,(R u98 Z1828 98),Z2968,Z4000⟩⟩,⟨⟨⟨Z288,Z4133,Z288,Z288⟩,(R u18 Z1083 18),(R u98 Z2151 98),Z3500⟩,⟨Z524,Z1403,Z2358,Z3816⟩,⟨Z691,(R Z1552 u90 90),(R u120 Z2690 120),Z3940⟩,⟨Z819,Z1905,Z3087,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,(R u34 Z1922 34),Z3111⟩,⟨⟨(R u39 Z304 39),Z4139,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1095 18),(R u98 Z2161 98),Z3559⟩,⟨Z531,Z1412,Z2365,Z3837⟩,⟨Z697,(R (R Z1631 u31 31) u64 64),Z2732,Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z912 82),(R u55 (R u39 Z1970 39) 55),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z377,(R Z4159 u53 53),Z377,Z377⟩,Z1239,Z2242,Z3595⟩,⟨Z584,(R Z1444 u90 90),Z2435,Z3875⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u120 Z2793 120),Z3965⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,(R u18 Z971 18),(R u120 Z2057 120),Z3341⟩,⟨(R u1 Z423 1),(R Z1286 u90 90),(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨Z624,Z1500,Z2525,Z3909⟩,⟨Z783,(R (R Z1794 u103 103) u107 107),(R (R Z2938 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4121 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R Z2112 u107 107),Z3462⟩,⟨(R Z484 u2 2),Z1381,Z2335,Z3759⟩,⟨Z658,Z1530,(R (R Z2642 u119 119) u123 123),Z3927⟩,⟨Z805,(R u98 Z1840 98),Z2991,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 Z315 39),(R Z4143 u53 53),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1119 82),(R (R Z2191 u47 47) u59 59),Z3574⟩,⟨Z543,Z1425,Z2370,Z3849⟩,⟨Z715,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z948 87),(R (R u39 Z1980 39) u47 47),(R Z3229 u128 128)⟩,⟨⟨Z401,Z4167,Z401,Z401⟩,Z1251,Z2265,Z3615⟩,⟨Z611,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨(R u111 Z754 111),(R u98 Z1735 98),Z2804,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4094 u53 53),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z986 18),Z2067,Z3412⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),(R u111 Z2304 111),Z3722⟩,⟨Z632,Z1504,(R u34 (R u18 Z2551 18) 34),(R Z3913 u53 53)⟩,⟨Z787,(R u34 Z1810 34),Z2958,Z3991⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4125,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u87 Z1065 87),(R u34 Z2122 34),Z3488⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1393 u95 95) u123 123),Z2343,Z3764⟩,⟨Z667,Z1540,Z2647,Z3932⟩,⟨Z811,(R u39 Z1854 39),Z3003,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4057,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u87 Z332 87),Z4149,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u87 Z1167 87),Z2223,Z3581⟩,⟨Z555,Z1429,Z2376,Z3860⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,(R u39 Z2018 39),Z3324⟩,⟨Z406,Z1260,Z2269,Z3620⟩,⟨Z615,Z1478,(R u111 Z2465 111),Z3898⟩,⟨(R u111 Z768 111),(R u98 Z1740 98),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3974⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),Z2080,Z3434⟩,⟨(R u65 Z447 65),(R Z1362 u31 31),(R u111 Z2315 111),Z3735⟩,⟨Z646,Z1509,(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z791,(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z275,Z4130,Z275,Z275⟩,(R u18 Z1077 18),(R u34 Z2137 34),Z3495⟩,⟨Z518,Z1399,Z2355,Z3774⟩,⟨Z671,(R Z1547 u90 90),(R u120 Z2680 120),Z3937⟩,⟨Z816,(R Z1899 u103 103),(R Z3016 u90 90),(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z901 82),(R u55 (R u39 Z1961 39) 55),Z3220⟩,⟨⟨(R Z348 u103 103),(R (R Z4153 u51 51) u53 53),(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2230,Z3587⟩,⟨(R Z564 u107 107),Z1439,(R u127 (R u111 Z2411 111) 127),Z3866⟩,⟨Z723,(R u98 (R u65 Z1692 65) 98),(R u120 Z2782 120),Z3960⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4083,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u87 Z962 87),Z2052,Z3331⟩,⟨(R u1 Z415 1),Z1280,(R Z2274 u107 107),Z3639⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),Z2479,Z3903⟩,⟨Z779,(R u39 Z1751 39),Z2922,Z3979⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4116 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1046 u23 23) u53 53),Z2089,Z3452⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),Z2330,Z3742⟩,⟨Z652,Z1516,Z2624,Z3923⟩,⟨Z795,(R u98 Z1836 98),Z2971,(R Z4005 u51 51)⟩⟩,⟨⟨⟨Z289,Z4134,Z289,Z289⟩,(R u18 Z1087 18),(R u98 Z2154 98),Z3505⟩,⟨Z525,Z1404,Z2361,Z3817⟩,⟨Z692,Z1606,(R u120 Z2691 120),Z3941⟩,⟨Z820,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
