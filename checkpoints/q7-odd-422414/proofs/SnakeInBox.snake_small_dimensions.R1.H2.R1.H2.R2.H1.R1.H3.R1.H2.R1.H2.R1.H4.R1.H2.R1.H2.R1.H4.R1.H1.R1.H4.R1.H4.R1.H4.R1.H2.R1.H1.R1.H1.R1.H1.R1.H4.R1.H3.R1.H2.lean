import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 134156727894194) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 128655344099466) (lf 3547567) (lf 128655344099466) (lf 128655344099466)) (node (lf 35738222026781) (lf 136351656640566) (lf 35738222026781) (lf 35738222026781)) (lf 1777753)) (node (node (lf 10403094675) (lf 136905574121688) (lf 10403094675) (lf 10403094675)) (node (lf 131953275027600) (lf 3424615) (lf 131953275027600) (lf 131953275027600)) (node (lf 106115221553312) (lf 131954281152576) (lf 106115221553312) (lf 106115221553312)) (lf 68725987057693)) (node (node (lf 32437539397651) (lf 991329) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 3277185) (lf 1499191) (lf 1499191)) (node (lf 15638143177) (lf 16643981398) (lf 15638143177) (lf 15638143177)) (lf 128108608643239)) (node (node (lf 1315106069726691362) (lf 3260709) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 136902151184567) (lf 10469769244) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033618214931) (lf 136355146301546) (lf 50033618214931) (lf 50033618214931)) (lf 129758144315562))) (node (node (node (lf 11208351879) (lf 13724936103172250566740) (lf 11208351879) (lf 11208351879)) (node (lf 1360113478899384334) (lf 3424599) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 139101174472891) (lf 131953878499386) (lf 139101174472891) (lf 139101174472891)) (lf 66526963769369)) (node (node (lf 15944596496403) (lf 1121530463204868280) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550856883) (lf 3391851) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 786499) (lf 1728707) (lf 1728707)) (lf 794713)) (node (node (lf 33537051025429) (lf 794689) (lf 33537051025429) (lf 33537051025429)) (node (lf 1396146674501730326) (lf 9664462864) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14832738507) (lf 16912449626) (lf 14832738507) (lf 14832738507)) (lf 127008761233574)) (node (node (lf 56628540203047) (lf 3457327) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711622809) (lf 786467) (lf 16711622809) (lf 16711622809)) (node (lf 14564368595) (lf 138554572243056) (lf 14564368595) (lf 14564368595)) (lf 139104127639757))) (node (node (node (lf 11476885643) (lf 16980582645) (lf 11476885643) (lf 11476885643)) (node (lf 96768768655502) (lf 3391835) (lf 96768768655502) (lf 96768768655502)) (node (lf 139101174472861) (lf 13087801408) (lf 139101174472861) (lf 139101174472861)) (lf 1558296054712647754)) (node (node (lf 100615582834823) (lf 139104597409980) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515699) (lf 3285391) (lf 1515699) (lf 1515699)) (node (lf 1679561) (lf 16644595832) (lf 1679561) (lf 1679561)) (lf 128658297348290)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (node (lf 101167352037526) (lf 105563317338136) (lf 101167352037526) (lf 101167352037526)) (node (lf 6510207049) (lf 16107044960) (lf 6510207049) (lf 6510207049)) (lf 136905372803273)) (node (node (lf 126455515504774) (lf 3506487) (lf 126455515504774) (lf 126455515504774)) (node (lf 1414163272303001626) (lf 11677728814) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 14564368533) (lf 132507057856689))) (node (node (node (lf 43433863536651) (lf 2039929) (lf 43433863536651) (lf 43433863536651)) (node (lf 106114751783057) (lf 3539291) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557171377) (lf 12885688384) (lf 106115557171377) (lf 106115557171377)) (lf 1810525)) (node (node (lf 119307280507017) (lf 1024113) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 3309941) (lf 1548473) (lf 1548473)) (node (lf 1630279) (lf 16643981390) (lf 1630279) (lf 1630279)) (lf 1892455)) (node (node (lf 10805780625) (lf 3391763) (lf 10805780625) (lf 10805780625)) (node (lf 12953526455) (lf 136349643374616) (lf 12953526455) (lf 12953526455)) (node (lf 7584096273) (lf 16643981413) (lf 7584096273) (lf 7584096273)) (lf 1630362445917274154)) (node (node (lf 32438747488267) (lf 3473723) (lf 32438747488267) (lf 32438747488267)) (node (lf 103366643826842) (lf 105565330604086) (lf 103366643826842) (lf 103366643826842)) (lf 1540279456911474758) (lf 1990771)))) (node (node (node (node (lf 1138823) (lf 134156727763122) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 3178821) (lf 1433647) (lf 1433647)) (node (lf 33539064438813) (lf 138550679928886) (lf 33539064438813) (lf 33539064438813)) (lf 66526963769431)) (node (node (lf 14161191059) (lf 136905574121656) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 3457383) (lf 1466419) (lf 1466419)) (node (lf 680003) (lf 133053792796736) (lf 680003) (lf 680003)) (lf 139103053717661)) (node (node (lf 32437539397643) (lf 991297) (lf 32437539397643) (lf 32437539397643)) (node (lf 31339772796951) (lf 100065222246416) (lf 31339772796951) (lf 31339772796951)) (node (lf 1663051) (lf 16912449622) (lf 1663051) (lf 1663051)) (lf 127558852821190)) (node (node (lf 1368103) (lf 3309861) (lf 1368103) (lf 1368103)) (node (lf 136901614297241) (lf 136349911810076) (lf 136901614297241) (lf 136901614297241)) (node (lf 63228026183699) (lf 138554169589866) (lf 63228026183699) (lf 63228026183699)) (lf 1941613))) (node (node (node (lf 11208417415) (lf 139104933028083) (lf 11208417415) (lf 11208417415)) (node (lf 1360112928808026126) (lf 3473751) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16980091067) (lf 136351925076026) (lf 16980091067) (lf 16980091067)) (lf 136903762026649)) (node (node (lf 954848893111279762) (lf 2072701) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16308953267) (lf 3457387) (lf 16308953267) (lf 16308953267)) (node (lf 1859779) (lf 1597536) (lf 1859779) (lf 1859779)) (lf 1859683)) (node (node (lf 1319067) (lf 14167657960940944228416) (lf 1319067) (lf 1319067)) (node (lf 1396146124410372118) (lf 131951059927056) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15906611405) (lf 827488) (lf 15906611405) (lf 15906611405)) (lf 1908841)) (node (node (lf 56628540137479) (lf 3522863) (lf 56628540137479) (lf 56628540137479)) (node (lf 136902151184537) (lf 16643981347) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804051) (lf 136355683172466) (lf 14832804051) (lf 14832804051)) (lf 139104396091597))) (node (node (node (lf 13624500363) (lf 16712114389) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 3440987) (lf 1450033) (lf 1450033)) (node (lf 16980091037) (lf 12885540928) (lf 16980091037) (lf 16980091037)) (lf 1558296054712647706)) (node (node (lf 1253401) (lf 139104597278908) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 3482023) (lf 1548467) (lf 1548467)) (node (lf 1745097) (lf 16913031292) (lf 1745097) (lf 1745097)) (lf 133056343859394)) (node (node (lf 35736342732817) (lf 3482023) (lf 35736342732817) (lf 35736342732817)) (node (lf 1515577) (lf 10201251864) (lf 1515577) (lf 1515577)) (node (lf 7584096335) (lf 16241279072) (lf 7584096335) (lf 7584096335)) (lf 131957033582792)) (node (node (lf 126456052375686) (lf 3522871) (lf 126456052375686) (lf 126456052375686)) (node (lf 1414163272302936090) (lf 131953073193006) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 16443482325) (lf 16175169768))) (node (node (node (lf 43433863536647) (lf 8120901689) (lf 43433863536647) (lf 43433863536647)) (node (lf 132504104607919) (lf 3318163) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115490054320) (lf 12885729344) (lf 106115490054320) (lf 106115490054320)) (lf 68725987057755)) (node (node (lf 6789122479188201341064) (lf 1024097) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2007225) (lf 3449251) (lf 2007225) (lf 2007225)) (node (lf 56630687948871) (lf 16912449614) (lf 56630687948871) (lf 56630687948871)) (lf 1612345848116297766)) (node (node (lf 12953329817) (lf 3490067) (lf 12953329817) (lf 12953329817)) (node (lf 12416639129) (lf 138548666662936) (lf 12416639129) (lf 12416639129)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (lf 1630361895557480490)) (node (node (lf 58827831894059) (lf 3506491) (lf 58827831894059) (lf 58827831894059)) (node (lf 103366643761306) (lf 12214452278) (lf 103366643761306) (lf 103366643761306)) (lf 1540279456911474710) (lf 1666395641519816754)))) (node (node (node (node (lf 1597579) (lf 1099011914909499570) (lf 1597579) (lf 1597579)) (node (lf 1360113478899417126) (lf 3490127) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 68723570860061) (lf 105565599039546) (lf 68723570860061) (lf 68723570860061)) (lf 53332287348761)) (node (node (lf 14161240211) (lf 136905573990584) (lf 14161240211) (lf 14161240211)) (node (lf 32439284424723) (lf 3506535) (lf 32439284424723) (lf 32439284424723)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (lf 139103053652125)) (node (node (lf 50031738724379) (lf 925793) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396146674501828646) (lf 105562780467216) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 58829979639883) (lf 786522) (lf 58829979639883) (lf 58829979639883)) (lf 127558852821158)) (node (node (lf 30239724216359) (lf 3408175) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953526425) (lf 138548935098396) (lf 12953526425) (lf 12953526425)) (node (lf 116562394103954) (lf 133057014022256) (lf 116562394103954) (lf 116562394103954)) (lf 139104396091627))) (node (node (node (lf 13356032135) (lf 16712114419) (lf 13356032135) (lf 13356032135)) (node (lf 96768768688294) (lf 3490135) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953559197) (lf 138550948364346) (lf 12953559197) (lf 12953559197)) (lf 136903761928345)) (node (node (lf 47832447000599) (lf 139104664527069) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308986035) (lf 3506539) (lf 16308986035) (lf 16308986035)) (node (lf 11953940565911115726914) (lf 16107724912) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 63229100089443)) (node (node (lf 1319063) (lf 3162371) (lf 1319063) (lf 1319063)) (node (lf 101167352135846) (lf 136349106503696) (lf 101167352135846) (lf 101167352135846)) (node (lf 1504245711217672206) (lf 15435874400) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 136905372803303)) (node (node (lf 127005875364007) (lf 3408183) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531963) (lf 105564793733166) (lf 1531963) (lf 1531963)) (node (lf 14832836821) (lf 138554706460786) (lf 14832836821) (lf 14832836821)) (lf 131957302051020))) (node (node (node (lf 112709673787531) (lf 16980549845) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622097) (lf 3473755) (lf 35737416622097) (lf 35737416622097)) (node (lf 1581121) (lf 12885606464) (lf 1581121) (lf 1581121)) (lf 1558296054712582170)) (node (node (lf 84628054252200188107210772) (lf 139104060407996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466517) (lf 3391859) (lf 1466517) (lf 1466517)) (node (lf 1745101) (lf 786510) (lf 1745101) (lf 1745101)) (lf 133056612294850)) (node (node (lf 10805813401) (lf 3514795) (lf 10805813401) (lf 10805813401)) (node (lf 66524816023607) (lf 10201333784) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510206993) (lf 16643981408) (lf 6510206993) (lf 6510206993)) (lf 1630362445917470794)) (node (node (lf 1400875) (lf 3391803) (lf 1400875) (lf 1400875)) (node (lf 1414162721943142426) (lf 136351119769646) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832803989) (lf 16175169712))) (node (node (node (lf 6493974569610265067656) (lf 136905641238745) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132503030849681) (lf 3514795) (lf 132503030849681) (lf 132503030849681)) (node (lf 106115490054304) (lf 126456722931776) (lf 106115490054304) (lf 106115490054304)) (lf 53332555816989)) (node (node (lf 7969822190145161576596) (lf 1024065) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2007229) (lf 3187075) (lf 2007229) (lf 2007229)) (node (lf 109964519030918) (lf 786518) (lf 109964519030918) (lf 109964519030918)) (lf 1612345848116068390)) (node (node (lf 12953329809) (lf 3490073) (lf 12953329809) (lf 12953329809)) (node (lf 16711622839) (lf 105563585773596) (lf 16711622839) (lf 16711622839)) (node (lf 50033618231379) (lf 138553901154406) (lf 50033618231379) (lf 50033618231379)) (lf 129758144512202)) (node (node (lf 102266259726474) (lf 3522875) (lf 102266259726474) (lf 102266259726474)) (node (lf 102816283967642) (lf 12214599734) (lf 102816283967642) (lf 102816283967642)) (lf 1540279456911376406) (lf 1666395090623021106)))) (node (node (node (node (lf 11208302727) (lf 2007157) (lf 11208302727) (lf 11208302727)) (node (lf 1360113478899417102) (lf 3408215) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12953559227) (lf 12483035194) (lf 12953559227) (lf 12953559227)) (lf 66526426882073)) (node (node (lf 14161436819) (lf 136904768684216) (lf 14161436819) (lf 14161436819)) (node (lf 63225878470707) (lf 3539303) (lf 63225878470707) (lf 63225878470707)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (lf 121510263619740)) (node (node (lf 12550643867) (lf 925761) (lf 12550643867) (lf 12550643867)) (node (lf 1396146674501828630) (lf 9664315408) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 58829979607051) (lf 16643981402) (lf 58829979607051) (lf 58829979607051)) (lf 127558852591782)) (node (node (lf 30239724199943) (lf 3440943) (lf 30239724199943) (lf 30239724199943)) (node (lf 16711688377) (lf 12885426211) (lf 16711688377) (lf 16711688377)) (node (lf 7852433491) (lf 136355548954736) (lf 7852433491) (lf 7852433491)) (lf 132507057873101))) (node (node (node (lf 11476787339) (lf 16980549875) (lf 11476787339) (lf 11476787339)) (node (lf 96768768688270) (lf 3539287) (lf 96768768688270) (lf 96768768688270)) (node (lf 16980123837) (lf 12885450816) (lf 16980123837) (lf 16980123837)) (lf 119311240331416)) (node (node (lf 12282175639) (lf 139104597410012) (lf 12282175639) (lf 12282175639)) (node (lf 133603213598867) (lf 3539307) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745091) (lf 16643981379) (lf 1745091) (lf 1745091)) (lf 133606435250403)) (node (node (lf 87971266216078) (lf 3293443) (lf 87971266216078) (lf 87971266216078)) (node (lf 101167352135830) (lf 138548129792016) (lf 101167352135830) (lf 101167352135830)) (node (lf 6510207053) (lf 15704342624) (lf 6510207053) (lf 6510207053)) (lf 132506789404873)) (node (node (lf 100067236438150) (lf 3424567) (lf 100067236438150) (lf 100067236438150)) (node (lf 1414163272303001642) (lf 13087653934) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16443449557) (lf 138555109113976) (lf 16443449557) (lf 16443449557)) (lf 1974385))) (node (node (node (lf 43433863553039) (lf 1135043461982863572) (lf 43433863553039) (lf 43433863553039)) (node (lf 62126769446959) (lf 3490139) (lf 62126769446959) (lf 62126769446959)) (node (lf 11806208974138999439392) (lf 12885639232) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1558295504352788506)) (node (node (lf 119307817394327) (lf 1024121) (lf 119307817394327) (lf 119307817394327)) (node (lf 2007219) (lf 3424627) (lf 2007219) (lf 2007219)) (node (lf 116561924391106) (lf 16107044942) (lf 116561924391106) (lf 116561924391106)) (lf 958565)) (node (node (lf 12953329821) (lf 3547567) (lf 12953329821) (lf 12953329821)) (node (lf 66524279136281) (lf 131951596797976) (lf 66524279136281) (lf 66524279136281)) (node (lf 7583948817) (lf 16912449632) (lf 7583948817) (lf 7583948817)) (lf 1630362445917470762)) (node (node (lf 32438747504683) (lf 3440955) (lf 32438747504683) (lf 32438747504683)) (node (lf 103366643826858) (lf 138550143057966) (lf 103366643826858) (lf 103366643826858)) (lf 16443416725) (lf 16175136944))) (node (node (node (lf 82814444134824463330082835) (lf 136905641107641) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607889) (lf 3408231) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115489988768) (lf 128655746220096) (lf 106115489988768) (lf 106115489988768)) (lf 68725718605853)) (node (node (lf 1269787) (lf 991345) (lf 1269787) (lf 1269787)) (node (lf 1098981675520901268) (lf 3416479) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564270279) (lf 16107044950) (lf 14564270279) (lf 14564270279)) (lf 1612345298024710182)) (node (node (lf 106113677861009) (lf 3178789) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288719513) (lf 10469720092) (lf 106115288719513) (lf 106115288719513)) (node (lf 63228026216531) (lf 131957099724906) (lf 63228026216531) (lf 63228026216531)) (lf 129758144512170)) (node (node (lf 128654538793098) (lf 3522881) (lf 128654538793098) (lf 128654538793098)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (lf 1540278906820018198) (lf 134156727894226)))))
set_option maxRecDepth 65536 in
private def p1640691 : Prog := (q (q (q (q (q (q (q (q (w 0xdc61aa81530671 0xa841b9c2bb04cd 0x9fe12b827e8543 0x212151c2530545) (w 0x1ec043437580d2 0xde60f281f286ef 0x9ba142c29d0509 0x95413d425184a2)) (q (w 0xdf615f827486f7 0xc1a1bdc37b052d 0xd5a1bfc3050492 0x92418b423d847a) (w 0x94c1344381868a 0x95612a827084a7 0x9aa134c2bb0511 0x3541aa426b84ae))) (q (q (w 0x89206ac2fd0632 0x26c08d42898416 0xe1610582008707 0xa1c148c2bf0521) (w 0x8ec11b8354870f 0xdc611f8370846f 0xc921c4c1eb03e9 0xd52192c3190482)) (q (w 0x90e19282490486 0xc0617e82410601 0x892137c37304dd 0x2cc0664325817a) (w 0x9041ad437380da 0x9041b3435b869a 0x7da1b3c37106a2 0x67c1a2438b8282)))) (q (q (q (w 0xada0cfc2e106ae 0x2e407c42b78576 0xaf412642bb8162 0x184000825f049b) (w 0xaf615f82b484bf 0x6fc15a82bf053d 0xafc132438d83fa 0xbd213ac275071f)) (q (w 0x4721c8c30b00f6 0x95c13e439380ae 0x6fe03481be84af 0x28c05380fd060d) (w 0x35c02d82d484fb 0x3061aa80c101aa 0xad206ac159066d 0xacc1554159871e))) (q (q (w 0x8d405e822e8557 0xad605380f08567 0xaa219bc07b03b1 0xe3c1544395857e) (w 0xe3e08482328553 0x2121cbc16d026d 0x4fc09b426f84de 0x88405d82268733)) (q (w 0x48405c811e8737 0x41268282873b 0x9bc065412d825a 0x8ec1248326849b) (w 0xa0e0e681f684df 0x4b60b0815d0259 0xa320aec0ab0401 0x89212ac0c704aa))))) (q (q (q (q (w 0xa7414643278162 0x9ce1408272851b 0x482140c10501e1 0x9cc065439f81a6) (w 0x33c00580708743 0x39c11243a3819a 0x576106815c874b 0x70c0e2800d0279)) (q (w 0x8860e68220827b 0xa5a1d3c20b045d 0x7340f94297853a 0x33c00580cc8753) (w 0x6ce09581b28017 0x822094c12902c9 0x4641b94165836e 0x48e091812c8233))) (q (q (w 0x7a000c24f0001 0x96400f412d84b6 0x6de1308060803f 0x92a030c26300c1) (w 0xafc00f42098582 0x92e14e825c803f 0x6da096c29d0259 0xa6c00041b78562)) (q (w 0x6c609581b08003 0xa02013c0270251 0x4403f424f808a 0x96e03181c684b3) (w 0xe7a12ec1090469 0xaac14542618126 0x4ec0d6817903aa 0x4da131c15f028a)))) (q (q (q (w 0x8020d1c1a3034a 0x4441c941a5841e 0xa0604f81208223 0x3f607e80b301f5) (w 0xea20bcc13b02f1 0x34037428b83ca 0x4f2006c1c50386 0x4da037c1c3027e)) (q (w 0x48209fc18d0316 0x7441cd40eb81d6 0x8440858232831b 0x5e60af8178838b) (w 0x80214dc0b90461 0x892013c1ff004e 0x73403842138426 0x89c071800c80e3))) (q (q (w 0x4ce09981a6853b 0xe5a070c0e10239 0x73414e42b18292 0xafe0af817a853b) (w 0x5fe0c8838702fd 0x892160c37b01e5 0x84411943738422 0x52c118437b821e)) (q (w 0x50410e8137021e 0x88a177c16d05de 0xbbc0f9822d01ce 0xbd412482ed06f6) (w 0xbdc12282f30482 0x844114422d8476 0x844118422981ce 0x46a1bdc10f05df)))))) (q (q (q (q (q (w 0x43c1bd81f101ce 0x924176822d0452 0x914179824105ea 0x8a6178823b05ee) (w 0xae2116c20f0461 0x1140c942b98002 0xbd60aa82fc85e7 0x7fe0b7816903fd)) (q (w 0x47217bc0b30465 0x2bc07c437b81ca 0x436086811c8727 0x7d21cdc20d0401) (w 0x55c164439f8136 0xeae13a80f282af 0xeb6183807b069d 0x69a1d7c27501dd))) (q (q (w 0x69e11982310296 0x22a062c0a70189 0x80c1a943af875e 0xece0e881f28763) (w 0xc4a1dac1ff004d 0xc9c10043b782a6 0x5541894327876a 0x1641dac2c50632)) (q (w 0xeee0aa82c48773 0xef618e813b0629 0x3da1ddc3bb0625 0x80a1dfc0b10172) (w 0x4e40e44025804a 0xf0602580f88393 0x4a21e1c0b10172 0x55406a412982d6)))) (q (q (q (w 0x66c0ce82e481ab 0xede1db83208337 0xb32165c1530595 0xd221e2c33902aa) (w 0x66e0cd82df0342 0x68607381070239 0x3da0f6c14b03d9 0xb7e084811d0162)) (q (w 0x55e19a815706a1 0x35606a82cb058d 0x55e04d809902ae 0x67a163c2030645) (w 0x941c9419b8336 0x8c40f68232804b 0x8940a081d2833f 0x42408d41d38446))) (q (q (w 0x844085823083db 0xe4e0f282308597 0x8dc1ab824106dd 0x9bc11e8318846f) (w 0x60c0c382d4847b 0xb640c283548307 0x62416941838306 0x60e0c18341067a)) (q (w 0x2320c3c0b7019d 0x33a048c091001e 0x4ac0da41898152 0x49e09382b0836b) (w 0x46a012c0af0049 0x6b40dd40af8176 0x364087811a84df 0xcec0aa82ce8563))))) (q (q (q (q (w 0xdbe06c811a85a7 0x33a1e3c13b0379 0x1b40e943c98166 0x4c03e406d81a2) (w 0x432009c1df03ba 0x2f4111410d80ae 0x61e0c3822283bf 0xd4c1a282bf0679)) (q (w 0xf3612c80f88797 0x22212ec1e504b9 0x7c411143cf8542 0x321e8c11b0462) (w 0x56404243d3839a 0x8441e8415983f6 0x82c11143d1821e 0xcd40a2834487ab))) (q (q (w 0xf4607383d087af 0x47a1ecc10f0239 0x2b40d243db80ba 0x8f4108824287bb) (w 0xd5c107835287bf 0xf8e106835287c3 0xd9c11c821106ad 0x13408e43e586a2)) (q (w 0x2dc06780bd07be 0x86c10443e78176 0x9ec063817b049e 0x7c096826d050e) (w 0x405281610052 0x1940338061036e 0x1dc03c8045005a 0x30405383e28003)))) (q (q (q (w 0x99c12880c90196 0x29c1f0401f8112 0xdf407980f5020a 0x7c000808704ca) (w 0x5c183802d008a 0xd1407c82d505c2 0x16c086833d066a 0x7bc04f82c90096)) (q (w 0x47408d809307ca 0xba41a58329022a 0xbc405d80bd016e 0x61ef83e705fa) (w 0x65200fc379042d 0x73411140298582 0x23c004807280c3 0x8341d24009811a))) (q (q (w 0x1e60e781f680ef 0x23605980b10705 0x592047c19d05e5 0x92419e40a582ce) (w 0x8ec19e4115862a 0x7940fa412d8686 0x7ec05281fc82c3 0x5960698110814b)) (q (w 0x59e19e82410681 0x59c1e88245067d 0x45619e8115025a 0xa6a096c07b01dd) (w 0x8440cf41678176 0x6de1ca81da833b 0xdda0edc145066d 0x6fa0f7c07b0756))))))) (q (q (q (q (q (q (w 0x16c11e41bf8276 0x5b40a0818e83f7 0x8920b6c2250446 0x3da104c21101d2) (w 0x7a409f40f7879a 0x86e09f8208842f 0x67403f81eb000a 0x160f2810b01f6)) (q (w 0xb2a03fc2490775 0xc641238351000a 0x7ec025805900fe 0x1340c440058486) (w 0x3ee06d818880ff 0x4ec03483cf0379 0xea40c4c1cb069a 0x7bc1a781e506f2))) (q (q (w 0x2540808345008a 0xb241a882e1002e 0x91c02a833505fa 0x8a411e837f0492) (w 0x90c02c8005022a 0x8c40a5821a833b 0xed20a5c3110466 0x3c20cec059033a)) (q (w 0x25400b808904ea 0xdc0388226812b 0x38c06780cd0016 0x1140318094806f) (w 0xcd41c080d10592 0xb8402680590202 0xd4401b80a300aa 0xdfc124824701c6)))) (q (q (q (w 0x67400282290486 0x73411340058772 0x4ac09281c2806f 0x1c05a803a80ab) (w 0x1e018800b01a2 0x89a005c23b0605 0xc609f813703a2 0xe8a01dc39106c1)) (q (w 0xa7202cc0a901b6 0x822037c1cd00de 0x3ea04ac2cb042e 0x6dc13240a9805e) (w 0x3ee03483c6816b 0xf2080c3890435 0x4fc018822502ee 0x7340c3403181c6))) (q (q (w 0xbc06d83c8807b 0x496058820081b7 0xe409f80150039 0x76195821a802b) (w 0xbc404b83510712 0xe612482430126 0x78c0f281db069d 0x72c09283d48257)) (q (w 0x82c0df80fb0356 0x6b405a808481f7 0x4a05ac3d700f6 0x2d41a7812583ca) (w 0xbc41a681b300d2 0x6d20bbc35301da 0x5dc0e6806f06f2 0x52410d41778656))))) (q (q (q (q (w 0x1ec1d3834f03c2 0xe54042812b00ea 0x3ec153829f04d6 0xcd41a2832b00d2) (w 0x7ac1d440fb85fa 0x3ec1a68221027e 0x91c1a881770416 0xbf419e82f10656)) (q (w 0x3ee01c82490486 0xd32000c0010461 0xd3c0da80b500de 0x2d61a982f10656) (w 0x3b405a81b30025 0x1c03840b583d6 0xea405a800787aa 0x344018806303d6))) (q (q (w 0x90c12380e306a2 0x1401c80fb005e 0xc611e82490656 0x24c04b810106a1) (w 0xfc13e40398656 0x2140cb81fd00ea 0xa7c1358297057a 0x6b40df82a7054a)) (q (w 0xd4a038c06902be 0xd340d8807107ba 0x1c61a78345067a 0x7340da80e907a9) (w 0xf5c038806f80de 0xcd4178832b069e 0x1c4195809480e3 0x8f4123803906a2)))) (q (q (q (w 0xbf4018830705e2 0xe3201cc2430492 0xc1a038c13b035a 0x92401880390152) (w 0x57c05380708063 0xe14059814a8073 0xe419182430416 0xbe40348305047a)) (q (w 0xa340d481788073 0x25e0d681bf054a 0x8f404b83dd0645 0xc6418e81b10072) (w 0xc5c189831505f2 0x1bc1904039863e 0xc6411e8243048a 0xc417680390622))) (q (q (w 0x53c0a881228073 0x5340c880190036 0x82404980148033 0x44042800f009e) (w 0x50c0f0807500fa 0xa5c0aa82c50032 0xa940cc826b050a 0x6cc0df83a7054e)) (q (w 0xc840f280130356 0x1411e8243048a 0xc4418c82e70636 0xef401c8317062a) (w 0xbe418e80690626 0x90a007c03105da 0xc44007823d012a 0xc82007c0390062)))))) (q (q (q (q (q (w 0x8f412182450516 0xc418c8039001e 0x461068222801f 0x57c051806300e1) (w 0xc5418b80cf01a2 0x38c18e8323005e 0xc4189800f0486 0x82c0c58026802b)) (q (w 0x38c11e80150512 0xc418f800f0486 0x16400940158362 0x1c0d9401983ca) (w 0x38c01780d10032 0x914190823d002a 0x3c12180310632 0x38c01e4005800a))) (q (q (w 0x1418c802f076e 0x161218031001e 0x9ba003c05b0239 0x16c1bd400f80d2) (w 0xd7c1e88360802b 0x2f4100401986c6 0x96a013c0b30037 0x8ec1b44031839a)) (q (w 0x1ec1af4039848a 0x17c140403d8612 0x47401783c8809f 0x17e03d83ae80b3) (w 0xb3a02cc05b00b1 0x8ec19d406f8476 0x1be037815500fb 0x8dc03081890445)))) (q (q (q (w 0xcd417e82c9002e 0x4541ec80bd00de 0x13c049811d0452 0x12027c0050242) (w 0x13c01c406f87b2 0x8e41ab408580de 0x1bc042809586a2 0x394002805b009e)) (q (w 0x37c02c404f800a 0x8ca002c005009e 0xf62027c21102da 0x6bc1d1405981b2) (w 0xe8a037c15d0156 0x1fc08e40858166 0xd8a03fc10701b2 0xce204bc30d00f6))) (q (q (w 0xe72054c2cd002e 0xbda05ac2290136 0x41401440df816e 0x38e03d8145008a) (w 0x56c13d8297011d 0x4c409940f381e6 0x914124832081f7 0xcd412083388203)) (q (w 0xec120834e820b 0x3b6076822900f6 0x48e1a382410689 0x25203ec07d0669) (w 0xf441b640398072 0x256122823b06ca 0x5ea095c0e70425 0x114014413384aa))))) (q (q (q (q (w 0x50e12483528053 0x256120809506d5 0x52608080610485 0x52e11e82ef0485) (w 0x1ac0b181470571 0x6ec0478195014a 0x9dc1518297056e 0xad40d6827904f6)) (q (w 0x6c40138323014e 0x8ac1218219063e 0x3fc18c830f05ce 0x44c16e8045063a) (w 0x3cc101406b847a 0x7740f081b300ea 0x49c18b804500d6 0xacc11282dd0332))) (q (q (w 0x2f405c81130166 0xea40f983b30396 0xc64080823d0486 0x5b2035c14b01fe) (w 0x1ac17c80cf005e 0x2e405982b3060a 0x90c0a5810b017a 0x57c1d8402f847a)) (q (w 0x30c0bd406b82b6 0x95c134811701e2 0xbcc14c829304fe 0x14c06d82fd00d6) (w 0x5b4002809d0592 0x24c1238351067a 0x114059819901fe 0x60412482e1068a)))) (q (q (q (w 0x68c1bf80b9044a 0xcac118822f0216 0xd441d9823d03ea 0x90c0178249048e) (w 0xbe11e82430422 0x322022c2630699 0x4ec139834d0062 0x6440bf82990272)) (q (w 0x1ac17e8199005a 0x2e405880dd0466 0x9c0a1403181a6 0xd340d8823304c6) (w 0x894030816d0302 0xd4401982110062 0xf5c1a2833d048e 0xb540f281e3069e))) (q (q (w 0x91c1a881eb003a 0x90c11e802f0632 0x694191401d866a 0x9a40ea82bf0356) (w 0x9e14a82930556 0x6440ad815f058d 0x6140168145004e 0x66418a83170626)) (q (w 0x374168823305f2 0x90c07480b90162 0x4040f2831f03c6 0x74124823d005e) (w 0x98c189402787be 0x4dc0ff8323062e 0x74418e81b1062a 0x89411181490302)))))))) (q (q (q (q (q (q (q (w 0x78c12183df004e 0x79418f831103d6 0x92411e802f0202 0x29c0ac401d803a) (w 0x73402a402780d2 0xc60538132805f 0x80a019c1990325 0x77a029c0bd0166)) (q (w 0x39c00840558172 0x1ae002818e8023 0xefc15d81e504b1 0x94094408f82ce) (w 0x2b4107838f0406 0x3941c140258212 0x11c15d8110813b 0xe0c04c80d4808f))) (q (q (w 0x8dc08780d90562 0x74c11f83548133 0x4741a880bd0232 0x36404180b50242) (w 0xd440368370814b 0x134067808d016e 0x262052c0d9014a 0x33c04680b700da)) (q (w 0x1b602680d9014a 0x1b402c80b50071 0x38c170406d8106 0xd141a78357066a) (w 0xb4a04cc19b060e 0xa407f836f013e 0xd8c04b82e5028a 0x8ec03e830d0692)))) (q (q (q (w 0x364086819b0132 0xa603f806d0452 0xd841a0815f00e1 0x254082835b068e) (w 0x1141a940718482 0xd141a7833d066a 0x7c4097813d00e2 0x69c0da80fb03c6)) (q (w 0x2dc05580df0462 0x33c0c180630146 0xf44026805701a2 0xa402c810f0562) (w 0xa606c806d000a 0x6cc06681c1003d 0xe4c10780b7042a 0x36408783d1024a))) (q (q (w 0xdba00fc07f00da 0x6cc042801303e2 0x36403780610446 0x33c02680e0808b) (w 0x8dc02280b7017a 0x1b403f8029003e 0x904183401f81b2 0x1f2014c03b01da)) (q (w 0x13a01dc10507a2 0x141b38039021e 0x1600f80d900da 0xb3200fc05b031d) (w 0x72022c2c90482 0x1400e404d812a 0xee01d801c800b 0x13e0ec82a90115))))) (q (q (q (q (w 0x57c15f838705e5 0x90411d801880af 0x1cc0484019803a 0xe00480810006) (w 0xd4a018c15f0061 0x5ac101404d809a 0xf4416b405982e6 0x1b6120824505b2)) (q (w 0x47a037c23b05b6 0x4240ab811b0786 0x1be03782d480e3 0x860ba80210055) (w 0x84039c0e7017d 0x86084804701f2 0x11e08e805d0141 0x42401080b103da))) (q (q (w 0x714038821107a2 0x47404783668043 0x1fe01080710212 0xbd2040c00505f5) (w 0x141618081000a 0x27c047811a810b 0x21417e815305fe 0x1c408480050102)) (q (w 0x21612083c48103 0x3dc01f803304b9 0xa4406380a301f2 0xa3c143815f04e6) (w 0x21406083cb068a 0x2040388109022a 0x134010818300ba 0x1b416a4025804a)))) (q (q (q (w 0x20408a8025005a 0x940108366804b 0x86084801500fe 0xf4401e82450759) (w 0x62012c2290052 0x25a00cc34f048a 0x7401283070476 0x9600c807b0106)) (q (w 0x8da014c1a10039 0x9400e802905be 0x8ec1ae402980ea 0x8ec1644033869a) (w 0x12c07e403d859e 0x96014802500ea 0x72014c1070039 0xa84007403f80de))) (q (q (w 0x2c17e400f86ea 0x1c01f400b800a 0x2c00e8007805a 0x99c12880cb022a) (w 0xcc005837500d2 0x8dc07380b700c2 0x12e00e80930146 0x7400280070601)) (q (w 0x12c1e880b1022a 0x97a003c01d004a 0x3d408180430082 0x21c132837d025a) (w 0x28c03280670152 0xc2c1758359065e 0x434171801d07a2 0xc0412680b10032)))))) (q (q (q (q (q (w 0x28c00e800507a2 0x12407a4041804a 0x92c1be8035025a 0x60c063827104da) (w 0x16c06082e1007e 0xc1c08e8051021a 0x28c01080410482 0x14180809f0126)) (q (w 0x6402583d10162 0x1e003801d004a 0x741b380e7008d 0x46a003c0070106) (w 0x1e003801d0162 0xc2a01ac01700f9 0xc32020c3070482 0x1a021c3070476))) (q (q (w 0x6c41cd80078166 0x17a023c2370372 0x11c02680a7006a 0x6400e805d007a) (w 0x10c005806901fe 0x98406240358052 0x9dc129825106ea 0x7405380ef04f2)) (q (w 0x6c026404780d2 0x1c0128035008e 0x6e40d880ff0016 0x15200dc0290086) (w 0x8dc00d8033039a 0xf4c00881b48037 0x10a01ac005039a 0x88c103802701ee)))) (q (q (q (w 0x4402681ad000e 0x20c01a80330032 0x8dc073811b0126 0x94005801d0036) (w 0x5a4011802a8023 0x83403b8073040a 0x440e5800f009a 0x16c01a81b10066)) (q (w 0x43408d811d0126 0x1c012808301ce 0x7400582370032 0x854119400f8036) (w 0x740f58137021e 0xcac12083308023 0x5600a801c8037 0x60c01680d70061))) (q (q (w 0x1408a8301007e 0x7408780148047 0x9e087801c802b 0x15c018816505c5) (w 0x45401681830046 0x740028301007e 0x5c1ed80448047 0x514091402b803a)) (q (w 0x941ad8069009e 0x1418080190076 0xd6007801d07a2 0xe540eb81ab0019) (w 0x7dc049808704ca 0x640128083039e 0x532006c035000a 0xab403182850392))))) (q (q (q (q (w 0x48c0a281d9009e 0xec01281f9036a 0x7400783d10032 0x16409b4035806a) (w 0x24c0fa83890022 0x75c157826b010e 0xd402681a50356 0x640038025001a)) (q (w 0x3c00e83d10036 0xac04f8044800f 0x2006c01d002e 0x9c04f804502aa) (w 0x78c041801d07a2 0x9c01d800d000e 0x6007801d07a2 0x7401380af0461))) (q (q (w 0x3400381e30002 0x7400783d1004e 0x8440cf80018076 0xcb4122832a800f) (w 0x740878006801b 0x401c800106ce 0x4ac0c681368003 0x5040f48396800f)) (q (w 0x84411182310466 0x3e00e80e7021e 0xbc01b8399038d 0x2c03180690066) (w 0x10a008c01d07a2 0x94406580a70782 0x83402683d10016 0x7407380bd023a)))) (q (q (q (w 0xd2411d83448033 0x22400b803a804b 0xcca00bc01904ce 0x1c00cc32b0476) (w 0x72003c01d07a2 0x4400b402b81ce 0x27c016803d016e 0x4fc0fb803f0126)) (q (w 0x1c10f816f043a 0xf4400c800b022a 0x4c400f4007803a 0x4600e8007026a) (w 0x1c0f380830025 0xac08e83c10002 0x4401b81b3003a 0xac05e811d041a))) (q (q (w 0x88a003c0b7003a 0x1aa008c0070056 0x10c014807302e2 0x9cc06580a3014e) (w 0x1a404182bf051e 0x1c01580610066 0x741e881d10016 0xe82009c0110302)) (q (w 0x6ec10182a70146 0xc9c03581ab02d2 0x18401980690106 0xf4400580070056) (w 0x440e881cb003a 0x1340098024802f 0x45400e83d1002e 0x74409a806a8027))))))) (q (q (q (q (w 0xfa008c0830022 0x4409f8115005a 0xf4400c800b0026 0x1c0158225003a) (w 0xac1b98038800f 0xe4000800d001e 0x8c0204007800e 0x66409180150042)) (q (w 0x794116804d046a 0x740008367004e 0xd9a000c007046e 0x740008229073e) (w 0x104018804c800f 0x840c18203005a 0x740028301022a 0x4dc0b58123007e))) (q (q (w 0x2340f580d30036 0x7404e83830176 0x1c1b380010452 0x8a400e809b00f2) (w 0x2ec11983670002 0x4114801d0706 0x14001400786ce 0x1c03880010452)) (q (w 0x8a400e809b02c2 0xac001c3670002 0x47402d816c800f 0x84400e80030466) (w 0x7408780070006 0x3aa003c2370007 0x3600e800700b6 0x34007c09b0071)))) (q (q (q (w 0xc00e80010452 0x40078228801b 0xe2008c003003a 0xa0c00340138006) (w 0x1400880130012 0x46a002c0010452 0x26c003802b064a 0x7400082290026)) (q (w 0xac029811a8013 0x741c5818f02d2 0x3401c80070012 0xea008c0110006) (w 0xb4019817d0276 0x454006803f0506 0x29c077827b051a 0x46c07f80290086))) (q (w 0xc00e802b0016 0x6040028075000e 0xe4008804d0012 0x8a4001800f0006) (w 0x1d0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640691 : (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) p1640691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h40 h55 h59 h61 h64 h79 h90 h95 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2960 u123 123) u125 125),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3620,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1503,Z4048,Z1503,Z1503⟩,Z2223⟩,⟨⟨(R u65 Z437 65),(R (R Z3118 u123 123) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1231 u84 84) u86 86),Z3787,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4075,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2345⟩,⟨⟨Z624,(R u64 (R u63 Z3270 63) 64),Z624,Z624⟩,⟨Z1341,Z3890,Z1341,Z1341⟩,⟨(R u98 Z1839 98),(R Z4122 u107 107),(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2624⟩,⟨⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z3493,(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1427,(R Z3952 u112 112),Z1427,Z1427⟩,⟨Z2077,Z4160,Z2077,Z2077⟩,(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2991 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3719,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1530,Z4061,Z1530,Z1530⟩,Z2242⟩,⟨⟨Z460,(R Z3123 u128 128),Z460,Z460⟩,⟨(R u90 Z1262 90),Z3803,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4085 u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u64 (R u40 Z2452 40) 64)⟩,⟨⟨Z677,(R u64 (R u63 Z3274 63) 64),Z677,Z677⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z3909 u112 112),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1936 98),(R Z4132 u109 109),(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z935,Z3540,Z935,Z935⟩,⟨(R u90 Z1436 90),(R Z3999 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u98 Z2145 98),Z4164,(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2787⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u90 Z3004 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3735,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1542,Z4066,Z1542,Z1542⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z546,(R (R Z3225 u125 125) u128 128),Z546,Z546⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3823,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u98 Z1735 98),Z4100,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z777,Z3333,Z777,Z777⟩,⟨(R (R Z1392 u95 95) u123 123),Z3925,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u40 Z2016 40),(R Z4137 u112 112),(R u40 Z2016 40),(R u40 Z2016 40)⟩,Z2690⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z3578,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z4025 u112 112),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u98 Z2158 98),Z2898⟩⟩,⟨⟨⟨Z316,Z3071,Z316,Z316⟩,⟨Z1216,Z3741,Z1216,Z1216⟩,⟨Z1643,(R Z4070 u112 112),Z1643,Z1643⟩,Z2329⟩,⟨⟨Z600,(R u64 (R u63 Z3266 63) 64),Z600,Z600⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3848,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1746,(R Z4112 u103 103),Z1746,Z1746⟩,Z2594⟩,⟨⟨(R u79 Z808 79),Z3403,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u90 Z1421 90),Z3938,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u40 Z2031 40),Z4149,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z1037,Z3594,Z1037,Z1037⟩,⟨(R (R Z1496 u95 95) u125 125),Z4035,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2191 u47 47) u59 59),Z2912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2961 u123 123) u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z3632,Z1129,Z1129⟩,⟨Z1508,Z4049,Z1508,Z1508⟩,Z2229⟩,⟨⟨(R u65 Z441 65),(R (R Z3119 u123 123) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z3789,Z1235,Z1235⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4076,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,Z2374⟩,⟨⟨Z626,(R u64 (R u63 Z3271 63) 64),Z626,Z626⟩,⟨Z1344,Z3901,Z1344,Z1344⟩,⟨Z1852,(R Z4123 u107 107),Z1852,Z1852⟩,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z917,Z3495,Z917,Z917⟩,⟨Z1430,Z3959,Z1430,Z1430⟩,⟨Z2083,Z4161,Z2083,Z2083⟩,Z2753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3721,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u90 Z1533 90),Z4063,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2265⟩,⟨⟨(R Z507 u66 66),Z3177,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u90 Z1265 90),Z3806,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4086 u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2488⟩,⟨⟨(R u111 (R u79 Z754 79) 111),(R u64 Z3290 64),(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3914,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1948 98),(R Z4133 u112 112),(R u98 Z1948 98),(R u98 Z1948 98)⟩,Z2647⟩,⟨⟨Z937,Z3543,Z937,Z937⟩,⟨Z1439,Z4013,Z1439,Z1439⟩,⟨(R u98 Z2148 98),Z4165,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2793⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u90 Z3007 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1182,Z3737,Z1182,Z1182⟩,⟨(R u90 Z1545 90),(R Z4067 u103 103),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z565,(R (R Z3226 u125 125) u128 128),Z565,Z565⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3830,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u98 Z1736 98),Z4102,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z791,Z3335,Z791,Z791⟩,⟨Z1394,(R Z3929 u107 107),Z1394,Z1394⟩,⟨(R u40 Z2019 40),(R Z4138 u112 112),(R u40 Z2019 40),(R u40 Z2019 40)⟩,(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z3579,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1471 u31 31) u61 61),Z4030,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u98 Z2160 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩⟩,⟨⟨⟨Z319,(R u64 Z3090 64),Z319,Z319⟩,⟨Z1217,Z3756,Z1217,Z1217⟩,⟨(R (R Z1654 u95 95) u128 128),Z4071,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2332⟩,⟨⟨Z612,(R u64 (R u63 Z3267 63) 64),Z612,Z612⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3861,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1763,(R Z4113 u103 103),Z1763,Z1763⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u79 Z809 79),Z3408,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u90 Z1423 90),Z3939,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2064,Z4156,Z2064,Z2064⟩,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z1038,Z3595,Z1038,Z1038⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4038 u103 103),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2193 u47 47) u59 59),(R (R Z2934 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z2962 u123 123),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3686,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1510,Z4050,Z1510,Z1510⟩,Z2230⟩,⟨⟨(R u65 Z450 65),(R (R Z3120 u123 123) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,Z3791,Z1247,Z1247⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4077,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2375⟩,⟨⟨Z628,(R u64 (R u63 Z3272 63) 64),Z628,Z628⟩,⟨(R (R Z1363 u31 31) u59 59),Z3903,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1866,(R (R Z4124 u109 109) u112 112),Z1866,Z1866⟩,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z922,Z3538,Z922,Z922⟩,⟨(R u90 Z1432 90),Z3960,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2112 u107 107) u109 109),Z4162,(R (R Z2112 u107 107) u109 109),(R (R Z2112 u107 107) u109 109)⟩,Z2781⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u90 Z2995 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3722,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1538 90),Z4064,(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2269⟩,⟨⟨Z522,Z3220,Z522,Z522⟩,⟨(R u90 Z1268 90),Z3808,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4096,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,Z2499⟩,⟨⟨(R u111 (R u79 Z757 79) 111),Z3317,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3916,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4135 u112 112),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩,Z2678⟩,⟨⟨Z961,Z3574,Z961,Z961⟩,⟨Z1447,Z4019,Z1447,Z1447⟩,⟨(R u98 Z2154 98),Z4166,(R u98 Z2154 98),(R u98 Z2154 98)⟩,(R (R Z2802 u86 86) u114 114)⟩⟩,⟨⟨⟨Z277,(R u90 Z3010 90),Z277,Z277⟩,⟨Z1190,Z3738,Z1190,Z1190⟩,⟨Z1606,(R Z4068 u107 107),Z1606,Z1606⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z588,(R (R Z3227 u125 125) u128 128),Z588,Z588⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3835,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u98 Z1739 98),(R (R Z4105 u103 103) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R Z2539 u81 81) u114 114)⟩,⟨⟨(R u79 Z804 79),Z3337,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1401,(R Z3931 u112 112),Z1401,Z1401⟩,⟨(R u40 Z2020 40),(R Z4139 u112 112),(R u40 Z2020 40),(R u40 Z2020 40)⟩,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z1023,Z3591,Z1023,Z1023⟩,⟨(R (R Z1473 u31 31) u61 61),Z4032,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u98 Z2161 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩⟩,⟨⟨⟨Z400,Z3111,Z400,Z400⟩,⟨Z1218,Z3763,Z1218,Z1218⟩,⟨(R (R Z1655 u95 95) u128 128),Z4073,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2333⟩,⟨⟨Z614,(R u64 (R u63 Z3268 63) 64),Z614,Z614⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3866,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R Z1794 u103 103) u107 107),(R (R Z4115 u107 107) u112 112),(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u79 Z811 79),Z3437,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u90 Z1424 90),Z3946,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2065,Z4157,Z2065,Z2065⟩,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z3596,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4041 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2195 u47 47) u59 59),(R (R Z2938 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z2965,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3718,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u90 Z1527 90),(R Z4056 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2233⟩,⟨⟨(R u65 Z452 65),(R (R Z3122 u123 123) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1248,Z3792,Z1248,Z1248⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4078,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R Z2377 u109 109) u112 112)⟩,⟨⟨(R u79 Z647 79),(R u64 (R u63 Z3273 63) 64),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z3906 u103 103),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1872,(R Z4131 u109 109),Z1872,Z1872⟩,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z934,Z3539,Z934,Z934⟩,⟨(R u90 Z1433 90),Z3987,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u34 Z2125 34),Z4163,(R u34 Z2125 34),(R u34 Z2125 34)⟩,Z2782⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u90 Z2998 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3724,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1539 90),Z4065,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u79 Z544 79),(R (R Z3224 u125 125) u128 128),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1280,Z3809,Z1280,Z1280⟩,⟨(R u98 Z1732 98),Z4099,(R u98 Z1732 98),(R u98 Z1732 98)⟩,Z2525⟩,⟨⟨(R (R u79 Z771 79) u95 95),Z3325,(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3917,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u40 Z2013 40),(R Z4136 u112 112),(R u40 Z2013 40),(R u40 Z2013 40)⟩,Z2679⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z3575,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1469 u31 31) u61 61),Z4021,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z2157 98),Z4167,(R u98 Z2157 98),(R u98 Z2157 98)⟩,Z2859⟩⟩,⟨⟨⟨Z310,(R Z3012 u114 114),Z310,Z310⟩,⟨Z1191,Z3739,Z1191,Z1191⟩,⟨(R Z1627 u31 31),(R Z4069 u109 109),(R Z1627 u31 31),(R Z1627 u31 31)⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z598,(R u64 (R u63 Z3265 63) 64),Z598,Z598⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3837,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z4110 u103 103),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u79 Z806 79),Z3339,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1404,Z3936,Z1404,Z1404⟩,⟨(R u40 Z2021 40),(R Z4140 u112 112),(R u40 Z2021 40),(R u40 Z2021 40)⟩,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z1025,Z3593,Z1025,Z1025⟩,⟨(R (R Z1495 u95 95) u125 125),Z4033,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2163 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩⟩,⟨⟨⟨Z429,Z3113,Z429,Z429⟩,⟨Z1228,Z3786,Z1228,Z1228⟩,⟨(R (R Z1656 u95 95) u128 128),Z4074,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2339⟩,⟨⟨Z618,(R u64 (R u63 Z3269 63) 64),Z618,Z618⟩,⟨(R u90 Z1337 90),Z3875,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u98 Z1827 98),(R Z4120 u107 107),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z820,Z3488,Z820,Z820⟩,⟨Z1426,(R Z3951 u109 109),Z1426,Z1426⟩,⟨Z2076,Z4158,Z2076,Z2076⟩,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z3619,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1500,Z4046,Z1500,Z1500⟩,(R (R Z2196 u47 47) u59 59),(R (R Z2959 u123 123) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640691 ok1640691)
