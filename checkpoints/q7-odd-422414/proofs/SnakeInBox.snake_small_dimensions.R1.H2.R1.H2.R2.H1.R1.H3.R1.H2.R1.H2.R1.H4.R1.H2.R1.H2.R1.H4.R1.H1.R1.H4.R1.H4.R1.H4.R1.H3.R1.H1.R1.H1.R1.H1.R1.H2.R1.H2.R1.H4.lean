import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1466419) (lf 1558295504352788506) (lf 3424627)) (node (lf 113811198713999) (lf 4094009373) (lf 1049465172316979368) (lf 133051376877596)) (node (lf 14564139161) (lf 50033081294923) (lf 1693419987324829752) (lf 15436529766)) (node (lf 1324080283297005574) (lf 102158438020455122562727954) (lf 3408193) (lf 16644874360))) (node (node (lf 9597689991) (lf 7852204085) (lf 123709890978005) (lf 3416479)) (node (lf 7674638247921714299016) (lf 811075) (lf 8389501035) (lf 15704768618)) (node (lf 102815008776331) (lf 8634058123378647646346) (lf 16980549853) (lf 16644522104)) (node (lf 7046766601) (lf 7852433429) (lf 3490127) (lf 7046766601))) (node (node (lf 1812062219) (lf 101167352135830) (lf 1843421) (lf 126453501706256)) (node (lf 10182981059645284720658) (lf 47834058006599) (lf 1666395641519685682) (lf 15033720928)) (node (lf 10671546511) (lf 1504246261309063182) (lf 3293443) (lf 16644595832)) (node (lf 102816082649227) (lf 1540278906820018198) (lf 3318163) (lf 102816082649227))) (node (node (lf 24740957921293) (lf 136901614182553) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 118209782161559) (lf 7896134315035445444742) (lf 68727597867093) (lf 1425509)) (node (lf 1368227) (lf 6510223437) (lf 3277083) (lf 15369715802)) (node (lf 12685025453) (lf 66526963769369) (lf 3391851) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 133602945179827) (lf 990912328639266970) (lf 3252619)) (node (lf 96217938911367) (lf 103916399599773) (lf 1630362445917470762) (lf 1425566)) (node (lf 50029725442059) (lf 99740291233316286277107722) (lf 16712114361) (lf 16912924796)) (node (lf 100616656707719) (lf 133604958691475) (lf 3522881) (lf 136354877866086))) (node (node (lf 10134610055) (lf 16443154611) (lf 139103053766869) (lf 3539325)) (node (lf 5570224147) (lf 1859779) (lf 110016824868412175078228012) (lf 1425443)) (node (lf 120409073868939) (lf 7315497035) (lf 139104664395965) (lf 14362894422)) (node (lf 15637749927) (lf 14295916693) (lf 3408215) (lf 15637749927))) (node (node (lf 9597722763) (lf 3825639449) (lf 63229100089443) (lf 10604445720)) (node (lf 1237015) (lf 47834057990151) (lf 134706483585203) (lf 15704809578)) (node (lf 10671595665) (lf 114912858300559) (lf 3482023) (lf 123159127523406)) (node (lf 6862972516324592599178) (lf 118761685926038) (lf 3473761) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 1116994424494424216) (lf 127008828350631) (lf 10940022812)) (node (lf 100615985488007) (lf 7047028745) (lf 136905641320661) (lf 16241770610)) (node (lf 10773348927599370633250) (lf 114912858316945) (lf 3178789) (lf 138553095848026)) (node (lf 96218744414351) (lf 119311441764505) (lf 3539307) (lf 96218744414351)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 1810525) (lf 3449251)) (node (lf 6420178585566483398790) (lf 499769) (lf 129207851638955) (lf 1597598)) (node (lf 102815008792731) (lf 129207314784459) (lf 1121530463204868280) (lf 14362820694)) (node (lf 127005875364007) (lf 133605361344659) (lf 3293509) (lf 138554706460786))) (node (node (lf 13355901063) (lf 12685058197) (lf 139103053766813) (lf 9663963152)) (node (lf 12013723795) (lf 1679561) (lf 1135037413527748780) (lf 1523747)) (node (lf 51131384569877) (lf 14832738507) (lf 2040033) (lf 15033983072)) (node (lf 15637881001) (lf 16443482325) (lf 3539287) (lf 15637881001))) (node (node (lf 11476787339) (lf 8120639513) (lf 8929260084949279064226) (lf 12483493912)) (node (lf 87421443301523) (lf 118211393167559) (lf 134156727763122) (lf 1491118)) (node (lf 15100797073) (lf 113813011087502) (lf 3244303) (lf 123159664394326)) (node (lf 1417261) (lf 53332287348821) (lf 3162467) (lf 1417261))) (node (node (lf 87420906365067) (lf 102816351084699) (lf 127008761233574) (lf 10469531676)) (node (lf 7895918115861830975622) (lf 13490512009) (lf 134706483601589) (lf 1491011)) (node (lf 1417385) (lf 1008921229187940496) (lf 3309863) (lf 133055940280416)) (node (lf 96768768655502) (lf 136903762043081) (lf 3408241) (lf 96768768655502)))) (node (node (node (lf 4764803079) (lf 8929061900174174208146) (lf 68725718605853) (lf 3187075)) (node (lf 10035389090457605750796) (lf 1597507) (lf 129758144315562) (lf 15033679968)) (node (lf 102814874558603) (lf 129206509461643) (lf 1711436585662906428) (lf 1876154)) (node (lf 8486285992611741450374) (lf 8929206034056095482002) (lf 3359055) (lf 8486285992611741450374))) (node (node (lf 900812294652502150) (lf 101717107859607) (lf 193520556802136) (lf 12483428368)) (node (lf 14161436819) (lf 1876173) (lf 202317119488048) (lf 1597603)) (node (lf 121508719730837) (lf 15906611405) (lf 3195139) (lf 15704342595)) (node (lf 102816082665643) (lf 48934106587207) (lf 3473755) (lf 102816082665643))) (node (node (lf 13624500363) (lf 136901614297269) (lf 1908965) (lf 123155503644696)) (node (lf 100615985504407) (lf 127008023109831) (lf 68727597867123) (lf 13825851470)) (node (lf 1335331) (lf 5436465225) (lf 3211543) (lf 133055269191766)) (node (lf 11879686315) (lf 53332287348761) (lf 3424615) (lf 11879686315))) (node (node (lf 96216999387271) (lf 103366643761306) (lf 7047274537) (lf 123155772080156)) (node (lf 10330573028832560988180) (lf 15638143177) (lf 2039929) (lf 14631223386)) (node (lf 1876141) (lf 63228026216531) (lf 3326259) (lf 15436914790)) (node (lf 401425) (lf 1794139) (lf 3506545) (lf 401425))))) (node (node (node (node (lf 1138823) (lf 1378130076700524562) (lf 121510733439131) (lf 3473779)) (node (lf 96217938911371) (lf 8389107741) (lf 1117020815994978472) (lf 138548935098396)) (node (lf 7969822186296669536392) (lf 58829979623499) (lf 13872496542763149099064) (lf 15704965226)) (node (lf 100617059377319) (lf 120410953392339) (lf 3440961) (lf 16913309820))) (node (node (lf 10134560903) (lf 7852171285) (lf 123709890977997) (lf 3441021)) (node (lf 1204243) (lf 1630403) (lf 7315742765) (lf 16241639538)) (node (lf 120407194820747) (lf 1679437) (lf 16980549821) (lf 16912957564)) (node (lf 11879653543) (lf 14564368595) (lf 3539279) (lf 11879653543))) (node (node (lf 2885804043) (lf 101167352037526) (lf 1843417) (lf 128652524994576)) (node (lf 954862087250813074) (lf 56630151028807) (lf 1666395090623021106) (lf 15435874339)) (node (lf 87421577519247) (lf 1504246261309030414) (lf 3318163) (lf 16912449603)) (node (lf 129205167055019) (lf 119311441748167) (lf 3375457) (lf 129205167055019))) (node (node (lf 95117487743115) (lf 833265998702641304) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 100615985488019) (lf 8486430125394151096454) (lf 68727597867061) (lf 1876142)) (node (lf 1400995) (lf 6510223433) (lf 3326235) (lf 126458467762266)) (node (lf 15906250925) (lf 66526426767385) (lf 3441003) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 120960977617050) (lf 3375481)) (node (lf 113810124955783) (lf 139100906021037) (lf 1630361895557480490) (lf 1491102)) (node (lf 1270030489893355530) (lf 120410416455883) (lf 136905641107641) (lf 1523779)) (node (lf 127005875314855) (lf 133605361377491) (lf 3547567) (lf 138553901154406))) (node (node (lf 11208351879) (lf 12685090997) (lf 121510733455517) (lf 3383707)) (node (lf 5570256915) (lf 696397) (lf 139104127639757) (lf 1425571)) (node (lf 8043492070650799079562) (lf 6241787981) (lf 1139544861982818492) (lf 14630469699)) (node (lf 12416589993) (lf 14832836821) (lf 3424599) (lf 12416589993))) (node (node (lf 10403029131) (lf 8120639541) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 47830433718291) (lf 56630151012359) (lf 133605898215603) (lf 16241680498)) (node (lf 15100797085) (lf 114363102478534) (lf 3514795) (lf 133054732320846)) (node (lf 8633913991695816810658) (lf 118761685827734) (lf 3490145) (lf 8633913991695816810658))) (node (node (lf 1171471) (lf 103916399648939) (lf 127558852821190) (lf 11678220316)) (node (lf 118208171532423) (lf 14027399367) (lf 136905641320629) (lf 16644423800)) (node (lf 1384611) (lf 123709085573321) (lf 3195173) (lf 15369764960)) (node (lf 792729753094504590) (lf 123709622509769) (lf 3178861) (lf 792729753094504590)))) (node (node (node (lf 1597587) (lf 133603213598867) (lf 53332555817045) (lf 3473785)) (node (lf 7600770206283894702214) (lf 499761) (lf 129758144512202) (lf 13825720398)) (node (lf 120407194837147) (lf 120410282221707) (lf 2072701) (lf 14631256154)) (node (lf 127005338427527) (lf 8043744303020015894674) (lf 3342661) (lf 127005338427527))) (node (node (lf 13356032135) (lf 16443220149) (lf 123709890928797) (lf 10939924496)) (node (lf 14161207443) (lf 1745097) (lf 202317388120144) (lf 1523875)) (node (lf 10478164998020038606868) (lf 15906480331) (lf 16913465568) (lf 1876163)) (node (lf 15637749897) (lf 14832803989) (lf 3359067) (lf 15637749897))) (node (node (lf 13624270987) (lf 66524279021593) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 100615582834835) (lf 127007486189767) (lf 1099011914909499570) (lf 1523886)) (node (lf 10537345169) (lf 1712209) (lf 3457297) (lf 15369683030)) (node (lf 7315267629) (lf 66526426882133) (lf 3309923) (lf 7315267629))) (node (node (lf 96216999387275) (lf 846779546229620890) (lf 1908841) (lf 13087506460)) (node (lf 7896026202252887867526) (lf 14564335817) (lf 9150688575524852891828) (lf 1597622)) (node (lf 1482921) (lf 1728595) (lf 3309867) (lf 136354475212896)) (node (lf 96218677297294) (lf 119311441666201) (lf 3441009) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 68725987057749) (lf 3219847)) (node (lf 10035389090457605750792) (lf 581699) (lf 1062978719843958954) (lf 1294437)) (node (lf 120409073885339) (lf 129207314768011) (lf 1711436585126035516) (lf 15436562534)) (node (lf 1384489) (lf 1744981) (lf 3408207) (lf 1384489))) (node (node (lf 900812294652559497) (lf 100617327796375) (lf 193520556802128) (lf 9664225296)) (node (lf 7748434236364146507923) (lf 1876181) (lf 1990771) (lf 13825761358)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 3227907) (lf 15705071722)) (node (lf 129204361732267) (lf 1540279456911474758) (lf 3490139) (lf 129204361732267))) (node (node (lf 7453250302387237781643) (lf 101717107875993) (lf 1941733) (lf 15369175064)) (node (lf 118208171548823) (lf 118211393151111) (lf 66528306159701) (lf 14362722390)) (node (lf 319523) (lf 6510223439) (lf 3277079) (lf 136353804124246)) (node (lf 12684992683) (lf 66526426882121) (lf 3457383) (lf 12684992683))) (node (node (lf 113809185431687) (lf 102816283967642) (lf 8121032777) (lf 15369207836)) (node (lf 10330573028832560988168) (lf 15638012041) (lf 1693419988130267224) (lf 15033876576)) (node (lf 1876149) (lf 50033618214931) (lf 3211577) (lf 15704342629)) (node (lf 97318524526737) (lf 1558296054712647754) (lf 3539313) (lf 97318524526737))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 120410684874907) (lf 3506547)) (node (lf 113810124955787) (lf 103916399665309) (lf 1925227) (lf 1294371)) (node (lf 1269787) (lf 58829979639883) (lf 16712114409) (lf 16241836146)) (node (lf 96218610196615) (lf 133605092925651) (lf 3473729) (lf 128658296356966))) (node (node (lf 11208302727) (lf 12416622771) (lf 139103322218715) (lf 3473789)) (node (lf 5570207763) (lf 1663171) (lf 8389501005) (lf 16644292728)) (node (lf 120409073901723) (lf 5436448843) (lf 16980484285) (lf 13826023502)) (node (lf 12416524455) (lf 14832804051) (lf 3342675) (lf 12416524455))) (node (node (lf 5033287691) (lf 100617260679318) (lf 1843409) (lf 133050571571216)) (node (lf 954862087519248530) (lf 56630687899719) (lf 134706483716307) (lf 15436374118)) (node (lf 87421510402190) (lf 1504245711217672206) (lf 3326211) (lf 16913031292)) (node (lf 129204361715851) (lf 119311441748119) (lf 3408225) (lf 129204361715851))) (node (node (lf 95118293049483) (lf 1116994424628740248) (lf 1612345848116068390) (lf 10604478492)) (node (lf 118208171532435) (lf 8486466154191170060422) (lf 66528305913909) (lf 15436464230)) (node (lf 1466531) (lf 6510223377) (lf 3490077) (lf 128657491050586)) (node (lf 15906349229) (lf 123709622509781) (lf 3457387) (lf 15906349229)))) (node (node (node (lf 1335435) (lf 102816619585683) (lf 120960977551514) (lf 3408249)) (node (lf 113811198697607) (lf 139100906021021) (lf 130307900334283) (lf 1523870)) (node (lf 87421711769747) (lf 129206509478091) (lf 16712016057) (lf 1597626)) (node (lf 127004935774343) (lf 120410953375891) (lf 3178821) (lf 136355146301546))) (node (node (lf 13355835527) (lf 12416622741) (lf 139103053766861) (lf 83572547584016)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 139104127639725) (lf 1490979)) (node (lf 8043618171440365453450) (lf 7315496973) (lf 2072825) (lf 14631329882)) (node (lf 15637815465) (lf 16443449557) (lf 3473751) (lf 15637815465))) (node (node (lf 11476770955) (lf 3825541145) (lf 133606435250403) (lf 11678187544)) (node (lf 47830433718279) (lf 56630687883271) (lf 134156727894226) (lf 16644333688)) (node (lf 10671562897) (lf 114363102478478) (lf 3547567) (lf 136353267253326)) (node (lf 8633859947400709554314) (lf 118211594469526) (lf 3514795) (lf 8633859947400709554314))) (node (node (lf 43431850270727) (lf 103916399648923) (lf 127558852821158) (lf 12215091228)) (node (lf 118209782210711) (lf 14564270279) (lf 139104664576213) (lf 16912859260)) (node (lf 1417379) (lf 114912858284177) (lf 3309861) (lf 126458870415456)) (node (lf 96768768688294) (lf 136904298930391) (lf 3285391) (lf 96768768688294)))) (node (node (node (lf 873787397950750854) (lf 6863008549520194945170) (lf 68725987057755) (lf 3506553)) (node (lf 7600842263877932630150) (lf 466993) (lf 129758144512170) (lf 14362591318)) (node (lf 102814874558611) (lf 129207314800843) (lf 1711436585663037532) (lf 15033909344)) (node (lf 127005875298439) (lf 8929188018558074372242) (lf 3260743) (lf 127005875298439))) (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 1843297) (lf 11678122000)) (node (lf 12013756563) (lf 1876169) (lf 202317388120112) (lf 1597475)) (node (lf 10478164998020038606860) (lf 13758980237) (lf 3162371) (lf 15435874371)) (node (lf 1400875) (lf 16443416725) (lf 3391835) (lf 1400875))) (node (node (lf 11476885643) (lf 11511308765289616048152) (lf 893029) (lf 13087473688)) (node (lf 118207768879251) (lf 113812943986823) (lf 133605831098546) (lf 1425475)) (node (lf 15100747921) (lf 5436465229) (lf 3522833) (lf 126458199326806)) (node (lf 7315365933) (lf 53332287348809) (lf 3359079) (lf 7315365933))) (node (node (lf 113809185431691) (lf 103366643826858) (lf 8121032807) (lf 117658213859356)) (node (lf 1253401) (lf 15638077641) (lf 9298262528114529304756) (lf 13825917006)) (node (lf 1876137) (lf 50033618231379) (lf 3162419) (lf 138553498501216)) (node (lf 1450033) (lf 136903762043033) (lf 3457393) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 7852171315) (lf 68725987057693) (lf 3375485)) (node (lf 14026940553) (lf 614467) (lf 129207784521898) (lf 1876126)) (node (lf 102815008776339) (lf 8043708269824413548682) (lf 14020088509751603462204) (lf 15704997994)) (node (lf 7046832169) (lf 7852433491) (lf 3440975) (lf 7046832169))) (node (node (lf 1138699) (lf 828762948696850582) (lf 193520556769360) (lf 13087408144)) (node (lf 15944596496403) (lf 1026937276964864194) (lf 1666395641519816786) (lf 14362632278)) (node (lf 10671579287) (lf 1695823) (lf 3260675) (lf 16241942642)) (node (lf 102815948431499) (lf 1540279456911474710) (lf 3539291) (lf 102815948431499))) (node (node (lf 1155085) (lf 136901614297257) (lf 2007269) (lf 126454038577176)) (node (lf 100615582834823) (lf 127007486173319) (lf 68727329415253) (lf 14631157850)) (node (lf 352291) (lf 53331750412305) (lf 3522841) (lf 138552827412566)) (node (lf 11611234445) (lf 66526426882073) (lf 3506535) (lf 11611234445))) (node (node (lf 96217938927759) (lf 1548349) (lf 8121032745) (lf 126454307012636)) (node (lf 12416393367) (lf 8560262142083443769480) (lf 1693419988130267192) (lf 1491045)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 3350935) (lf 15705350250)) (node (lf 97318524493969) (lf 1558296054712647706) (lf 3359091) (lf 97318524493969))))) (node (node (node (node (lf 1335431) (lf 100617462112403) (lf 120960977617098) (lf 3539315)) (node (lf 113811198697611) (lf 139100906021045) (lf 1630362445917470794) (lf 1335454)) (node (lf 50029725442067) (lf 50033081278475) (lf 16712114393) (lf 16644489336)) (node (lf 127005338443943) (lf 133605361361107) (lf 3506497) (lf 133056342933606))) (node (node (lf 13355786375) (lf 12685058227) (lf 123709890977949) (lf 3506557)) (node (lf 3422740499) (lf 1728707) (lf 8389500973) (lf 16912728188)) (node (lf 120409073868947) (lf 6241755211) (lf 16980353213) (lf 14362001475)) (node (lf 11342766217) (lf 16443416787) (lf 3359063) (lf 11342766217))) (node (node (lf 5033385995) (lf 1515577) (lf 1859683) (lf 136349106503696)) (node (lf 954862087519273109) (lf 56630687948871) (lf 134706483716275) (lf 15704342563)) (node (lf 10671595673) (lf 114912858300615) (lf 3449251) (lf 117661569302606)) (node (lf 129205167022219) (lf 118761685926086) (lf 3440993) (lf 129205167022219))) (node (node (lf 112711552868493) (lf 1116994424628641944) (lf 1612345298024710182) (lf 10469269532)) (node (lf 118209782145171) (lf 1646665) (lf 68727329169461) (lf 15704899690)) (node (lf 1859747) (lf 123709085573325) (lf 3522845) (lf 133055537627226)) (node (lf 97318524510375) (lf 136903762043093) (lf 3506539) (lf 97318524510375)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 120410617757850) (lf 3424633)) (node (lf 113811198828687) (lf 1135011022027194524) (lf 130307900334251) (lf 1294403)) (node (lf 87421711769739) (lf 113813212455051) (lf 16711884985) (lf 13825949774)) (node (lf 100617059360903) (lf 133605092909203) (lf 3227973) (lf 136355683172466))) (node (node (lf 11208417415) (lf 16443187381) (lf 121510733389981) (lf 10604380176)) (node (lf 10403111059) (lf 1679555) (lf 130307900154029) (lf 1491107)) (node (lf 1286173) (lf 14027432139) (lf 2072801) (lf 15033172035)) (node (lf 12416524425) (lf 14564368533) (lf 3490135) (lf 12416524425))) (node (node (lf 10403045515) (lf 8120639529) (lf 8634112179769926238370) (lf 12215058456)) (node (lf 1252013892092182534) (lf 98531217785703672605851654) (lf 134156727894194) (lf 16912769148)) (node (lf 15100797081) (lf 114363102445710) (lf 3383707) (lf 119861129461846)) (node (lf 8633913990596238000266) (lf 1777753) (lf 3539297) (lf 8633913990596238000266))) (node (node (lf 1215980696489771014) (lf 103916399583387) (lf 127558852591782) (lf 12483526684)) (node (lf 118209782145159) (lf 15638012103) (lf 139104664576181) (lf 1523894)) (node (lf 1482915) (lf 123709085573265) (lf 3211559) (lf 128657893703776)) (node (lf 96768768688270) (lf 123709622509721) (lf 3375473) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 8929043885775664726162) (lf 53332555816989) (lf 3539321)) (node (lf 1187857) (lf 175925887434800) (lf 1062978719843958954) (lf 14631026778)) (node (lf 120407060603027) (lf 120410416439435) (lf 1711436585663037500) (lf 1523813)) (node (lf 6715398561535624495238) (lf 8929206032956583854226) (lf 3342667) (lf 6715398561535624495238))) (node (node (lf 92919001325703) (lf 101717107957911) (lf 1585320401323098192) (lf 12214992912)) (node (lf 14161240211) (lf 1745101) (lf 202317387923504) (lf 1335363)) (node (lf 14832607389) (lf 15906513101) (lf 3187075) (lf 15436636262)) (node (lf 1342096881098178570) (lf 1761367) (lf 3440987) (lf 1342096881098178570))) (node (node (lf 13624369291) (lf 101717107974297) (lf 1876195) (lf 117657945423896)) (node (lf 87421443301511) (lf 127008023060679) (lf 2007157) (lf 1597614)) (node (lf 123155772539024) (lf 53331750412361) (lf 3178773) (lf 128657222615126)) (node (lf 7315234829) (lf 66526963769431) (lf 3408231) (lf 7315234829))) (node (node (lf 87420906365063) (lf 103366643826842) (lf 7047274569) (lf 119857237147676)) (node (lf 48929945346069) (lf 14027399305) (lf 9298276040562678857908) (lf 14362787926)) (node (lf 1482925) (lf 63228026200147) (lf 3277107) (lf 15435874405)) (node (lf 3288670225) (lf 9150593986187708924056) (lf 3482023) (lf 3288670225)))) (node (node (node (lf 4765048839) (lf 3825639445) (lf 105181121517887267174711324) (lf 3391869)) (node (lf 14027202705) (lf 680003) (lf 1941613) (lf 15436333158)) (node (lf 120407194820755) (lf 8634004080183119200394) (lf 16980549869) (lf 16241868914)) (node (lf 7046897705) (lf 5704933397) (lf 3457359) (lf 7046897705))) (node (node (lf 5033271307) (lf 101167352135846) (lf 15101305049) (lf 113259361976336)) (node (lf 29139004497941) (lf 1630279) (lf 1666395641519816754) (lf 14631067738)) (node (lf 10671579279) (lf 1504246261309063238) (lf 3285391) (lf 16643981379)) (node (lf 129205167038635) (lf 1540279456911376406) (lf 3244381) (lf 129205167038635))) (node (node (lf 15944059559947) (lf 136901614297241) (lf 1892455) (lf 128653061865496)) (node (lf 118207768879239) (lf 127008023044231) (lf 68727329415221) (lf 15033811040)) (node (lf 417827) (lf 5436465169) (lf 3244315) (lf 123159932829786)) (node (lf 15906218155) (lf 66526963769429) (lf 3359083) (lf 15906218155))) (node (node (lf 113810124972175) (lf 4094074909) (lf 136904835915945) (lf 128653330300956)) (node (lf 14563877001) (lf 1663051) (lf 1693419988130136120) (lf 1876150)) (node (lf 1368103) (lf 63228026183699) (lf 3375425) (lf 16242221170)) (node (lf 97318323159184) (lf 1558296054712582170) (lf 3391859) (lf 97318323159184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d23c9c38b078d 0x74c254479583f2 0xcfa3cbc4b30972 0x11543cb479986b6) (w 0xbcc15e47978966 0xd441a7830d0f37 0x1e7e1a9834c8f3b 0x1e861a882eb0699)) (q (w 0xf2c1c780df0029 0xc3415e82d1078e 0x1e5425c47a38632 0x175423087008f4b) (w 0x1e5425c85ef0a9e 0x1ea631585d48f4f 0x1eae38384750e01 0xd341a983690f4e))) (q (q (w 0x35400a8051038a 0xb6415f852d01c2 0xf24223849905b6 0xaf41868493098a) (w 0x147c22e84ed05a2 0xda40ab47a7879e 0x134061834d0276 0x1eb6005805100aa)) (q (w 0x1ebe3b684750ee5 0x1a9423a83e10cb9 0x1eae3d580ed0f5e 0x1a941f084610cb9) (w 0x1ec4230876c8f63 0x12e42f7854f0baa 0x14404847b18f2a 0xd341a987b08123)))) (q (q (q (w 0x246296852f0122 0x1eb607287ad0029 0x7243d8c0af04ed 0xcec0288067002a) (w 0x1eac0488369069a 0x1eb424984470a5a 0x19e297830d0932 0x176c27e85490c25)) (q (w 0x15362a685888123 0x1bec35283e10c91 0x71400a80e70b13 0xf243d387ad00ce) (w 0x126424984c5098e 0xb4416d82bd061a 0x14b422e82bf05b2 0x148c290851f0a5e))) (q (q (w 0x19e1e784ef09da 0x17ca3d3c6110c1d 0x12e43d5c60f0c22 0x3bc07585888f67) (w 0x124c18c87a3002a 0xf1c1e5838f098a 0x14b422e83cf00ce 0x19e276851f0a5e)) (q (w 0x13141e382f307ed 0x14bc29684930696 0x11aa2c4c4ed0a3e 0x14b423987af089a) (w 0xe3c00a47b58a5e 0xd3c1e383cb0052 0x1c5217cc2f505f2 0x12623dbc6df0386))))) (q (q (q (q (w 0xaf400a830d00a2 0xfcc3ce80d501be 0xaf206fc3c7079a 0xc343d187b987e6) (w 0x117406f84c50926 0x1b4206fc4ed0a3e 0xf14046802b048a 0x171a3d1c45d0f3a)) (q (w 0x1ef630787bb8c22 0x7e425c47bf887a 0x17cc34f862f08ea 0x11d412885028f83) (w 0x13ea281c69f0c92 0x183c28147c388ea 0xdb438387c10a8e 0x3bc07582fd06a6))) (q (q (w 0x543d183cb0046 0x14b426b838f0992 0xaf417c846b00ce 0xc6422e84ed061a) (w 0x52011c0df0b12 0x1e7405882f98052 0x8c1e383cd09aa 0x162418c84ed08ba)) (q (w 0x204344402381be 0x1f0c30785470f82 0x394073868a8a07 0xf343ce8029002a) (w 0xc6401184c5078e 0x13b422e80df0b12 0x151c30784fe8047 0x1f043d387c281bf)))) (q (q (q (w 0x1e763d4860a8b13 0x1e8e23a87c308c2 0xafc29687010e0e 0x17042b647c185b2) (w 0x1f1615681690b22 0x124c22384d70f81 0xb4415e830d0a3e 0x15242ed47c188ba)) (q (w 0x9023e3c4670bb7 0x6ec0cc47c9834a 0x91412081a502fa 0x1a943d186e48f97) (w 0x1eb40738015038a 0x135c3e087cb01c2 0xafc291852f0a5a 0x111c24c82db05b2))) (q (q (w 0xc34290851f0926 0x131c22e82d1057a 0xb4415e830d0926 0x147c22e80670046) (w 0x1252011c4ef09da 0x52033c16302ce 0xac0cb87ad8422 0xbd40be834f0376)) (q (w 0xb4c238846b0352 0x2dc13b87108f83 0x13b429183930992 0x19c0118493062a) (w 0x83c38847cd8a3e 0x8c3e684d50dee 0x1a523e6c51f00ce 0x91c32b824101b2)))))) (q (q (q (q (q (w 0x11d43e184fd07c2 0xd4402882f88f9f 0x9d438842f98922 0xafc0bf824505f2) (w 0x153c2ea846108c6 0x111c03387cf0c16 0x38c34a42f988ea 0x91c04884628f9f)) (q (w 0x1f3c122824102fe 0x1d5423a86f705f2 0x1f34223844d098e 0x135c011875b0ea2) (w 0x19c291852f0a5a 0xaa424940238a3e 0x147c0118091854a 0xbe607686a08047))) (q (q (w 0x540cc80830a05 0xf2c0158353079e 0x119415f83510696 0x914120817f034a) (w 0x175417c847508be 0x9023e6c73b0d92 0x182c17c84fd048e 0xbe623a87cd0a9e)) (q (w 0xd2c0c582f50905 0x1e1416c847108d6 0x1e3426b845d05f2 0x6a424142f98a5a) (w 0x11ac1a582f50f9b 0x1f3e29682d908e2 0x13541c782f90e05 0x140a17cc0230eae)))) (q (q (q (w 0xbcc1fb80db06a6 0xf341a8834b079e 0x3843814503878e 0xf841e4865f0fa3) (w 0x10e23e9c7c3079e 0xd8c15683df0826 0x14dc2c685eb0f2e 0x17cc230844b0ba2)) (q (w 0x153c2a385d50b8e 0xc8c3e9860b0c1e 0x140c15f82d1057a 0x12ec26b82f90992) (w 0x1ce436384ed0a26 0x14bc3b7877b0e76 0x1e14296878d08ea 0x8c22e87570f9e))) (q (q (w 0x1d941c5840685f3 0x8c3ab852105f2 0xa4029801485f3 0x140e197879a87bf) (w 0x2c41ef8797869e 0x1c0a3cdc3c7079a 0xaf418780150422 0x13543cd82d105b6)) (q (w 0x1cec36484ed08ba 0x1e6e17c80230eae 0x1f3e15e830f0029 0x1e12168c2d105b6) (w 0x11c41e783650b12 0x22c01583cb0c86 0x541a7802900f6 0x1cec364830f065e))))) (q (q (q (q (w 0x1f4e31585ee8b13 0x15c3eac2770e39 0x132416885890642 0xbe43cd838b071e) (w 0x13b429184d708ba 0x14b43c6873b0d92 0x8c3ab852f0ede 0x102c158832085a3)) (q (w 0xf7c06a80af07ee 0xf1c281834f00a6 0x1f441fb42f9879a 0xf3417c834b05e6) (w 0x113c26282d9078e 0x1b2439d875705a2 0x14bc296845d0046 0x1b9a011c4ed0a42))) (q (q (w 0x11cc381846f0322 0x183c3e184fb0f0a 0xb4621e85c70a8e 0xb4217cc36d0579) (w 0xf7e26b834b06a6 0x15b40be81d102d1 0x164412185430316 0x92c23d82ad0e06)) (q (w 0x3243c2819f048e 0x1f0c27f84fb06ea 0x169c30783bb077e 0x170c2e3854f0a8e) (w 0xbac15e8323087a 0x1b1c26b845d06a6 0x1dec39d87390d92 0xaf20cfc2bf07ae)))) (q (q (q (w 0x1e1402e82d30676 0x183c2a987c30132 0x171c2e485470a92 0x135c22e81f9087a) (w 0x204373405d8e76 0xf5c02e833b8c86 0x844120405d80d6 0xcee1b2833a8a07)) (q (w 0xf7c0cf834d00ba 0x148428f84070eca 0x1e341eb84ef09da 0x8c297876f0a5a) (w 0x19fc0a9865e80bb 0xd9420b82510c86 0x182c21e843909fe 0x1c0a0a9c4d70b86))) (q (q (w 0x9120cfc2470a06 0x140e10884d508d2 0xaf418780150e06 0x1e8c3c282d305ba) (w 0x163429b85d10896 0x11741b18361055a 0x1b2436384bb09ae 0xafc3bd873b0e72)) (q (w 0xb4c16e87ce861f 0x1f0c27f8785033e 0x10f42e385470c1e 0xefc1ba80c9061e) (w 0x54c2a785a70776 0x1b2427684d708ba 0x14b43c683d70e76 0x174011852f0ede))))))) (q (q (q (q (q (q (w 0x2d426a4153857e 0xb4c16a844f002a 0x102c18b830b057a 0x67c0a98764833f) (w 0x1b24276852108ba 0xb420a9c05d0e76 0x67e03d864306ca 0x1e1423781950e05)) (q (w 0x171c2a3860f0f86 0xcbc15e82f5087a 0x11740cf834f06a6 0x1c720cfc73b09ae) (w 0xc2e02b805904f2 0xc84205811f0d41 0xb42187c73b065e 0x54187834f0676))) (q (q (w 0x1740a9819f0616 0x13b4291852109ae 0x1e341eb873b0d92 0x8c297876f0a5a) (w 0x148c05b87d480bb 0xf7a0a9c05d0992 0x152c30a419f833e 0xeec3c285af0f86)) (q (w 0x135c0cf82bf05ba 0x170c21e419f87ae 0x169c1a982d18a9e 0x13c1dd830b869a) (w 0xc5c1ef840d057e 0x54c1c9819f002a 0x1dbc1eb805d06e6 0x14b4364873b0f1a)))) (q (q (q (w 0xedc27685210a5e 0x1e84172405d8046 0x124c028844d06a2 0x54e00183190932) (w 0x1c1c1eb87a30e01 0x111c26382450df6 0xc415e830d0926 0xafc16e82d50066)) (q (w 0x14bc29684d708ba 0xedc0a9801509da 0xd20cfc51f00ce 0xbe217bc34905ee) (w 0x1ec1a8834f061a 0xbe60e181f280f7 0x1bac383830f831e 0x22c352433b8e42))) (q (q (w 0xedc0a980150676 0x147c011852d00ce 0x1ecc3e1433b80ba 0xd2623a81f906ca) (w 0xd8606e818f0485 0xc5420384c50925 0xc3a1efc5210a3e 0x1c04372871b011a)) (q (w 0x5426b83d70692 0x147c03383b702a6 0xd3c0458698861f 0x151c2f984b906a6) (w 0x1b7a290c1f90c1e 0x1bec06e8243031e 0x13f41ee82470cb2 0x1ed43b685210f86))))) (q (q (q (q (w 0x5429784d7061e 0x147c03383b702a6 0x83c13a430f833e 0x18e431b81c30a43) (w 0x148c19d830f0c6a 0x54c00a819f00f6 0x147c0338023076e 0x1ee22e84ed00ba)) (q (w 0x13540d487c10905 0x11342358471092a 0x11740cf839300f6 0x19c27784ed0a5a) (w 0xedc02e815307be 0x33a03dc51f0046 0xb3c2ca853f0ab6 0xeec1de829b003a))) (q (q (w 0x153c2d387b707ae 0x3d439084fd0c16 0x65c120824704d2 0x2dc0be82770376) (w 0x11cc0d483730166 0x1f04235847109aa 0xc3415e82e705a6 0x117422f844d0926)) (q (w 0x14bc296833d09ae 0x19c27784ed0a46 0x1428f83b702a6 0x47413b41538146) (w 0x70c346419f8426 0x38c3e542cf8d12 0xb3c0cf86ef0422 0x13bc291845d02a6)))) (q (q (q (w 0x19e002851f00ce 0x18e403f836d069d 0xf5c3d18349057e 0x14b438a871b0e42) (w 0x125422384d70a5e 0x54e29182750a3e 0x1a32167c17f0489 0xc3413a82bd02a6)) (q (w 0x125424c844d098e 0x148c22e807b00ce 0x17428f802309da 0x8e28f805d0122) (w 0x102a02ec3650879 0x23c3464067823e 0x1e5c1a8407b8da6 0x11bc0d8823e8123))) (q (q (w 0x11d43d241538316 0x105c0a38674861f 0xf5c1f0874f0cae 0x11ba19dc43d0876) (w 0x84c00a43498326 0x18642ba436d82ca 0x147e076814487bf 0xf2a29fc22f09ed)) (q (w 0x17522a1c2eb05e6 0x11b22a5c4b30fa6 0x18842e245538322 0x522bac43b0c3e) (w 0x1bd22c4c7290d7a 0x522cac6d1011e 0x1bcc357878d8106 0x1e3437647978da2)))))) (q (q (q (q (q (w 0x18723c6c6cf0e8a 0x17342e5479b8a9e 0x167e2fb859e8f4b 0x16022d0c5cd0b41) (w 0x16ca3d9c61f0c42 0x1f062e187b58c56 0x1afe39686bf0029 0x523e5c7b50c39)) (q (w 0x523a2c6cf0e8a 0x52360c6c10e62 0x1ee2359c70d0d66 0xd9c15e43e987d2) (w 0xa9415384068e63 0x1f3e30885aa8f73 0x182c3e8c62b0b4d 0x1f5e27f83bf0fab))) (q (q (w 0x1abe37986af0029 0x9123ecc7cf0b39 0x10b415e47db8322 0x1bdc1eb8706885b) (w 0x1f442e147dd8df6 0x1f86310861e8fbf 0x5a42bd861b0ad5 0x1f8e12f82408af7)) (q (w 0x5f23f2c08f03dd 0xab235ec7530d7a 0x1b3c0be47e78b1a 0x21c0f946cf8f06) (w 0x13c0f947e98382 0x9d405a8235002a 0xd0a3f5c1b904f2 0x117426747ed8b32)))) (q (q (q (w 0x9d23f8c4570fdf 0x5123f9c27700aa 0x20c36c47f5824a 0x59412247f7810a) (w 0x47435f47f982c2 0x5123fdc1250242 0x1ffe09087fd8106 0x200615182a70799)) (q (w 0x12623f6c54f0fd9 0x1fb42e148038386 0x512402c43b0fdb 0x182c27f4807811e) (w 0x202e22684949013 0x170c406c62b0b31 0x16d631085b4901f 0x204e1fe88118b52))) (q (q (w 0x16b240ac2d9069d 0xefc23288178bb6 0xecc09c80c49033 0xa8c17241398462) (w 0xece18b84068463 0x7ca40dc19108dd 0xb9402c881d8322 0x207e043834f069a)) (q (w 0x20863c383790ec5 0x52411c1c103e5 0x1fa6348868d0fd2 0x209633582830dd9) (w 0x209e15182a908e1 0x952414c47508c9 0x1b5c00a42558af6 0x1fe400a457b8d56))))) (q (q (q (q (w 0x52415c8010ff3 0x1a8235dc7250d76 0x1dba416c6a30892 0x1174266482f8892) (w 0x7040f7483188ae 0x66241ac0871067 0x834120483782c2 0xdc241dc0d31073)) (q (w 0xd3c1a882f3065e 0x20f62a485f485e7 0xf5c375483f8972 0x10643af48418db6) (w 0x126233cc6790eea 0x12c23bac1db03ca 0x177a421c45b066e 0xb741a748458c56))) (q (q (w 0x99c0b98264908f 0x99e308860084cb 0x9da300c62b0bf9 0x211430e4849841a) (w 0x18042f7484b890e 0x17f63cd85fc909b 0x188a3cdc60b0a01 0x151e30785190a8e)) (q (w 0x213e112822b04ed 0x1af2306c7e10c19 0x76c0e648518356 0x14d2429c27704f6) (w 0x42b488558c32 0x1364352485782d2 0x216e31085fe90b3 0x217625f86010c15)))) (q (q (q (w 0x17fe2ff86210bad 0x1a9a42fc4c308ce 0x14d4000485990b2 0xbac11845358a6e) (w 0x3a407180148a6f 0x153c2ef848890c3 0x218e3f085f08bbf 0x14de1a885370699)) (q (w 0x146a432c1d9039d 0x136428c4867893e 0x21ae064814490d3 0x11460b3845708a1) (w 0x21b602880530939 0x1662437c4750a01 0x15242c247d38fa6 0x21c60e181ee8a93))) (q (q (w 0x12e22a4c5490be9 0x10a4216487386ca 0x10b62fb85e48853 0x21d60ed81e103dd) (w 0x178243bc1a303dd 0x1fc0ab45e18c42 0x21ee092827a90f3 0x21f615282a7081d)) (q (w 0x15ea43fc4d709fd 0x214a440c08b011e 0x146a429c27b02c6 0x1f442f748838942) (w 0x221e222834e910b 0x2ec11683af018d 0x31e1c5840e8177 0x1762116c4a1096d)))))))) (q (q (q (q (q (q (q (w 0x110c1e443af8c22 0x1f263e488368bb3 0x1032444c4450699 0x13c1a6488b8846) (w 0x223e21182bc911b 0x224601780330799 0xd321d5c3ab0579 0xcc42054893811e)) (q (w 0xf941f582bc912b 0x225e16d83cc87d7 0xf2a404c4d91011 0x5c413448998886) (w 0x223e210888e9137 0x136444ec3dd09fd 0x22860e281f2913f 0x11b2425c84b0a35))) (q (q (w 0xdac39848a3832e 0x1cc6047835086d7 0x912452c1a5106d 0x192c00a48a78f92) (w 0x17cc25c464b8caa 0x153c30e851a8cab 0x442a858c8a9f 0x5ac00a4855855a)) (q (w 0x22a6107824482d7 0xa3a455c20f04f5 0x113a456c5290466 0xbb4170444f88ae) (w 0x17e62e685f8915f 0x8ac0df81a502f9 0x9dc13d8241048a 0xe2c1e448b1841e)))) (q (q (q (w 0x22d61d884cc9167 0x5245bc3870816 0x103a45cc0e701de 0x83c26a4895912a) (w 0x22f623484509177 0x215245fc2070481 0x11ba180c301060e 0xc7a460c2f505d6)) (q (w 0x230e205840700ae 0x132611484c909e5 0x16ca279c12504ed 0x16ce1fd854f8a9e) (w 0x133423984d709f5 0x124413d48c588d6 0x121a463c125081e 0xbc401c48c98942))) (q (q (w 0x10f2465c1af004e 0x233e1df88cd8fbe 0x21561bd837510a9 0xfec2f285f70b71) (w 0x234618285e58916 0x234e114823304e9 0x11d41f087bf0a01 0xaf41c1831c8f7f)) (q (w 0xb641e648d5854a 0x236620a83fe91af 0x7ca011c02309a1 0x14bc147487790ee) (w 0x223602b888c91b7 0xff446ec7c10871 0x17e62fc85ca91bf 0x18d41b2805d061e))))) (q (q (q (q (w 0x238610784ce861f 0x238e23b83630965 0xcfa472c4e90905 0x23a621e88e7901e) (w 0x1752475c4170cd5 0x10e2168c46105a2 0x22aa2d5c5ab0f76 0xf8421c47bb838e)) (q (w 0x23be1ad843c91db 0x1182478c35d0c69 0x10e2479c5d30896 0x23d630f86210b8a) (w 0x19aa47bc4150a2a 0x105420b86ed051a 0x13b447b86ec91f3 0x164c15648f789ae))) (q (q (w 0x23ee0aa86348b27 0x11ac47ec03308d9 0x13b4258817111ca 0x23fe15b844d099a) (w 0x1a22480c4470939 0xeb41e4890381da 0x241e12887be920b 0x1344484c20f0da5)) (q (w 0x2402482c9051217 0x1b8c25887a303be 0x11843ce85009203 0x243e372890d88ea) (w 0x1b42488c0850289 0x152c2304905920a 0x5403a83708a97 0x134429886d10422)))) (q (q (q (w 0xd4415b86ab09d2 0x1d636b82e50696 0x13f437682910a2d 0x1a22148c4d709da) (w 0x1b4410880150fee 0x1b5c355829109a2 0x184c312833d093e 0x11d425985f50bee)) (q (w 0xd2c1a980750dd6 0x1b5c48282e506a2 0x1b4203ac6e5093e 0x240e1e683719206) (w 0x1b42482c5c30875 0x14c436f49139212 0x245e48984d0922b 0xd6c2a5491989d2))) (q (q (w 0x17342d7491b88ea 0x1334223891a923b 0x246e24f82c711ee 0x246a48fc1c706d9) (w 0x246e37586db1082 0x24860a584190cd5 0xadc26b84ed1201 0x17bc14a84b49203)) (q (w 0x11d423085d50c56 0x133422386e5121e 0x1bac163849f1202 0xb8c48186db1232) (w 0x1b9403a86d90dae 0x182c30e82909203 0x111c23085d50c56 0x12c423a81df093a)))))) (q (q (q (q (q (w 0x13b415b849f0dc6 0x12cc1af88fa8523 0x11842ea862b0bde 0xa44266844708ea) (w 0x127c48083dd0c9a 0x246c36f86eb058e 0xb8c48186db1232 0x1b7403a86d90dae)) (q (w 0x2c0e440758dca 0x4a436948fb842a 0x1aac36b80b5002a 0x103c20383b109a2) (w 0xc6400a407580ea 0xf1c1e482e30162 0x240e48984d49203 0x53c344490f891a))) (q (q (w 0x1d2491c64d1237 0x1eac2594075921e 0x249637284750f86 0x3bc1e483ad1215) (w 0xf1c01883c8924f 0x249e49386d09253 0x249415f83530695 0x135c372849f0522)) (q (w 0xa42495c4e90dd6 0x24ac496c6d9058e 0x242c37284e90dd6 0x24ae03a89270db6) (w 0x24be1a6802d0695 0x1b42498c5310dd5 0x91c27e492b9256 0x842fb81030c26)))) (q (q (q (w 0xafc25983510bea 0x24bc1a9829108ea 0x1bac1da84d7093e 0x193406e892d09d2) (w 0xf3c27486eb07ba 0x1b6c49586d11216 0x8603a86e5124e 0x225c16d802906a1)) (q (w 0x12d4149851680eb 0x183c30885f30c46 0x135c37284750f86 0x13b437684e90dd6) (w 0x8648780208523 0x172c2e686270a35 0x97c36842938872 0xd6c49243b58a22))) (q (q (w 0x184e13881c88be7 0x65a485c2750da5 0x1134472846d0476 0x243c0b884b0921f) (w 0x1b8c47f82b70792 0x13b426a83ad0d56 0x243e010844d099a 0xb840cb83190f59)) (q (w 0x239424e846b08da 0x12c4226817103be 0x23fc15b86d7121e 0x13b426a86ab0dc6) (w 0x86010844d099a 0x239649482e3078d 0x1b6447fc35b0875 0xd2c49782e4921f))))) (q (q (q (q (w 0xcc018824285cb 0x1b4c44687ba924b 0x22e636b86ab1172 0x22e41e483cf0871) (w 0x1b4448786d705ca 0x145430f86210b8a 0x127c48984d109ae 0x1bb420a83370666)) (q (w 0x1b5c01082bd0956 0x247c0e4461f8dc6 0xbc41b462180a2 0x1b44487c23f0482) (w 0x14c429f84f702e6 0xaf4255891309a2 0x1b7c37186d70042 0x154309461f8c3e))) (q (q (w 0x187c20386dc8c27 0x8415e83390666 0x23ea30fc6e30dae 0x11b4019818b123e) (w 0x5f427b847f08d6 0x133426a849d0452 0x12ac257861f089a 0x1aac01082bd0666)) (q (w 0x10ea010c6d70dc6 0x2234458461f86ca 0x22e41c786d3002a 0x1b8c355892f05ca) (w 0x15d428a48b18dae 0x242a45cc41509ae 0x15d428d48fb84fa 0x22e4267848f11f6)))) (q (q (q (w 0x22c436c835b1212 0xcdc37684150da2 0x123e010849f0956 0x79424e84cb1215) (w 0x123c29684b103be 0x10ea247c0210dc6 0x15d62fa85f70b92 0x14ca458c03305c5)) (q (w 0x1b7c24788b98956 0x12cc44283ba9217 0x10f2442c35b058e 0x249e2fa85f70b92) (w 0x1b6417283530966 0xe1436d8841110a 0x1bac23a890b057a 0x127c36b86e3091e))) (q (q (w 0x1b7c372802106e6 0x242e48984ce891f 0xaf4246892b874e 0x8437186d70666) (w 0x23341dd448d891e 0x374368448f86b6 0xdc08d80c50206 0x15413080150392)) (q (w 0x1314275849d02fa 0xce420683910d56 0x123c1ec864d079e 0x12bc17286d9058e) (w 0xe1c15e83370666 0xdcc37286e30dae 0x123436e838b0db6 0xf3c1da86df0042))))))) (q (q (q (q (q (q (w 0x152c23983d90c9a 0x16442e085d30896 0x123c1ea83d1055a 0x12ec24286d506e6) (w 0xd6c16386e10d52 0xcdc19182e50db2 0xe1c15e86df0666 0xe2c36d86e30dae)) (q (w 0x1b94010848d0dba 0xb9436c4037893e 0x1bac4208475110a 0xaf41998337006e) (w 0x1b741c583870db6 0x1b5c37186df091a 0x1b940108373093e 0x1a22130c531006f))) (q (q (w 0xd344978015010a 0xf2a1dac6d70d56 0x83c07682451162 0x1b5c36886d30d12) (w 0xed61c783b50886 0xab42e886190b19 0x11841ac84e10896 0x182c2ee84b30f86)) (q (w 0x16bc31585cd0bde 0xb1c23a83bb0b4e 0x174c225854a87a3 0x164431a85c106be) (w 0xf74156864d02aa 0xb1c1e883db07a6 0xed436d82e50db2 0xccc25583370dda)))) (q (q (q (w 0x1b8435486d50646 0x127c24284bb0dae 0x11d401b802106e6 0x98637282610dd6) (w 0x79436885210da5 0x1b8c28984b103be 0xed629786ec866f 0xde01b8261066e)) (q (w 0x90a130c47508c1 0x1f3c1de43378356 0x2cc12043d18b8e 0xaf4257817c87a7) (w 0x12721edc3a709d6 0xccc257800b0392 0x11b2246c2bd0726 0x131623f848f8316))) (q (q (w 0x152e2758209099d 0x12bc24e86130819 0xe1c15e83330672 0x163c15644af889a) (w 0xf6c26286d08b1b 0x1b5c0108037089a 0x113448586ab0dc6 0x23741fd43db806e)) (q (w 0x62c48f82148b1f 0x1b8c45c82bc842b 0x16be21a83db0dae 0xcc00a831905c1) (w 0x120c24e846b08da 0x65a2e9c17103be 0x11ac236820905ba 0x8520cbc48302fa))))) (q (q (q (q (w 0x1134235846d05ba 0xcc170421582e6 0x11c2309c46b08da 0xc6400a818d05ba) (w 0xeec310830a831b 0x6a423882bf05ba 0x634226849d042a 0xeea0c6c44d032e)) (q (w 0x17d415f85f70b5a 0x120c0d484b308e2 0x1b641ad861308e6 0x210426785d3031a) (w 0xe241c283a70db6 0x1b5c37186ab0b5e 0x11340108373093e 0x11c20c6c3db006e))) (q (q (w 0x1b4a0cbc46b0f9a 0x54199849d038e 0xe141c782df057a 0x8436b86e30d56) (w 0x8cc13b4215889a 0x2dc05c84cf09ee 0xaf41c9848d0956 0xfe401086d70d56)) (q (w 0x1b8c2268197042a 0x12c2185c3db006e 0xadc1c485d30a5e 0x8436b86ab0616) (w 0x65c0c686df042a 0xf6c01b86e3089a 0x5424188fc831b 0x103427b805502e6)))) (q (q (q (w 0x12ac19c84cf093a 0xe4415e84af0666 0x65c0c686dd070e 0x1b5c37186ab07b6) (w 0x8601b844d0042 0x1b4407788a90da5 0x147c34440379122 0x126402a80510da2)) (q (w 0x141c1e4418d861a 0x85610880e709a2 0x1b42185c52d0dd9 0x1aac0c68015042a) (w 0x63618680750dae 0x63210ac3710791 0x3b41e6418d8042 0x1b4401b82e30d12))) (q (q (w 0x1b5c15e818d0dae 0x142c12040378dc6 0x21842848240831b 0x1b4c10781c709a2) (w 0x1aac18684990d12 0x23ca1edc0210dae 0x21542a084770b82 0xc1c1bd801b0002)) (q (w 0x1e641a183bb077e 0x18ac2ee85990b4e 0x10dc2e585c30b9a 0x902246c35b058e) (w 0x193412f80d91212 0x1b64344848d07b2 0x1b8435486d507b6 0x1b9419184850976)))))) (q (q (q (q (q (w 0x1b4a1edc4150db6 0x2254255c689024a 0x1b7437186d7057a 0x1b8c36b82bd07b6) (w 0x18d201bc6d1006e 0x82426843db82a2 0xdc48a44af89d6 0x3841fb40378616)) (q (w 0xab2185c3c7079a 0x8a427b450b8b22 0x662114c4cd09aa 0x90411f817301d2) (w 0x83c268853f09ee 0x1aac34486d10da6 0x66637180370a26 0x121436b891f0045))) (q (q (w 0xc3403a84990da6 0x1b8c36b82bd0042 0x18440e986548047 0x17cc2f5860f0952) (w 0x174426b861909f6 0x1b54223844b099a 0x121425d86e10d52 0x1d61ad86e508ea)) (q (w 0xd6c372847505a1 0xafc18586d083a7 0x23941e7807503a6 0xc8c36f80230db2) (w 0x1bac37186d7057a 0x14bc0cc86ed006e 0xc3a011c1990dda 0x1b5c18682e506d2)))) (q (q (q (w 0x1d40e942d18dca 0x210416886d9058e 0x1b6c37583230dca 0x74e29786de80eb) (w 0x664376802300ea 0xdc37186d7057a 0xf2406a864c8047 0x10ea01bc3cf07c2)) (q (w 0x3561a08075901e 0x16ea0ccc7ed0879 0x246401142d18b9a 0xc2e094840e85cb) (w 0xc3e49489010925 0xc8e20a84a50919 0x60411f819b04d1 0x1704231857102fe))) (q (q (w 0xab431585910baa 0x129430582c5059a 0xf7414884fb0f46 0x111c368891b0c9a) (w 0x1b5423a891309aa 0x1bac1cd86e10d52 0x13c426b86e505ca 0x66e01184ed0dda)) (q (w 0x1aa436a83230db1 0x10e2148c4850dc2 0x4b2156c4150b8e 0x22044308145028e) (w 0x22ec10886890c9a 0x183c27f86d104a2 0x124c02c82ad0c22 0x1b5c35584c7092a))))) (q (q (q (q (w 0x1a22166c4d707f2 0x944120864d01b2 0x183c27f82470da2 0xa4416682ad0c22) (w 0x66c36f884111ee 0x245c26b84ed0dda 0x1bac01180210976 0x66e36d86e505ca)) (q (w 0x852148c4c7061d 0x1a2210ac02307ca 0x1e8c1f0864d01b6 0x135415f84470dca) (w 0xeb414883c9078e 0x85436f891709ae 0x8c01086d70d56 0x66e0cd82e50dd6))) (q (q (w 0x102a10ac1510d11 0x8c48b83b10956 0xd42011c19b0dba 0x120c309419b8922) (w 0x540e4892902e2 0xc7420580b504e2 0x120c451429180b2 0x540e4821102e2)) (q (w 0x65c14882dd06da 0xadc1d683b109d2 0xa4602c84d5099a 0xb3613581db0391) (w 0x1b5c37186ab0521 0x14bc29882288523 0x113424986e30522 0xa4601080231016)))) (q (q (q (w 0x184c420847309f5 0x52172c6eb0dae 0x9c4369430f8162 0x1b5c18e84d5116e) (w 0x1b42191c2b700b2 0x183c46282dd0f5a 0x1aac42082ad0c22 0xab637584d50dae)) (q (w 0x1b7415682d9078d 0x13a43768323062a 0x202c02c83ad09da 0x842268493099a) (w 0xab614886df0046 0x2b421b813b11d5 0xb7c00a8037016a 0x18ac2e1860b05ca))) (q (q (w 0x65c15f87990b32 0x1b5c37186ab0dd6 0xf2201bc6d906b6 0x11b43098891061e) (w 0x1b5c01b85070a0a 0x135416684cd09ae 0xc3419a86dd0d56 0xab415e83110662)) (q (w 0x1b5c37182910dbe 0x1134249805905fe 0x8e01080231016 0xb3a01bc2bf0685) (w 0x17541de84630192 0x1404305862b0b4e 0x246c32683dd04a2 0x14c437584750da2))))))))) (q (q (q (q (q (q (q (q (w 0x244c2678447015b 0xaf41d386e506e6 0x1b6c01186e30dae 0xab615484508523) (w 0x113a166c2a31179 0x59410c42cf82ce 0xb6615383928433 0x114a172c45d09e9)) (q (w 0xa8c170430d82ce 0x85e0b2821685c3 0x722187c2a7072d 0x58c0e541c982c6) (w 0x73e0b181ce8397 0xc720e6c1630399 0xa9c1ca431d854a 0xcc615383988647))) (q (q (w 0x14fa171c2a305c5 0x117427b433588ba 0xc8615283208727 0x120218fc2a5063d) (w 0x1164241439588b2 0xe6622d84b0872f 0x21921d6c0851101 0xa8c45743b182c6)) (q (w 0x10de22e84c887cb 0x80a184c29d0611 0x56c0c0415f82be 0x60614f838082b7) (w 0x22820aec15d036d 0xb5417b41b78106 0xb5634387e88407 0xc0217bc00f103d)))) (q (q (q (w 0xa7c42a4301853a 0x5b60b687ea8703 0x2225c5410001 0x14e4000444f8a8a) (w 0x114e29d800088a3 0x5a2000c53d0001 0x15ac0b444818ad2 0x5a62b681688907)) (q (w 0x1552246c5cd0ac9 0x162c2ae44a98b16 0x13262c585668963 0x120a228c61b08a1) (w 0x182422944838c36 0x1336304858c88a7 0x112a000c5ed0001 0x1704285444b8b82))) (q (q (w 0x13c62be856289db 0x113a27ac57d0af1 0x58400a444f8afa 0x5be0b7801482c3) (w 0x520b3c1670029 0x58c00a415982b2 0x5960b2801482c7 0x5227bc6b70029)) (q (w 0x1b1400a44fb8d0e 0x142e36580148a0f 0x5229cc6690029 0x1b2400a453b8d9a) (w 0x5631980148a7b 0x5f2003c00702f9 0x440be400d801a 0x5f635c817c8023))))) (q (q (q (q (w 0xc3229fc2a9059d 0xe9c21b430d88ae 0x59e1548166886f 0x13da0acc6b502b1) (w 0x1ccc0be44f78532 0x13ee34884fa82fb 0x142a283c7370a0d 0x19cc29c450b8e7a)) (q (w 0x14ee3a0853a8a73 0x5229ec73b0a79 0xc17b40158c7a 0xaf41c2829085ef) (w 0xa4637186d70046 0x111c1208335099d 0x1b6c16c80ad0166 0x244c298852f06e6))) (q (q (w 0xcc44c40ad8da2 0x90412281a5106e 0x244c36880ad06e2 0x12ac20640ad8dca) (w 0xadc05684230622 0x65a148c2910046 0xc740b182dd0a62 0x16415e83870712)) (q (w 0x59416f82d8870b 0xcc0b045418172 0x72413b846d016e 0x5cc0bb8233072e) (w 0x65c2a084cf0726 0xadc188852f0a62 0x8c37186d7070a 0x1134249880b00b2)))) (q (q (q (w 0x166a010c2910042 0xb3c48140238b6a 0xb3c49580210dae 0x1b5c37182bd0042) (w 0x960128836832f 0x5920e4c02b0489 0x732148c00d000e 0x2dc429438583b6)) (q (w 0x2b411445418016 0xb3c371852f0a62 0x65c15b80210dae 0x9dc1898384815b) (w 0x244c369840d04f6 0x2b421182298956 0xd12056c021032e 0xe9445a41978fb2))) (q (q (w 0x133c1d384d4870b 0x15164088400874f 0x209422383051095 0x108421983850dba) (w 0xe1637684a10822 0x2094210c11104ed 0x134426b851704fa 0x244c34486d30c4a)) (q (w 0x1bb425088c9085a 0x244c1d344338dce 0xc1421984470aab 0x1b641c288c30dba) (w 0x1b5c37182bd0a5e 0xfea1c2c0210dce 0x179c34482d11242 0xdcc37384471192)))))) (q (q (q (q (q (w 0x1b7418285550abb 0x14bc36c86ed070e 0xaf41c280210dce 0x23ea1c2c6d70dc6) (w 0x1f842448517036a 0x15562f785f1108a 0xd4c1b78795096d 0x11a40a0824486df)) (q (w 0x15541b7834b069a 0x111c26b843305fe 0x1a2436884d509a2 0x1b9c37684a11226) (w 0x22221b7c52f0697 0xe9c1d6855d05fe 0x14bc37689130d12 0xdbc1c386dd0712))) (q (q (w 0x1b8c15e80ad070a 0xffa1b7c0210dae 0x38c0b343858f96 0x152414b438781d2) (w 0x2094128835f096e 0x52c32686350f2a 0x1a24289891b02a2 0x1b9c25085310dd6)) (q (w 0xeb440a43898042 0xd9c1a5854105b2 0x1a2436983890db2 0xadc05680211226) (w 0x2b628983f906de 0xd2e25b88630a2d 0x3400880070af5 0xe261b984d086cf)))) (q (q (q (w 0xed2219c0050259 0x38c12040ad815a 0x8411443b58422 0xdbc05686dd0846) (w 0x2b61b9840a8043 0x1672114c2df0799 0xb2c1a1436f84ce 0xdfc180442380da)) (q (w 0x8e01183fa88d3 0xdbe25f836f0681 0x16ca2a4c7cb07f9 0x17722aac4a1060a) (w 0x167c1a2455d85a2 0x15962a682968ac7 0x52c34445678c52 0x3a4071857a8ad3))) (q (q (w 0x111c24f84928ad7 0xfec25e851505fe 0x16043da86010fc2 0x944491456d8afe) (w 0x8542b68795052e 0x15a433588250832 0xde429786ed09b2 0x15c601086e90dd6)) (q (w 0xdcc20c856d052d 0x19ac412879504a2 0x52c0a8864d0792 0x1364344891b06e2) (w 0x15c436d852f0dda 0x15b601086e90dd6 0xa5c20c87b30a39 0x94433588250f2a))))) (q (q (q (q (w 0x1a24326814b02a2 0x136425086ed1236 0x15b4373852f0dda 0x147601086e90dd6) (w 0x13fa2b6c02b02c1 0x106414185478a8e 0x110c28e457189b2 0x160c1ee80de8a3b)) (q (w 0x20941c182970db6 0x9440a584d90816 0x1a243ca86ed0956 0x85448d864d0a5e) (w 0x1b8c15e80210dd2 0x1b7437584410dae 0x49420640218a3a 0x129c25287c481bf))) (q (q (w 0xe0e25084b2842b 0x1182010c5310041 0xb41e64461858e 0xd9e37183668967) (w 0x145228ec0db0791 0x13bc26745798942 0x11400d844e89df 0x6042d28343067e)) (q (w 0x6061dd83bf0152 0x107e26685bf083d 0x1462114c0ef0451 0x13642bc44cd91ea) (w 0x4a418d840c8afb 0x16363e883bc8b17 0x164623882ef08d9 0xf2a1e8c3d10871)))) (q (q (q (w 0x89c10b459985be 0x9e210bc27b04f2 0x9022d2c1c70232 0xb1c1dd45a7816a) (w 0x150605c85408b5f 0xe622d9c27d0a31 0x16ee24e8493037e 0x2dc2dfc31f0819)) (q (w 0x170646183230016 0xd9a2e5c20f047d 0x10ac15e45cd8516 0x1f4c25b442b885e) (w 0x90c1128218885f 0x3a40ca85d1848a 0xf2c03580368ba7 0xf9c15e4037828a))) (q (q (w 0x3bc2cc42bd87e2 0x45e08b840a87cf 0x9122eac47308d5 0xadc01045eb841a) (w 0xddc23445ed8566 0x11a6106857a86ef 0x17c621c87c107fd 0x133a2f9c3790b5d)) (q (w 0x6fc13a418d831a 0xe4426a45f5841e 0x182610782768bef 0x9e21c1c35b0705) (w 0x8ac2e6460f824a 0x1846107890e8b9b 0xeea30cc5f9096d 0x1ef421c461b8fa2))))))) (q (q (q (q (q (q (w 0x18ae1b983cc8c43 0x512319c2ff0699 0x11cc237463d875a 0x19a618c834c8cab) (w 0x9022d9c4d70b65 0x135c268467381b2 0x188631085008d0f 0x13422bbc57702bd)) (q (w 0x45a2d9c2770b66 0xe8c18741178722 0x1ad648e86048d57 0x17435bc5f90971) (w 0x18d43ca86b986ca 0x1b261bc83bc8d8b 0x12e2365c3790775 0x20441e046cd88ea))) (q (q (w 0xf7437547a387f6 0x13d627a85928f5b 0xa4a3d9c5a10bcd 0x186402e4293883a) (w 0x1074266461986ca 0x1ef626c8546899b 0x1f0e27184e10429 0x94e23e82530a01)) (q (w 0xd8e1b1847b0971 0x3123e5c3d90db5 0x2cc0b040c58752 0x14c437d47cd805e) (w 0x146c128841d0e0e 0x21142a6861d052e 0x1c0422484890bd2 0x1c0c18684a108e2)))) (q (q (q (w 0x7cc32781b50386 0x514018802f01ae 0xa0c37986ef0d16 0x1c022f4c6d10976) (w 0xb6c1e546cd8d9a 0xb741a486d08fd3 0x12e423984750e02 0x11d414a85008693)) (q (w 0x1b440f881930e02 0x20f43d3834903ea 0xd2621e85c90b8e 0x1fae0fa81f10da1) (w 0x11cc23a846f0e01 0x10f42e4883d0972 0x1fb637d87070fba 0x3240ac1210ddd))) (q (q (w 0x7bc43a82270346 0x70413c827b03e6 0x1bfc40fc6d10dde 0x1abc3cb884b902a) (w 0x1bfc3cb881e90ab 0x70413c481f8d5e 0x21961ad86f490c3 0x1c0a40ac8150d5d)) (q (w 0x220624f84a10932 0x167c25b834105fe 0xfbc1e54885907a 0x1c2429687ec9113) (w 0x228604486d09133 0x1f72451c4d10e09 0x193a457c52d0a5e 0x1c1c3ee83dd029e))))) (q (q (q (q (w 0x70c25087029163 0x172441e8885096e 0x51c336841d0876 0xd940fc83d90c9e) (w 0x165403585310df6 0x1b4403e86370dde 0x1f0a458c3b71162 0x94c27f84b70582)) (q (w 0x20343d3883d0686 0xb062bf85830b0a 0xa0c45ac14b0cd9 0x7e412882c1052e) (w 0x1bc40a7864f06be 0x1c1c29986fd0d5a 0x70c38142c18a26 0x17242508885116f))) (q (q (w 0xd940fc805d0c32 0x22c416085310df6 0x18dc377859500d6 0x13fa160c6d100fa) (w 0x5a43f384e50496 0x640d0844b0a6a 0x12e401f81d7065a 0x26c1a1834106c6)) (q (w 0x203441e87a70132 0x170c2e485c70952 0x7e402e86190b9e 0x22bc38386fb06ca) (w 0xb04384852d0a5e 0x165403e80a30c6e 0x1ab437886d10f2e 0x22841db806b0dfa)))) (q (q (q (w 0x9f413b86ee8033 0x26e06d864e8133 0xf3420b82bf1009 0x47c05b866d0df2) (w 0x16541ae806b021a 0x18dc00c86f701ca 0x1b44044879700fa 0xf3c15f819881b7)) (q (w 0x9ea0ebc3c9079a 0xcb637782c18386 0x20341a083050e06 0x105c21d84a98b86) (w 0xe3425486f889cb 0x18dc1ae81d70172 0x36c035859500fa 0x1b44044879701ca))) (q (q (w 0x1c22254c0190dee 0x10543f3c7070a5a 0x12a421e843b07c2 0x139433681470c9e) (w 0x75c05c838d0df2 0x1654035835d01b6 0x1e5c072807d0c6e 0x6437b86d10112)) (q (w 0x75e2b285a281b7 0x193c01b828304a2 0x110c0a5814f0cda 0x1bdc044879701ca) (w 0x1c1c29787090032 0x1bec1af81f90a62 0x1b4403e863701b6 0x47437740198b2a)))))) (q (q (q (q (q (w 0x2243cb801901b7 0x11d441f40198da2 0xb7c21e87010b92 0x12a649483cd079e) (w 0x17240c9883d0d99 0xf0c07f843d006a 0x31408140ff879e 0x7640ff81730356)) (q (w 0xcc01381f303e2 0x6425480ff0796 0x55c0fc88150da2 0x14b429787070df6) (w 0x1bba013c0db012e 0x3fe37c80c5824a 0xf0e082837307fa 0xf240ab83f50a65))) (q (q (w 0x10ec2e187b50786 0x19b404b86fb083a 0x1aba1e1c0270e12 0x11d402a870105be) (w 0x12dc25c82ff1102 0x1614406883d067e 0x94415f82970afe 0x1c1c32783cb0506)) (q (w 0xf0c298814f0886 0x9c384866d01b6 0x107446f80fe85bf 0xf2c1e784430df6) (w 0x1abc448803306e6 0x1b440f781f100aa 0x9c38482df03ea 0x36c00c81050cda)))) (q (q (q (w 0xb7e08886ee804f 0x5c42a4027804e 0xc1c1948381023a 0x1be420b83ff11be) (w 0x1bbc08881250cda 0x1ed441e84b908f6 0x10f430c85c30b92 0x14bc45787070df6)) (q (w 0x41437e86ad0a5a 0x219c24c43c38dee 0x1c0c36881c30506 0x1f841ff82ff060a) (w 0x10642e185c50f6a 0x140423d87c28953 0x1e9c28c851b04a6 0xa5c2c085830fc2))) (q (q (w 0x193c14183dd04a2 0x1bec298814f0e0e 0x1ab437884a90876 0x19b437c84190dfa) (w 0x1bdc0828111024a 0x9c37783c30e12 0x1f741f0809a8787 0x127204dc4350e0e)) (q (w 0xd4437a44a9889a 0xc82272c2ff060a 0x16061a7835106d2 0x106437d852f0e11) (w 0x10743f346cd882e 0x1f0e21e843b07c2 0xb6c1e583a30121 0x21c43684091912e))))) (q (q (q (q (w 0x1faa2c0c1f50b02 0xc00c85810066 0x1f7600c87ea8b03 0x1ed438184e507fd) (w 0x1f0c0f785c30386 0x1bd4019835b0da2 0xc002812d0b02 0x7d40a6864f020a)) (q (w 0x1f740a4866d0d9a 0x54437d80c50df2 0x2052272c6370032 0x1396272858181b6) (w 0xd6c1fe87c10f85 0x2441e486f506e6 0x1bcc1e783d90dee 0x53432781050dfe))) (q (q (w 0x54437d80db102a 0x4f40a4866d0d9a 0x12da3e0c6370032 0x5a427683250652) (w 0x13fc1ce836304a6 0x94414b827f0502 0x94e37e86ad0de2 0x1b4425088b71101)) (q (w 0x14b438482830a36 0xffc17f82530e0e 0x20f43f087a711be 0x17142e3854d0f6a) (w 0x10e42e785c30b92 0xfe4366812d0f82 0x19b40a6864f020a 0x205400184e50292)))) (q (q (q (w 0x18dc0a886fb01b6 0x9c37a425381fe 0x6437f86f30122 0x12941c0427f84a6) (w 0x146c1fe8135007e 0x1ed43f0828311b2 0x173c2e185c50992 0x5c37e86ad0c3e)) (q (w 0xa0616f866c807f 0x22bc1ea8709007e 0x4141b2827f0dee 0x36c40a813d04a6) (w 0xd241e186f4807f 0x14b438381f906ca 0x30213fc2530032 0x133411185350aae))) (q (q (w 0x4cc46f837b06ea 0x173c264813500be 0x9fc38482830872 0xb7c336815701ea) (w 0x41435686f10dee 0x4f421a8253012e 0xfc06d8815002e 0x1bd41ae8026807f)) (q (w 0x1bfc379803f0122 0x205409e82530032 0x105c140402781b6 0x852013c0ff004e) (w 0x215a01fc47b08fa 0x93c02f8061014a 0x4d409983fd043e 0x153426487b5052e)))))))) (q (q (q (q (q (q (q (w 0x118a052c6290c3a 0x1c0422383ff0aba 0x202c24a82ff02fe 0x1c0c0e1888103e6) (w 0x127c2508705007e 0x146c27084d909c6 0x4b436880a50a32 0x1bc409786cd0506)) (q (w 0x41400c86fd0d5a 0x14bc38485310e0e 0x9c37d825303f2 0x1400180c50df2) (w 0x9c37d88b5002e 0x136445140278b02 0x22dc37740a589ae 0x1fb42968709045a))) (q (q (w 0x172441e86d103e6 0xbc0fc836500ba 0x193c1ec84350062 0x51407586f701ae) (w 0xa5a060c019004e 0xd3c43240c584a2 0x9c0a2803106a6 0x82c00340db8032)) (q (w 0x6e40fe83730b66 0x1bbc0f981f1077a 0x17a420e86d10e0a 0xbc3ee80c90dfe) (w 0x30431b81490cda 0x17143f085c30fa2 0x193c1ec80db087a 0x51407586f701ae)))) (q (q (q (w 0x36c44c8019004e 0xc401784350fba 0x64013814501d6 0x1384271803e8183) (w 0x20f427f8501096e 0xd7c2c185850f4e 0x9440fc86f5052e 0xd3c336828307ba)) (q (w 0x52c38487070c6e 0x14bc2988151088a 0x1bdc32780c10df6 0x1bc407580d70062) (w 0x9c0a286fd0d5a 0x29427f403f8032 0x3cc1ee80b30162 0x1e9c01f81450dee))) (q (q (w 0x1c1c12882970b06 0x7e40a7864f0a62 0x1c2414181510c6e 0x9c0a5866d0a5e) (w 0x71c13d40a58032 0x294072881e8183 0xfc00c8027028a 0x35e00c884a814b)) (q (w 0x105406dc0670df1 0x2cc05286fb0822 0x3ce00c8027028a 0x19b4208841701b5) (w 0x18dc2e181490872 0x233c1df83650fa2 0x39432786f707b2 0x35c35780d10166))))) (q (q (q (q (w 0xfc01381450192 0xd3c15f80a50df6 0x16cc37740d78032 0x9c04c40db804e) (w 0xc5438188830133 0xafc1bc83510df2 0x36c38288cf077a 0x171437b87d10fc2)) (q (w 0x2c407280f30b86 0x32442a843d0166 0xfc00c8027028a 0x35c1a980a50df6) (w 0x193c1ec86f681b7 0x207c07fc0d101ca 0x640a280a50df6 0x36e06d803f004e))) (q (q (w 0xc341bc83150df1 0xd44268846b0e0a 0xafc23984d70e02 0xef428084ff0f7e) (w 0x1f443d38251119e 0x170c2e3864f0dee 0x34405980b101ca 0x1c1c04d8855087a)) (q (w 0xd4c06d87090a5a 0x51406486f301ae 0x1bec01f8019004e 0x231c377409b814a) (w 0xc3438283790df2 0x11cc26b846b09a2 0x1e9c1de850109fe 0x170c2e382bf0fa2)))) (q (q (q (w 0x1efc21e88cf0e02 0x14b4383825106b6 0x26c37a80c90de6 0x1bec07f80b10166) (w 0x1bdc068864f014a 0x64013814501ca 0x2c419686d08137 0x35e00c8027028a)) (q (w 0x26406b88830e05 0x10e42e287e10162 0x3fc04d870901e6 0x1bec00c8027028a) (w 0x6601f8855014a 0x9e4013c22704f5 0x4400686ae807f 0x136425e40998dfe))) (q (q (w 0x29620b88de8137 0x175204cc0070131 0xa3413c40d7888e 0x3ce03c81f081b7) (w 0x3fe36583791025 0x87e0f883b103e5 0x1e6a13fc08f069d 0xef423982818fa2)) (q (w 0xc96197832085bf 0x65e16381970be5 0xcb61bc85450be5 0xcbe090811d0d5d) (w 0x127424a83330639 0xd8e17f88028693 0x2621c0c80f0681 0x1e7423240998dfe)))))) (q (q (q (q (q (w 0xec612884750a02 0x82e10584eb099d 0x9d21e1c18703d9 0xf2a1eac279016a) (w 0x21ba1e3c3c70f9a 0x17fc25f447b8c16 0x1386113828e88fb 0x8ec13d44e383c2)) (q (w 0xf2a275c1f309cb 0x2c40b245358d56 0x1cc4192834e8a8b 0x7cc02a821e864b) (w 0x157617682e28aaf 0x220a2c0c3cd0792 0x644121458390c6 0x58c0b081f28b0b))) (q (q (w 0xa8c15287308bab 0x225c1d183ca8bd3 0xce41cc45ff85b6 0x193e29a83cc8673) (w 0x175a336c49f0935 0x1aae233848b0bc2 0x144201dc09d0075 0xb42ae409d872a)) (q (w 0x220a2aec3cd0792 0x7941cc46ad8822 0xac01684708d9b 0x1bf61e783ca8deb) (w 0x1bfe07480e30b11 0xc2c19183a50819 0x160e2c1822c8e07 0x1512383c6ff0289)))) (q (q (q (w 0x1e6e121823f01d2 0x211a306c60d0a2d 0x1114446479d8116 0xbbe17782308f83) (w 0x9123e1c2ed0461 0x1f9e0f987dd84e2 0x17e02f806110ad 0x18608380bd0265)) (q (w 0xcce24a83330939 0x18fa3f5c2c70685 0xd7c25c463f86b6 0xd6c1c0843c8fdb) (w 0xc46188888a8703 0x127420280570639 0x9e2202c2710666 0x101419984950d9a))) (q (q (w 0x34003850a880b 0x1c35946cd8efe 0x7b2405c719001a 0x34003816302c2) (w 0x1e94302481382fa 0x207e1eb88de902b 0x7bc0f6804f0ad9 0x20fe1bc88de8adb)) (q (w 0x9e2423c0111015 0xf542b6484b8242 0x204e008881290ab 0x6e442ac85504f1) (w 0x215e348869d1026 0xf3c1eb83c90d29 0x151c34386a290c7 0x11922a3c4190ae2))))) (q (q (q (q (w 0x1ed43d483fd0772 0x18bc0fc82970afe 0x1a6434a847502aa 0x151c1e788630792) (w 0x49c05b86970832 0x1a7c13d81050ada 0x5fc0c88239046a 0x76c353866503da)) (q (w 0x204c13e828b0512 0x95c344824710ae 0x1a94348868d04b6 0x55634e868b04be) (w 0x441dcc1e102d9 0xd8c1a04465800a 0x128440683638d42 0xa0c14b834b0afe))) (q (q (w 0x8b41b1454786be 0x1304301883d0b3e 0x199408d869706f2 0xd8e1af84d90a8e) (w 0xd0c37a82c70d3d 0x170c24c880d061a 0x218c1c0805d05fe 0xd8c353852f0d32)) (q (w 0x1a8c34883cd0d2a 0x1a4c1af802d00d6 0xe941874381811a 0x222434a44038806) (w 0x14ac353853306c6 0x1a4c1c084370806 0x1a8c035802d011a 0x18bc100820f03e6)))) (q (q (q (w 0x7ec13a818f01ba 0x91c0ec81e302da 0x11940fa825f0d4a 0x1a34348869d02aa) (w 0x1a24345825704b6 0x1c00684fa86c7 0xd8c13c43818d3a 0x11941c081d903c2)) (q (w 0x96c12b868902aa 0x1a74348868d0d16 0x8b43e9834082ab 0xe021b1c35f060a) (w 0x220a1c0c69d0022 0x100e14184190ace 0x10de18283851105 0x2164232c85d09f9))) (q (q (w 0x80410786a3105a 0x183427e452b8d4a 0x63c06e824489fb 0x128423a84fc8a8f) (w 0x133c1d3833489fb 0x135c1c28518866b 0x4740a243858832 0x2240b740d181a2)) (q (w 0x2d4122457f8106 0x1a1e080851c8c1b 0x2176015808f106d 0x218e13d81db04ed) (w 0x352432c0b9081d 0xb82433c35d060a 0xbfc1b748718b22 0xdbe24a8499088e))))))) (q (q (w 0x7b2440c22b04e9 0x15d2442c1ab034a 0x1e9c43f4889882e 0x207e1bc881e9117) (w 0x1c6a3e3c7c70b71 0xafc16384731036 0x20343d383430a02 0xf5c21e85c30b8e)) (q (w 0x1474387835d0e22 0x1ac04786390e2a 0x5140a6814f0202 0x97c3908155048e) (w 0x51d8da6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1491103),(16,123708749971630),(17,1508756458811572298),(18,1035923583082487945),(19,851283146058317978),(27,827009236169709322316370542671),(29,941362284558745737),(31,102816485294234),(46,193520556769297),(47,16616688715103144019930474951534026758),(48,85837127803408787347546131),(51,990912328638914707),(58,184174707966032),(61,13893058703),(72,68916704750337343626526855),(76,100067639132328),(77,13651153631026661310546),(78,75264635318065311360942248),(82,3579078226249758515226),(86,120960977158227),(93,4401802874728299242425065558687891),(96,1058448728715903115),(98,1441218405238964249),(99,1094495120404332698),(104,842260551761551502),(106,3579082725451138416654),(107,127006881423459),(109,1139513521471725722),(111,990912328102273183),(121,792729752825897095),(127,34760011924706101771681818),(139,1094495670428213395),(156,121508719665298),(169,1040440377856114857),(170,12416434329),(172,80273610948643),(173,161630893957126),(174,163830185680906),(175,168228769128466),(176,873790146729820294),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,480377561656164984347566645382),(183,873797843311214726),(190,107214464712872),(192,3813882065134267505692918882532686877061300258),(198,75264598406563314047271062),(203,284757342233196325944452268046),(204,3579064711052628901902),(205,8670992145571644792974),(207,1094478076094701715),(219,1058442130840871051),(228,824256598411174023),(229,1053944579064430763),(230,1053937981860438154),(231,1053944578930204810),(233,16979968096),(235,184172224643120),(257,63174011941252126548869255),(261,1121529913046163637),(266,2535571101611267883558907536539682),(267,8929066404872709161106),(268,1089973376486105234),(271,8633913992245169733770),(276,1040449725516931207),(278,1657393389530382384),(280,1035945575462789254),(297,100066229706768),(298,297135834677144667480610062360),(304,1612355193965133894),(306,136351858475160),(307,3449203),(319,936862535235526815),(320,1544801199621603384),(328,68915929865480813025755282),(329,4612172460519363936285),(342,16242229475),(350,9187505488733838868674),(352,1058448728716075162),(358,133056142303399),(359,128658297348290),(360,3514715),(362,7637740267720613707910),(364,981902380739747986),(367,70424393500982588605923350),(368,963883583378350214),(369,1035941177416278150),(370,1135041812513849524),(375,1049465171377447046),(377,8265118739953760731278),(379,64685206127272410331078795),(380,1058448728514674830),(384,2028466290842674116885172300431366),(388,12175328519691929477130),(389,986403780672577675),(390,133056612294850),(391,1089990970819895442),(392,1058469622188712090),(398,981897982156300426),(399,1053955576194228362),(400,1053962173263995018),(401,1089988771796639890),(402,579421832480570821402724253834),(406,284757342233196325944452268058),(407,842273196547989638),(408,1089990970954113170),(409,129207784546474),(410,9298276039463032791218),(411,824256049930616982),(412,138554371711148),(413,106393515870361244291309648),(420,8670987648019868237962),(421,4612208495363159982128),(432,828762948495417479),(433,37782879876059935574990862),(435,98967724851368),(437,8412728724089973891266),(438,8965991420966902775942),(439,4787230549663885844985537347600398),(440,14429831319),(443,2332724719933924086383570313297926),(448,98967590600862),(449,13577366647034503503951),(450,74051318547282716386369562),(451,1022417731398590602),(452,134156727500883),(457,1135043461982617780),(458,128108541313192),(459,136355079848104),(460,138554371571884),(467,133605831123122),(469,8412710712439907877058),(470,113810124980367),(471,3449191),(472,4464575984982540206105),(473,990912328639307915),(474,1094475876803010707),(476,480377259350914093897645138054),(481,1040428282691272873),(483,7969961822627082592394),(488,3579082729849721864214),(489,950360688727310483),(490,103366643761299),(493,123706736369680),(495,3186995),(498,977398780709625990),(499,1040450275608289415),(500,8412692696941886718105),(501,8412728726839155589314),(513,4612167953619054100509),(514,623992812530612712113513586858),(527,2515266406971510306941989988876316),(528,846779546229530781),(529,12322888955985366491143),(532,9335079443522806939842),(533,8412710713539151020189),(534,3481963),(535,184175446065200),(537,8043618171440365387911),(539,37782879880570134352855066),(549,14942159955973048975366),(551,15089733908562725388294),(552,14499438098204019736582),(553,14647012050793696149510),(560,13208337187768711700559),(562,36574286205938771480215602),(564,6899906540717149864070),(573,1855549573843058744),(574,1616856045618741298),(576,14315123789751604543522),(577,14499591230488700059682),(582,3514653),(583,1044962122311065769),(596,1094503917571096746),(597,14698266779),(599,1121529911972389045),(600,3547417),(601,968389378673074311),(610,1121523315976364201),(612,3547421),(614,4612208489316382900253),(624,1135011021960085660),(625,1135011021960126620),(626,6899906535768877908119),(629,56524034363538295227605134),(630,14942313105852063088706),(631,1139544311555596466),(632,3350811),(633,986391685037965471),(634,11326751267404990971970),(635,80273610948675),(637,86871217619078),(638,37783396497499386980827192),(641,73450766883216111613165715),(643,1035908187906162790),(645,1089951383434608754),(654,63475468551829998338777238),(655,968374535870169230),(656,1094478076094898346),(661,41875712484219018030674576063251406904),(666,73148055835491134084399250),(667,8486466158039661658246),(668,702641815480746012),(669,1116972981198831736),(670,1053922586415644778),(671,15705358563),(672,1053958323832209555),(673,118211527385238),(674,873796744135131270),(675,824256600088977543),(676,1715922041670615066),(677,1121529913046130869),(678,3547457),(679,1562817797422809148),(681,1044962122311065775),(682,37782879880570134554337340),(683,8633913992245169840270),(686,8486470663288824971407),(689,1914073277308387342),(690,238048294404144),(691,209460992081968),(692,15100919965),(693,824254399991963786),(694,7158129430352400441490),(696,37783396492986990253768733),(698,202866405638224),(699,219905815633938),(700,1711436585663029340),(701,95667310641286),(702,14020088512500852416604),(703,7158151948349799022735),(704,8486470663288824971398),(705,4612167954170420625456),(706,1040432681274695830),(708,963850593868234838),(709,1058466873409495179),(710,1860035030454779926),(711,3579082731499056414794),(712,127008761258150),(713,15052993570294320398402),(714,100066229608526),(716,1040450275608019079),(719,3481935),(720,3514703),(722,1058449279075721355),(723,828762947153215635),(725,188572754477144),(727,12618036865563303231567),(729,940907879848905379600898433116),(730,3416411),(733,9298217483320551882939),(735,70730278001249820706291850),(736,4908922546521090517159659309727938),(741,1094477526137757862),(742,9334903784443359903912),(744,8929061901822569136274),(745,73148535320217265558929543),(746,7158124910807975280774),(748,123709488251030),(749,3481959),(751,1860046026913366058),(752,3416427),(754,32342381650910976496189482),(756,113812541137055),(757,842273746773524627),(758,15101239470),(760,3579082731499056349210),(761,103367400792108542938767439),(762,8966176069101918019757),(763,1094498968963268755),(764,3023201),(766,3121523),(767,968391031765778567),(768,3383667),(772,1094478076094898330),(774,824250001677009043),(775,986391685037899935),(776,73450729886136926427529384),(777,70126220951341723301773506),(780,486442091975933969),(781,1860035030454779974),(783,193520556802065),(784,4464580493531446706232),(789,118210788769875),(793,114363101986891),(798,932332544376094866),(799,927820694585745424),(805,684627416971264024),(807,8929206034604978520210),(810,127006881923177),(820,1058460275534053515),(822,1058470170803388525),(825,828762948696793241),(828,9298167939323382202461),(835,968389381022015641),(853,32342566145363964701524006),(854,1711489362825142332),(855,100065357152390),(857,102264380407942),(858,3039575),(859,194070782279728),(860,468427693466451985),(861,927821796849270862),(862,963869287847886934),(863,981864992377716826),(864,1008886590141939808),(866,783705506979782744),(868,12618090910408166268950),(869,12618090910408166268998),(870,8929034874177625145458),(871,1135006073687965820),(890,127008760782983),(894,118210788769881),(895,7896030709700805869654),(897,599229175598864247485581377675),(899,64684283573870651220508758),(920,932356186829086879),(930,1134987379708313724),(954,129206173802669),(966,9297875165764312416380),(969,1094495120471548102),(970,11678122033),(971,819742553154904198),(972,1504255607157899334),(973,7158165463547197513866),(974,1040445877024710791),(975,113813010628689),(976,113813011112078),(977,27808651550416138681237526),(978,3514721),(979,3449209),(980,3383655),(981,3088753),(982,1116988371072901145),(983,1117019166458323040),(984,846779546229465235),(985,2974031),(986,3383643),(987,129207650050144),(988,14765744323),(989,8966176068551893532811),(990,37783396492987540009615416),(991,4464575989931013767193),(992,123708950929547),(993,1035947225669755014),(994,2028448957264014187371642338213922),(995,1562805702123634726),(996,69519986937908557633470598),(997,963865984279191577),(998,950366185211486346),(999,3449175),(1000,3383639),(1001,3023183),(1002,3088727),(1003,36574286084332233813327894),(1004,2810191),(1005,1040432131183337622),(1006,6899906536318566621334),(1007,2892119),(1008,3416445),(1009,1121496924475826326),(1010,932341891634380959),(1011,56524034363536096271450254),(1012,972895730904776839),(1013,12322888959833724805134),(1014,1657381842778980369),(1015,133606032556210),(1016,16309330098),(1017,103366643826827),(1018,986391133402873998),(1019,87420772114510),(1020,7158160941804285935750),(1021,842260551895662682),(1022,788217356300238987),(1023,842269348257251467),(1024,14430003350),(1025,1062978718233223343),(1026,3579082725451138383886),(1027,932341340804694166),(1028,15200680133218263564344),(1029,837768498281513106),(1030,3383631),(1031,2892111),(1032,2842967),(1033,8412526042313250930856),(1034,3039585),(1035,2941271),(1036,31435871735624143372337174),(1037,1044962120432017583),(1038,1040432130981970062),(1039,36574249231379233229168666),(1040,8929260079443331440723),(1041,842269348726947979),(1042,138550143320125),(1043,15503745190),(1044,1612355193964904486),(1045,7932924192900087103622),(1046,1089999763288154211),(1047,8634085096041432768608),(1048,16309330130),(1049,842269899086741643),(1050,932347939015483531),(1051,1035923583082487942),(1052,842274297670189203),(1053,842274297670213779),(1054,3481969),(1055,34760196396652087829258266),(1056,1117010367009792089),(1057,138554371612844),(1058,3383659),(1059,1026922981702860968),(1060,846779546565034131),(1061,846779545692659851),(1062,3039601),(1063,102816753819802),(1064,7896039728446677811286),(1065,8633918497494601515146),(1066,7158183480145401471146),(1067,56826413414915840278855838),(1068,1135043456143368307),(1069,3416435),(1070,8486434611399444652175),(1071,34760417784597621097512998),(1072,846779546028163211),(1073,102816283992218),(1074,986399381082292371),(1075,32342344757422828875292686),(1076,14020088512500852293692),(1077,87421510336535),(1078,129207784038539),(1079,1693419987257720888),(1080,69823804974949734867583110),(1081,1657381843986939921),(1082,103915594293390),(1083,96218677321870),(1084,8265073677566389452943),(1085,986391134678106271),(1086,14698438810),(1087,1693488158186602552),(1088,842274847292014762),(1089,1711436585058926652),(1090,101716571013289),(1091,123708951281806),(1092,1661881594921222173),(1093,1896150141418274872),(1094,114363102093451),(1095,8412728729038447247554),(1096,118211594215559),(1097,936862535503962271),(1098,120410617782426),(1099,968389382498336903),(1101,1116994424494465176),(1102,13872496542762007986201),(1103,113643639274792352479641625),(1106,1035929630799093894),(1107,8486326530506415587462),(1108,1094477526070509718),(1109,1094477526070542490),(1110,1103503417425625244),(1113,1094495120471548054),(1117,1094498968359362743),(1119,828762948898046099),(1120,127007620407462),(1121,70730278001252019864174786),(1124,1630371791766306890),(1125,109413823348873),(1127,3579064714900986707990),(1128,32342381650910976496230442),(1129,134702725243050),(1130,564565645462391544464620978314),(1131,1040449725517127830),(1133,1013413832088191132),(1135,3579082731499056414746),(1136,1099011914909311159),(1137,1657384043413250121),(1139,1589814654229102662),(1140,3579064711052628934726),(1142,1585333595798208537),(1143,193520556769359),(1144,783705506509889615),(1148,6973711528656550731867),(1151,193520556802127),(1154,226505905635408),(1155,544992186270875673),(1158,4464575990481306566712),(1160,932332544376094859),(1161,16308920494),(1162,16711532640),(1166,3514711),(1170,109413756493959),(1171,202866405605456),(1172,118761685926023),(1176,15100919928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22660f981bb043d 0x91410680b90a39 0x9ec0df85409143 0x1b4c43183669147) (w 0x228411a825b04ae 0x9ec0f480d090c7 0x1c441eb85ae81a3 0x1f84434871f071e)) (q (w 0x10ec2e185c50fa2 0x22be1b98283083a 0x170c1eb82c70c35 0xe441c7833b0e22) (w 0x12b424a433b86e6 0x112438e81bb0723 0x12e42f787a908c6 0xab438f847503f2))) (q (q (w 0xd7445787230676 0x51219dc71b0e42 0x5140aa407b80f6 0x22be1ae81988c37) (w 0x53c337833b0e29 0x1f431c851d028e 0x4403d870f0c36 0x218c0c880d10e32)) (q (w 0x554450817f046a 0x1ee12d825f04ae 0x9e2068c0890289 0x141a19dc1b910ea) (w 0xafc16384731036 0x20343d383430a02 0xf5c21e85c30b8e 0x53c2c486c106ba)))) (q (q (q (w 0x1aec29d80151056 0x224041807d075a 0x554123814500d6 0x140228ec07b04be) (w 0x186e2e387a70caa 0x1bac2cc8841087a 0x210416381988b33 0x166437283cb0db6)) (q (w 0x1666035802b005a 0x104420b840d0db9 0x1ba4434878c8cab 0x9e4107827d0b9a) (w 0x97c375815504f6 0xd9c369857b037a 0x17143f0825b04ae 0x15ec02986550876))) (q (q (w 0x18d436f835d0b32 0x5340a781010cd6 0x1b6412f8247028e 0x147403d8155075a) (w 0x55203dc155028a 0x3f403d851d8032 0x3f6112888080f7 0x16660d581a503d5)) (q (w 0x1a0e20a84170d05 0x14743c6c18f03e5 0x48408e86c090c7 0x15d425c48818e2a) (w 0x1c4c23a8365082e 0x1c8438d86390cde 0x15d608e810d023e 0x12e433788890e25))))) (q (q (q (q (w 0x11d41b2810f0246 0x1c8438d86390d66 0x220413a84b98aea 0x7ec11a8191029e) (w 0x7bc0f9887503ea 0x147412f807b10c6 0x55403d813f02aa 0x534478843a8aeb)) (q (w 0x218e1fe87b50b86 0x171c107888b09a1 0x21041bc84390dd2 0x91c1b986870db6) (w 0x1b7420b825f0dd6 0x14740a786df0956 0x55436981110cd6 0x1fa436c488980f6))) (q (q (w 0x237c43183cf1082 0x53c36f84171112 0x474088857b0cd6 0x12ac36986dd0242) (w 0x97c03d81050aea 0x15d60aa851d01b2 0x202c090878d1055 0x96c12b8687016e)) (q (w 0x1c6400847e981b2 0x2244154863823a 0x202c09080d90fd2 0x1fa612b825b10c6) (w 0x1d843bf8417103d 0x53c3c0867b0ed6 0x3640c780071152 0x1af43fc867b86ce)))) (q (q (q (w 0x48409281110fd2 0x5f41b388631016 0x95c03d81050aea 0x147406c825b04be) (w 0x44433d457582aa 0x1af40b1880b024a 0x154082817d10c6 0x105c42088de8cf7)) (q (w 0x4140a788890dbe 0x44433581250dba 0x96c2ba867b0372 0x1ec28e825704be) (w 0x2240f847e982aa 0x1fa4369818f0ff3 0x97c12d867b03b2 0x55403d851d04ae))) (q (q (w 0x21fc26947e98aea 0x14fc2e3871f0f4e 0x105c0c88439103e 0x53c440889907ae) (w 0x1c443908105048e 0x96c33d86d30376 0x2d428e825704be 0x1c4c086866f016e)) (q (w 0x1543f486b3023e 0x134e03d81550aea 0x134c2e3c1e90489 0x36436986b3016a) (w 0x55403d851d00aa 0x15ea269c7e90aea 0x1fa4269811d0372 0x97c12b81550cf6)))))) (q (q (q (q (q (w 0x15d402a851d04b6 0x4041e344d380f6 0x9c40b182450066 0x3644008055023a) (w 0x1a1c1c5812c8203 0x142a38219028e 0x2dc343425784ae 0x40436982571056)) (q (w 0x3642ba805509a6 0x1ee0aa807b0a3a 0x4060ab83ed04d1 0x5dc0768245034a) (w 0x9a41b482bc82ab 0x5e40ee81550142 0x232c0d2880102ee 0x9140c882e303ce))) (q (q (w 0x1c820aac2ed01da 0x1c6c12bc2590762 0x19440c881550022 0x1ec09f86d30e32) (w 0x9140d2817f021a 0xafc1e483cf016a 0x3b441580b7079a 0x1c6c12b886282ab)) (q (w 0x6940bf807b0ca2 0x9140c882bf079e 0x2dc1e683c9016a 0x7ec080425781da) (w 0x1ec0f7825702ee 0x2d412281a5021a 0x55441580b70792 0x18fc21e415581da)))) (q (q (q (w 0x554369405d80ba 0x15740c8809482ab 0x95e46b885c812b 0x202a0aac13f02a9) (w 0x28439081fb04b2 0x10d4052815707c2 0xaf6337807b0ca2 0x9a40bb81ff0ad9)) (q (w 0xaf444081510a62 0xf2c46582e305d6 0x2c082880100f6 0x13c025810f00aa) (w 0x6442c08373034a 0x48c38980ed0da6 0x110c440404b82aa 0x1c4c02583cf014a))) (q (q (w 0x4142c083730cde 0x3b40aa8123021e 0x55a025c6d30322 0x22342b6809f088a) (w 0x200403d86d30096 0x55408780550016 0xf84052404b81da 0x1bac36e866b0c9a)) (q (w 0x12c0f986d2857b 0x12e0aa804f00aa 0x10640fc856710d1 0x14bc39087230506) (w 0x1c4c38f81570a62 0x91c2ae838d071e 0x20c415808f00f6 0x147c03e863901da))))) (q (q (q (q (w 0x1c8a0aac66f0096 0x136438a82eb8a5e 0x1e9c2e184ff00ba 0xd7c1a1859d101a) (w 0xf3c38f86390e1e 0x22bc38a83ed0e42 0xf241e683cf057e 0x64412282110172)) (q (w 0x1c3c076806b048e 0x147c03e8639011e 0x158408588de80bb 0xc1c18080010826) (w 0xb2c161880d0682 0xd7421e88af0b86 0x1c8c25684968597 0x10ec22484150e3a))) (q (q (w 0x170c008831d08ce 0x203412c82b1075e 0x1c8415f82e30b3a 0xf3c1f083cb006e) (w 0x6940f4835d0596 0x1c7c122871502fe 0x4bc0a58713055a 0xdcc1c6838f0172)) (q (w 0x1742ae871b02aa 0x1ac4328870f0c72 0x1ec38587190e2e 0x28c047807d00d6) (w 0x12c28f80831056 0xd943df403781da 0xde01b86d28097 0x9a40c782250489)))) (q (q (q (w 0xdc076807b0da6 0x6943fc86d280bb 0xdc02e81558356 0x1b9402586de80bb) (w 0xb2e375864d0c6a 0x63c04488991015 0x55402e82590da6 0xde01b8003000a)) (q (w 0x17638a84170cdd 0xf341e782bf115d 0xc1419f41558792 0xde01b86ee863b) (w 0x22403e80830029 0x894115827286d3 0x7041e3c59904c6 0x3ac076813d0d5e))) (q (q (w 0x104e1b4803700f6 0x125e44880330a69 0xda420982530289 0x12b60c787e684a7) (w 0x51409082531056 0x94e01b83690826 0x914209c1e904f5 0x2ec1e444d3841a)) (q (w 0x103c44a831e8177 0x1f42698636863f 0x94c08e80e5028a 0x3ac0684253806e) (w 0xf24287826481a3 0x39403d80bb041a 0xdc0e080d102c6 0xafc2b185b889a7))))))) (q (q (q (q (q (q (w 0x236c0ab450f87f6 0x25c03d884f04ee 0x134c05c81b904a6 0xdc0e080d102c6) (w 0x1476076882a89a7 0x34426980130de6 0xcba269c0370382 0x9122a3c11d1056)) (q (w 0x14c4132455d831e 0x1ec0ab85470aba 0x4f40e08253012e 0x4f601b84d304e2) (w 0x147c0a280e50d5d 0x58c2f5801889a7 0x134c0a081e91002 0x70409e811101a2))) (q (q (w 0x2243cb413d806e 0x20c28f83c689a7 0x3f413143c78242 0xdc09e84d30b32) (w 0x2243c6426380f6 0xf1c13180ed1056 0x98e03d8037027a 0x1bea269c13f04f1)) (q (w 0x556035859502aa 0x158600280950bd5 0x158413283ed02a9 0xf1c12980970792) (w 0x4740a2808f027a 0x1ec13180e5006e 0x39405c827a81cb 0xdc09e8263023a)))) (q (q (q (w 0x1b7c47c88de81cb 0xf2c1e783ed0dba 0x20ac448803306e6 0x4140908125023a) (w 0x3f413d827504d2 0x1ec01b81a5046a 0x4f607286d101da 0xd9c144853102ad)) (q (w 0x556368807b04ba 0x1b7c1f088f90f79 0x193437686dd0dd2 0x9f403d82470dd6) (w 0x94e03d8157051a 0x5c4129856911b5 0x20ac038815504d2 0xc3c1d183cb005a))) (q (q (w 0x51411285eb1152 0x1ec122803704da 0x55607286d101da 0x14c4134817111b5) (w 0x1ec12282250ad2 0x1dc41542638da2 0x1302132c0ed00e2 0xd7421e83c7902a)) (q (w 0x1ba436c86df09b2 0xf3c37586350dda 0x20ac045802d0796 0x10341b3805304ba) (w 0x55c09b8289051a 0x22a41b9815504c6 0x51413282250402 0x3b42f5824504da))))) (q (q (q (q (w 0x394368803700f6 0xa2412e836682ab 0x1b4403d815704a6 0x20ac029830b0886) (w 0x5541e483cd005a 0x22a4136814504ca 0x91411280370bd6 0x55607286d101da)) (q (w 0x94e01b813d09a6 0x17ac09285ed061d 0x176436880ed1152 0x3b401b82530a3e) (w 0x94e09e80e50da2 0xd5c2a8806f0685 0xffc183837708a6 0x10e42e1880d0f6a))) (q (q (w 0x1b7c052841706fe 0x1b7437486d90cd6 0xafc37086d50d52 0xf241e68897079e) (w 0x12743734263802e 0x16dc13384c30892 0x19ac36f841707fa 0xab437286dd0dd2)) (q (w 0xe8c2ff88d507ce 0xc3c15982bb056e 0x55c04b826306e6 0x48409281111056) (w 0x17ac454851f020a 0x4f41228201006e 0x39436880ed00f6 0x4ec0ab426384a6)))) (q (q (q (w 0xb441581210092 0xe8c1d483a50796 0x126187826501da 0xf34016884b1055) (w 0x94c131860f0092 0x4f445485eb02aa 0x1b44076807b006e 0xb4415404981ca)) (q (w 0x2244122413d80a2 0x147c09082711056 0x94e07683cd027a 0x69412b81490129) (w 0x8342f580bb028a 0x94c002800b023a 0x213c1b3409581da 0x694368820d1146))) (q (q (w 0x254076811d0bd6 0xdc07286d10092 0x10ac09d40bb80f6 0x4041f8817903ba) (w 0x40603d826906ce 0x1bac21c84d9078d 0x10c43db86e90dda 0xac4034813b0822)) (q (w 0x7341e7814b07ee 0x55c18883ea80d3 0x5d412e81cd00d2 0x894061810102e2) (w 0x9140aa830f0402 0xf2c01583a31152 0x144132813d1056 0xdcc0768801028a)))))) (q (q (q (q (q (w 0x3943688049012a 0x1a605d807b006e 0x73422182bd0f6d 0x30e03d826902ee) (w 0x6341b381bf0a7d 0xe8c18780c304b2 0x6540d280330796 0x444138882b048a)) (q (w 0x1a40828121024a 0x12404a83730176 0xdc03d86d101da 0x8c1a2403781ca) (w 0x19dc20e87688047 0x16ac36440498d06 0x187441685de80d3 0xb3c250888309aa))) (q (q (w 0x9ec16081b50d42 0x1a4405780b30162 0xb1c45740958d3e 0x30e0e183488177) (w 0x200a072c4d70711 0x12433c4101893e 0x40608086a08093 0x3ca09dc4a10d41)) (q (w 0x7040b18381030a 0x582079c6910372 0x7bc0f6807900e6 0x12da03cc69101e6) (w 0x7c2079c22d0202 0x215a080c029005e 0x7940f1817102ee 0x13441c28696827b)))) (q (q (q (w 0x2dc33286a7024e 0xa2414581050ada 0x9d413d827d03c2 0x1a7a0aac691041e) (w 0x220c353418588c6 0x18ba0c6c27d0516 0x7760fc868900f2 0x94e0f88051039d)) (q (w 0x6ac0d28171110a 0xeec3ec833e84af 0xaf618283fe84c7 0x1a32167c11b0815) (w 0xc4614186650236 0x90a1a4c47f08d9 0xf7c24043578a1a 0xdfe18a834c86ef))) (q (q (w 0x1b7a1c2c3790f45 0xf7432843899082 0xf7429d43a98e42 0xf7432c43c78c96) (w 0xf643b943df87ae 0x195a1efc3df0cc6 0x8621f3c75107c2 0xbd41ca43f18172)) (q (w 0x47c091816087ef 0xf7c1f3875a8857 0xf9e415858887bf 0x20aa218c5fd0a2d) (w 0xf2412080830172 0x110e076851f01a2 0x7b2240c53f09a9 0x2c410c44c180a2))))) (q (q (q (q (w 0x7c210cc243047e 0x1ad426144c18982 0x7c2269c3790d92 0xf9a2b0c1ad0352) (w 0x3b428f8121023a 0xbbc1fb834e87cf 0xac419087a085df 0xd3e07188388643)) (q (w 0x233a1fbc0831065 0x1f1c2004563858e 0x1cea2b3c3050892 0xde416385670186) (w 0x22ec0c8873d0a0e 0xa9c2f48725065e 0x151c0b081670b12 0x49409087fb023a))) (q (q (w 0x514197c17f020a 0x5842f486ba8a8f 0x9e40e085448aeb 0x102c024459584ee) (w 0x70c46945ab8822 0xc36154830c8bb3 0x1bfa2efc2a70f99 0x4414845fd81da)) (q (w 0x1576077855c8523 0x1c1a048c0090121 0x1ee446146378a3e 0x174e00285d28c7f) (w 0x170210ac4550429 0x5f414844558f72 0xc9604783248523 0xbba201c1f90805)))) (q (q (q (w 0x1c6442342ef90ee 0xe9c1c984ce8b83 0x12ce01484b28727 0x29232cc18f0ba1) (w 0x1ac435466386f2 0x10ce00184328cef 0x90233cc0e3117d 0x2e42c0467b844e)) (q (w 0x1a0e01b82411056 0x90a171c2e30795 0x10dc35046878052 0x38c10882448d23) (w 0xc9419082308d6b 0xc9602c85368643 0xe5a379c0550ad9 0x191a1cbc46d0b22))) (q (q (w 0xa041df40bb8176 0x1bee16384750c8f 0x4237fc35b0ac5 0x132c15646798cf2) (w 0x56e2b7815a8e0f 0x15be3cd818f02c1 0x17522f8c4170be1 0x13ea3b4c0e301d2)) (q (w 0x15123b9c08d010e 0x206c34f47978062 0xe623d0c2bf058e 0x17523dbc4950666) (w 0x3a411e47b98022 0x21c4238423d831e 0x1f3615684948f8f 0x14da2d3c0e30b4d)))))))) (q (q (q (q (q (q (q (w 0x201a3ecc0030632 0x23c2b787690b4e 0x38c0a245a78bd2 0x186625086188fd3) (w 0x242c485fd1001 0x202e15f88ce8ff3 0x20563ac84d90eb9 0x90240fc3050915)) (q (w 0xbec01c4833806e 0xbee07082408073 0x90219ac20f0669 0x440b3483988d2) (w 0x211e22b8007001a 0x58242ec2050521 0xd7c3a548638022 0x213425a486b8c8a))) (q (q (w 0x12d62248475097e 0x1a8c349835f06dd 0x20b4230436f8c5e 0x9da230c6950d3e) (w 0x16ea426c12710ca 0xabe15482a5055e 0x4cc05e80bf00bd 0xe2c494405f826a)) (q (w 0x2fe1418882817b 0xe0209ac5c50fc2 0x8140c1807903f6 0x9ea03cc2410486) (w 0xb540e0823b111a 0x1a2403c80dd09f6 0xd4c1ad86931076 0x4d430f862f0876)))) (q (q (q (w 0x4d603d868d0d16 0x1dd402788430cd1 0xc6424c827504f6 0xb5434445bb838e) (w 0x37427d85bb0476 0x1ec345883b0a26 0x64434445bb8d1a 0x83c18c849d055a)) (q (w 0x63c34443198d1a 0x20ec421c4fb0c3f 0xc62432c68d00f6 0x9041218865038e) (w 0x1a3403d868b0b76 0x4f40c887cc8b77 0xab23e6c68d0d12 0x83c42e87b70316))) (q (q (w 0x187c27d81c70f9a 0x1ec41d869d0a26 0x1a84345868d041e 0x20f407947cd8c92) (w 0x10ec0fa80530b92 0x71c34481ed03e6 0x1f3412180dd09f6 0x1a3403d868b1076)) (q (w 0x1a842dd869306b6 0x16ee34c8649026a 0x64415885d90139 0x1a241cc828f0306) (w 0x1a2c28984990eea 0x9d413d8057013b 0x13ec1eb81c70d4a 0x8fc17d80dd0d2a))))) (q (q (q (q (w 0xf3c41d85bb0482 0x1a84097807b0d16 0x1a3434c8649026a 0xde426886a28b77) (w 0x156406745d986e6 0x11c083801d08a2 0x2941e883bb07f6 0x10e42e187b50fa2)) (q (w 0x4ac0e38274803b 0x133441d85b304fa 0xde42ec86a309ae 0x1a3c1fc801d06e6) (w 0x1a54346812f0d0a 0x1a2c324807b05f6 0x1a5c21c85c50fc2 0x13ec0e3827b0252))) (q (q (w 0x1a2c41d824101ba 0x192409a86a100f6 0xc6c18540478d1a 0xb3419983e8814b) (w 0x3841e682430792 0x1a5c1bc86950257 0x1a8c34e8373014a 0x1a3c00e40a5838e)) (q (w 0xb34202401d8d0a 0xc3c18c83a30796 0x1a54070812b0486 0x83434e83f9003a) (w 0x144c15780a5038e 0x4d43508047041e 0x1a2c346864900f6 0x1dd419c8498803b)))) (q (q (q (w 0x4a418d858b04f2 0x144c0e3801d0d2e 0x1a3432481350d42 0x37430f8242803b) (w 0x192403d801d09f6 0x1a343458047041a 0x13ea00ec6990b76 0x2012023c83b06c2)) (q (w 0x1ac34a87a106b6 0x7cc0708693035a 0x60c12182d503da 0x9ec13c828910ba) (w 0x2c001807b0d3a 0x29634681c10232 0x37642e828904f1 0x192434c80a50d15))) (q (q (w 0x76344801d0cca 0x9ca052c0dd04f5 0x1a2a06ec285040a 0x192403d868d008e) (w 0x9ca00ec689003a 0x2bc13d4115822a 0xcd4351412b8482 0x1f84244857d088e)) (q (w 0x144c2e185c5108a 0x1284352868d0d16 0x172c0178240826b 0x217412042af841e) (w 0x10e218cc02f0312 0x15741ef8135826a 0x1a2c1c0885d04b2 0x3d434c869d0d1a)))))) (q (q (q (q (q (w 0x4d2199c689003a 0xccc12e86a507c2 0x6d40dc81c109f6 0x7434c868d0d16) (w 0x3f442b41358d12 0x17e411643338d1a 0x7ec31783650876 0x77414b433983ea)) (q (w 0x9f40c686290a9a 0x3f41c083390666 0x4d444282470d1a 0x4d634486990d42) (w 0x1dcc349835b01a9 0x554156881d00d6 0x4f4401849505fe 0x70c07e88850702))) (q (q (w 0x1a64346868b026a 0x14c27d41358d12 0xab42c2881d0052 0x200c24a82ff02aa) (w 0x4f634681c3027a 0x13441e2809d0a65 0xa1427d82ad00ae 0x9ec0c7819101e2)) (q (w 0x234c11f824104ea 0x3d434e838110ba 0x1a2c09e87b7003a 0x144c344868d0386) (w 0xafc1b28804803b 0x1dcc237862f0d26 0xab40d681fd00d6 0x60c2e581ed03e6)))) (q (q (q (w 0x70c09e87b7003a 0x1a64346868b0a26 0x8fa00ec1350d12 0x1a741c0885d04b2) (w 0x11c4401830c813b 0xd0c1a082bf05fe 0x7b40f981e300d6 0x14c434c40f18372)) (q (w 0xb40b6413586b6 0x209c0dc881d08de 0x1f4c078416d8322 0x18bc0fa81350fda) (w 0x7b40f0852103f6 0x3c634681b90322 0x8342f580af04e5 0x3c434981358ee6))) (q (q (w 0x7b40f0816d08e6 0xe040dc8191103a 0x5b6346825d04b2 0x7b40f981e10269) (w 0xc442b241358372 0xd8c11686970bf6 0x14b4353418d86be 0x1ec134818d03bb)) (q (w 0x1a840148243048e 0x18bc02784950126 0x9e4049c06b0d26 0x4d40b8817703e6) (w 0x4d4349418d8372 0x632078c68d01e2 0x78c0fd8521055a 0x1a340dc81f503c2))))) (q (q (q (q (w 0x13c27d40f181e2 0x6e407881ec8667 0x3c634684730d12 0x6c40b5820d047d) (w 0xce623688270dea 0x206c1ee82bf0fad 0xe0412e81b10d4a 0x135442784d70a7e)) (q (w 0x2cc057869509a2 0x32408084fb01ce 0x70c345820f1152 0x1a3434481c10372) (w 0xd8603d8649048e 0x32434a83dd0c8d 0x2742f580e70d4a 0xce423984fb057e))) (q (q (w 0x1a3423686f508e2 0xce603d8649048e 0x40427d80af109d 0x1a741c0885d048a) (w 0x1a3434581b90382 0x1f4423d43638d12 0x1a9a1e2c6a506cb 0x102c20885270f7a)) (q (w 0x1b2434b827704fa 0x32434a83dd078a 0x17ac07380b3015e 0x1ec3248247041a) (w 0xc3419c869f0d46 0x1a2c0dc81c103e2 0xd84344868d0386 0xdcc18f43e98d4a)))) (q (q (q (w 0x1e842f983bb0d2e 0x1a240e081c30d16 0x11ea202c6930d1a 0xb431584c30c02) (w 0x63c2ae81f10402 0x1a340e084fb0202 0x1a2c35282470d12 0xc14426869688a3)) (q (w 0x21ba23dc68d05fe 0x13d2266c6a5048e 0x130c25e815f09b6 0x13d61a8869289b7) (w 0x122c15f82ff08f6 0x182c3d4884508ce 0x7a41c0822b099a 0x11441f4817f0306))) (q (q (w 0x70c35081b9036a 0x11ee34586890d1a 0x1a2c23d85530d3d 0x1a340e184bb061a) (w 0x1ea40c2447b8d12 0xd8c305817f0322 0x1a2c23981b10a02 0x61635282470d12)) (q (w 0xe0429f822f099d 0x83c1b081830322 0x1a240dc81c30d16 0x61423d43618d1a) (w 0x6e40c1838104b2 0x1a2c0c8869f105a 0x12ec344868d0386 0xc0c42d84da88f7))))))) (q (q (q (q (q (q (w 0x119c35586970bae 0xf2415f8373071a 0x11ec1e783e30796 0x86c12c882d0d4a) (w 0x13ec1c0869f0146 0x63c0c181910472 0x6d434d868f02fe 0x70c35081c10372)) (q (w 0x1ec32486890d1a 0x1bf2181c68b0976 0x13ec2288101005a 0xce434f882d07d2) (w 0x704181830d03e2 0x1a340e1868b0372 0x2721f1c4bb0d12 0xc0c1f1845184ba))) (q (q (w 0x1a3434481b90d16 0xf8e228868c8607 0x40412282710809 0x6c427d8773078a) (w 0x1a941b183e907ba 0x7c419c869f07c6 0x91c0e081b90d16 0x12ec186807b0c92)) (q (w 0x1a54344868d0386 0xbfc27a43398606 0x119c24582bf0f42 0x133430587a9108a) (w 0x20b435283dd030a 0x7a41c0869f04b2 0xce40bf81830322 0x1a840dc81b50d16)))) (q (q (q (w 0x1924344868d0386 0xc0c34a84bb00f6 0x200417683aa830b 0x9d2181c3c9079a) (w 0x12fc28b820104fa 0x178c42282670c3a 0x10da19cc4490912 0x49c34b43638832)) (q (w 0x414027836309f6 0x199413e827b0d1a 0x9ea1b1c68d0512 0x18bc2018697024e) (w 0xd8c34987730102 0xa2433286890372 0x55415640818d1a 0x7943ba849505fe))) (q (q (w 0x6e40f081ed0322 0x20435041558d1a 0x7b4015823502aa 0xe040dc81e110ea) (w 0x1a24123868d0456 0x7ec11a818c8103 0x215c13a81f503c6 0x9a4290816d055a)) (q (w 0x1ec34681770372 0x1a5a0aac0810d12 0x1f4414b86c90622 0x13fc30b860b0a9a) (w 0x13ec2ae869507ba 0x79c12280c9015e 0x1a8c0c2885903ea 0x1924123853f066a))))) (q (q (q (q (w 0x704352851300f6 0x636344868d0386 0x134430583730b19 0xf74239830d0a02) (w 0xc434a881b08e2 0x32405784fb0aba 0x70c0c68191048a 0x1a3413a82770382)) (q (w 0x1a2403d8649048e 0xf74364418d8d4a 0x964117818c8623 0x2040aa885d0702) (w 0x1a8a040c68d0d3a 0x79c0aac361030a 0x1a343448275048a 0x78c0fd8092830b))) (q (q (w 0x81442b81f303ea 0x21740dc8279026a 0x24e34686890d3a 0x8ac09ac28b0701) (w 0x5b41568092831b 0x83c102823504d2 0x1a9c0c6868900f6 0x107a049c68d0102)) (q (w 0x10e41958131073e 0xa5c07c86c9077a 0x12c43e887a50f7e 0x185c30586150a9a) (w 0x20b448684cd058a 0x1a8c18684710d3e 0xf74123869b0d1e 0x1a9c29786990d4a)))) (q (q (q (w 0x206a098c07b0c92 0x134429f837305be 0xf740fa813109de 0xc4352869503e2) (w 0xf8c117855d0052 0x32411c838109f6 0x6e40e081c3015e 0x24c13a8277030a)) (q (w 0x1a2404086a7031a 0x1ec32482470d1a 0x6940aa81ec8103 0x1a2c04086890356) (w 0x2400784fa8103 0x4c601586868127 0x14c1ad892701e5 0x1a4c26081f303ea))) (q (q (w 0x1a6427d868d05aa 0x14b435385310d12 0x81417240f3879e 0x13c43a4155841e) (w 0x4ec149416d84f6 0x4643328049003a 0x1fcc13d827d0252 0x1a6429686a70d1a)) (q (w 0x1a840fc8618803b 0x217403c813d0c5e 0x14c434c801d0476 0x13ec07986890306) (w 0x1a2c040868d0d3a 0x761e7852d0d4e 0x74098878d0d11 0x37200ec68b0102)))))) (q (q (q (q (q (w 0x11f423140498232 0x80410786a3105a 0x204098878c81bb 0x5b413a40f38d16) (w 0x145419384ec82db 0x10b430e88e31192 0x180c3008573107a 0x20b419c84bf02ba)) (q (w 0xc341cd85530d3e 0x80410781550d46 0x1414298816d0d32 0xf4346869b0d1e) (w 0x12840e880f309f6 0x1a2c040813d0d42 0x1a7a0aac52d0d4e 0x5fc0c8816d01ba))) (q (q (w 0x55428880f108e6 0x7407984fb0d1a 0x3763458081027a 0x18bc2f781f910e5) (w 0x20b423180790f52 0x1a6434f820f0476 0x11cc0bf819102da 0x135c28880f10a62)) (q (w 0x204346813d01ba 0x7407984fb0d16 0x1264348869281bb 0x223420e83990d2e) (w 0xbd4082812900ae 0x9ec34c827d0562 0x144429887f3072a 0x217429686a70102)))) (q (q (q (w 0xe0402486650d3a 0x644469868d0d16 0x13ec06e8381013a 0x74345868d01e6) (w 0xd2c1b7813a8093 0x9e415b827d0732 0x13c26b82e506be 0x1a4c27d85110c5e)) (q (w 0xa40fa81ad03fa 0x7cc0f6806b0ee6 0x5c400e852d0d4e 0x804121868d0b96) (w 0x1a2c0c18081047e 0x76344804902e6 0x1a3400e820d0255 0x21a200ec68b0102))) (q (q (w 0x4d2024c4190a92 0x4aa04ec6a7050e 0x1a34345820d0102 0x1261bc804881bb) (w 0x1a2c34681191085 0x3ce014833281e3 0x200c1fe849f0a9d 0x133c268853f06e6)) (q (w 0x153406286488257 0x21a434a862905f6 0x234c09586a30092 0x5b42b6838103ea) (w 0x24c00e86a50832 0x3c4332810504fa 0x13ec094869700ae 0x9ec06e8241005e))))) (q (q (q (q (w 0x1a240c881830d1a 0x274040868b047e 0x1a3411f86890306 0x18ba024c68b0102) (w 0x7d40fc81eb00e6 0x31643682f8813b 0x118412880e10c91 0x17bc2a687a9052e)) (q (w 0x1cc31787ed0bf6 0x1a4c04e80c503e6 0x1a3406e800305aa 0x11d4156868b0306) (w 0x31600e86a50d3e 0x3c627d813110ed 0x20412180dd018a 0x10ba062c68b0306))) (q (q (w 0xd7c4018343093e 0x18bc029830d057e 0x1a4c27d85531036 0xa40fa81ad03fa) (w 0x20741e1806b0ee6 0x2043468243018a 0x2174345818301ba 0x83c13e869d0516)) (q (w 0x31634680490d16 0x127c25084990d41 0x1cc317835f0696 0x1dcc349809d00a6) (w 0x4c427d409d81ba 0x9f4040809d0257 0x1a8c06288590d4e 0x1a2c024801d041e)))) (q (q (q (w 0x12d204ec0dd0d1a 0x1a7c0fa86a10942 0x27440e81eb05f2 0x216435382010d4a) (w 0x12410786a3018a 0x27600e868d0d16 0x180c2ed847508c5 0x1a7c09e882d097e)) (q (w 0x5fc0c1819110ba 0x1a740628859013a 0x37400e86a50102 0x12410786a30402) (w 0x126344868d0d16 0x27600e84750d49 0x316346804904e9 0x4d63db81e30929))) (q (q (w 0x127442e805701e1 0x1a2c040869d027a 0x124346827901ba 0x120c0ad40f18d12) (w 0x118c13084a3003e 0x92c12785db096a 0x12fc2328603052a 0x80407886a1105a)) (q (w 0x117c156809d018a 0x74352869b0d0a 0x1a2c02485210d46 0x3cc2c2401f8d1a) (w 0x3743458081103a 0x204027812a813b 0x6b41cb40c58d16 0x9e404e86888257))))))))) (q (q (q (q (q (q (q (q (w 0x1a34024801f0d3e 0x18bc2f78872803f 0x8ec23180790f52 0x31434c81f302fe) (w 0x20b42b681f50a5e 0x1a7c156847501e2 0x1a940408689013a 0x9d413c80dd0126)) (q (w 0x1484351801f10b2 0x1a343458049003a 0xbc05784fa803b 0x154138823f0482) (w 0x7434580810d1a 0xbfc2078696803f 0x8fc2b0885c805f 0x13ea024c18f0262))) (q (q (w 0x20434e80491092 0x1a240e081b90d16 0x12600f801d0d1a 0x7c34688490d15) (w 0x122425081dc80f3 0x740da8603085a 0x14c4179831e8127 0xdcc1bc85110d2e)) (q (w 0x24c25f84c309ae 0x70c35081c10102 0x7e00f801d0d1a 0x14ac025852f0d31) (w 0x7c352847504a2 0xc40fe86950c5e 0x7c4100885d01de 0x63c098823f0486)))) (q (q (q (w 0x1a7c416807909f6 0x11c32480490aa6 0x6e434580810d3a 0x70c18686a30382) (w 0x7e00e868d0d12 0x1a2c040818f047d 0x7400f826b0d12 0xbc24540498d1a)) (q (w 0x6d43e888450622 0x9441ee8809003a 0x1a8c34481c30d42 0x74346801f04de) (w 0x14c42d58094805f 0x9bc13e802f0d4a 0x20b422f804909f6 0x177c02386490386))) (q (q (w 0xa1412080c90382 0x60c1c082870d4e 0x1a2c040826b047e 0x7c00e86890372) (w 0x39c120402f8d1a 0x1e60c8823e808f 0x11c34a802f0d3e 0x7c135804909f6)) (q (w 0x1a240e0868b0102 0x120200fc68d003a 0x172c12081910bbe 0x7040e1801f041e) (w 0x1a2c040868d0d12 0x1641a6401d803a 0x62c42e401f80a2 0x1462017c2410486))))) (q (q (q (q (w 0x602024c3fd01ca 0x3b42c24081858e 0x25621884be8127 0x27607e8885108d) (w 0x31612c825d108d 0x6c40178797047d 0x62c2368471104e 0x396143827681bb)) (q (w 0x31e02a8059018d 0x3c607180e90c95 0x3f6008800702c5 0x90411581a502fa) (w 0xc143af413b848a 0x105c35f413d8e92 0x141a0aac5390d82 0x1de40068011000e))) (q (q (w 0x57600886cc82b7 0xe2c44a83030815 0x1274383827a82db 0x6061858129038e) (w 0x23820c2c1bf0721 0x13420c6c3350a12 0xd3c2b741dd841e 0x5dc44d41e787ee)) (q (w 0x125429288548497 0x79442a426f8386 0x70c24a87b7026a 0x1c4439486db026b) (w 0x4840d5856e850b 0x9d41ea827910ba 0x9bc24a81e30a4a 0x1bdc00e86db0386)))) (q (q (q (w 0x1d4c3ab8711050a 0xb620f1c4470e52 0x67e0cf8277024a 0x67c29182330725) (w 0x238410788bb074e 0x9be388801d0dee 0x111c0f184490eb2 0x60c0f086bc83c7)) (q (w 0x13a411f81e7033e 0x238410788bb031a 0x1d5c22487590416 0x7438886db026a) (w 0x1ca40f1852d0dee 0x5c406e418d888e 0x3760c883970982 0x3742a981910255))) (q (q (w 0x11b42b0839681bb 0x20c090833a8257 0x143411f879b10ba 0x131436d85530322) (w 0x1ca43a986f7003a 0x1c440c68755088e 0x1bdc06e86da833f 0x6343aa84470ea6)) (q (w 0x151206ec19f0e22 0x13042c2823f005a 0xe5c0d681b10ac2 0x6362a9819108e2) (w 0x3120afc37702bd 0x7140f7419f8376 0x1d3c08b867483c7 0x45e2088415083a)))))) (q (q (q (q (q (w 0xd320c0c31b0301 0x19cc32b41e7862e 0x1bdc00e824704a2 0x17f40c788a88417) (w 0xb0408e81210b12 0x1bdc00e8711041e 0x17ac2c442858db6 0x224158c5fd052b)) (q (w 0x740c8881d036e 0x1b6c38881c30dee 0xb141568134858b 0x1b6c3888729050a) (w 0x92c0e0809c826b 0x22a42e580d90bfa 0x1c44137853f0322 0x9be36d86f7003a))) (q (q (w 0x1d1a142c07b0ce5 0x23fc17f83531126 0x21143d288c90876 0x374441861d0c4e) (w 0x4d43ab86db003a 0xac45442c58a26 0x7042fe86370b12 0x74107811704f6)) (q (w 0x1d3c08d86db0dee 0x107433a8711082a 0x17f42e38636822f 0x130c100827b0382) (w 0x178c08b82670eb2 0x10341b982ff1192 0x1d3c33a811b059e 0xb142088415083a)))) (q (q (q (w 0x1bdc00e871101ba 0x144c09a87570db6 0x80410584fc822f 0x20540c680950eaa) (w 0x9bc2508759061a 0x45c3a885310eb6 0x1bdc36d81350eae 0x25628980dd0e52)) (q (w 0x63c06ec1e90a8d 0x45e0e085fd048a 0xa1c2b688510add 0x9d408e81210516) (w 0x1c44394811704f6 0x45e36d801d0dee 0x4d62c480890c6d 0x1b6c00e81c104e2))) (q (q (w 0x1c4437b8117041a 0x7cc041856e8417 0x92a137c183110a 0x4842b7827580f6) (w 0x9bc42e828b04f2 0x1b6c08b820d0416 0x1d4c29686f7003a 0x4d208bc7110e52)) (q (w 0x9e413b81c1041a 0x7414186750222 0x1d7404a827d0e22 0x25636d86f7022e) (w 0x51208bc1870691 0x7e43f64135820a 0x13541d382d88417 0x1f842da804884df))))) (q (q (q (q (w 0x130408085448093 0xb160c88585047e 0x123a167c4490985 0x82427742d58362) (w 0x89c115823e85bf 0xbd610885f685e7 0x9e217dc1830431 0x464052430389c6)) (q (w 0x9ec0ed828e8233 0xdcc0ee430b84ee 0xcae427830a864f 0xcce14d829f0781) (w 0x70c13c84e104f5 0x23604681f2866b 0x7ba19cc47f08dd 0x9340b441ef83f6))) (q (q (w 0x7f40c181f08693 0x5f400680fc8697 0xd3606487e281fb 0x8fa0aec77f02b9) (w 0xedc1c4436182c2 0x1ba42f986e486c7 0x23fa1b7c6dd0db2 0x8621bbc35b0d6e)) (q (w 0xa8c23542198316 0x6fc24a42a38552 0x3442e80e48703 0xd860b283608723) (w 0xe4e229855f0215 0x111c23340ab8156 0x14fc0ca8166872b 0x20343e88080872f)))) (q (q (q (w 0xe6616384668103 0x217a012c1a70049 0xe520d3c2c70892 0x79424a439582fe) (w 0x7660ec80fc8737 0x90a1cfc29104dd 0x211c1cf43a781b2 0xf84390439f8022)) (q (w 0xf6432e43ab8ca2 0xf3401985808787 0x3bc0b343c58486 0x5cc10c40ef81ce) (w 0x5f400388628433 0x12c31c417d801a 0x1c4a1eac7210e36 0x6b4236405d80ba))) (q (q (w 0xf6438843e38316 0x21433443e98ca2 0xd840ca879a87ef 0xf561ea86508807) (w 0xe2c091883102d9 0xe60d9803882db 0x3ca0d9c0ed1065 0x36407840f38286)) (q (w 0x50e00787f881e3 0x1ec21f3c3b707cd 0x3b434140b18162 0x105e115867a880b) (w 0x3ca09dc1db0275 0x4c0a140f3815e 0x50e1ae83408027 0x58a20ec0530e05))))))) (q (q (q (q (q (q (w 0x16fa20fc0e901c6 0xc7c19183a5056e 0x49424b83e6874b 0x14d209fc0ed027e) (w 0x3f2217c4b3005a 0x20fc28541df83be 0x10d43fd81550b12 0x1ae20aac121020a)) (q (w 0xfc41e2443188ea 0x4f40cb43f18482 0x107209ec7490ebe 0x112426944378016) (w 0xea61d4871088a3 0x118638984190cdd 0x1a2199c3330e4d 0x8340b24465882a))) (q (q (w 0x18e4218871488d7 0xf5c38a44318e36 0x42bb44738e22 0x1d541ee865c88f7) (w 0x64441382c488fb 0x120604387d8858b 0x120e39086210e29 0x15bc0c7808307cd)) (q (w 0x6cc01b820d0486 0x123e1db801301da 0x10aa17dc17305f5 0x94c0f64497831e) (w 0x11ce239872084a7 0x3f2251c20d008d 0x84402344b38372 0x1ce03981e2808f)))) (q (q (q (w 0xb2a0f1c2510c95 0xb2e326843504a2 0x22a20aac11102a9 0x229a25ac20f0f92) (w 0x17aa073c20d01ce 0x34e069883b114a 0x12fe12280b90ba1 0x53431c81f90861)) (q (w 0x133621a85328863 0x133e10687c90bd5 0xef409080ad0db9 0x2b6064856b0622) (w 0x514255811d02a9 0x10441f386db015a 0x1e9436c88ed00fe 0x182c30a835b0fa2))) (q (q (w 0x94416585010f7e 0x11d437486890c9a 0x534344407f8dca 0x11d403f86c5015b) (w 0x1954335407f8dca 0x14c0a3879506ee 0x20ac05687f7009e 0x193406980e107ce)) (q (w 0x11d403f83e10712 0x1fe34484350dca 0x238413785290819 0x9dc13d853f00b2) (w 0x38c2bd81210f76 0x1fc10784b50366 0xe4203fc4cd0d12 0x13aa056c2790516))))) (q (q (q (q (w 0x7043ff81210106 0x1aec2f485d481a7 0x12c3df836906b6 0x12e32581e30a0e) (w 0x514146807d02ad 0x834071811d04ee 0x12e21a80d30096 0x5423a81f90d71)) (q (w 0xd3c3ff814d0a0e 0x74025807b01b2 0xd3c3ff8588802b 0xf5c1ef807b01b2) (w 0x7400a848f086a 0x17200ac4cd00fe 0x73c403837f021a 0x7ec02c8163083e))) (q (q (w 0xec40bf81f103e6 0x1c3c13f8893057e 0x1efc03e835306b6 0x194412883d50906) (w 0x1c6c23a870d086a 0x1b4c21a8431003a 0x12e2025c015003a 0x110c0a6863903f2)) (q (w 0xf3c1d5847300f6 0x1b4c025801d086a 0x6f41c84015802a 0x36c0ab404b815a) (w 0x1c60a2807100a2 0x9e413b820d02c5 0x474088853880ff 0xdcc20883d0815b)))) (q (q (q (w 0x20aa06dc40f081a 0x9ea070c11f0bfa 0x1baa0aac1c3041a 0x34c35241e3802a) (w 0x2ea069c1e3002a 0xf7c3a6806b00fa 0x1d6c03d8807028a 0x1a94247834f01c6)) (q (w 0x1e24069853b086a 0x147a05dc1e3002a 0x2ec39041e38106 0x34c39040bb802a) (w 0x47435240d3802a 0x2ec00a80d30a76 0x14ea00ac0150e42 0xb8a05dc11d0242))) (q (q (w 0x34e18782b30746 0x592165c379059d 0x70c13d849d054a 0x34c2c042cf82aa) (w 0x164005870281a7 0xb8e43e860f00fe 0x1c0a1b4c86100fd 0x5043b443898636)) (q (w 0xe2600583888723 0x40a1d1c0b907a5 0x14da081c2ed05e2 0x382027c057009e) (w 0x147a070c3b70246 0xbb6171860f00a2 0x12ca0a9c20f02a5 0xbc60f881f30356)))))) (q (q (q (q (q (w 0x142ff830f112d 0xeae002842e861f 0x9ea1e9c1231221 0x4a438143d58382) (w 0xc4c20343e18016 0xe34029882a8627 0x3842c08145081a 0x364134438d81da)) (q (w 0x5840b28361048a 0x15c20b5c16f02d6 0xc4c31f416f84a2 0xd8618b83e08627) (w 0x101e14181f90b05 0x121c1c182bf01ad 0x2034422883d063a 0x12841ad861d0c4a))) (q (q (w 0x232206bc3051106 0xd7c203431d860a 0x10403680aa8707 0x1ed41a083fb057a) (w 0xd7421d85c3101a 0xdb44294041860a 0xf2c1b9850e80db 0x61c19c40ab8792)) (q (w 0x9ec0e081628673 0xdb600c868a8683 0x101e30480550a41 0xf02217c28b0be9) (w 0xbfc1fd443186e6 0xa601483aa8887 0x10e2241c1f90c89 0x83408a44878f4a)))) (q (q (q (w 0x46e08d80a4822b 0x1c21a4c2490691 0xe7410a40718242 0x12ce08483fe8957) (w 0x1bca060c1210181 0xd6c0cc44b98016 0x133643c81448333 0x36441d87ff0add)) (q (w 0x10541fd44d780f6 0x7260e488a689b7 0x1ab2274c2af027d 0x8340b044eb84fa) (w 0x13b61218241031e 0x227208ac2890229 0x109c14744ef8faa 0x7ae27181ea884f))) (q (q (w 0xc4618884d909dd 0x70443b833b0019 0x12f410e815e89b3 0x76c1b3415f8986) (w 0x18240c8818b082e 0x11ba271c8a91156 0x10740b244ef805a 0xb8c0ed827b041a)) (q (w 0x97412044f5824a 0x10ec407814289fb 0x644238414386ba 0x1fc20b830a8a0b) (w 0x63c2a34509841a 0x47427482428a1f 0xde420040eb81d6 0x3400387b889d3))))) (q (q (q (q (w 0xc0438324800f 0x9e2043c1cb039e 0x1641f041cf8516 0x1ac09a4325839a) (w 0x184a09ac197065a 0xc940e541978546 0x12e090804a8547 0xc9638f83850e25)) (q (w 0x79a196c3790781 0x3a42e841e7810a 0x7e425b4515800a 0x12620c8048896f) (w 0x164a0ddc1bb03dd 0x1b220f7c35906aa 0xd561ec843d0fbe 0xa0c14b824d00bd))) (q (q (w 0x63c00a424d8832 0x4d21acc5850486 0x1bd440e4135860a 0x145e05a840e887b) (w 0x2c0938541063d 0x10861468420824f 0x1efa292c1c71095 0xd4c405452786b6)) (q (w 0x1afc1ec84d28a53 0x1124298887d0d82 0x32410088270a0e 0x83428581650476) (w 0x50400e452b841e 0x13ee10684fa8283 0x3c40f982710a55 0xbe429e84fb0bfa)))) (q (q (q (w 0x8340a0823b08d2 0x11a6417876c8283 0x1dc43a884d30ebd 0x504074801c89f7) (w 0xcb6163832c8283 0x1b72295c1bf0931 0x1b6c37386e508a2 0x1f2c36f44518dd2)) (q (w 0x11a427d45358c9a 0x21441144698ee2 0x13ec076845089f7 0x83c064823b0282) (w 0xf6448a453b8402 0x3b429d864d0db6 0x8ec0a084fb01b2 0x19403181568a77))) (q (q (w 0x55c18180a080c7 0xe609080030072 0x6f409084590149 0x18c02d83470072) (w 0x12c14881bd0a62 0x11c423684c508b2 0x8ec10280850a76 0xc340a0812101b2)) (q (w 0x14d42284039841e 0xc064830d0f8e 0x50401c80d901da 0xe6100820f0476) (w 0x16e0e0808303e5 0x14c40a0823b0072 0x14d447c80688073 0x14c4031c6db0dbe)))))))) (q (q (q (q (q (q (w 0x6dc29286e90dba 0x8ec064820f0072 0xe60a080d901da 0x1b6437283d90dfd) (w 0x7cc3e386df0c9a 0x10741b08531012a 0xe24171830d04d6 0x3b406c81210072)) (q (w 0x8ec064820d041e 0xe600e81410006 0xd0a032c1c30929 0x213c07e408586be) (w 0x1bd444c40a5834a 0x5060c887c70006 0x7c441a81010ae9 0x198c3354101811e))) (q (q (w 0xa4636981050222 0x9dc10682370c79 0x49414886dc8607 0xdc29a86db0606) (w 0xc0e21a86d300f6 0x1b6c148852d06c5 0x47436e857b01d6 0x10d436981250242)) (q (w 0x1b743cf8354868f 0x1b6c171864d00b2 0x32407480d90ad6 0x8341d681450a3e) (w 0xc0c1a3827904ee 0xb8e36c86e90da6 0x18e03180c90999 0x5141d6807b1075)))) (q (q (q (w 0x1c40b2430381b2 0x6cc28f84a30756 0xc0c0318371006e 0x10d437486d707f2) (w 0x592031c6d3051a 0x147c25180710116 0x1c61b880370366 0x1c41b0856b0999)) (q (w 0x52038c6d30dae 0x22c1d6820d09fa 0x1ec06c802f028a 0x1b8c03186dd00e2) (w 0xa2c1b3828d086a 0xa42031c6d3050e 0x6cc03d86db0a6a 0x49413683470dba))) (q (q (w 0x1b4c21a82e300c6 0x18e0e986e90db2 0xf441b9852309a1 0x15ac29a80590caa) (w 0x1b6c0a280c901b2 0x6cc29786df1156 0x182410784210cd6 0x138c26740718da6)) (q (w 0x22c3fb83ad0ad6 0x18c36986d900e2 0x17340cd852080e3 0x65401981890a7e) (w 0x15ec1d688a90482 0x48408e826f0ad6 0x83c0d98071024a 0x18e36c86d300c6))))) (q (q (q (q (w 0x1b7c29a82ff0be1 0xcc03d888706a2 0x83c45482af0366 0x118c0ce815e80e3) (w 0x127c1c086e70892 0x74428d8061052e 0x1bac12c8367104a 0x6940bf864d113e)) (q (w 0x904122824700f6 0x1b8436886d30d52 0xde433586ed0832 0x127c412851a82bf) (w 0x130c22486e7092a 0x18740af820104e2 0x13242ed87a704ce 0x16e42db87b50a9a))) (q (q (w 0x1b6c1bc83fd0b7a 0x1ba43768419061e 0x19ac03882ad0dca 0x15ac2bd83ad0222) (w 0x49408e86dd0242 0x7436986d1020a 0x80c0d8803a80e3 0x11bc01a835100f6)) (q (w 0x1e7416e8403032a 0x15ac2bd83ad00e2 0x1b443698121023a 0x1b7a01ac01d0dae) (w 0x119201dc569082a 0xfea038c6df0a6a 0x1b242d485b50c66 0x17b41b583790192)))) (q (q (q (w 0x57e20c86e30dae 0x19ac0af83dd1261 0xd8436e80710296 0x193437686d30976) (w 0x15ac07686db0192 0x1c636880e3075a 0xafc36f8535119d 0x7c1a88353088a)) (q (w 0x1c437488ab00b2 0x3b42b583ad0db6 0x1b4436980c901c6 0x540c585ea80e3) (w 0x15a400886df09fa 0x105c13d830b03b6 0x22c1d6807f041a 0x1b4c0388911028a))) (q (q (w 0x4636886d70dc6 0x51404585090759 0x440a380d91222 0x1b6436b8063006a) (w 0x4600e86d30da2 0xd6139887503fd 0x135419d83850e3d 0x14fc11d81ff012a)) (q (w 0x1f9443b81f305b2 0xbdc00f82b305a6 0x38c076876900ae 0xbfc04785e90192) (w 0xfe413f82bf1126 0x1c630e80be80c7 0x201c08283ff0f6a 0x121444982ff00c6)))))) (q (q (q (w 0x63c3ee808c80ff 0x1c4a045c8070ff6 0x2234045821f092e 0x22e04785e9100e) (w 0x79c0f984e50e25 0x22c3b48057003e 0x23c2f4848500fe 0x79c3b440579126)) (q (w 0x23c2f4808b0eca 0xbe40c787fa80ff 0xdfc3b48713100e 0x23c2f4807f07ee) (w 0x22e28782f880ff 0x854390824f052d 0x8c4173853103f2 0x10cc05a81b30fb6))) (q (w 0x22c358870b025a 0x146428d82230742 0x1534264861d0266 0x4141ff85bd0f6a) (w 0x17a41fb8769100e 0x9fc141812f011e 0x57e1fc889305fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,68915929865478614002499726),(6,1026919682631073931),(8,1425486),(9,107214665932886),(10,1117019163707097185),(12,1491103),(14,158),(15,114363102224523),(16,123708749971630),(17,27808651527896491276943374),(18,126455515504777),(19,851283146058317978),(20,1089990971020664967),(23,69823878640316744065187990),(26,3793251356038272608733445368184974),(27,14429921439),(28,1121499123834839191),(29,783712655214616667),(31,102816485294234),(32,2170458015767001613514229202255889),(35,1094492919300546707),(36,1032515441575152628214060523546),(37,76472970648196653763518603),(39,8486466158036507517062),(43,34564126802334719341047263800414928925),(45,842269348727087243),(46,1008926175781945437),(47,3166841946425577600608726120151796729356886022),(48,85837127803408787347546131),(49,38884138130468839907355921796335108187),(50,1062978719843836079),(51,990912328638914707),(52,34760196396652087829258262),(54,601709588411321238805166506118),(56,1855551773134782493),(57,1058442681200550027),(58,184174707966032),(60,1040432681274720431),(61,1515673),(63,62871780396262182586499162),(64,562165413741641321675455296180960576946210),(66,1504245710948802574),(67,70730646913613845308473515),(69,71031291808897981134061710),(70,932341341542989959),(72,8412683685340961161351),(73,8523364137141049614495),(74,1753174),(76,100067639132328),(77,13651153631026661310546),(78,8375664084311025746090),(82,68915671633577930871070874),(85,534855082268526168386226962446),(86,6899798441129537486876),(88,103366643605651),(93,9150427321111833264248),(94,1094495120471548039),(95,1711436585058926621),(96,1058448728715944075),(97,71032730812578761746538634),(98,1121521114201645228),(99,1094495120404078731),(104,968370137823658119),(105,599232500292500697545736077446),(106,3579082725451138416654),(107,571966081029748775686446374972),(109,66196141802114400809312278),(110,56523739197617068433391750),(111,990912328102273183),(112,8080642278820653785222),(114,1139513522210095258),(115,69521167570066619963170950),(117,64986662715332832934453383),(119,1022435325195247754),(120,824246153117777944),(121,10403111055),(126,1026919682631098536),(127,34760011924706101771681818),(128,512563700040256549024015990862),(129,7416487435122425118868),(138,6899906537418346700947),(139,1121523315976298665),(140,68915671624569631903293579),(141,68916852234211894783967389),(147,8634062628076712738963),(149,9150625516330419536014),(152,101167351849095),(154,3225274543752966592563240613109839),(156,121508719665298),(157,68915745411550324989280394),(158,37222805957337297256416767353769615374),(159,599227965676834873488390185106),(160,571996610354788220889556443309),(161,3579082724901046591502),(169,8966158060200966676649),(170,8670811988390866796691),(172,80273610948643),(173,1035926881885814886),(174,1089970077414260850),(175,2620643849521703866082283275144548332821782545),(176,873790146729820294),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,14905419600110310195234),(181,74960558977053760920043654),(182,8966104026349407748235),(183,37783396492986990253547545),(190,1026919682631073959),(192,1058472370967634059),(194,1139539913509134509),(198,9150625516331694743727),(203,8560329705974331457736),(204,436897547668733966),(207,75264303263144142135746731),(211,284758551601733291994249576486),(217,118209782366367),(219,1058442130840871051),(221,1058442131310518414),(228,8486326530506415587471),(229,1053944579064430763),(230,1053937981860438154),(231,1139513521673158810),(233,16979968096),(235,184172224643120),(236,1026919682966642856),(238,1099011913835569335),(239,1067478468093370536),(241,7932924206644854997131),(243,986402681496264843),(245,623978908149531051570102501518),(247,15052993570294656000066),(261,202317119479825),(267,8929066404872709161106),(268,8929264565456276480169),(271,8633913992245169733770),(276,1040449725516931207),(278,1657393389530382384),(286,6789226075725204021383),(293,136351858401432),(294,29233199622594050368839034432271001131323530289158),(297,8633913992795529773222),(298,297135834677144667480610062360),(299,1053944579802652841),(304,1612355193965133894),(305,26599578134329822517215302),(306,7932924197847889485967),(307,3449203),(311,8966135553199758000274),(314,16644513965),(319,936862535235526815),(320,1544801199621603384),(322,100617260621977),(329,4612172460519363936285),(330,529894860848465752559216279638),(337,73148646149317538956542123),(342,16242229475),(343,1094477526137757831),(344,529894860848465757507018604630),(350,12765628834750780792858),(352,1058448728716075162),(354,1040432681274704047),(357,111829881547431942942285874),(358,133056142303399),(359,581900129672843494267743715462),(360,3514715),(362,1040455771153162409),(364,981902380739747986),(367,1139544311555612853),(368,963883583378350214),(370,1135041812513849524),(373,15101018236),(374,4908885398647324667572932530233478),(375,576949579437753854169768378502),(376,68915671633582329186009230),(377,103916131229862),(378,1094498968963309715),(379,64685206127272410331078795),(380,1058448728514674830),(381,8929061902373466005673),(384,2028466290842674116885172300431366),(388,12175328519691929477130),(389,9298001285247925452954),(390,16242262243),(392,309521584070549423609117614102),(393,8634067138824709456011),(396,68915671629080378624761991),(398,13356005718149586182223),(399,8634062630277010899082),(400,38884584370724171464149310769110007942),(401,1089988771796639890),(402,599228872333896224760591335446),(403,1099011912292032595),(405,9298001287996704522394),(406,103367400792108542871592982),(407,56523739179598271608963206),(408,1089990970954113170),(409,188030850195478),(410,76170997447705630625464474),(411,824256049930616982),(412,1121523314097250473),(416,58639802135330033620893830),(420,14905419602859089215513),(421,824254950418817166),(422,1121496924475826199),(423,842274297670262931),(427,1121524412602171542),(428,9150413823508432994401),(434,1544801199554494520),(435,98967724851368),(436,58639839069354977142194310),(438,182),(439,846824135369770964982606528599),(440,14429831319),(443,468427693735141424),(449,4612167954170353262609),(450,34760011924705551143452694),(451,1022417731398590602),(452,73148683042805687247913099),(454,569518917071996022524854132870),(456,7158160955549053804682),(457,19948530528354027813552134),(458,1612413472376414278),(459,8634098644228005576842),(460,13208332681419566997542),(461,1058470169930997930),(463,73450656238788712510881960),(465,116010826260627),(466,599233709255209296722970951818),(467,828762947891486873),(468,1117010367815549017),(470,113810124980367),(471,3449191),(472,4464575984982540206105),(473,990912328639307915),(474,1094475876803010707),(476,480377259350914093897645138054),(481,8486186877131357364311),(482,69521167673662056447795350),(483,74959009283906837427200087),(489,986402128519151755),(490,842270998598467723),(493,123706736369680),(495,1117015867252736089),(496,8929210537655118815371),(497,1040455771018895529),(498,977398780709625990),(499,7932942225441410891910),(500,963872585040011353),(501,8412728726839155589314),(504,4908912641489139218137072927146134),(507,1058460275534192779),(513,69822624248208381566926986),(514,69521167655635011876503686),(515,1094478076094898315),(521,6899884020519520125071),(527,7158160953350030549130),(529,12322888955985366491143),(531,76170628665970734161887404),(532,9335079443522806939842),(533,8080547694432385982598),(534,3481963),(535,9335147005211651268781),(536,1540347076876484630),(539,73148092724462484783751307),(542,8523413676186657964167),(545,1558357077675171922),(549,14942159955973048975366),(551,15089733908562725388294),(553,14647012050793696149510),(554,599233709292125307270466224332),(560,981886983818158173),(562,37783175050993312446734358),(564,40213893525861085607136952157747953686),(565,7158178974346951868550),(569,1117015867253014617),(573,19949194714727321077628934),(574,8486466127797655748697),(576,8671005660219421614219),(577,133050571571249),(579,235851754471512),(582,3514653),(583,968376736504209567),(593,968376736571383955),(596,1094503917571096746),(597,2535590911371942650288074146512930),(598,56524034363530048621887623),(599,1121529911972389045),(600,3547417),(601,12765561280205473161227),(602,73450729886136376067539078),(603,202317387923473),(604,873795096478441611),(607,8929174493463661822102),(608,96768768655499),(610,1121523315976364201),(612,3547421),(615,69520134534379144305860742),(617,34760233285634986286137366),(619,7158178974346683605145),(620,68915671611061580860604555),(621,12765709902292852555850),(624,1135011021960085660),(626,6899906535768877908119),(628,12765664862997775466522),(629,1711489367120257131),(630,58639802162356030840946826),(631,1044962118284206215),(632,3350811),(633,986391685037965471),(634,40213589250093881487463612610918867078),(635,80273610948675),(637,7637794315864481456267),(638,1121496924475957398),(641,73450766883216111613165715),(642,1040455772025577647),(643,1035908187906162790),(645,1089951383434608754),(650,8929061901822569209991),(651,986403780672512147),(654,7932924197847889428614),(655,968374535870169230),(656,1094478076094898346),(658,1058449279075737739),(659,4464575989930946658329),(660,7711635292468659544086),(661,1062978718233223341),(666,1008923975953350745),(667,8486466158039661658246),(668,702641815480746012),(670,1053922586415644778),(671,15705358563),(673,118211527385238),(674,873796744135131270),(675,56523739179598271273353350),(677,1121529913046130869),(678,3547457),(681,1044962122311065775),(682,37782879880570134554337340),(683,8633913992245169840270),(689,31133418919791602235465750),(691,2332742054721546701969483549163546),(693,824254399991963786),(695,58639691477383589835980938),(696,37783396492986990253768733),(700,1711436585663029340),(701,95667310641286),(703,7158151948349799022735),(704,8486470663288824971398),(706,1040432681274695830),(708,963850593868234838),(711,3579082731499056414794),(712,127008761258150),(713,15052993570294320398402),(714,58639839069350577686372486),(716,833262149740863630),(719,3481935),(720,3514703),(722,1058449279075721355),(723,7637780809464249835658),(725,9298167934925336166493),(727,12618036865563303231567),(736,102266662387880),(741,1094477526137757862),(742,9334903784443359903912),(745,8929264565456209174663),(746,7158124910807975280774),(751,116009685147786),(752,3416427),(754,32342381650910976496189482),(756,113812541137055),(757,842273746773524627),(760,3579078226249221644314),(761,103367400792108542938767439),(766,824246153117778006),(768,3383667),(772,1094478076094898330),(774,824250001677009043),(775,986391685037899935),(776,73450729886136926427529384),(781,106696226868557072286023736),(805,684627416971264024),(807,8929206034604978520210),(812,73146875099735434166681735),(817,34760196392146838866862106),(822,1058470170803388525),(827,87421509361679),(828,68915560944106289157628051),(855,100065357152390),(857,102264380407942),(858,1094475325906346131),(861,927821796849270862),(862,963869287847886934),(863,981864992377716826),(864,1008886590141939808),(869,12618090910408166268998),(871,1135006073687965820),(893,36573806468986317968965654),(895,3800466176732373311510),(920,932356186829086879),(930,1134987379708313724),(948,58639654547857848767987850),(954,129206173802669),(969,1094495120471548102),(970,11678122033),(972,1504255607157899334),(973,7158165463547197513866),(974,1040445877024710791),(977,27808651550416138681237526),(978,3514721),(979,3449209),(980,3383655),(981,3088753),(982,1116988371072901145),(983,1117019166458323040),(985,2974031),(986,3383643),(989,8966176068551893532811),(992,123708950929547),(993,1035947225669755014),(994,2028448957264014187371642338213922),(995,8523413693231168536710),(999,3449175),(1000,3383639),(1001,3023183),(1005,1040432131183337622),(1006,6899906536318566621334),(1007,2892119),(1008,3416445),(1010,932341891634380959),(1011,56524034363536096271450254),(1012,824246153319178382),(1013,12322888959833724805134),(1014,1657381842778980369),(1015,133606032556210),(1016,16309330098),(1018,986391133402873998),(1019,87420772114510),(1021,842260551895662682),(1022,788217356300238987),(1023,842269348257251467),(1024,14430003350),(1027,932341340804694166),(1030,3383631),(1032,2842967),(1033,8412526042313250930856),(1035,2941271),(1036,31435871735624143372337174),(1038,1040432130981970062),(1039,13355924648408021327914),(1040,8929260079443331440723),(1041,842269348726947979),(1042,138550143320125),(1043,15503745190),(1044,1612355193964904486),(1051,1035923583082487942),(1052,56524071293057438420385926),(1054,3481969),(1056,1117010367009792089),(1058,3383659),(1059,124806650757288),(1060,846779546565034131),(1063,102816753819802),(1070,8412557571359201657000),(1075,32342344757422828875292686),(1076,14020088512500852293692),(1077,1089984369185931345),(1078,129207784038539),(1083,96218677321870),(1085,986391134678106271),(1086,14698438810),(1088,1008893738108371040),(1089,1711436585058926652),(1090,101716571013289),(1094,114363102093451),(1095,8412728729038447247554),(1097,936862535503962271),(1098,120410617782426),(1100,6862977020473640075402),(1103,113643639274792352479641625),(1107,8486326530506415587462),(1108,1094477526070509718),(1109,1094477526070542490),(1110,1103503417425625244),(1113,1094495120471548054),(1117,1094498968359362743),(1120,127007620407462),(1124,1630371791766306890),(1127,3579064714900986707990),(1128,32342381650910976496230442),(1129,134702725243050),(1133,1013413832088191132),(1135,3579082731499056414746),(1136,1099011914909311159),(1139,1589814654229102662),(1140,3579064711052628934726),(1143,193520556769359),(1151,193520556802127),(1154,226505905635408),(1155,544992186270875673),(1161,16308920494),(1166,3514711),(1170,109413756493959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e02f81f70499 0x16f400b854d0992 0x47432f83ff0baa 0x1ffc403814f020a) (w 0x1dec363873900c6 0x23c2f4815f0e3a 0x1fc44982ff0506 0x1da4045406380ae)) (q (w 0x18c321863907ee 0x15e04785e900ae 0x1da424081c51039 0x18e04785e901da) (w 0x47c05a81b30641 0x17a43b488070baa 0x6ac11e415f811e 0x87c0dc827103fe))) (q (q (w 0x201c0c7808d03e2 0x62604785e90ed2 0x17540af80b50fb5 0x17a43b488070312) (w 0x8ec01a415f811e 0x4840e084fb10ee 0x15a01ac7ff0202 0x4400e836d088a)) (q (w 0x2c047803480af 0x25415f84308017 0x1cc420480c90fa2 0xc5c1e985ef03c6) (w 0x11840fc822d0246 0xd4c00586390e3a 0x104400e836d0022 0x79c0058712806b)))) (q (q (q (w 0x4400e836d006a 0x4400e836d02be 0x1214222807e806b 0xdb402b8419006a) (w 0xd60978011003a 0x1da40a5800b0cdd 0xd400e808f0bd2 0x57a02bc01106da)) (q (w 0x19bc3ff807f8116 0x23c01a80570296 0xd6008836d003a 0x1f04175808f00fd) (w 0x2c1754057900e 0xdb401a80570ed2 0x4400e808f0bd2 0x70427284fa8017))) (q (q (w 0x17a41b687690242 0xd6008801d011e 0x15e39885291125 0x14b438f84650e45) (w 0x8ec29f801504de 0xc5c0f9881d0e26 0x2541f4805700b2 0x1da403180350e2a)) (q (w 0x3a407180ed01b2 0x23c2f4836d0192 0xd60058011003a 0x9140d58225073d) (w 0x63c0f885151132 0x43408985a70baa 0x201c04785e9021e 0x1614001804e80af))))) (q (q (q (q (w 0x15c0ab807b0b4e 0xd6202bc719100e 0xff41b983c907ea 0xd4c21d85c30f6a) (w 0x2234389805d02ae 0x2442d380e1021e 0x1c6438a8057006e 0x15e0478807020a)) (q (w 0x23403d82710479 0x4442ea8157031e 0x201c02b87ff023a 0x23c2f4836d006a) (w 0x2e0058011003a 0xd602a881d009d 0x64400f809f03e1 0x234c192401f903a))) (q (q (w 0x14b428880950b56 0x1ebc40c404f8a96 0xf7c00a87510eda 0xad416c8007009e) (w 0xbdc15f87c30566 0x27c0bf823904fe 0x1f940f982ef03f6 0x14dc17f8059062e)) (q (w 0xd40a8801f0a7e 0x3643b480630292 0x32407480e301da 0x1e047834b0bd2) (w 0x7e25c809f1119 0x2d42f881b307d1 0x10ac440866f0e26 0x4140c7854702c2)))) (q (q (q (w 0x13e30685d4806b 0x1f7404383150259 0xd4027800503e6 0x17a4047880705fe) (w 0xbfc01a804f05b6 0x13e2f4808f100e 0x1e743ed80b50ba9 0x27c449827f009e)) (q (w 0x5240a6815103f6 0x1c403808f003e 0x6cc29b404f8bd2 0x58401a80b505fe) (w 0x13c0f88191031e 0x5440a68149003e 0x23c0058007100e 0xdb4008801d0bd2))) (q (q (w 0x47425685d4800f 0x441b6870f0e4a 0x740a28007003a 0x1c3c20980108017) (w 0x4741068245000e 0x1c3c00580890d76 0xdb4008801d000e 0x1c3c008801d0ffe)) (q (w 0x208c387400b800e 0x3a407186bb0fee 0x74008836d0016 0x4840e084e5000e) (w 0x2c07480e30d76 0x441b680070e1e 0x60c1294007803a 0xe4121400b9026)))))) (q (q (q (q (q (w 0xcc01888a8803f 0x29442387ee8067 0x69410788ab03b6 0xa9c45d40358456) (w 0x2c4027c16302ce 0xd430440558a42 0xd61078241048a 0x51200fc01f047d)) (q (w 0x176044805781d2 0x4dc4564063824a 0x101c02a407f881a 0x21e22d81de80ab) (w 0x1b4a046c1210159 0x1407340918b9a 0x8e0118006813f 0xc4a056c005099d))) (q (q (w 0x4941c440b18766 0x4060a1800681cf 0x72096c867000d 0x158c0034143865e) (w 0x62637d800682bf 0x1a0cdc6ff000d 0x484176419d8ace 0x77e09084d883a3)) (q (w 0x10da0f3c4f90029 0x47409f41f78252 0x77e04181de827f 0x211a06bc41501ad) (w 0xf520fdc28b050e 0x14bc3b541298252 0x1944128872083ff 0xe3c10984d48407)))) (q (q (q (w 0x8560d183368427 0x88e40f87b30689 0x8b633782830e45 0x21e24980870939) (w 0x1f6a118c7b51209 0x111c15684c30402 0x1d43f5423d8976 0x23bc3ef85ae80eb)) (q (w 0x101c0e68520849b 0x94e15784b4849f 0x982136c0370039 0xb82139c2c70892) (w 0xd7c25b40338066 0xaa4152849c84ff 0x2bc3ed42878386 0x79424d40af8422))) (q (q (w 0x14bc3c5421189c2 0x123c23e8571051b 0x91c0a5867d029e 0x47401a8787069e) (w 0x1c6c38086e5003a 0xa4429887888523 0x13cc11588da8523 0xd4148876309ea)) (q (w 0xd3c08e820d028a 0x1c0424787370a0e 0x1c6c372814b0ffe 0xa0c02f4291803a) (w 0x1324146805f8832 0xc1420085bd0a9a 0x1d8c4108785020a 0x18c454808b028a))))) (q (q (q (q (w 0xa4400b818f0112 0x544320814b0cfa 0x1c36187350eee 0x53c32e848f0eaa) (w 0x1c0400e871b0dca 0xa46286801e851b 0x2172053c0a708f5 0x116412182450362)) (q (w 0x1a125c2430496 0x1432c42a5867a 0x2dc0598034800b 0x2ce10788bb04de) (w 0xf3205bc5e10639 0x14e2137c38f0a06 0x512169c0e301d2 0xb66044818f0fce))) (q (q (w 0x16540ef81c1004d 0x77e1e1876c804f 0x19ac326816f0dd5 0xb6e43486ea82df) (w 0x174a16ec4190aa9 0x14143e3803105b2 0x211403842e38322 0x1c743378461103e)) (q (w 0x20c40e81b50382 0x1c1fc80e902ce 0x64418686b5088e 0x35c38a4071803a) (w 0x1c7411682690a62 0x22a403d82570412 0xc3403885850fb6 0x1c60c88513000e)))) (q (q (q (w 0x2240f683b90139 0x1c7c3cd82f90386 0x644038844d036e 0x1c6154836d003a) (w 0x15409082f30615 0x7445480e90ad6 0x179206bc6d3041e 0xc2c0da8233064e)) (q (w 0x7420381211156 0xb9e0038305041e 0xb9c2bd811d00d9 0x113437380d7032a) (w 0x19ac36986e90832 0x74154844700e2 0x2ca036c36d0a26 0x1b4c374820f0366))) (q (q (w 0x3f410487da80e3 0x249421e803105aa 0x1c19e87c70282 0x154c22c85050322) (w 0x506136809281af 0x1f6c173c22503b1 0xb401882d503e2 0x5043e38925087a)) (q (w 0x644282855308b2 0xfe41b6806d00e2 0x1b6003833d003a 0x1c19e814105c5) (w 0xc4286824a85d7 0xcf4238846d0f8e 0x12ec17586d3000e 0xc603d806d003a))))))) (q (q (q (q (q (q (w 0x1b6c1bc85550dcd 0x144c412866b0832 0x15ec08e832a8497 0x8d412582ed8182) (w 0xbac3698031032a 0x144c00e806d0976 0x15ac41c4031800e 0x71c1cd885c85df)) (q (w 0x65417780c10a4a 0x1f1a179c6e30316 0x1c19e8471124a 0xbdc179824a85ef) (w 0xbac36980070062 0xc600e806d0976 0xf3c1f683ef02dd 0xc1409680ab0dbe))) (q (q (w 0x2ae3358419000e 0x18d405582f30dcd 0x6541f3806b04ca 0x9b407684a30486) (w 0x7417586d30062 0x193a018c06d0976 0x3b42518243059a 0xb4422140ab84da)) (q (w 0x130c29286050eea 0xbc0ca820105de 0xbb2096c2430482 0x1b4c00e8195046a) (w 0x127c29580c482df 0x227c28d82ff0dd6 0xb44305861d07f6 0x80426186050c02)))) (q (q (q (w 0x1ec326816f048a 0x115c223812d048e 0xc343358419104a 0x1b4c05586db06f2) (w 0x144c00e84bb0062 0x134a096c06d07f2 0x30410080390f5a 0x32406c856b0c9a)) (q (w 0x1b4c05586db025a 0xc34223801d07f2 0x2ae03684bb0062 0x7d4390819f03d9) (w 0x15343058297113e 0xde411e86070c02 0x91c11680950ca2 0xc340db838700f6))) (q (q (w 0x4b6289801d0976 0xbe42f5808902cd 0x6dc3cd8387025a 0xc3405581910282) (w 0x12ec00e80310552 0xc600e801900da 0x592036c30d05d5 0x5540db82f90112)) (q (w 0x9c20f40ab8582 0x83c45580e90fe2 0x444055806d1152 0x87a013c191104e) (w 0xcfa096c1670112 0xe4c27882c903de 0x168416882bd0216 0x207c1ba837b0bce))))) (q (q (q (q (w 0x20c40e81b511a2 0x35c223812d007a 0x1c7403683050d6a 0x1c5c3588191000e) (w 0xf60a080950e16 0xf0206bc44d01ad 0xc1c1c982c9019a 0x247416883fb07fa)) (q (w 0x59c11e80a30c0a 0xbac2e98379070e 0x1ec32880d70e3e 0x25401e81b70f36) (w 0x209c01386b10e16 0x4bc00381910282 0x3341838392807b 0x1a42c788df0196))) (q (q (w 0x14d4243406986f2 0x207c0a585e70dbe 0x1c40d981b5088e 0xfe425d89131156) (w 0x1b4c0888147000e 0x6f408c40a38dce 0x128c017840302e2 0x1a2066c26d01da)) (q (w 0x52c085c6df0a6a 0x4bc00380350dd2 0x51c32686a90daa 0x46636d86d30222) (w 0x1aa436a810b000d 0xc42085c6db0c9a 0x42c29886eb04a2 0x28a085c6db0c9a)))) (q (q (q (w 0x15ac08586e90f76 0x51c06681190192 0x1b5c37186d30222 0xc4097801d007a) (w 0x52c36f403d86da 0x3360a587148147 0xf420a80a3004e 0x9e00e803106da)) (q (w 0x15bc122821505cd 0x1c3438c81f303e2 0x1acc0748089031e 0xc600e810d021e) (w 0x743f480570d65 0xd7403a403d8062 0x33403ac007082a 0x22431c8405012a))) (q (q (w 0x7401e806b00fa 0x9c38d8007067a 0x1ea41ca403d8dde 0xbfc0db81c5093a) (w 0x10e4474871d0b86 0x18e41f4835d0082 0x1ac40978149028e 0x105404a82c70e16)) (q (w 0xf40f1814b0e2a 0x1c38d86ef0062 0x11a2018c027003a 0xe405583df002a) (w 0x9ec06482010476 0x52c45581470ffa 0x444001800f0382 0x52c3604015891e)))))) (q (q (q (q (q (w 0x4540be403d882a 0xf7c27e825903d2 0x4f4106834f0bd6 0x1dbc3a887710ed6) (w 0x106044806b0d82 0x18ec034c3d900d1 0x1d4322862d0c62 0x4bc04a8415000e)) (q (w 0x1ac0a48147091e 0xc40888035028a 0x52c0618041003a 0xcf401a8145055a) (w 0x9c00a848f000e 0xc4088814707f2 0xf41c24041803a 0xb1c29e850b060a))) (q (q (w 0xe1c2fe80c30166 0x10406480e301d2 0x542478007067a 0xfe400e80270062) (w 0x1054034850a807b 0x56427b86c10166 0x3a41c380f10bfa 0x7400383f901c6)) (q (w 0x1d606e827a8083 0x105403480350f0d 0x1d54003876d0082 0x52c01386c30e6a) (w 0x5401e81470cba 0xc4088836d091e 0x9c00e83f9025e 0x8c33b87a2802b)))) (q (q (q (w 0x1c14182dc8047 0xd1405b859a8063 0xb1c224814500d6 0xf600e8007060a) (w 0x106122818f0285 0xc2034c2c70709 0x2cc29e850b06f2 0xfe41c385fd0186)) (q (w 0x38c2478007067a 0x7aa018c01d01d2 0x4841b4827b0476 0x3a400780830382) (w 0xc4169400f803a 0x54289801d001e 0x181416883fa801f 0x14f41658379060a))) (q (q (w 0x83428385890a16 0x5ec09d40318402 0xc413d830b04ee 0xfe401a82ad0186) (w 0x742478007067a 0x30c01880408147 0x4740a181671152 0x1c19e83f90146)) (q (w 0x742478015004e 0xc620c800f0a26 0x3c01880890959 0xc40448145003a) (w 0x19fa018c00f003a 0xab434080c3007a 0x1ffc19e83f9006a 0x19f400e848f0cea))))) (q (q (q (q (w 0x137c05340a3800e 0xf0425e84c30086 0x1f3c1338345103e 0x16e42db859f085a) (w 0xde418284490802 0x22a404586810cfe 0x23400b818f0112 0x19d416380a3020a)) (q (w 0xc433e86670ce2 0x1c247800f0ffe 0x6400a8027003a 0x14c4101400f803a) (w 0x54447f8714802f 0xe0c31386390f4a 0x19bc00e80071106 0x3c11683f908c2))) (q (q (w 0x112a018c0150a26 0x17c12481690212 0x108c14b8479094e 0x7e43f6827f00c2) (w 0x53c31c865106be 0x1e9447f871502a2 0x1534264880d107a 0x18a430e86250c4e)) (q (w 0x1c5c358801d000e 0x139c0b4405f8e16 0x23623b84790b26 0x17ec2a68349052d) (w 0x112c227808d0416 0x12ca046c1f9000e 0x184211808d060e 0xd7c24685a105a2)))) (q (q (q (w 0x5c14b4061800e 0x19440fc80610b0e 0x740a8814f0c72 0x129438587170d62) (w 0x17c28c851b094e 0x11e41108254802f 0x1fb407a829708ea 0x1c31c815703f2)) (q (w 0xfea030c7170d62 0xbfc23b84790956 0x7140fa849906ee 0x96433c856f00e6) (w 0x194410d89070e42 0x6ec0a6834b0b82 0x1ed441e806100fa 0x173c2e185c90a9a))) (q (q (w 0x5c38a88ff06b6 0x146c28c849f094e 0x1c6c00e800700be 0x1c2c35886ef004e) (w 0x1184337870d0e32 0x54289822d07f2 0x3e00780310e3a 0xf0200ac14f0751)) (q (w 0x13243e7813301ee 0x3fc1fe85bd0b6e 0xf1436d401786f2 0x1c19e837306f2) (w 0xb0c03583428063 0x4140838301028a 0x137401883fd07f6 0x1ed43f084230a32)))))))) (q (q (q (q (q (q (q (w 0x10ec2e185c5101a 0x53436f863506ba 0x36412986e9029e 0x1b4400e800700f6) (w 0x1b8436980270dca 0x106428988250d52 0x1b9a02fc00f0cd6 0x1b6c14781a70a4a)) (q (w 0x20dc2bd80d302e2 0x4c4100820502fe 0xc41208243015a 0xcf400e83f9028a) (w 0x1b4c37286d1000e 0x19b428d40318976 0x16a437387e1038e 0x8c1e082ff060a))) (q (q (w 0x15ac36d82c706f2 0x7400380c906e2 0x209436986e50da2 0x3c33584190a26) (w 0x18601384bb055a 0x1ce02882110a49 0x18d43ca81d70109 0x1b9c039857b00ee)) (q (w 0xde4011803d05fe 0x91c13686db058e 0x514018806b0392 0x12ec1568061015a) (w 0x1b94368801d000e 0x144c41286d3004e 0x8e007866b0832 0xd429f81c7083d)))) (q (q (q (w 0x1b4437480711156 0x8c018c6d30dae 0x3c013801d07f2 0x1b6c2eb83988047) (w 0x111c0d9804902fe 0x1ba403889131152 0x9c372800707f2 0x15ac08288250cd6)) (q (w 0x7436980230242 0xf600786d10a26 0x5e00382c7002d 0x5c36d826d01d5) (w 0x474090857b007a 0x17c3268023020a 0x7433588250832 0x9c37286d10a26))) (q (q (w 0x147a00bc00f0da6 0x3b404f80d30052 0x1b44003833d0db6 0x8e01884bb0da6) (w 0xa600b800f0075 0x30413e803905b5 0xc143f086e70b4a 0x15ac1e080690b52)) (q (w 0x1b9416386d10192 0xc40118379000e 0x3c36980170222 0xa41fc801d004e) (w 0x8c1db80290232 0x1b4436980170222 0x741fc8027001e 0x5e3e987ec801f))))) (q (q (q (q (w 0x153414b827d06d1 0x1d6412387eb0b46 0x1b4247834f0f0e 0x142c435811d0e0a) (w 0x224041807d0e96 0x9e39e806b011e 0x1c1402b873d06d1 0x151c2f5850a8053)) (q (w 0xf740c4403b8ffe 0x120c013403d84a2 0x1c1420f814500fa 0x1cf437482c10252) (w 0x3c3b3871f04f6 0x912013c01d0f22 0x1c140e08183083e 0x39407e801d0dd2))) (q (q (w 0x9dc13d81db004e 0x9e38f873d0efe 0x1c141b480890051 0x1c7c39e801d0dd2) (w 0x9c38f826b0053 0x224041850a8093 0x1e3c01e866080bf 0x7c06480d900c3)) (q (w 0x17c02b85990076 0x1d64055806d0f0e 0x1c14247820d0306 0xa2c00e815d0dd2) (w 0x1cf40248279044e 0x1e1a024c0270e3e 0x32406c803900c2 0x1d6402f803b103a)))) (q (q (q (w 0x1c14247820d00c6 0x1c7c01486e904d6 0x1e440078767004e 0xb62013c049003a) (w 0x1ba4382850b01d2 0x1c7c05a801d0242 0x3a40204029804e 0x47437487050a16)) (q (w 0x9c38f801d0242 0x104406a40278052 0xa6207840b05fe 0x79a01dc0d90b09) (w 0x11ba024c18f0322 0x1f1a02bc1ad0346 0x5c042405f811e 0x10342758278802f))) (q (q (w 0x232424482ff036a 0x17400e40618942 0x1a603e814480bb 0x1c8a038c1f70749) (w 0xe2c0134073801e 0x23e1048026811b 0x9a04fc4d1004d 0x12ec17240a3889a)) (q (w 0x2de25d830c814f 0x9a066c4c7004d 0x12ec19140d58996 0x39625d833081bb) (w 0xab2075c20f004d 0x22ec01340f78976 0x3fe489802681fb 0x9a083c7bb004d)))))) (q (q (q (q (q (w 0x12bc01341099152 0x4361da80268217 0x1152087c793004d 0x12ec2e941158976) (w 0x4a630880268233 0x9a05ec0bd004d 0x2384013412f855e 0x4ee2e580268267)) (q (w 0x9a09ec1dd004d 0x22cc01340c7818e 0x51e16f80268283 0xdba0a4c4a9004d) (w 0x12ec1f8414d8976 0x5760b6802682ab 0xbea0b2c4bb0431 0x12ec0fb41698976))) (q (q (w 0x4fe25d813e82db 0x9a0b7c2f5004d 0x12ec25f4047808e 0x34e25d80d2833f) (w 0xf820d1c4bb03a1 0x101c01341bb8976 0x7262178026838b 0x9a073c4bb01cd)) (q (w 0x12ec15141d19156 0x776304802683af 0x9a027c04f004d 0x1540134035806a) (w 0x78e25d821680ab 0x9a0a9c153004d 0x84c01341eb849e 0x7de129802683df)))) (q (q (q (w 0x9a019c033004d 0x9bc01340d781ae 0x1b625d806c840b 0xb8a002c4bb0009) (w 0x2bc01342098976 0x2ce0598026815f 0x1c2013c6b5004d 0x2d40a240718976)) (q (w 0x1c2205ac0e3048a 0x1aba107c6f9001e 0x123c00c42118a3a 0x20043fe81608427) (w 0x3c36e40d181a2 0x1cc38941618dda 0x8561ad88e880e7 0x61c0fe807d03e1))) (q (q (w 0x85e10e847a83fb 0xd6c040839d0b5d 0x239c21d42198fa2 0x11640cb421d86b6) (w 0x9c440e4197856a 0xbe405b421f8fb6 0x9260b387c68443 0x7ca0cbc457032d)) (q (w 0x1f1a0c9c0890326 0x49436e41f3816e 0x3243e881450d96 0x66446785c300d6) (w 0x92e008835b11de 0x11bc1ee82bf03a6 0x9740c581b10dd6 0x1ec32686d10db6))))) (q (q (q (q (w 0x9140ca857a849f 0x12c427856b023a 0x1b8c127836710ba 0xafc30d424f8da2) (w 0xf74008824b11de 0x1bac0e9824b84a2 0x1934025818b003e 0x93c01780d90ad6)) (q (w 0x93e36886e30db6 0x6dc04e811d0add 0x63405b81c30156 0x94e0c888270a5a) (w 0xbe40c983ad0491 0x17c09541938386 0x93c129801880bf 0x14f418286ba8257))) (q (q (w 0x41408e87fb09d2 0x7ce0e181f28493 0x14cc15980a70a21 0x15c0a583e505c2) (w 0xfc19a8847035a 0x2dc0b3811d013a 0x20c04482a50f8e 0xa940f9812b03da)) (q (w 0x183c107403f8112 0x83a02bc19103d2 0x5f402b822710f6 0x61c0c881e9032e) (w 0xfe09582a5007e 0x640c882210411 0x1b7a02bc2a5007e 0x1bac326814b0496)))) (q (q (q (w 0x62c26280d909c2 0x1c40f1885d028a 0x75c093860f10f6 0xcf436d86e3016e) (w 0x15c0b081250022 0xb40b340118256 0xb540d8846f0bd6 0x51442783670316)) (q (w 0x1b44371856b005e 0x584092801101ce 0x1aca008c12b00ae 0x5aa016c11f0246) (w 0x10d40ff40578232 0x4542138368813b 0xf6412640a780c6 0x1c39984d70cb6))) (q (q (w 0x1dac22c855302b6 0x115c22e813306f2 0x5e438c848f0d7a 0x47e3b0817502f6) (w 0x1b3c42287e100c1 0x10e429685c30b8a 0x104432d878107b2 0x18c08a84d703ce)) (q (w 0xae43b5811f024a 0x1c19e87330576 0x1df4224848f0d7a 0x1174099845b00ca) (w 0x11642a9815b0e32 0x5ec0ba817908ae 0x27409280a680c3 0xcf439982bb0572))))))) (q (q (q (q (q (q (w 0x123c22e8133000e 0x1c6422d845700ca 0x5d404c836700c2 0x18e00e817902f6) (w 0x1d84007852f0f05 0xd9c00e806100c6 0x5e40bd81750132 0x18e14083bc80c3)) (q (w 0xfaa032c0610851 0x184006409980c2 0x276030885c801b 0xba053c0610631) (w 0x184178402f80c2 0x47e030888e822b 0x12a08dc0610235 0x1840ec404b80c2))) (q (q (w 0x2e030800a824f 0x292095c06102f9 0xa8404d406180c2 0xa7426d409b853e) (w 0x14b43a140a5853e 0x109410e872e82b7 0x5ae14e829b0822 0x5d6464852f0e85)) (q (w 0x3bc16b811f0161 0x28c0468141021e 0x1bc414c8531031a 0x2c405784f681df) (w 0x3bc04c843f112a 0xa64298818d0146 0x1b54378808d0452 0x1c2c06481088133)))) (q (q (q (w 0x23242f187cf0666 0x1d0c0c680a30e72 0x1b540c8852f0a62 0xa8414c829d0132) (w 0x17840ba40998de2 0xa7414d82610bae 0x23240ad40af8542 0x2bc298873e81df)) (q (w 0x26604c87350e72 0x70c075887b0039 0x1b5437880990e16 0x194c1a6873e8133) (w 0x1f3c1ec83d70666 0x1e641ad859d04c6 0x1bc414f829d0536 0x3ac00380af8e4e))) (q (q (w 0x1c2c04c872f0de2 0x13dc18d8086821f 0x8a4051816f098a 0x21e378808d0216) (w 0x1604085c0ed0d1d 0x85208fc6f1011a 0xa7414d80bd079e 0x2f608780990e5e)) (q (w 0x2f419e811f021d 0x21c0778738817b 0x178408782a1017a 0x26439787990b36) (w 0x1a3a043c29b053a 0x1d0c0b5840b01c2 0x166c2f087391192 0x1cfc13087350452))))) (q (q (q (q (w 0x1e642ce83af010e 0xa6c14e80990e5e 0x43c04686f10542 0x31c18d8148817b) (w 0x2f4051816f09ee 0x1cfc13087350452 0x1e642ce83af010e 0x1bc4150829d0536)) (q (w 0x43c04680990e5e 0x3b40ae4087800e 0x29420a8230811b 0x7ac115802e8133) (w 0x23c0bb87db0396 0x1d0c1ad8098814b 0x1c298852d0e5e 0x1d0a04cc0870e56))) (q (q (w 0x21e043872b001e 0x1cba05ec10b0de1 0x2be05780c78a5e 0x21c37880eb017a) (w 0x8141cb40bd800e 0x69405181fb038a 0x38608480eb0482 0x13dc095828b0389)) (q (w 0x65407081ef028e 0x3ac12081a5010e 0x2f637880bd0212 0x17742d08799018d) (w 0xa6c05e873504c2 0x26439f82a1053a 0x3ac04380af010e 0x21e38580070de2)))) (q (q (q (w 0xa641ec84d70ca5 0x85437886d50e16 0x1c2c36a848f0e4e 0x1bc414e829b000e) (w 0x194a04cc01d0e5e 0x24740a783bb07ba 0xa7c14d809b0c0a 0x123c3938099010e)) (q (w 0x1bc400e86d50e16 0x14c4297873f0e86 0xd5c23640878132 0x1de03b81448133) (w 0x9a204dc373013d 0x91404fc07b044a 0x1c540a88638815f 0x11d4126820b017b))) (q (q (w 0x16b441e8379003a 0x31e38d80070be6 0xfe4070c52d00e5 0x8b2063c0c70e42) (w 0x16c42a682970a5e 0x14043d5820a81df 0x1c390820308ea 0x53c31c85310217)) (q (w 0x43e38d801d02a2 0x33c04b80f502ad 0x15442ad811300de 0x1142298001028a) (w 0xdf403580c90036 0x9340cc819b042a 0x31c389810f0e2a 0x1ac400e8007058e)))))) (q (q (q (q (q (w 0x342000c0870e36 0x90c10880d30246 0x9b40028155040e 0x1c19e80ed0366) (w 0x1be36986ef003a 0x5600e801508e5 0x1bc04a80010a62 0xa1405c8028812f)) (q (w 0x25c38a83e906ba 0x1ff431c806b0d66 0x140168069028a 0x25400086d3000e) (w 0x1600e86ef00de 0xfa4014c5310e29 0x5400e800501b2 0x1bbc03780950002))) (q (q (w 0x254000801501c2 0x15e4184400180de 0x113c155841b0b2e 0x6c10c80810fc2) (w 0x170c2e280450152 0x934477821502be 0x1c163835b0332 0x97c1d34005810e)) (q (w 0xfa40024045803a 0xfe439186b1012a 0x1be296800580e6 0x438a86ef008a) (w 0x9b412140818e36 0x1bbc00e808101da 0x84404680e08103 0x400e826d008e)))) (q (q (q (w 0xb40a240478dde 0x20c0c7852d00e6 0x4386810d0ade 0x25e00e86d30dde) (w 0x7404b80d900dd 0x63c02380010e36 0x1ba04bc6ef0da6 0x63c023809700f6)) (q (w 0x438d86d30102 0x1b4a023c7150dde 0x1c8438a86ef0092 0x3a40f34049808e) (w 0x1bc057824280df 0x1c5402387210092 0xefa023c6ef003a 0x7c406481f501de))) (q (q (w 0x542bf8245058e 0x9b41348225012a 0x1c6c38686d3000e 0x11c0a782030296) (w 0x1bbc000801d004e 0x3b401e80948003 0x1c6c00082430192 0x11c0a786510dde)) (q (w 0x20a2000c721003a 0x3b43d483cb057e 0x82c1e780150bde 0x40bf84750216) (w 0x53c38d80070e42 0x11c00e81510c72 0x602385310dde 0x143449280ed05c1))))) (q (q (q (q (w 0x154c28285910132 0x64400e8007067a 0x36a023c6d30dde 0x2541f480590192) (w 0x48c046881d028a 0x11c051812d0106 0x9c02285310e2a 0x43698191003a)) (q (w 0x402023c0e10dde 0x1ac38a841105fe 0x14c4033840f0c72 0xb40cf8069016a) (w 0x6dc03983910d66 0x11c08c806d0a5a 0x40c8870d003a 0x1f6a016c6d30dde))) (q (q (w 0x741c8879b013e 0x1bbc00081910e1a 0x1f12023c02d0da6 0xba40d083a10652) (w 0x122424584ff03aa 0x182c14b80fb01f2 0x1f442a684b1085a 0xef403185b10b5a)) (q (w 0x1c7439087170d62 0x25410d81b503ea 0x111c05280c9002a 0xc2ab851f0f8e) (w 0x80c3288007067a 0x2074093808f050a 0x6dc03684c10106 0x743698191008e)))) (q (q (q (w 0x21c01686ef0002 0x23c03c822f0136 0x130440e806d024e 0x6440238083036e) (w 0x1b4c377801d0002 0x14bc20780728003 0xafc46780590e2a 0x11bc1af881d0aae)) (q (w 0x32404180950752 0xec3cd8093035a 0x1c12b800b0b0a 0x60c0b881730e1a) (w 0x740fe86390dde 0x1c4a005c0010da6 0xde402b87db0a2e 0x28c1c380950922))) (q (q (w 0x1e6c16a826d110a 0x1c3400e800b036e 0x1bbc36980010306 0xf940668510802b) (w 0x5a403c8093124a 0x45c12e847f0672 0x74003833d002a 0x5600086d30dde)) (q (w 0x3b429680050051 0x11412e81690486 0x1bbc0008183003a 0x622002c71b0da6) (w 0x3b410180950752 0x7412180c901b2 0x1b4c37780010306 0xb638d80298e42))))))))) (q (q (q (q (q (q (q (w 0x1c293810b0179 0xea43288721003a 0xb4123825b04da 0x400a871b000a) (w 0x9c35940158dde 0x6ac0f880890982 0x7437780010306 0x167c042402d8da6)) (q (w 0x11bc11e82bf0c06 0x18e4085871b00be 0x22403e802d083e 0x22140f884c100d6) (w 0x9b40d581b10752 0x74003825d04b6 0x1b4c00081830e1a 0xf94288402d8dde))) (q (q (w 0x35c066846f0016 0x59407483e3035a 0x161403c82c50126 0x60c00e8007067a) (w 0x2e36986ef0002 0x1638d80050051 0x2e00a802d0016 0x2c1b9802d0009)) (q (w 0x59406a82f6800b 0xb400280790126 0x40c1800b06e6 0x600e86ef0da6) (w 0x110436f853501b5 0x1b6c0258161081a 0xa140c580c900b2 0x4ec01a81d100f2)))) (q (q (q (w 0xe8c201812101d6 0x1600e8001054e 0xe425088410525 0x1fd4376866b0dbe) (w 0xc2c16280210dce 0xadc073805304fa 0xa2c14481e10566 0x3940dd81a302ee)) (q (w 0x484002801101ba 0xa9c1d184030006 0x227a002c001003a 0x193437587a704a2) (w 0x2fc06c80390c46 0x1b9c208866b0fea 0x39c058811b02da 0x6f402581610dda))) (q (q (w 0x5c4002820d0806 0x1b5c000801d0022 0x21ec0b0400b8db6 0x9042b581bd0096) (w 0x7400881710016 0x6dc0c9400b8002 0x2c1a7819100da 0x4aa005c001003a)) (q (w 0x48411984e5037a 0x1e40c5857b00aa 0x4ec086812f0482 0x14005813d01d6) (w 0x1b9a002c001003a 0x19ac20884990706 0x46c06f863503ca 0x1bb402982650346))))) (q (q (q (q (w 0x654025851f02c2 0x100c0b881bd027e 0x4c017824301fe 0x3b40d982130946) (w 0x740038005076e 0x40c17e40058002 0x1940ab83f30a86 0x4e409b84e1084a)) (q (w 0xe340d181710352 0xac132857b106e 0x4fc012851f0046 0x128c009824303ee) (w 0xedc07681b30426 0x400e8007067a 0x5b43fa400b800a 0x512009c001003a))) (q (q (w 0xde40d386e710da 0x2c36d80130dba 0x48407b80070dca 0x229c100801d0002) (w 0x21ea009c003000a 0x247419686dd03ae 0x1b9c22484670bba 0x4c064823b0182)) (q (w 0x74001883702e2 0x2c36d82c70002 0x5fc00380050dca 0x43fa801c8007) (w 0x69c0c286e68027 0x4c0b086dd06f2 0x90409880a70402 0x5fc001856b0af6)))) (q (q (q (w 0x1b6c000801d000e 0x1407b86e50016 0x36401e864c8007 0x7c12186eb0192) (w 0x1b6c000801d0006 0xe00286e50016 0x14fc02c807f0265 0x484083803103a2)) (q (w 0x4a42bd805502e2 0x400e812f03ee 0x1c43fa4013800a 0x74003833d024a) (w 0xc00940158002 0xc07180ac8007 0xe0028001003a 0xc7c0d383790e59))) (q (q (w 0x804075853d0286 0x1ca439b828702fe 0x90c1208009054e 0x1c19e87ff09da) (w 0xc1a7800b000a 0xcb2004c01d0002 0x11243968467102e 0x14f407e831f058e)) (q (w 0x177c2fe85070ade 0x3241a78007067a 0x14fc0bf801d01d2 0x8ec00080030582) (w 0x41ea80050012 0x2e004823b0006 0xb1c1bc819d0e75 0x141c2b780c301fa)))))) (q (q (q (q (q (w 0x1fec1c385df0bfa 0x2c0828121024a 0x14003833d02fe 0x3a40008003069e) (w 0x141a005c01d0012 0x2ec2fe80f1007a 0x3241a780050242 0x7c00e800901d2)) (q (w 0x1cb2009c00b0002 0x1cec18f844909a6 0x141c16783c7054e 0x1c19e85450bfa) (w 0x3a40648003069e 0x7c00e800901b2 0x14000813b01ee 0x4c005823f0402))) (q (q (w 0xc000800b00b6 0x20441244003803a 0x1fec17c80b3065a 0x3a411c80f3070e) (w 0xdc003833d0192 0x409281210006 0x32c10b4005803a 0xb2c25e801b0086)) (q (w 0x99c1a2881f0782 0x16dc2cf842d0f9e 0xde418284490b72 0x564325853d0492) (w 0x474090833d0ff6 0x1c163801d0002 0xb6400e4009810e 0x3dc06180090002)))) (q (q (q (w 0x484001807b067a 0x117c00e8001024a 0x102004c005000e 0x4002800901d6) (w 0x1bac1ee83b0800b 0x5fc29f81c9018a 0x7401b81090166 0x193400382c708be)) (q (w 0x40b0800300f6 0x2e33181d28013 0x7401b852f0a69 0x2c009c00300f6) (w 0x1b7433580090017 0x414002856b02c2 0x408881250242 0x2c3354005803a))) (q (q (w 0x49408281610dba 0x2600e80010222 0xa3418285f10ed9 0x87c3c287630cfa) (w 0x1c07480890116 0x40888125020a 0x824283400b803a 0xdc003833d02ce)) (q (w 0x408e81210006 0xa340ef401b803a 0x3a4044800b043e 0x400e80090036) (w 0x26002800300f6 0x42402081950dc9 0x3ac0598167070e 0xc01b80050012))))) (q (q (q (q (w 0x408e81250242 0x7401b8095003a 0x2602e80058006 0x43ff85470529) (w 0xc01b86db0012 0x8dc1a0400b803a 0x14000800b01c6 0xdc36d80090e52)) (q (w 0xac2005c01d0006 0x1b6c004800b0106 0x7400180370002 0x11ac002827a8037) (w 0x4394800b0106 0xc01b86db0012 0x7a400d401f803a 0xdc36d800b003e))) (q (q (w 0x13a005c01d0006 0x704004801d004e 0xc14111401b8002 0xb1c18f86bf003f) (w 0x14f428382a70892 0x14003833d02c6 0x1a010c1b50016 0x11d400b401f803e)) (q (w 0x17aa00bc00703f2 0x1ac01f802101c6 0x2400e8003006e 0x40e181c10372) (w 0x213c000401b8036 0x6c08a80050006 0xa5a00dc0030002 0x284010c54d0f2a)))) (q (q (q (w 0xcc1df88c10b62 0x6ac0d78153057e 0x213c064827d001a 0xcf4008803503ba) (w 0x7401b8247000e 0x6f4001800b000a 0x8e00d8001009a 0xd430587a904e5)) (q (w 0xf423a80c90a02 0xc1238001000e 0x9600583dd000a 0x2c1ee80230dca) (w 0x1b9c001807b0c9a 0x8e00d8001038e 0x1bac12e82590019 0xc00081bd0046))) (q (q (w 0x15ac0a2400d8036 0x6c002801d001a 0xcf41b2814c801b 0x2c0018247000e) (w 0xf6c36f40238dca 0x740038199002e 0xd9c12e86eb002f 0xb1c0008003037e)) (q (w 0x9e003800b0dca 0x7c42480710db9 0x1b9c0e6844903b6 0x6d40018037067a) (w 0x1442b5803500d6 0x400d801d001a 0x1c00582c7000a 0xf7412e86ea803f))))))) (q (q (q (q (w 0x7c0df802706ce 0x193400580010dca 0x34035800300f6 0x2dc04c401f8036) (w 0xdc0088275037e 0x1442b580350006 0x400d801d001a 0x213c00f400d800a)) (q (w 0x140018001001a 0x1fd40358016801b 0x97437583dd0046 0x19340e8801d06ce) (w 0x2c37282c700f6 0x9ec11b884f000e 0xc0008005001a 0x1dc01085a2802f))) (q (q (w 0xbfc035846b068a 0x12640a281610302 0x9f400b81e50516 0x7413d8279046e) (w 0x3436b8003048e 0x1b9416380050002 0x4d200bc0070016 0x1c40b086dd0026)) (q (w 0xdc0008007067a 0x2c002801d0006 0x74400e81450dce 0x342f580050002) (w 0x2e00b86e50002 0x13ba009c27b0001 0x5840b6846b0522 0x4413a8145039e)))) (q (q (q (w 0x1b5c00982370016 0x340e8801d006e 0x2e0008003000a 0x83411b80ab0029) (w 0xc01b887b10fa 0x400681d1003a 0x272008c00b000a 0x94145874104ba)) (q (w 0x82400785070e8a 0x59c35f82870e76 0x8dc3ff846b0c96 0xcf413d8279041a) (w 0x1ec00e8037000e 0x400681d10006 0x440058009000a 0x740048074800f))) (q (q (w 0xc0038239046a 0x9da004c0050002 0x69400280010122 0x240018007046a) (w 0x13cc0ed80608017 0x24009800b02c2 0xc0028007046a 0x7400c8001003a)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1235,(R (R Z2302 u47 47) u61 61),Z3837⟩,⟨Z336,(R u32 Z1514 32),(R Z2696 u120 120),Z3958⟩,⟨(R u80 Z610 80),Z1854,(R (R Z3096 u59 59) u64 64),(R Z4044 u27 27)⟩,⟨(R (R Z938 u23 23) u27 27),Z2089,Z3615,Z4150⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1303 18),Z2356,Z3875⟩,⟨Z402,(R u34 (R u1 Z1669 1) 34),(R u56 Z2755 56),(R Z3976 u15 15)⟩,⟨Z658,Z1903,(R u128 Z3215 128),(R Z4063 u29 29)⟩,⟨(R u18 Z986 18),(R u34 Z2137 34),Z3686,(R u18 Z986 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),(R u128 (R u80 Z2477 80) 128),Z3912⟩,⟨(R Z483 u2 2),Z1751,(R (R Z2935 u59 59) u61 61),Z4000⟩,⟨(R u80 Z755 80),(R (R Z1982 u47 47) u55 55),Z3325,Z4100⟩,⟨Z1063,(R (R Z2196 u47 47) u59 59),Z3756,Z1063⟩⟩,⟨⟨Z261,Z1440,(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨Z548,Z1794,Z2977,(R Z4026 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u56 Z2025 56),Z3446,Z4126⟩,⟨(R u82 Z1113 82),Z2242,Z3803,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1265,(R Z2324 u111 111),Z3854⟩,⟨Z343,Z1534,(R (R Z2722 u55 55) u61 61),(R (R Z3963 u15 15) u23 23)⟩,⟨Z627,Z1877,(R u128 Z3110 128),(R Z4049 u27 27)⟩,⟨Z951,Z2100,Z3619,Z4156⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1323 82),Z2361,Z3879⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1695 65) 98),Z2778,(R Z3981 u23 23)⟩,⟨Z664,(R u34 Z1911 34),Z3222,Z4082⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3718,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1406 32),Z2499,(R Z3919 u15 15)⟩,⟨Z512,Z1764,Z2948,Z4008⟩,⟨(R u80 Z805 80),Z1988,Z3335,Z4105⟩,⟨Z1070,(R (R Z2219 u111 111) u123 123),Z3761,Z1070⟩⟩,⟨⟨(R Z296 u66 66),(R Z1446 u96 96),Z2636,Z3942⟩,⟨Z555,(R u34 Z1815 34),Z2994,(R Z4031 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2041,Z3488,Z4132⟩,⟨Z1167,Z2253,Z3809,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,Z2329,Z3861⟩,⟨Z347,(R u32 (R u31 Z1607 31) 32),Z2745,(R Z3968 u15 15)⟩,⟨Z647,Z1886,(R Z3121 u123 123),(R Z4054 u29 29)⟩,⟨Z961,Z2109,Z3639,Z4166⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1331 82),Z2365,Z3898⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R Z2805 u120 120),(R Z3985 u29 29)⟩,⟨Z690,(R u98 Z1936 98),(R u128 (R u127 Z3296 127) 128),Z4086⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3724,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1413 32),Z2538,(R Z3924 u29 29)⟩,⟨Z539,Z1777,(R (R Z2961 u123 123) u125 125),(R (R Z4017 u23 23) u27 27)⟩,⟨(R u80 Z812 80),(R (R Z2010 u111 111) u119 119),Z3385,Z4115⟩,⟨Z1076,Z2224,Z3765,Z1076⟩⟩,⟨⟨Z328,Z1490,(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨Z560,(R u98 Z1829 98),Z3001,(R Z4036 u27 27)⟩,⟨(R u82 Z906 82),(R Z2063 u120 120),Z3505,Z4138⟩,⟨(R (R Z1180 u95 95) u119 119),Z2257,Z3827,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1286,Z2339,Z3866⟩,⟨(R Z377 u16 16),Z1659,(R (R Z2750 u119 119) u125 125),(R Z3972 u15 15)⟩,⟨Z652,Z1894,(R (R Z3200 u61 61) u64 64),(R Z4058 u29 29)⟩,⟨Z966,Z2116,Z3680,Z966⟩⟩,⟨⟨(R Z191 u66 66),Z1375,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3902 u29 29)⟩,⟨(R u65 Z452 65),(R u98 Z1740 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3992⟩,⟨Z716,(R u98 Z1948 98),Z3319,Z4093⟩,⟨Z1051,Z2172,Z3738,Z1051⟩⟩,⟨⟨(R u65 Z239 65),Z1424,(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z544,Z1789,Z2966,(R Z4022 u23 23)⟩,⟨Z830,(R u56 Z2017 56),Z3424,Z4121⟩,⟨(R u82 Z1103 82),Z2230,Z3787,(R u82 Z1103 82)⟩⟩,⟨⟨Z332,(R (R Z1497 u95 95) u125 125),(R u56 Z2654 56),Z3952⟩,⟨(R Z588 u16 16),(R u98 Z1839 98),Z3071,(R Z4040 u27 27)⟩,⟨(R u82 Z912 82),Z2076,Z3561,Z4142⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2276,Z3831,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1256 u27 27) u29 29),Z2309,Z3839⟩,⟨Z340,(R u32 Z1516 32),(R Z2699 u120 120),Z3960⟩,⟨Z615,Z1860,(R Z3097 u64 64),(R Z4045 u27 27)⟩,⟨Z948,Z2091,Z3616,Z4152⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1308 18),Z2357,Z3876⟩,⟨Z406,(R u98 (R u65 Z1689 65) 98),(R u56 Z2757 56),(R Z3978 u15 15)⟩,⟨Z659,Z1905,(R u128 Z3216 128),(R Z4064 u29 29)⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3688,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),(R u128 (R u80 Z2480 80) 128),Z3913⟩,⟨(R Z509 u66 66),Z1752,(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨Z761,(R (R Z1983 u47 47) u55 55),Z3326,Z4101⟩,⟨Z1064,Z2198,Z3758,Z1064⟩⟩,⟨⟨Z276,(R Z1441 u96 96),(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨Z550,Z1795,Z2978,(R Z4027 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u56 Z2028 56),Z3449,Z4127⟩,⟨(R u82 Z1115 82),Z2243,Z3805,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,(R (R Z2325 u111 111) u125 125),Z3858⟩,⟨Z344,Z1535,(R (R Z2726 u55 55) u61 61),(R (R Z3964 u15 15) u27 27)⟩,⟨(R (R Z639 u15 15) u29 29),Z1880,Z3113,(R Z4051 u29 29)⟩,⟨Z952,Z2102,Z3620,Z4157⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1325 82),Z2362,Z3881⟩,⟨(R u1 Z424 1),(R u34 Z1723 34),Z2787,(R Z3982 u23 23)⟩,⟨Z666,(R u34 Z1916 34),(R Z3228 u125 125),Z4083⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3719,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1407 32),Z2513,Z3921⟩,⟨Z516,Z1765,Z2958,Z4012⟩,⟨(R u80 Z807 80),(R (R Z2005 u111 111) u119 119),Z3337,Z4111⟩,⟨Z1071,(R (R Z2221 u111 111) u123 123),Z3762,Z1071⟩⟩,⟨⟨Z300,Z1478,(R (R Z2641 u119 119) u123 123),(R Z3943 u23 23)⟩,⟨Z556,(R u98 Z1826 98),Z2995,(R Z4032 u23 23)⟩,⟨(R u82 Z901 82),Z2042,Z3489,Z4134⟩,⟨(R Z1176 u95 95),Z2254,Z3810,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,Z2330,Z3862⟩,⟨Z348,(R u32 (R u31 Z1608 31) 32),(R (R Z2747 u119 119) u125 125),(R Z3969 u15 15)⟩,⟨Z648,Z1887,Z3177,(R Z4055 u29 29)⟩,⟨Z962,Z2112,Z3641,Z962⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),Z2368,Z3899⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3986 u29 29)⟩,⟨(R Z694 u16 16),(R u98 Z1937 98),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4090⟩,⟨(R u82 Z1012 82),(R u98 Z2161 98),Z3733,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1414,Z2539,Z3926⟩,⟨Z541,Z1778,(R Z2962 u123 123),(R (R Z4018 u23 23) u29 29)⟩,⟨(R u80 Z814 80),Z2011,Z3395,Z4117⟩,⟨(R u18 Z1089 18),Z2226,Z3773,(R u18 Z1089 18)⟩⟩,⟨⟨Z329,(R Z1494 u95 95),Z2647,Z3948⟩,⟨Z562,(R u98 Z1836 98),Z3015,(R Z4037 u27 27)⟩,⟨(R u82 Z907 82),Z2064,Z3524,Z4139⟩,⟨(R (R Z1181 u95 95) u119 119),Z2258,Z3828,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2341,Z3868⟩,⟨(R Z378 u16 16),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),(R Z3973 u15 15)⟩,⟨Z654,Z1898,(R (R Z3201 u61 61) u64 64),(R Z4059 u29 29)⟩,⟨Z970,Z2117,Z3682,Z970⟩⟩,⟨⟨(R Z193 u66 66),Z1381,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3904⟩,⟨Z455,(R u98 Z1742 98),Z2912,Z3994⟩,⟨Z722,Z1955,Z3321,Z4094⟩,⟨Z1053,(R (R Z2191 u47 47) u59 59),Z3739,Z1053⟩⟩,⟨⟨Z244,Z1428,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z545,Z1790,Z2968,(R Z4023 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u56 Z2019 56),Z3427,Z4122⟩,⟨(R u82 Z1107 82),Z2231,Z3789,(R u82 Z1107 82)⟩⟩,⟨⟨Z333,(R (R Z1499 u95 95) u125 125),(R u56 Z2664 56),Z3954⟩,⟨(R Z590 u16 16),(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64),(R Z4041 u27 27)⟩,⟨(R u82 Z914 82),Z2077,Z3582,Z4143⟩,⟨Z1211,(R (R Z2297 u47 47) u61 61),Z3832,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,Z2320,Z3840⟩,⟨Z341,Z1532,Z2700,(R Z3961 u15 15)⟩,⟨Z618,Z1866,(R u128 Z3108 128),(R Z4047 u27 27)⟩,⟨Z949,Z2093,Z3617,Z4153⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2358,Z3877⟩,⟨(R u1 Z415 1),(R u98 (R u65 Z1692 65) 98),(R u56 Z2767 56),(R Z3979 u15 15)⟩,⟨Z660,(R u34 Z1906 34),(R u128 Z3218 128),Z4080⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3706,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R u128 (R u80 Z2481 80) 128),Z3915⟩,⟨(R Z510 u66 66),Z1754,Z2946,Z4006⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1984 u47 47) u55 55),Z3327,Z4102⟩,⟨Z1065,Z2200,Z3759,Z1065⟩⟩,⟨⟨Z281,(R Z1443 u96 96),(R (R Z2619 u55 55) u59 59),(R Z3940 u15 15)⟩,⟨Z551,Z1796,Z2981,(R Z4028 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u56 Z2031 56),Z3456,Z4128⟩,⟨(R u82 Z1120 82),Z2250,Z3806,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1273,(R (R Z2326 u111 111) u125 125),Z3859⟩,⟨Z345,Z1536,Z2732,(R (R Z3965 u15 15) u29 29)⟩,⟨Z645,Z1881,(R u128 Z3115 128),(R Z4052 u29 29)⟩,⟨Z953,Z2103,Z3632,Z4160⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1328 82),Z2363,Z3895⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),Z2788,(R Z3983 u27 27)⟩,⟨Z669,(R u34 Z1924 34),(R u128 (R u127 Z3291 127) 128),Z4084⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3721,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1411 32),Z2525,(R Z3922 u23 23)⟩,⟨Z521,Z1766,(R (R Z2959 u123 123) u125 125),Z4014⟩,⟨(R u80 Z808 80),(R (R Z2008 u111 111) u119 119),Z3339,Z4112⟩,⟨Z1072,(R (R Z2222 u111 111) u123 123),Z3763,Z1072⟩⟩,⟨⟨Z307,Z1479,(R (R Z2642 u119 119) u123 123),(R Z3944 u27 27)⟩,⟨Z557,(R u98 Z1827 98),Z2997,(R Z4033 u23 23)⟩,⟨(R u82 Z902 82),Z2044,Z3495,Z4135⟩,⟨(R (R Z1177 u95 95) u119 119),Z2255,Z3823,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1282,Z2332,Z3863⟩,⟨Z349,(R u32 (R u31 Z1611 31) 32),(R (R Z2748 u119 119) u125 125),(R Z3970 u15 15)⟩,⟨Z650,Z1892,(R (R Z3198 u61 61) u64 64),(R Z4056 u29 29)⟩,⟨Z963,Z2114,Z3647,Z963⟩⟩,⟨⟨Z139,Z1369,Z2435,(R Z3900 u23 23)⟩,⟨(R u65 Z449 65),(R u98 Z1737 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3990⟩,⟨(R Z695 u16 16),(R u98 Z1938 98),Z3317,Z4091⟩,⟨Z1023,(R u98 Z2163 98),Z3735,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R Z1418 u27 27),(R u34 (R u18 Z2560 18) 34),Z3927⟩,⟨Z542,Z1779,(R (R Z2964 u123 123) u125 125),(R Z4020 u23 23)⟩,⟨(R u80 Z821 80),(R u56 Z2014 56),Z3399,Z4118⟩,⟨(R u18 Z1094 18),Z2228,Z3784,(R u18 Z1094 18)⟩⟩,⟨⟨Z330,(R (R Z1495 u95 95) u125 125),(R u56 Z2652 56),Z3950⟩,⟨Z565,(R u98 Z1837 98),Z3016,(R Z4038 u27 27)⟩,⟨(R u82 Z909 82),Z2065,Z3553,Z4140⟩,⟨Z1182,Z2259,Z3829,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1297 18),Z2345,Z3873⟩,⟨(R u80 Z397 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3974 u15 15)⟩,⟨Z656,Z1900,(R Z3203 u64 64),(R Z4060 u29 29)⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3683,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R Z1388 u95 95),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3905⟩,⟨Z460,(R u98 (R Z1745 u66 66) 98),(R (R Z2933 u59 59) u61 61),Z3996⟩,⟨(R u80 Z751 80),Z1958,Z3323,Z4098⟩,⟨Z1057,(R (R Z2193 u47 47) u59 59),Z3741,Z1057⟩⟩,⟨⟨Z247,Z1429,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z546,Z1791,Z2971,(R Z4024 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3439,Z4123⟩,⟨(R u82 Z1108 82),Z2233,Z3791,(R u82 Z1108 82)⟩⟩,⟨⟨Z334,Z1500,(R u56 Z2665 56),Z3955⟩,⟨(R u80 Z597 80),Z1850,(R (R Z3093 u59 59) u64 64),(R Z4042 u27 27)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,Z3613,Z4144⟩,⟨Z1214,(R (R Z2299 u47 47) u61 61),Z3833,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1264,(R (R Z2323 u111 111) u125 125),Z3841⟩,⟨Z342,Z1533,(R (R Z2721 u55 55) u61 61),(R Z3962 u15 15)⟩,⟨Z625,Z1867,(R u128 Z3109 128),(R Z4048 u27 27)⟩,⟨Z950,Z2096,Z3618,Z4155⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1319 82),Z2359,Z3878⟩,⟨(R u1 Z420 1),(R u98 (R u65 Z1694 65) 98),(R u56 Z2768 56),(R Z3980 u15 15)⟩,⟨Z663,(R u34 Z1910 34),(R u128 Z3219 128),Z4081⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3716,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1394,Z2488,Z3916⟩,⟨(R Z511 u66 66),Z1763,Z2947,Z4007⟩,⟨(R u80 Z804 80),Z1985,Z3333,Z4103⟩,⟨Z1069,(R (R Z2217 u111 111) u123 123),Z3760,Z1069⟩⟩,⟨⟨Z289,(R Z1445 u96 96),(R (R Z2620 u55 55) u59 59),Z3941⟩,⟨Z554,Z1799,Z2984,(R Z4029 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2039,Z3458,Z4130⟩,⟨Z1156,Z2252,Z3808,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,(R (R Z2328 u111 111) u125 125),Z3860⟩,⟨Z346,(R Z1552 u96 96),Z2733,(R Z3967 u15 15)⟩,⟨Z646,Z1882,(R u128 Z3116 128),(R Z4053 u29 29)⟩,⟨Z960,Z2106,Z3635,Z4165⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1329 82),Z2364,(R Z3897 u15 15)⟩,⟨(R u65 Z443 65),(R u98 Z1731 98),Z2789,(R Z3984 u27 27)⟩,⟨Z671,(R u98 Z1932 98),(R u128 (R u127 Z3293 127) 128),Z4085⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),Z3722,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1412 32),Z2537,(R Z3923 u27 27)⟩,⟨(R (R Z533 u15 15) u27 27),Z1769,(R (R Z2960 u123 123) u125 125),Z4016⟩,⟨(R u80 Z810 80),(R (R Z2009 u111 111) u119 119),Z3341,Z4114⟩,⟨Z1074,Z2223,Z3764,Z1074⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1481,(R (R Z2645 u119 119) u123 123),(R Z3945 u29 29)⟩,⟨Z558,(R u98 Z1828 98),Z2998,(R (R Z4034 u27 27) u29 29)⟩,⟨(R u82 Z903 82),Z2046,Z3500,Z4136⟩,⟨(R (R Z1179 u95 95) u119 119),Z2256,Z3826,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1285,Z2333,Z3864⟩,⟨Z353,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z2749 u119 119),(R Z3971 u15 15)⟩,⟨Z651,Z1893,(R (R Z3199 u61 61) u64 64),(R Z4057 u29 29)⟩,⟨Z964,Z2115,Z3670,Z964⟩⟩,⟨⟨Z175,Z1370,(R (R Z2456 u47 47) u64 64),(R Z3901 u27 27)⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3991⟩,⟨(R u80 Z713 80),(R u98 Z1943 98),Z3318,Z4092⟩,⟨(R (R Z1044 u23 23) u29 29),Z2170,Z3737,(R (R Z1044 u23 23) u29 29)⟩⟩,⟨⟨(R u65 Z238 65),Z1423,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z543,Z1780,Z2965,(R Z4021 u23 23)⟩,⟨(R (R u80 Z829 80) u96 96),Z2016,Z3412,Z4119⟩,⟨(R u18 Z1095 18),Z2229,Z3786,(R u18 Z1095 18)⟩⟩,⟨⟨Z331,(R (R Z1496 u95 95) u125 125),(R u56 Z2653 56),Z3951⟩,⟨Z569,(R u98 Z1838 98),Z3017,(R Z4039 u27 27)⟩,⟨(R u82 Z910 82),Z2070,Z3559,Z4141⟩,⟨(R u32 Z1199 32),Z2275,Z3830,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1302 18),Z2354,Z3874⟩,⟨(R u80 Z399 80),(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3975 u15 15)⟩,⟨Z657,Z1901,(R u128 Z3214 128),(R Z4062 u29 29)⟩,⟨(R u18 Z985 18),(R u34 Z2126 34),Z3684,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1389 u95 95) u123 123),(R u128 Z2473 128),Z3906⟩,⟨Z471,Z1746,(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨(R u80 Z752 80),(R (R Z1979 u47 47) u55 55),Z3324,Z4099⟩,⟨Z1058,(R (R Z2195 u47 47) u59 59),Z3745,Z1058⟩⟩,⟨⟨Z249,Z1430,Z2594,Z3935⟩,⟨Z547,Z1792,Z2972,(R Z4025 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u56 Z2021 56),Z3445,Z4124⟩,⟨(R u82 Z1109 82),Z2235,Z3801,(R u82 Z1109 82)⟩⟩,⟨⟨Z335,(R u32 Z1512 32),Z2682,Z3956⟩,⟨(R u80 Z609 80),Z1852,(R (R Z3094 u59 59) u64 64),(R Z4043 u27 27)⟩,⟨Z917,Z2083,Z3614,Z4148⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2300 u47 47) u61 61),Z3835,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
