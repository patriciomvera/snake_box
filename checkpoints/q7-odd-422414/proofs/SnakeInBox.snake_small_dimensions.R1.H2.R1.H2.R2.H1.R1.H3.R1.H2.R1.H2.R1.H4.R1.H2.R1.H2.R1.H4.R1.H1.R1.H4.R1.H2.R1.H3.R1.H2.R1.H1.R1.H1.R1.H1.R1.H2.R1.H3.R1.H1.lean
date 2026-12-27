import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2045948 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11289920813158069854226) (lf 139104127639725) (lf 141838208024582)) (node (lf 5570224147) (lf 68723839311917) (lf 2072701) (lf 5570224147)) (node (lf 1318945) (lf 7181262859) (lf 3522881) (lf 1318945)) (node (lf 4094042157) (lf 190221686292506) (lf 3506559) (lf 4094042157))) (node (node (lf 13356032135) (lf 11437260579666835947542) (lf 132507057856721) (lf 13356032135)) (node (lf 3691175955) (lf 1135012671898615964) (lf 8658067569) (lf 3691175955)) (node (lf 56628540203047) (lf 15906480269) (lf 3359067) (lf 56628540203047)) (node (lf 11142112669538808283150) (lf 15705358563) (lf 131953073193006) (lf 11142112669538808283150))) (node (node (lf 11476885643) (lf 8120639543) (lf 134156727894194) (lf 11476885643)) (node (lf 1269787) (lf 106115490054320) (lf 3473689) (lf 1269787)) (node (lf 7046832169) (lf 942163) (lf 3391851) (lf 7046832169)) (node (lf 62126769446959) (lf 62129454243913) (lf 138551351017536) (lf 62126769446959))) (node (node (lf 3154239499) (lf 11584834534455804051482) (lf 138555110105300) (lf 3154239499)) (node (lf 103914386137229) (lf 7047028807) (lf 3359031) (lf 103914386137229)) (node (lf 10994520702001000833034) (lf 5973368903) (lf 3539315) (lf 10994520702001000833034)) (node (lf 106114751733905) (lf 1630362445917470762) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 9799024774) (lf 133603213598867) (lf 1135039063399416012) (lf 9799024774)) (node (lf 12013707411) (lf 106115557187757) (lf 14020102025498824769596) (lf 12013707411)) (node (lf 10805813393) (lf 6241755211) (lf 3342661) (lf 10805813393)) (node (lf 15906218155) (lf 8389369933) (lf 1179664) (lf 15906218155))) (node (node (lf 110512261177481) (lf 101717107957911) (lf 132506722107568) (lf 110512261177481)) (node (lf 450583) (lf 4228341815) (lf 8657969217) (lf 450583)) (node (lf 96218610196615) (lf 183623408467982) (lf 3490139) (lf 96218610196615)) (node (lf 96218744414351) (lf 1612345848116297798) (lf 1490998) (lf 96218744414351))) (node (node (lf 86321394720907) (lf 106115288719529) (lf 2007157) (lf 86321394720907)) (node (lf 3959660571) (lf 178126521466952) (lf 3326245) (lf 3959660571)) (node (lf 15637749927) (lf 6241820755) (lf 3539307) (lf 15637749927)) (node (lf 106114751783085) (lf 132506789404841) (lf 1982578) (lf 106114751783085))) (node (node (lf 9731956871) (lf 103916399583387) (lf 13872528070710125199448) (lf 9731956871)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 3506487) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 188021991850006) (lf 3424633) (lf 102815948431499)) (node (lf 8855234388183685070992) (lf 130307900137643) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 4764917767) (lf 133053390676114) (lf 1135039063399170220) (lf 4764917767)) (node (lf 14161207443) (lf 139100906021037) (lf 139104664395965) (lf 14161207443)) (node (lf 105563922071696) (lf 14027432139) (lf 3440975) (lf 105563922071696)) (node (lf 12684992653) (lf 138553297895628) (lf 1277980) (lf 12684992653))) (node (node (lf 1812062219) (lf 101167352135830) (lf 64329148424243) (lf 1812062219)) (node (lf 3825475607) (lf 96718788228421268288241712) (lf 3293443) (lf 3825475607)) (node (lf 127005875364007) (lf 7583965201) (lf 3359079) (lf 127005875364007)) (node (lf 96768768655502) (lf 128108608643239) (lf 138550679928886) (lf 96768768655502))) (node (node (lf 112710479126669) (lf 105565532897448) (lf 13724936103172250435636) (lf 112710479126669)) (node (lf 10537361547) (lf 14228750536) (lf 3408175) (lf 10537361547)) (node (lf 15637881001) (lf 14564368595) (lf 3408241) (lf 15637881001)) (node (lf 97318524493969) (lf 136905372803241) (lf 133056342933606) (lf 97318524493969))) (node (node (lf 11745222791) (lf 103366643761306) (lf 136905641238713) (lf 11745222791)) (node (lf 1319067) (lf 14027399305) (lf 3440955) (lf 1319067)) (node (lf 129205167055019) (lf 991321) (lf 3391869) (lf 129205167055019)) (node (lf 1466419) (lf 129207784521898) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11208351879) (lf 7852204085) (lf 13577380161132188991568) (lf 11208351879)) (node (lf 7748434236364146507923) (lf 139101174472861) (lf 139104060407996) (lf 7748434236364146507923)) (node (lf 1409192) (lf 14832771277) (lf 3408215) (lf 1409192)) (node (lf 1433647) (lf 1859683) (lf 105564793733166) (lf 1433647))) (node (node (lf 11476770955) (lf 3825655861) (lf 1666395641519685682) (lf 11476770955)) (node (lf 5973155873) (lf 96718788228420168508112928) (lf 3482023) (lf 5973155873)) (node (lf 1035923583082487942) (lf 114912656949392) (lf 3506535) (lf 1035923583082487942)) (node (lf 26941189365777) (lf 127558852591782) (lf 138550948364346) (lf 26941189365777))) (node (node (lf 1140973579) (lf 33539064487979) (lf 139104933028053) (lf 1140973579)) (node (lf 12550627475) (lf 581639) (lf 3522863) (lf 12550627475)) (node (lf 58827831877675) (lf 16443449557) (lf 3391859) (lf 58827831877675)) (node (lf 132503030849681) (lf 1117024664621220008) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 7674638256168252850312) (lf 35738222026781) (lf 136905574121656) (lf 7674638256168252850312)) (node (lf 1269911) (lf 1663051) (lf 3350935) (lf 1269911)) (node (lf 1053937981860438154) (lf 16644776136) (lf 3383707) (lf 1053937981860438154)) (node (lf 32439284424723) (lf 13429788193594314162220) (lf 32439284424723) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816619585683) (lf 139104396091597) (lf 1138823)) (node (lf 3422773267) (lf 68723839311901) (lf 68727329366109) (lf 3422773267)) (node (lf 2214830097) (lf 15705145547) (lf 3547567) (lf 2214830097)) (node (lf 11879686315) (lf 190221686226970) (lf 3539327) (lf 11879686315))) (node (node (lf 1140924423) (lf 11437260579666835849238) (lf 132506990739664) (lf 1140924423)) (node (lf 188435) (lf 4362592315) (lf 8658067521) (lf 188435)) (node (lf 56628540137479) (lf 183623811153990) (lf 3391835) (lf 56628540137479)) (node (lf 97318524510375) (lf 16242229475) (lf 133052584837166) (lf 97318524510375))) (node (node (lf 13624369291) (lf 4362543157) (lf 134156727763122) (lf 13624369291)) (node (lf 32437539397651) (lf 106115490054304) (lf 3490073) (lf 32437539397651)) (node (lf 11879653543) (lf 679955) (lf 3441003) (lf 11879653543)) (node (lf 62125695688721) (lf 66527500755017) (lf 1884262) (lf 62125695688721))) (node (node (lf 3154239495) (lf 11584834534455803985946) (lf 2039929) (lf 3154239495)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 3408183) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 188022394601542) (lf 3178869) (lf 102816082665643)) (node (lf 132504104607913) (lf 1630362445917274154) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 1105927) (lf 102266796662930) (lf 1135039063399415980) (lf 1105927)) (node (lf 14161191059) (lf 106115557187741) (lf 14020102025498287898684) (lf 14161191059)) (node (lf 12953329821) (lf 7315497035) (lf 3490121) (lf 12953329821)) (node (lf 12685025453) (lf 8389369885) (lf 126453501706256) (lf 12685025453))) (node (node (lf 109960827576454) (lf 101717107859607) (lf 1085497268139327664) (lf 109960827576454)) (node (lf 12282159251) (lf 4228341807) (lf 3162371) (lf 12282159251)) (node (lf 127005338443943) (lf 1712209) (lf 3318163) (lf 127005338443943)) (node (lf 792729753094504590) (lf 1612345848116297766) (lf 126456051843126) (lf 792729753094504590))) (node (node (lf 95117487743115) (lf 136902151184567) (lf 68727597867123) (lf 95117487743115)) (node (lf 3959644179) (lf 1679561) (lf 3309863) (lf 3959644179)) (node (lf 12416589993) (lf 7852433491) (lf 3342701) (lf 12416589993)) (node (lf 97318524526737) (lf 136904835915977) (lf 2031736) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 102816351084699) (lf 13872528070710125068344) (lf 96216999387271)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 3522871) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 1777753) (lf 3449251) (lf 129205167038635)) (node (lf 8855301943827497320592) (lf 129758144512202) (lf 8855301943827497320592) (lf 8855301943827497320592)))) (node (node (node (lf 9597689991) (lf 3825639475) (lf 1974385) (lf 9597689991)) (node (lf 12013756563) (lf 139100906021021) (lf 139104597410012) (lf 12013756563)) (node (lf 434217) (lf 14832738507) (lf 3457359) (lf 434217)) (node (lf 15906349229) (lf 121510263619740) (lf 138548935098396) (lf 15906349229))) (node (node (lf 2885804043) (lf 101167352037526) (lf 63228563054643) (lf 2885804043)) (node (lf 5972959255) (lf 96718788228421268288241696) (lf 3326211) (lf 5972959255)) (node (lf 127005338427527) (lf 132505178579089) (lf 3408231) (lf 127005338427527)) (node (lf 96218677297294) (lf 127558852821190) (lf 105565599039546) (lf 96218677297294))) (node (node (lf 774704907479523466) (lf 136351858475176) (lf 139104933028083) (lf 774704907479523466)) (node (lf 12550643867) (lf 1630279) (lf 3440943) (lf 12550643867)) (node (lf 15637749897) (lf 14832804051) (lf 3457393) (lf 15637749897)) (node (lf 132503030849705) (lf 136904835670185) (lf 131957099724906) (lf 132503030849705))) (node (node (lf 44533509398543) (lf 102816283967642) (lf 136905641107641) (lf 44533509398543)) (node (lf 10805764239) (lf 15638143177) (lf 3473723) (lf 10805764239)) (node (lf 129204361715851) (lf 136354006204616) (lf 3416479) (lf 129204361715851)) (node (lf 32439284441139) (lf 1941613) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 13355835527) (lf 7852236853) (lf 13577380161132188991536) (lf 13355835527)) (node (lf 3557007381) (lf 139100905906333) (lf 1056831) (lf 3557007381)) (node (lf 1368103) (lf 15906513101) (lf 3424599) (lf 1368103)) (node (lf 11142112670088899674150) (lf 63229100089443) (lf 1425454) (lf 11142112670088899674150))) (node (node (lf 10403045515) (lf 4362543159) (lf 1666395090623021106) (lf 10403045515)) (node (lf 10330428900450144256008) (lf 106115557171361) (lf 3514795) (lf 10330428900450144256008)) (node (lf 1035927981128999046) (lf 1728595) (lf 3539303) (lf 1035927981128999046)) (node (lf 35737416622121) (lf 127008761233574) (lf 1572928) (lf 35737416622121))) (node (node (lf 25839664226311) (lf 33539064487963) (lf 138555110105330) (lf 25839664226311)) (node (lf 12550627467) (lf 6912794631) (lf 3162419) (lf 12550627467)) (node (lf 32438747488267) (lf 14564368533) (lf 3424627) (lf 32438747488267)) (node (lf 106114751766673) (lf 1925227) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 68723839311931) (lf 136905573990584) (lf 7674638256168252833928)) (node (lf 1269903) (lf 630859) (lf 3375425) (lf 1269903)) (node (lf 1053944578930204810) (lf 6241804315) (lf 3408255) (lf 1053944578930204810)) (node (lf 63225878470707) (lf 139104396091627) (lf 63225878470707) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 133603213631667) (lf 139104396091565) (lf 1204359)) (node (lf 5570256915) (lf 68723570810909) (lf 14020102025498824900700) (lf 5570256915)) (node (lf 4362346525) (lf 13691871370) (lf 3178821) (lf 4362346525)) (node (lf 12684992683) (lf 190221015138330) (lf 95667175669776) (lf 12684992683))) (node (node (lf 2751602697) (lf 11437260579116744491030) (lf 132506990739632) (lf 2751602697)) (node (lf 3691175943) (lf 4362592311) (lf 8658034801) (lf 3691175943)) (node (lf 10847144912192706764806) (lf 183623811153934) (lf 3440987) (lf 10847144912192706764806)) (node (lf 97318524510351) (lf 16242262243) (lf 102266795671606) (lf 97318524510351))) (node (node (lf 13624500363) (lf 4362543145) (lf 1099011914909499570) (lf 13624500363)) (node (lf 32437539397643) (lf 106115489988768) (lf 3178789) (lf 32437539397643)) (node (lf 12416524455) (lf 7718199315) (lf 3457387) (lf 12416524455)) (node (lf 62125695639569) (lf 13282196226605859799080) (lf 1917034) (lf 62125695639569))) (node (node (lf 9731956875) (lf 11584834533905444192282) (lf 70926621122617) (lf 9731956875)) (node (lf 8117288054694580748428) (lf 99135754527527676485877768) (lf 3424567) (lf 8117288054694580748428)) (node (lf 96218878664843) (lf 188022394601494) (lf 3342709) (lf 96218878664843)) (node (lf 132503030800529) (lf 1630361895557480490) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 1543626759) (lf 133053390700723) (lf 1080994218401956012) (lf 1543626759)) (node (lf 10403111059) (lf 139101174472891) (lf 139104664527069) (lf 10403111059)) (node (lf 12953329809) (lf 6241787981) (lf 3359055) (lf 12953329809)) (node (lf 11879686285) (lf 139103053717661) (lf 131951059927056) (lf 11879686285))) (node (node (lf 109962438189190) (lf 100617327796375) (lf 1990771) (lf 109962438189190)) (node (lf 12282159239) (lf 4228309039) (lf 3187075) (lf 12282159239)) (node (lf 127005875314855) (lf 7583965261) (lf 3514795) (lf 127005875314855)) (node (lf 96768768688294) (lf 1612345848116068390) (lf 128655075131446) (lf 96768768688294))) (node (node (lf 95118293049483) (lf 136901614297257) (lf 66528306159701) (lf 95118293049483)) (node (lf 3959644171) (lf 1745097) (lf 3309867) (lf 3959644171)) (node (lf 15637815465) (lf 5704933397) (lf 3285391) (lf 15637815465)) (node (lf 132503030849709) (lf 136904835915945) (lf 2064508) (lf 132503030849709))) (node (node (lf 11745239183) (lf 103366643826858) (lf 13872528070709319761976) (lf 11745239183)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 3359035) (lf 8117414157133615890572)) (node (lf 129204227498123) (lf 729173) (lf 3187075) (lf 129204227498123)) (node (lf 8855301943827497287824) (lf 129758144512170) (lf 8855301943827497287824) (lf 8855301943827497287824)))) (node (node (node (lf 11208302727) (lf 4094074931) (lf 70926084186217) (lf 11208302727)) (node (lf 14161240211) (lf 106115557073053) (lf 139104597409980) (lf 14161240211)) (node (lf 160532187676712) (lf 15906480331) (lf 3490127) (lf 160532187676712)) (node (lf 15906218125) (lf 138553297895580) (lf 100067235512366) (lf 15906218125))) (node (node (lf 5033287691) (lf 100617260679318) (lf 1666395641519816786) (lf 5033287691)) (node (lf 3825393673) (lf 96718788228421268288176160) (lf 3350935) (lf 3825393673)) (node (lf 127005875298439) (lf 132505178546321) (lf 3424615) (lf 127005875298439)) (node (lf 1450033) (lf 127558852821158) (lf 1523770) (lf 1450033))) (node (node (lf 1171471) (lf 136352328261800) (lf 136905641320661) (lf 1171471)) (node (lf 102814874558611) (lf 598087) (lf 3457327) (lf 102814874558611)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 3482023) (lf 8560118009301034123400)) (node (lf 106114751783057) (lf 1080992019110232232) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 136904835801273) (lf 6493974569610265067656)) (node (lf 1319063) (lf 14564270217) (lf 3506491) (lf 1319063)) (node (lf 129205167022219) (lf 14564360392) (lf 3473789) (lf 129205167022219)) (node (lf 63225610018867) (lf 68727060930667) (lf 63225610018867) (lf 63225610018867)))) (node (node (node (lf 11208417415) (lf 1499191) (lf 13577380161132188794928) (lf 11208417415)) (node (lf 14228299922) (lf 1135012671898730668) (lf 25636634686) (lf 14228299922)) (node (lf 30239724216359) (lf 15906611405) (lf 3473751) (lf 30239724216359)) (node (lf 11142112670088899674126) (lf 194621209395299) (lf 126455514972206) (lf 11142112670088899674126))) (node (node (lf 11476787339) (lf 66524816023607) (lf 134706483716275) (lf 11476787339)) (node (lf 10330573028833030750228) (lf 106115557105825) (lf 3547567) (lf 10330573028833030750228)) (node (lf 1384489) (lf 696403) (lf 3309929) (lf 1384489)) (node (lf 26941189333009) (lf 1908841) (lf 126456722931776) (lf 26941189333009))) (node (node (lf 1140973575) (lf 32439015923739) (lf 136355885498580) (lf 1140973575)) (node (lf 1286173) (lf 6912794631) (lf 3277107) (lf 1286173)) (node (lf 58827831894059) (lf 16443482325) (lf 3473779) (lf 58827831894059)) (node (lf 132504104607917) (lf 59930564976683) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1204243) (lf 68723570860061) (lf 136904768684216) (lf 1204243)) (node (lf 1237135) (lf 876619) (lf 3408193) (lf 1237135)) (node (lf 1417261) (lf 5570650139) (lf 3441023) (lf 1417261)) (node (lf 63225610002451) (lf 132507057873101) (lf 63225610002451) (lf 63225610002451))))) (node (node (node (node (lf 1204363) (lf 133602945163411) (lf 132507057627309) (lf 1204363)) (node (lf 10134659219) (lf 68723570745373) (lf 14020102025498824900668) (lf 10134659219)) (node (lf 4362346513) (lf 5436448843) (lf 3293509) (lf 4362346513)) (node (lf 11611234445) (lf 1810525) (lf 105562780467216) (lf 11611234445))) (node (node (lf 4899086345) (lf 101717107957927) (lf 132506990543024) (lf 4899086345)) (node (lf 188423) (lf 4362592303) (lf 8658034753) (lf 188423)) (node (lf 100617059377319) (lf 183623811121166) (lf 3473755) (lf 100617059377319)) (node (lf 97318524477583) (lf 1892455) (lf 105565330604086) (lf 97318524477583))) (node (node (lf 7453250302387237781643) (lf 8120705081) (lf 133605831098546) (lf 7453250302387237781643)) (node (lf 1946378251) (lf 106115221553312) (lf 3309861) (lf 1946378251)) (node (lf 11342766217) (lf 14228807826) (lf 3506539) (lf 11342766217)) (node (lf 62126769446929) (lf 136905372803303) (lf 1966192) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 103916399648939) (lf 70926621024313) (lf 96216999387275)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 3473719) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 188022394503190) (lf 3375481) (lf 129204361732267)) (node (lf 132504104607889) (lf 130307900334251) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 2617368583) (lf 133053122240658) (lf 1135037413930401964) (lf 2617368583)) (node (lf 12013723795) (lf 103916399599773) (lf 139104664527037) (lf 12013723795)) (node (lf 106113677893777) (lf 7315529805) (lf 3408207) (lf 106113677893777)) (node (lf 15906250925) (lf 139103053652125) (lf 102265050841116) (lf 15906250925))) (node (node (lf 1138699) (lf 101167352135846) (lf 64329148555347) (lf 1138699)) (node (lf 100065692762246) (lf 1581121) (lf 3260675) (lf 100065692762246)) (node (lf 100617059360903) (lf 7583965257) (lf 3162467) (lf 100617059360903)) (node (lf 96768768688270) (lf 1612345298024710182) (lf 131953610063926) (lf 96768768688270))) (node (node (lf 95118293082253) (lf 136902151184553) (lf 13724936101522781667380) (lf 95118293082253)) (node (lf 10537361555) (lf 1745101) (lf 3359023) (lf 10537361555)) (node (lf 12416524425) (lf 7852499029) (lf 3375473) (lf 12416524425)) (node (lf 106114751783081) (lf 136905372803273) (lf 131956831289446) (lf 106114751783081))) (node (node (lf 11745222795) (lf 103366643826842) (lf 136905641238745) (lf 11745222795)) (node (lf 10805797007) (lf 15638077641) (lf 3391803) (lf 10805797007)) (node (lf 102816082649227) (lf 729161) (lf 3375485) (lf 102816082649227)) (node (lf 8855301943827363070096) (lf 129758144315562) (lf 8855301943827363070096) (lf 8855301943827363070096)))) (node (node (node (lf 10134610055) (lf 7852171315) (lf 70926084186161) (lf 10134610055)) (node (lf 14161436819) (lf 139101174472877) (lf 139104597278908) (lf 14161436819)) (node (lf 1417385) (lf 13758980237) (lf 3359063) (lf 1417385)) (node (lf 8707709976289488486540) (lf 138553297830044) (lf 102266258800686) (lf 8707709976289488486540))) (node (node (lf 2885902347) (lf 1515577) (lf 1666395641519816754) (lf 2885902347)) (node (lf 5973155863) (lf 96718788228421268019740704) (lf 3449251) (lf 5973155863)) (node (lf 819750800968704134) (lf 131955422757064) (lf 3457383) (lf 819750800968704134)) (node (lf 35737416622125) (lf 1044962122311188646) (lf 131953878499386) (lf 35737416622125))) (node (node (lf 25839664226315) (lf 1531963) (lf 139104664576213) (lf 25839664226315)) (node (lf 102814874558603) (lf 843847) (lf 3506479) (lf 102814874558603)) (node (lf 1400875) (lf 14832836821) (lf 3359091) (lf 1400875)) (node (lf 132504104607919) (lf 1117020816129196200) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 7674638256168252850316) (lf 35738222026805) (lf 136905574121688) (lf 7674638256168252850316)) (node (lf 1319055) (lf 15638012041) (lf 3522875) (lf 1319055)) (node (lf 837765199746654346) (lf 16644776148) (lf 3359103) (lf 837765199746654346)) (node (lf 63225878454323) (lf 68727060930637) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 13355901063) (lf 11437260579666835947558) (lf 13577380161131920359472) (lf 13355901063)) (node (lf 1237015) (lf 1135011022429847708) (lf 8658067577) (lf 1237015)) (node (lf 30239724199943) (lf 14832738445) (lf 3490135) (lf 30239724199943)) (node (lf 11142112670088899641358) (lf 133606435250403) (lf 128654538260526) (lf 11142112670088899641358))) (node (node (lf 13624270987) (lf 3825655849) (lf 134156727894226) (lf 13624270987)) (node (lf 10330573028833030750216) (lf 106115288670369) (lf 3383707) (lf 10330573028833030750216)) (node (lf 3825606697) (lf 7718215763) (lf 3359083) (lf 3825606697)) (node (lf 35737416622097) (lf 66528037642343) (lf 131954281152576) (lf 35737416622097))) (node (node (lf 3154255887) (lf 11584834534455804051498) (lf 138554908754132) (lf 3154255887)) (node (lf 33537051025429) (lf 13423403142) (lf 3309875) (lf 33537051025429)) (node (lf 58827831861259) (lf 14832803989) (lf 3506547) (lf 58827831861259)) (node (lf 132503030833297) (lf 1630362445917470794) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 3422740499) (lf 68723839311925) (lf 1121530463204868280) (lf 3422740499)) (node (lf 87971266216078) (lf 614411) (lf 3473729) (lf 87971266216078)) (node (lf 4094009387) (lf 190221686292554) (lf 3473791) (lf 4094009387)) (node (lf 11289668611578937106450) (lf 132507057873069) (lf 11289668611578937106450) (lf 11289668611578937106450))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17562c481c30b35 0x175e0e181c70b31 0x175c2c281c10b0d 0x175e17682d08b0b) (w 0x134a298c5790a61 0x176e29a85d98ad6 0x17762e183bf0b95 0x14022efc57909f5)) (q (w 0x15ac2b44501897a 0x17861cf83b28ad3 0x1652267c579099d 0x12722cac2a7054a) (w 0x159a2f1c4bf0aee 0x15e42bb45e58af2 0x17a629885668bcf 0x14da276c57909d9))) (q (q (w 0x17b61d785eb8972 0x17be11a81450461 0x12742f3c5e70acd 0x13862f284e08be3) (w 0x15dc2f2c5790a9d 0x17d624e841f0be7 0x66a2fbc1710365 0x133c2a745f98242)) (q (w 0x17f6102826c8bf7 0x12722ffc1c1056d 0xaac2cc46018b02 0xa8c15285a48c07) (w 0x181e0ae819c8c0b 0x182615382a30b2d 0x136a305c2090011 0x45410084c50ada)))) (q (q (q (w 0x183613d82b089b7 0xffc0d7803f07dd 0x1252307c167039a 0x108a308c1850312) (w 0x114c221461387f6 0x12fe25f856e8c2b 0x144a30bc2a30569 0x78c16346198aaa)) (q (w 0x145629685148c37 0x12dc272461d89ae 0x15c42b984fc896f 0x14862bc85208c3f) (w 0x13ba310c4bb09e9 0x188429446238ae6 0x189625185cc8c43 0x1422313c5210add))) (q (q (w 0x18a626482c9096a 0x6b22bec57d0939 0x12e426a462b8262 0x12ee25d84e889ab) (w 0x145a28dc56b0a35 0x136228bc5670af2 0x146c28844d9897a 0x18be0e482c48c5b)) (q (w 0x4c411a4631852e 0x18d62b985708c67 0x172a31bc1490231 0x8f62d485bb047a) (w 0x46231cc1cf0231 0x1414164463b8392 0x45425a84c88c7b 0x1326229847a896b))))) (q (q (q (q (w 0xa24160818304d9 0x18de31b847c8c7f 0x1662320c28d04dd 0xa942d44599855a) (w 0x75c16046438b76 0x191e31184e28c8b 0x1102324c22504c2 0x12fc286464b88a6)) (q (w 0x193e1cf83ec8c9b 0x148a328c5790a19 0x194e28c85238ae6 0x172a32ac45308ed) (w 0x12942e54657893e 0x16ec25385ca894b 0xeb42f5851c8cb3 0x1764272465b86ce))) (q (q (w 0x17660ee82c489cb 0x6ca32ec1310771 0xd042e8465f8262 0x9ec13c85928cc3) (w 0xad42ef85768b27 0xefc1d64577893a 0x198e1cd85c48bbf 0xf5a332c16f035d)) (q (w 0x199e213842505de 0x19a609381cf0361 0x171a2c0c52d0b01 0x80c11844a5894a) (w 0xbb417984288cd7 0x154e25c85528cdb 0x19be2c8838b0b99 0x19c60c2819307dd)))) (q (q (q (w 0x98a339c5790a7d 0x94a33ac27d02ba 0x6fc15b4677822e 0x19ee2b5855a8cf3) (w 0x155a29fc5e50a7d 0xc6c20745798af2 0x54433ec429084a 0x1a06339856e8cff)) (q (w 0x11b225fc4bf0aad 0x14fc1f145578ace 0x139410f453f883a 0x6140bc44e58342) (w 0x12aa341c26f04e6 0x426286858ada 0x11342354687822a 0x1a262b98558889b))) (q (q (w 0x682345c5790acd 0x15cc299468d82ba 0x9042e5468f8ab2 0x12b425580008d23) (w 0x12b631a85508957 0x11b22a8c44b0871 0x5ea270c22309c2 0x15cc26846938306)) (q (w 0xb0a34bc4ef0d2b 0x12f427b46998216 0x13de2258488897b 0x16d225cc4b909cd) (w 0x1a6e0f881fb04e6 0x1a7601e803f07e1 0xfb22abc3bf0aad 0x1794286469f87f6)))))) (q (q (q (q (q (w 0x17960e385c68a1b 0x1a862248275092d 0x124a351c647043d 0x1a542ac46a587f6) (w 0x15162aa85448ab3 0x1a9e0c2818b035d 0x14da354c143035d 0x7ec13044b98972)) (q (w 0x1aae0ae83e28a6f 0x138c356c5730a81 0x156c2b585428d5f 0x1ac625e825e8ab7) (w 0x15022fdc5fb0339 0xd7424c45418d2a 0x1ace1de83a88d2b 0x16142d081bf0b19))) (q (q (w 0x161608d8222837f 0x10722d0c3f50915 0x15ac29a46b587ea 0xd6417a82d08a6b) (w 0x1ade08b82548ad7 0x11aa35cc45f08ed 0x7aa35dc44b06e2 0x9ca0f5c1ed022e)) (q (w 0x12e411141ed83e2 0x53423e44b9875a 0x1afe0b981b28d7b 0x1412360c54507c5) (w 0x1a1616480010d0a 0x7ce0f981f90d0d 0xb14161814b04a5 0x1b0e102823483f3)))) (q (q (q (w 0x9c2362c20504e5 0x18a408a46c78512 0x1b261ac84928c53 0xb42365c4530925) (w 0xba416f40298052 0xe5416783968d9b 0xe5e1ae843e872b 0x1b3e23b815108f5)) (q (w 0x11aa368c205088d 0x15ea2f3c49d0bce 0x12741bf86d38a46 0xbec17f86848dab) (w 0xbbc17383b88daf 0x1b6e0c981188db3 0x109212ec25d0875 0xfd41ef46dd83c6))) (q (q (w 0x1b861e384288dbf 0x1b8e1a1833d0d09 0x157a354c6a90365 0x1b9629484350a5a) (w 0x46225dc4bb0a3d 0xf241da46e7849e 0x78416346e9825a 0x12742c0851e8dd7)) (q (w 0x12722c0c2d706ce 0x6240bb46ed8af6 0x15c42b9857a8ddf 0x12162428571893a) (w 0x122a284c5090591 0x108423b457b8c3e 0x147e296851e8c3f 0x160c275c50309d5))))) (q (q (q (q (w 0x982281c49d0442 0x8dc16346f184fa 0x15fe2bf849c8de7 0x78c16045558aaa) (w 0x8400f82328deb 0x1be6126847c8def 0x8bc118801d0271 0x17ce2f9849c8df7)) (q (w 0xb24297856d0a09 0x14be0a582328a0b 0x8d22b6c249045d 0x11f237ec3bb003e) (w 0xf341da86ff828a 0x1c0e09683b48e03 0x1c161da802105bd 0x15cc37647078766))) (q (q (w 0xf1c23b44ef89de 0x55c17c83ee8ae7 0x1c2e0a483d48e13 0xea2386c37508f9) (w 0x141c164470f8732 0x141e29685288593 0xc12294c2a90b2d 0x165e1f683eb008a)) (q (w 0xb02277c4ef04c1 0x1554289471184ea 0x127436983808a27 0x34c145826e8aab) (w 0x1c4e16b83228da7 0x1c56133818502ed 0xada38bc3c70845 0xabc0df47198476)))) (q (q (q (w 0xabe03786be837f 0x1922306c2a30c19 0x12c400046498552 0x12ce25980008963) (w 0x452000c4af0001 0x131c08a44af898a 0xb9628582e4822b 0x130a24ec5830939)) (q (w 0x14b417244c38a5a 0x62a6800085cb 0xb22258c52b0961 0x13e425942c98a56) (w 0x1316251860c8967 0x1c4a263c2ab0ce9 0x148c28744f985fa 0x14ae06486f08a17))) (q (q (w 0x10fc1a380970881 0x153613c82b28a5b 0x1b522c1c5230dd9 0xc74213460d85fa) (w 0x1afe02081788ceb 0x107236ac5e309f5 0x145c1b246f18be6 0xd4c1cb446b88d6)) (q (w 0x11041aa8446872f 0x125c0c9840c86ab 0x1c6e069826e8a2f 0xe0a140c2810969) (w 0xe2c064848b0c4e 0x11542b9462784fa 0x1c7e05580088e3b 0xa541624721815a))))))) (q (q (q (q (q (q (w 0x17ce2f984188e47 0x110a392c6d5056d 0x2ac11847278676 0x1cae1258729840e) (w 0x1262396c6ad07bd 0xfd4378472f851a 0x17416d83268de3 0x1cc6285837e85b7)) (q (w 0x143a235c0a908d5 0x364107472d8e5a 0x14e2399c27104da 0xb5c1d4837f0a0e) (w 0x1b54159473585fa 0x1bce0da86f28e6f 0x122429584310701 0x14ae00c80088863))) (q (q (w 0x1b5a235c24108d5 0xb2429e42d585aa 0xf7c2a2851c8593 0xbf416b839b06c6) (w 0x62c0f4453d8682 0xb1239cc2c70586 0x124a39dc1dd0512 0x1cf622c85178a2e)) (q (w 0x109239fc3c70e0d 0x112423d474187fe 0x15da3a1c489046e 0x324218474584f6) (w 0x1b941bf44318716 0x1d1e18983ea8dcb 0xe361c6838f05a1 0x152a1c7c3990875)))) (q (q (q (w 0xd5c364454b896a 0x109c17784248d93 0xd9c00683288e93 0xe7c1f5474b85b2) (w 0xc3418483228e9b 0xd400684b28613 0x1a6201ac3270646 0xbac1da430d8532)) (q (w 0xa3413842eb8776 0xbb417986128967 0x1d3e06b82708d33 0x9c23a8c2d706c5) (w 0x1b5a3a9c28902d6 0x814117475585b2 0x1d6614881188eaf 0x1d6e2f386a10565))) (q (q (w 0xb023aec44908f1 0x8409b475f8496 0x8d2010c3b50766 0x4de05681350422) (w 0x1c1a3b0c3cf05a1 0x175a3b1c3b305d2 0x1ae22ebc3570632 0xaca3b2c2cd079e)) (q (w 0x9ec30b476784f6 0x100414884988ed3 0x15f433d84348ed7 0x1dbe10182348edb) (w 0x11f23b8c3cd0df1 0xfec1e884250296 0x1dd610180088ee7 0x1d4200fc01f0d99))))) (q (q (q (q (w 0x180428f87778682 0x8140b5826c8ef3 0x1df60c984968ef7 0xdd23bfc35106e9) (w 0x1e0e1658781859e 0xe723c2c20504dd 0x101424a439d8a0a 0x1e1e14482c08a0b)) (q (w 0xf52218c27d0861 0xff416843d5829a 0x1e2e20084948f13 0x1e361ff81df084d) (w 0x46239ec73d05a1 0xb341c9478f852e 0x84e10984da8f23 0x10fa26dc24b0585))) (q (q (w 0x78c08c479388aa 0x1a6436482d08f2b 0x52c214469987f6 0x1e6608582c48f2f) (w 0x9ca3cdc3c90db9 0x17c4236479d8412 0x7fe26e81fe8be3 0x103226ec51f0abd)) (q (w 0xd041b2479f859e 0x1e8e1a083628f43 0x11aa3d2c60b04dd 0x155a235c44b0682) (w 0x188413145578bc6 0x1e9e0f8822e8c43 0xb023d4c1dd0231 0x7743ca47ab8dce)))) (q (q (q (w 0x124c2eb84768f5b 0xbf439884f88f5f 0x1ec628a85468e63 0x12523d9c24f08f9) (w 0xd6422f47b5831e 0x8423dcc4790f6f 0x1eee11782330156 0xe823dec0c90701)) (q (w 0x1efe0b881b10266 0x223e0c16f04e1 0xe7c1f847c3819e 0x1f0e06887c28f8b) (w 0x9ca2bdc57b0ed1 0x6ec257476982ea 0x90c15947c7836e 0x6ec08a427784ee))) (q (q (w 0xd4421f41b7836e 0x1ac0d841bb86b2 0x1f260ec81ae80d7 0x6ea3e5c17104e1) (w 0x7340d747cd873e 0x6c434981b28f9f 0x7660ec81b08d27 0x36c3e8c0d90011)) (q (w 0xfb418a83048fa7 0xb341bc47d587e2 0x76c391437786ee 0x826104826e86f3) (w 0x11b623685e90759 0xb1a2f4c1490275 0x4ac0d64723821a 0x1f6614481188faf)))))) (q (q (q (q (q (w 0x1f6e138809304d9 0x131a3eec18b084d 0xc2c20c44c78192 0x14e428a832d0646) (w 0x10da3efc5310a9e 0x1a3c21a47e183f6 0xef408d84e08d1f 0x22270c3b30776)) (q (w 0x199a3f1c08f002e 0x17ea3f2c117039a 0xce22fdc6b502ba 0x62c15047e78622) (w 0x1fae04780088fd3 0x8ca088c1d70221 0x5742e247ed8262 0x1a8c13047ef8b6a))) (q (q (w 0x1fc634b825e8d47 0x1bbe1f886ef07d5 0xe4a3f9c2f30771 0x1fd624b8495063a) (w 0x7b23fbc1fb0871 0x1a2421c41ed82ae 0x1fee0fd821e8ff3 0x1e1a38cc1c10e31)) (q (w 0x1ab429947fd83ba 0x67a3ffc3af07ca 0x124422f480180be 0x1fc63f881a08923) (w 0x200e00c801b0775 0x66c12f811b0f4d 0x1faa3d3c4d9097a 0x2016119822f015a)))) (q (q (q (w 0x1e22403c1210b85 0x1acc23b47898cda 0x202e1e784229013 0x6ec406c4530a59) (w 0x10041488494901f 0x203c367820b0232 0x114c220843f012e 0xfb418a83f0901f)) (q (w 0x20460dd852c862b 0x107a409c2d7064d 0x16642d348158662 0xb1c15045958b2a) (w 0x201c2d4459981ca 0x205e1418590900f 0xfb240cc14b08f1 0x10c182481b87fe))) (q (q (w 0xfb40c983f104e2 0x1b3c08c816b062a 0x204422080970416 0x1ac424e4043887e) (w 0x58425884cc87e3 0x13360e7863a82c3 0xc92294c2ad0a51 0xec295450b8a16)) (q (w 0x9c201dc1af035a 0x1f6c01d452b81b6 0x1ac60b1863b84e2 0xbf435a850d0649) (w 0xd7422e450d8662 0x207624c8811892a 0x1182286c49b0a19 0x2240fc44106aa))))) (q (q (q (q (w 0x208e037882180e2 0x2096139818504dd 0xb7a301c6030b65 0xe7c1dd482785d6) (w 0x20ae1cf83b49053 0x20b60a581450359 0xa4420088110ed5 0x204616983ba8ed7)) (q (w 0x1172417c2910e65 0x1df424946958d2a 0x6cc0b386928efb 0x1f9620287e49063) (w 0x20ce0b3840107d9 0x20d60b186a704e1 0x16d222dc69508b5 0x182430146958fa6))) (q (q (w 0x18262f583ac8c07 0x18142d982a90b4d 0x18161fd84248b67 0xc9241bc2fd0645) (w 0x5a4138483985fa 0x166c15685a89077 0xdc424d846a907b 0x20fe0c1811888d7)) (q (w 0x114c24a48418296 0x21161cd85aa9087 0xbee17f82fb0dc5 0xc9217fc31d0819) (w 0x103619885a10c9a 0x73c2cc81450361 0xa340298119072a 0x21c047826f106a)))) (q (q (q (w 0x14e00380d901fe 0x21e16281a504e1 0x20f21cac1710fa9 0x13340d845999046) (w 0x3fc057801d0c9b 0x462057c83d0b32 0x2bc321459983a2 0x1c9e2248726815f)) (q (w 0x126c17e83310a7d 0x20f426686428a7f 0xec13482c4908f 0x20f432180af108e) (w 0x9a60a28118815f 0x20d40d88847858e 0x212605780d9107a 0x2bc42481d500a5))) (q (q (w 0x16c2029c643107a 0x190a424c5c1054a 0x3fc04780530da6 0xb12029c0af01b2) (w 0x1b4e14684b3034a 0x1032043c0d9010d 0x171c2c485cd05fa 0x54433e80550b8a)) (q (w 0x1b4c036849b0232 0x5c4043828904ea 0x190c16380af01b2 0x19bc41e8053034a) (w 0x21c14580d90da6 0x190c41e80af00a6 0xa2442381ac834b 0x190c41e8053010e)))))))) (q (q (q (q (q (q (q (w 0x20f426680af034a 0x5c441640538c86 0x2be12782c6810f 0x69624a82ff092d) (w 0x1fac00b801d0361 0x1036119822f05ff 0xe34369c3190725 0x1264308884786ba)) (q (w 0x206a425c1850312 0xbcc385484d82ce 0x11f2427c47908f6 0x117c1ac82cd0e16) (w 0xb3c19c470b909e 0x6240c781ac90a3 0x6c401e817a90a7 0x51408b882d10ab))) (q (q (w 0x18b419148578296 0xa34160462d86c6 0x1254423849890b3 0x216e1e38424908f) (w 0xe0a42ec24f10b1 0xcd4168485f85fa 0x218e31a851890c3 0x17ca347c68f0751)) (q (w 0xf622f9c4a107ea 0x219623a815105e6 0x137c09281130401 0x3c04184b10996) (w 0x66c0ce825f04c6 0xac427d84cf09da 0xc4131400f82ba 0x13ec26784ed033a)))) (q (q (q (w 0x3e0ae82b1001e 0x1782018c15d07c1 0xed2089c2f305d2 0x5340d84125879a) (w 0x18740cf4201876a 0x9c01286288997 0x9e32b85cc804b 0x15fa267c6250b75)) (q (w 0x16a226fc39b0bda 0x92c23e42a98552 0x18960c581188bdb 0x18a612582c3058e) (w 0x18a432bc3710b95 0x92416346298552 0xaa431481cf10cf 0x16ea314c2a30b76))) (q (q (w 0x92c32b48698546 0x72414b82c090d7 0x72435382c090db 0x3dc07a82330c6e) (w 0xaa41b5886b0cae 0x6b2314c8690c52 0x18a42cd403d807a 0xf40d846298556)) (q (w 0x11e41ac8788807b 0x10ea3c4c47d0cfa 0x13761a087a109ba 0x21ae0a681490361) (w 0x19aa437c3d10cf9 0x1bc332466b8156 0x21c606d87c08ccb 0x68e16081a304e1))))) (q (q (q (q (w 0x21ce1b5847d0cad 0xe8443ac12b0231 0xd9c43185a090ef 0x21cc05482d70b8e) (w 0x16a42e185cd0cfa 0x5c443a85e90b8a 0xa2414681af0cde 0x68c0858275057a)) (q (w 0x126c06c866b01fe 0xaf433241a38012 0x17a606d887101fe 0x9bc11388750275) (w 0xaec0a280f1106a 0x3fa0d1c5e90346 0x68e2f481a30fa2 0x190a2f4c7d301fd))) (q (q (w 0x68e0d180090cd6 0x68c33281430231 0x68e2f480f1106a 0x1f4c0d1883504d1) (w 0x76c0f081188347 0x12461ae84908bd3 0x13da35ac4a10d69 0x12842d044f7893e)) (q (w 0x1f460b387ce8b43 0x4da13bc2a304ed 0xa9438c4137800a 0x218e08b886e8e33) (w 0x1e9a3a2c2a30e89 0x12a438c47a78556 0x1d1625187448e33 0x10922fdc4a10bf5)))) (q (q (q (w 0xe7c382486f88ea 0xc6c19c45e18bc2 0x21c61cd83aa8e0b 0x166a43ac6770581) (w 0x6240bd48798556 0x21f60c4811890f7 0x21ee0d6803d10f5 0xeb243fc2490231)) (q (w 0xef43a0488185ae 0x221618883049107 0xb1a3c0c7810671 0x1d7c333488781ea) (w 0x19a40d781890d4e 0x19a408c81b10262 0x222643c88690552 0x92c445c0f7058d))) (q (q (w 0x10943a4813107ae 0xaa40c28193035a 0xf5e43481191112 0xf5c446c0f70589) (w 0x8ca1ebc88910d2 0x49c16380f381e6 0x222415483d70492 0xf5e155859b10d2)) (q (w 0x199e09881270ccd 0x166c14f88230d4d 0x92c39582c70216 0xfdc1a4839c8e57) (w 0x126c243848907ea 0xeb41d783c10b82 0x18d428d853506c6 0xb5c193850f0a22)))))) (q (q (q (q (q (w 0x46c09883310b7a 0x15403681ad0b0e 0x180c14e86a7030a 0x1124229872b0b7e) (w 0xa8c31482ab04ae 0x9d421683d70552 0xd2612681188547 0x6c21cec131109d)) (q (w 0x8ca079c39d01e6 0x3cc2cd439d81ea 0xa8c434824b058e 0x3ce15483d70556) (w 0x21a2151c095088d 0x3ce15480f30ebe 0x1c540c286690231 0x6bc43c43c1800e))) (q (q (w 0x3d411882110782 0x1d7c07982a904ae 0x21a4154824b058e 0x21a412582c701ee) (w 0x10401d40f38552 0xed417583d88077 0xe9410388208423 0x924108887f02ce)) (q (w 0x3cc1eb8233046a 0xf40d682a910d2 0x5c38f42eb8362 0xaa40d8803d05d6) (w 0x8cc3f1822e802f 0x6c41d0816710fe 0x1032175c03d035a 0x24422343c1807a)))) (q (q (q (w 0x6c44108207046a 0x21a400b82eb007a 0x223443440178552 0x21fc0d681b1030a) (w 0x5c3dd88690552 0x11b200bc2a904ae 0xefc16b82eb8936 0x8dc08d86290b8e)) (q (w 0x21a400b82c70b96 0x4c42e183d701e6 0x16221dfc2a9002e 0x21a408683d98662) (w 0xefe1eb85c7077e 0x14221ebc3d70b8d 0x172401a8363067e 0x1ca428a851f05ca))) (q (q (w 0x8dc29c87df016a 0xb5c17583ad0cb6 0x126c2e585dd0b86 0x3cc03e82a90c52) (w 0xaa400b81310236 0x18f201ac3d7077e 0xb941b184690696 0x2d428f85670956)) (q (w 0x14c43ef80a3014e 0x177c32d82eb0a72 0x170c00482d7005e 0x14b2017c49b0bba) (w 0x18a4017407d872e 0xd41eb83bf0236 0x5c097813101e6 0x166c07985cb0552))))) (q (q (q (q (w 0x1140bb40178556 0x5da017c3ed07d6 0x193c3a680450306 0x20140978008806b) (w 0x2d60568008808b 0x3ce1f683150821 0x21a2154c8270775 0x5e00b8879099a)) (q (w 0xd9a155c7a10b91 0x73408c42e585ae 0xf9219fc1d305d7 0x74c08c43bf85fa) (w 0xbde17b802c87af 0x9ba046c08d04dd 0x115c36943f78d7e 0x4b41d0440d884e))) (q (q (w 0x11a61028757103e 0x116e202845b0a09 0x1e1a236c18904d9 0x12fc21c450f8392) (w 0x10be21786de897f 0x14c612781cf0581 0x12b62d084ad0d69 0x8143ab801d0461)) (q (w 0x20743cf845c803b 0xbb423e445d834a 0x81422f456785de 0x161e35e81ac88bf) (w 0x117622e818f1039 0x3ce079818f07d9 0x8ba2dfc3410e69 0x4b408c45c18262)))) (q (q (q (w 0x1c9c24445df8466 0x141c2b786038702 0x17b2314c6010bc6 0x73c3eb45ed8f72) (w 0x11e43db847c8c7b 0x19a612783cd0cb7 0x11e231ec1710c79 0x7ec11046bf849e)) (q (w 0x1afe35f81188da7 0x1f6a38ac5150651 0x9a4118471f82c6 0xe6c2df4727846a) (w 0xc42ad84368b7f 0xf1c010455b8736 0x10dc2ac819a8e57 0x77437a81188ab3))) (q (q (w 0xef43ae46f58582 0x1d763c786f48e6b 0xf4423c848f0db9 0x11e237ac75d0dea) (w 0xab42d2475d88a6 0x101408c479f802e 0x1f7e37a824f0fb7 0x48401886af043d)) (q (w 0x1abe0fd82ad0736 0xf14185834b0591 0x10ec21b82e10282 0x66c1d583af07ca) (w 0x13541cd815d0d5e 0x1a2427385450bd6 0x4840fd821f09c6 0x1b9c37a42c9855a))))))) (q (q (q (q (q (q (w 0xf16146849485c3 0x1bd421284710a09 0x1f7c170829703ba 0x12e609084b885c3) (w 0x1abe2c481030b21 0xc9237ac0170ff5 0xb1230ec19d0c3a 0x5c27747df821a)) (q (w 0x1f8e0e082b489df 0xaaa3fdc3cd0f65 0xd043fb481f8a3e 0x209e33580448fef) (w 0x1b43e446658cca 0x188631083828f93 0x1da434c13110a5 0x3a243cc195031e))) (q (q (w 0x4a40d84889870e 0x9fe13f82808253 0x1eea140c1930c75 0x4841d5488d885a) (w 0x22460b981ae911f 0x68a449c8030551 0x5c2f141a98352 0x225e1e38478912b)) (q (w 0x19f2092c12b0249 0x1c7244cc85b0312 0x71c40a489b86d6 0x111c1aa8346913b) (w 0x122c1ee8382868f 0x18d4291860286ab 0x180e08d81ac87bb 0x101424c87490719)))) (q (q (q (w 0x180e0ab8602913f 0x3b2450c34b08a1 0x5c29b40ed86b6 0x228e22984968a6f) (w 0x215a452c1fb09dd 0x1d12453c1510c0a 0xe6401848a98382 0x5c0ae83f09157)) (q (w 0x1a8e00b86a287e3 0x228621b88a10875 0xc32456c39f101d 0xf3435f48af846e) (w 0x22c604b820a8d7f 0xfba459c3fb084d 0x1d8245ac183031e 0x101e2138429080e))) (q (q (w 0x101c3b0c33310c1 0x97c041821290c3 0xbfa041c01704c6 0x4c43f6822f007a) (w 0xbfe0e988a68427 0xf52453c39b0875 0xf56264875d05e6 0x17fa381c1510e05)) (q (w 0x1c241c145ff8daa 0xfe62a583f88e13 0xf922a5c2e906e9 0x22de1cd86ed0d5a) (w 0x1eea355c2fd0d55 0x1e2421248b9824e 0x22ee0b1867c8f13 0x1d3a45ec1630231))))) (q (q (q (q (w 0x614150474f82de 0x9c2150c26f04e6 0x12fc27b48bf8312 0x16ba25fc44b0682) (w 0x1e2227bc11907a2 0x62c42d48c187a2 0x78c46048c38326 0x1e1c0c186c69183)) (q (w 0x23161e683b88f0f 0xdd2463c4a10b8d 0x11ec23c835705e6 0x232e0e581ae9193) (w 0x5ac40d48cd82c6 0x23460e08576919f 0x462469c1430041 0x11b246ac1df03ca))) (q (q (w 0xfdc136446d8522 0x207414888be87ef 0xa441378119040a 0x16ec153859a8523) (w 0xa4608b8290917f 0x132e09084cb1025 0x982277c1f109dd 0x1eea34bc19f0d2e)) (q (w 0x1d243f348d7825a 0x23661fd83ef1166 0xadc08d82370465 0xf1c23e48db833e) (w 0x237e0ab81a091bb 0x1ea470c01d0011 0xa3c41d48e38656 0x23960ef87409077)))) (q (q (q (w 0x239e200829b1085 0xed2468c4a911a1 0x1712474c151028a 0x48444048eb85fa) (w 0x23b61a0843a9103 0x64c33e48ef83f6 0x64407248f1884a 0x61401748f3853a)) (q (w 0x27c11148f587da 0x22c422048f78236 0x33425848f9887e 0x46c40848fb8196) (w 0x23f60c984249023 0x116a47fc12110e1 0x1f64137445b852e 0x16dc0ae85d29203))) (q (q (w 0xf6402f85fa8b6f 0x50c11945d38b12 0x1fc60ae87f08bf7 0x125a481c1dd0581) (w 0x1d743dd49059192 0x1e6a483c12d079a 0x103424c490987f6 0x242e0ed87de881b)) (q (w 0xb0c16080f50bf5 0x43437545fb8492 0x243614b890a8dd7 0x1d363e281890e99) (w 0x50c0a687570bd9 0x45c46047c58492 0x92430d490f8492 0x2446078826e8c37)))))) (q (q (q (q (q (w 0x3d407887870bbd 0x8c4102870a9227 0x2bc07a89130466 0x1f16124890f0f8a) (w 0x272487c0d304e1 0x3a607180e906be 0x13240dd83d306e9 0xfec017435f8eba)) (q (w 0x244e46b83a2805f 0x240a087c10f06f1 0x1ed40d24379852e 0x1e2e14b878a8f6b) (w 0x19f2481c453109d 0x45c0f189158792 0x24660c781e8922f 0x2012242c3f50909))) (q (q (w 0x21e248dc009026a 0x102620584090636 0x102e0ee88fd0589 0x1d403b82f10059) (w 0xbc614a85d8805b 0xbda2ecc40f0855 0x35c41d42f782a6 0x98600b826081af)) (q (w 0x992131c01704c5 0x5c12f4265802e 0x181e00b860684bf 0x116a41dc4a91139) (w 0x23c046445b85c2 0x19e61538678811b 0x1882393c1850e4d 0x9344834621802e)))) (q (q (q (w 0x12e615684b890f3 0x10c22f6c24b0bd9 0xb844604431802e 0x174e00b85d2913b) (w 0x1b4a007c2a7001d 0x128437846d3802e 0x21860ef88608de3 0x132a44fc29b113d)) (q (w 0xb3442844cb855a 0x23060c1817890a3 0x1712433c1e110cd 0x7c413048fd87ea) (w 0x24761cd84dc920f 0x17b248fc2891215 0xcc440945ed829a 0x17f441f82c49243))) (q (q (w 0x42c14f4923851a 0x600081fe924b 0x171a0ffc2950c5d 0x174c2e2462f8baa) (w 0x21540d645d38b6a 0x1174124892290ab 0x117614682c50586 0x248e11388bd0359)) (q (w 0xb2033c0671121 0x9c20c3c1af030e 0x5a408c48918eb2 0x1dd413748919122) (w 0x19e2494c293124f 0x229a33cc2a70daa 0xb5c2e846d58682 0x6b22e8c7a106ce))))) (q (q (q (q (w 0x1d6a453c1d3024e 0xba3adc5e309f6 0x249a017c69f030a 0x24c15147c18f82) (w 0x249e1cd83be8547 0x6c40d9814b1179 0x24ae0e0841a917b 0x92347c39b0d1d)) (q (w 0x9605e80bf0136 0xf1c1da814310c5 0x7d4343409b8e56 0x7d62c1885e817f) (w 0x18a22c1c0170ecd 0xe42277c01709de 0x1622314c2cb059a 0x78c0574107820e))) (q (q (w 0x19d618c86748e57 0x4620fac1f50b89 0x1be23b3c72b05e2 0x324277492d87a2) (w 0x1af405744ef84fa 0x23f42e346bd849e 0x24be0e780ae91fb 0x1aaa498c10b0ecd)) (q (w 0xbf436f493387ea 0x32413c86208dbf 0x17142c882fd02ba 0x24d61fd87488c43) (w 0xac23c8c2cb0f21 0x41c2dd49378382 0x24ee31085ba9273 0x24523f1c2a70fc5)))) (q (q (q (w 0x1d3c3d24915822e 0x1ae099806a8f4b 0x22462c12b1189 0x3563a787a501aa) (w 0x4623a7c8fd0b99 0x5bc00447a581ae 0x6d413a863a927b 0x4842d7493f8566)) (q (w 0x231c2e649418b9e 0x24fe49f82b6918f 0xdfa4a1c14b07a9 0x17f2285c2fd0a16) (w 0x9ca020c7850082 0x6bc07d86651246 0x1eca332c1ad024e 0x93c3dc87b387a2))) (q (q (w 0x101a3dcc2e107a2 0x14d4387440783ba 0xbe41918511072e 0x6600c813a8a23) (w 0x1d2387c87d0849 0x57430e492380ca 0x84c2cd494585fa 0x1f8c1598237036a)) (q (w 0x59c1d242b5856a 0x72c03581ad0552 0x1f7620287dc928f 0x1b824a4c4590ae5) (w 0x216a4a5c717031e 0x136446d494d87fe 0x1bc3e748db8a02 0x1da606d8768929f))))))))) (q (q (q (q (q (q (q (q (w 0x39201dc0070075 0x1aa2024c04901a2 0xa9c46840e582e2 0x129e253875a91a3) (w 0x8cc118812f0ee9 0x6ae3f481aa8eb7 0x5bc41a86a90231 0x254612682308d53)) (q (w 0x68a1ddc1310775 0x61413441338266 0x1b0c36287850462 0xd042aa4953840a) (w 0x1bf609a86fc8aab 0x146c112881106d1 0x159c1ba4811896e 0x1f7408c495588fa))) (q (q (w 0x108c1e884cf092a 0x19642dd84a90b8e 0x17141c385be8fbb 0x60c0c583150932) (w 0x46416883a30b92 0xf443ee845908a6 0x108c40585c3077a 0x133c32c84270e2e)) (q (w 0xc562dd84a90b8e 0xbc1f785110745 0xb5c3e4859b0c42 0xcac25485c710a2) (w 0x1e4442383190726 0x1d6430885b50b86 0x1ebc3678119077a 0xe4c423894908b2)))) (q (q (q (w 0x171c26786590f22 0x16ec2eb83190952 0xe643724319862a 0x17141f7869f05f2) (w 0xd042cd805f0a16 0x4642e48183039a 0x52c2c4844908a6 0xbbc2b383350f5e)) (q (w 0x1712177c32b0e92 0xe8c1a0869f0e62 0x170c18c86cb0b92 0xcac461829b1096) (w 0x12a42e382ef108e 0xc542dd84cf0cb2 0x52c22c870c8633 0x4641e884250f5e))) (q (q (w 0x133c32c82ef0632 0x16ec18a84a90b8e 0x10940a5895485df 0x1a3c2e2431987a2) (w 0x170c46c83bd05ae 0x62c4618185084a 0xd043b083190232 0x124c2e4844908b2)) (q (w 0xbbc1c386cb0932 0x12a42e384cf0cb2 0x170a177c5bb062a 0xc5616982d70772) (w 0xd9c28e8619106d 0xcac1fd85c5062a 0x16a4054814506d6 0x11e42028119049a))))) (q (q (q (q (w 0x12a42e3861f0842 0x196417784cf0b76 0xbf439684f8866b 0xb9c1d985c30736) (w 0x114c16885c9074a 0xcac210833508b2 0x171420183f30cb2 0x16ec25485c707f6)) (q (w 0x170a19ac4cf05de 0x52c1da88730a7a 0xe941e884290286 0x171422981190b92) (w 0xf4440c84288843 0x12a42e384210232 0x101419a83fb07e6 0xbbc2dd84a90b8e))) (q (q (w 0xe12177c659099e 0xc4c18243358682 0x108e3e881188843 0x126c09081fb0ab1) (w 0x142e02f861c899f 0x195438087730749 0x36c448451187a2 0x14f61a083688a3b)) (q (w 0x16ec2da854d0b21 0xfec423454d85de 0xfac18885968ab3 0x187e0e686b08c3b) (w 0x188612681270781 0x195638382e70765 0x13ba32cc1c70839 0x224c10044ef8716)))) (q (q (q (w 0x59c46542018422 0x1a3e28f83688423 0x1bb22b8c571090d 0x7c23e46b18ff2) (w 0x1b042bf46e58466 0x1c061e484288d83 0x58c14481c90c75 0xb7e00d82de8e1b)) (q (w 0xb0a38bc24f0dd5 0x94423e472d81e2 0x187e461861e8e63 0x15c61fa84a10ae1) (w 0x9443b9c4531191 0x1f2607b864c8f5f 0x6b23e8c9030359 0x1cca00cc1af0032))) (q (q (w 0x1f760c1818f1086 0x24fa2abc3710aad 0x4cc0d947f982e2 0xedc17382de9033) (w 0xf2409587010362 0x1ede3db88dc85bf 0xa0621282810cf9 0x1442425c1330361)) (q (w 0xfec24c881d0bae 0xe941d183c90c26 0x1ede3db88969123 0xde2465c3e70e65) (w 0x236617083798cee 0x17c2360c2fd0d81 0x22ec140493f8cae 0x5c02985a48503)))))) (q (q (q (q (q (w 0x13e628984f89177 0xcb6197832d0a11 0xcbe16288410585 0xa161428287095d) (w 0xfe2143c82d0c49 0x200c32f43f98616 0x21060b78720895f 0x12924a4c0a90445)) (q (w 0x2556177802708b6 0x8f24abc1f10e35 0x66a11ec2370582 0x128430049598382) (w 0x5bc41181b292b7 0x2d4093822f0406 0x49c11782330406 0x24055876e816b))) (q (q (w 0x22f40b7807112bb 0x2d609380b5105a 0x2a41b384bb0da5 0x22cc0a686128977) (w 0x9c4085832e8c27 0x243a4afc0d30526 0x1f5c1d1490f8526 0x1c6e149871a8faf)) (q (w 0x6b24b0c1750a55 0x170a175c8a705d6 0x13742e446638cc6 0x14f616b853c92c7) (w 0x10aa4b2c0ad0ee9 0x15ac01584030666 0xbaa015c15505ea 0x214421342eb82de)))) (q (q (q (w 0x64c0c580f51246 0x5a400182f70a56 0x196c1e8811912ca 0x167217bc2050452) (w 0xcce2d1859f123a 0x162a215c2a70b75 0x19841b2452b8b02 0x644138456b8b02)) (q (w 0xf3c06d837505ee 0xf4408c896502d2 0xbde10282290cb6 0x162e0c68195084d) (w 0x162c07e8303008d 0x5a440d80db10a2 0x196c1e8811912ca 0xb3c10287b70746))) (q (q (w 0x8a417b847b08be 0x12c07a802c808f 0x46400188d500ca 0x81432d83d1008e) (w 0x15aa023c9650452 0xccc215857d0a36 0xe8c34f82f785de 0xb8404f801f0772)) (q (w 0x17c295401f86d6 0x10ac24e84d9033a 0x5d444886e90666 0x79400f815704ce) (w 0x11e41b5802b036a 0xb841e8892d05de 0x7c417580470a3a 0x8b4114809f040a))))) (q (q (q (q (w 0x258a00fc9650006 0x1802015c5c90cc6 0x24aa023c2ef0856 0xbbc2dd85c70e9e) (w 0x10e41cd866083cb 0x462133c5c9086e 0x259406d82290f0e 0x1f1414685fa85d7)) (q (w 0xbda175c2eb0607 0xdd217bc14d10e6 0x11e40aa835905ea 0xb3c39e433388fa) (w 0x117e23783751192 0x22fc2be867b04cd 0x117c23d84490b8a 0xbbc17b833307a6))) (q (q (w 0x14741d280030552 0x178c1de854f03ca 0xac45f88730b36 0x27c07e86a90552) (w 0xbbc1d280db0006 0x8a410281f105d6 0xae4b2801f045a 0xaaa0f2c3410871)) (q (w 0x13ec28f82b10172 0x70446885e3008e 0x258413a859b0856 0x8a62e385bb05de) (w 0x8a43a983030231 0x27c102802b055e 0x259406d801f045a 0xae40b85ba803f)))) (q (q (q (w 0x4e2114c3d90b8d 0x196a09cc2330f6e 0x1c2a133c24d07a2 0x4e42e342eb8bbe) (w 0x234427d82b3046e 0x45c21582ef0bc6 0x194016413984ea 0xb60018101020e)) (q (w 0x19942cd85bb0272 0x35c13881910fd2 0xc00f811702d2 0x8ca06bc20501b6) (w 0x464126826705d6 0x35a09cc01f040a 0x36c09c81690d8e 0x5a62aa85c881af))) (q (q (w 0x1e1a0c8c0f10f0d 0x1542133c2890e5a 0x17341a086bb0d16 0x92c01385cb0b92) (w 0x8140f88267046e 0xa44078845c85d7 0x136a148c45b0ed6 0xbac148824b0322)) (q (w 0x4620c8c2050512 0x64414682918bf6 0xbde0c8829085d7 0x17242e6866f097d) (w 0xbdc13a828b0b96 0x4e4175820503e2 0x2209cc19105d6 0x50c443408d811a))))))) (q (q (q (q (q (q (w 0x8c4117863f0232 0x3c419741918272 0xbae144826d0517 0x644124890110fe) (w 0x9241e041398272 0x6ba0c8c1cf024e 0x3dc353424981ee 0xbde0e482c70582)) (q (w 0x62433343038496 0x17c2199c64d035e 0x6b409885dd06e2 0x16d400b81c9030a) (w 0xc0c25285cb0272 0xf0617b82370b8e 0x16d42e180170aad 0x4c43e444398b96))) (q (q (w 0x8dc1e082c50872 0x72425285c705ee 0xcca1e0c3030272 0x103428243338392) (w 0x255414b889f080a 0xef42f8440d804e 0x3dc1b882370816 0x4e42da801705ee)) (q (w 0xf0420683330b96 0x46217bc1c90606 0xb020c8c2f70322 0xbde1258139124a) (w 0x46417b82bd0bf5 0xbde1f885c4857b 0x16d4165841111ea 0x11540f8843d06ea)))) (q (q (q (w 0x9d4463856d08f2 0x186c0a1814d0bda 0xaf435e80af09b6 0x4640c881390b36) (w 0x250c3dd42bd8496 0xb1a181c8790286 0x4641708303073a 0xcce15e824b0272)) (q (w 0x15821cec24b110d 0x5741f884170f4e 0x17142ad8663086e 0x16d42e385c30b92) (w 0x7c409c81910b36 0x21e4170839d12a2 0x4e412582c104ea 0x1124247891311ea))) (q (q (w 0xb04199884f1206 0xaf417088790606 0x92c09c81910232 0xc0e0ed8722857b) (w 0x8cc064811b0d2d 0x42c07a805f0b22 0xc0c39c85890baa 0x16d400b81170496)) (q (w 0x4e40c8859b0b8e 0xc4c22c83928667 0x173445a878b0932 0x17c4a2827d0b8a) (w 0x5c08583d90b22 0x16240c781b504ea 0x9d4161875f03b6 0x16d415e824b0b36))))) (q (q (q (q (w 0xe762e381910272 0x8c418180f50e71 0x6441ce833303e2 0xcce15e81170496) (w 0x19c408d87f10b89 0x1f9c2c4823300be 0x6442cd830301ea 0x9d409c85b5002e)) (q (w 0x1d2421386fb03e2 0xb1c16081931186 0x92c0c8833303ba 0x5a2125c2bd022e) (w 0x164400b80c909de 0x9c33785b50b9a 0x19d419c42bd8272 0x10143a484270932))) (q (q (w 0x7743ef8799057a 0xa5c14a82bc8607 0x186c08c43038606 0x16d214fc29f0216) (w 0x17c3f842f785ee 0x126c2da85890b8a 0x5240f8860505ee 0x3d411982310236)) (q (w 0x4640f1861b0dd6 0x4e42cd8275053e 0x92c0c8830310fe 0xa4612583030522) (w 0xa7e1de811b0629 0x17c40a8327033e 0x67e2ea858907b2 0x464087890d0579)))) (q (q (q (w 0x154c0cf810d10ce 0x18042bf84d90a2a 0x16d42e38017093a 0x6442cd8291094a) (w 0x20c209cc24b0272 0x4c415480031006 0xd6433683748323 0xd9a0cfc89711ba)) (q (w 0x58c3d5424b8152 0x17da148c1af0fb2 0x49c42a42bd8266 0x1c8c2ea42f78232) (w 0xc9e22987b48607 0x7e117801f0465 0x160a199c453087d 0x12a43f1439d8946))) (q (q (w 0xfc60b2894e8783 0x17e2024c1090091 0x104046440b855a 0x103600b87f0811b) (w 0x256220bc49f0d75 0x93c44e4439854e 0x117e0c587dc88bb 0xad2242c4a10909)) (q (w 0x74c16f42b58952 0xb7e0da830283a7 0x236a0c3c117030d 0x40c01242a7854e) (w 0x40e0b881ae804b 0x61a181c11708b9 0xf341d041878396 0x127e3ac849688bb)))))) (q (q (q (q (q (w 0x12861f185410341 0xb12251c0c90b21 0x2222254c1c90d4e 0x12fe1c2837f0182) (w 0x200226dc16b0fa9 0x1642282c5890baa 0x14ae2e685b509de 0x109a2a8c5131241)) (q (w 0x1a240f24557881e 0x21340e9811883cb 0x109c44283ee8ab7 0xffc0b3860f039a) (w 0x15b620885968ad7 0x160e34e80f3035d 0x622c5c8f301cd 0xfaa2cfc11902ce))) (q (q (w 0x1f5218bc321062e 0x50c29743218b06 0x17143a786c087d7 0x1b6c365452f918e) (w 0xb9c19c45839146 0x109421484030ec2 0xa24197826c85cf 0x228c0c986ca8513)) (q (w 0x168e1ec83248807 0xf7c192c7b10649 0x17b60ae83be8bbf 0x6c2033c1cb00cd) (w 0x16e2009c0150026 0x562c9858f0506 0xda2141c27b0af5 0x2de1a087a3016e)))) (q (q (q (w 0x70e02f81c30995 0x1b3a265c03f0841 0x4ac100457b88a6 0x164e0f187008b1f) (w 0x188c29b86a10fed 0x15ec08c45b98d12 0xcc619886588bef 0x48e16e8123075d)) (q (w 0xd043d086530f79 0x17ee21687648bf3 0xc1e183830f07bd 0xc3e42d831b0dc1) (w 0x16d2307c9170f51 0x4142c844c5898a 0x21142d641058b76 0x18fe20185f68c37))) (q (q (w 0x193608c894310b9 0x44e3e6811305a1 0x1142329c0070139 0x1fc00044518aca) (w 0x794376407f842e 0x85e40f860083cb 0x173232cc1510231 0x196e2da85c71152)) (q (w 0x254a330c51f06c9 0x1b441a380950122 0xffc1f74091840a 0xf443cb847c812b) (w 0x1d3c20c85c6868f 0x11ac2e583c70452 0x16a41de849b0902 0xdfc29385530b86))))) (q (q (q (q (w 0x1204085810d0cde 0x20fc0d844198682 0x1bdc257801b0e06 0x6e09883bb0552) (w 0x5c407b80f51031 0x6e1d2801a8777 0x11ae00480710d25 0x68a257c0170b69)) (q (w 0xc13981b3045a 0x34c332c16f00de 0x1c445e80448ccf 0x9ca022c005025e) (w 0x80c3b781a98352 0x199c39080450012 0x199e32184af01a6 0x4be11a812f0fa5))) (q (q (w 0x1f04139822d0355 0x2b4037816f01b6 0x6ae33384810e42 0x4ba116c7750541) (w 0x1204333822d0eea 0x19920d5c0450356 0x190c0d5822d81b6 0x6ae45f80170b6a)) (q (w 0x8d602985291175 0x20f2150c79f0b35 0x199e0d585298272 0x1f62081c4cd0205) (w 0x1f2c3ce84cd0fae 0x1c407783950012 0x14c081817100de 0x6ac00b85b50272)))) (q (q (q (w 0x2141c141038cce 0x164290816106fe 0x14fc0bf854f00ba 0xbf425686b50a1a) (w 0x5c2e288fd0b12 0x19bc08186670332 0x43420982290216 0x120409c84af00a6)) (q (w 0x1760da80598356 0xf8c02a8157035d 0x199c30c85451072 0x17408684130452) (w 0x12bc02983f505fa 0x2ea0b0c1ab0272 0xa1425580a50046 0x122c04280c701be))) (q (q (w 0x149c2ba885f06fe 0x1640e281610982 0xfd42c485910b52 0x40c24d85c505fa) (w 0x42c337810d0202 0x120409c84af00a6 0x1c4424540238356 0x8dc1fa81610aea)) (q (w 0x40c24d80230b8a 0x12bc029810b0cde 0x1740d584810272 0x40c2df84188047) (w 0x12bc029810b0cde 0xbf40d584810272 0x11841d0852c80b3 0x1c3408c891707a2)))))))) (q (q (q (q (q (q (q (w 0x155a02ec1d70502 0x1c3402e82cf10a2 0x75c09c8053021a 0x172402c828080bb) (w 0x75c08185c500ba 0x8c24084af0b8e 0xa0202cc1ab0cce 0x1641de85c703ae)) (q (w 0x199c08184af0046 0x62011c4810356 0x19dc08b81630c3e 0x16609c867d0a1e) (w 0x16a42e58691127d 0xef409c8023004e 0x1b9a02ec48100b2 0x1f6400c864502c6))) (q (q (w 0x4e402e8863078e 0x196202cc48100b2 0x2f202ec2c70e76 0x112012c025069a) (w 0x76408840458006 0x75c02c40858362 0x296120822280b3 0x156205dc3710495)) (q (w 0x211c21340bd926a 0x52442a40c78e92 0xf1c32a40df822e 0xf1c44c41039296) (w 0x58603681b08223 0xee205ec0bd1165 0x9b20bfc14d0286 0x4c40d685c1050e)))) (q (q (q (w 0x71609c85ba8357 0x16620ecc0030551 0x144c41b424b8396 0x9ec3a1839c8503) (w 0x1bd4301825e850b 0xa1e0fd84eb097a 0xd361b587310cad 0x1221b8c8290b91)) (q (w 0xd6c32943f58ca6 0x182c32040498092 0x9a40d880ef00e2 0xb04386863b02de) (w 0x3be266828d058a 0x514134c0f70361 0x18e416082c50232 0x58c417435b851a))) (q (q (w 0x3be09c80ef06b6 0x138c3448663086d 0x2a409c85a90442 0xd6e09c849b0b52) (w 0x841ad883d03c9 0x172408b864103e2 0x20742388449074a 0xa340c182c1046e)) (q (w 0x20bc0b586110312 0x5a20f2c0ef0272 0x142a0b4c0c1107a 0x16242e385d505fa) (w 0xd6e2cd82290b8a 0x3bc48f81690936 0xe1c0b5815708b6 0x20bc0c4872f03ca))))) (q (q (q (q (w 0x114c43a41698272 0xa3409c86110306 0xb1422f81f883cb 0x1b1a209c28d0272) (w 0x5a40f2841301e2 0x694456864c82d3 0x5a4146813908a6 0x232c1e241e585c2)) (q (w 0x7941d2828d0272 0x5fc2a587fa878b 0xf141ae811910ba 0x5fe0f281690746) (w 0x52c0a6835708fd 0x257c08c87f510ba 0x1d1c1c943c5851a 0xd74107800702f2))) (q (q (w 0x1234399832f1222 0x4e40bf895f078a 0x7940b480ef051a 0x1ccc145826e82ff) (w 0xa2e14681e50272 0x16a42c481c30b8d 0x70e114859b0b86 0x1c0bc83e7076a)) (q (w 0x50c0f0828b041e 0x464399885d029a 0xb840f2817f0e5e 0x5a4077828d0272) (w 0xa3409c81f882ff 0x2a42d741f982fe 0xd7605485a88517 0x147c17243c58272)))) (q (q (q (w 0x16a4120822309d2 0x166c2e588070b86 0x4e40bf86570a52 0x16a2172c3c501de) (w 0x1b6419c43c58272 0xb0418d81450673 0x4640f185930f36 0xb940868169051a)) (q (w 0xaae05482aa8827 0xab430044198a3e 0xf1407784190b36 0x104c0bf84a50cae) (w 0x50c0a6882a82ff 0x116e1cf88e910b2 0x21640bc814303b1 0x3bc07888e90966))) (q (q (w 0xfdc0d2843d02d2 0xa340bf811908b6 0x104c172816901de 0x1cac08c416983f2) (w 0x4620bfc2ef0e76 0xa3416182c50296 0xbbc39d817f004e 0xb14193873282ff)) (q (w 0x5fc46384a5051a 0x55c17781390fde 0xbbc0b488c682ff 0x9a0ecc7ef034b) (w 0x7e617787ef02d2 0xb9617786c70231 0xdd416582ed0bb1 0xf443d9847906b2)))))) (q (q (q (q (q (w 0x9c436382e50576 0x55c07882ef05c2 0x7640fc817f0fde 0x7e63ec82ee82ff) (w 0x5fc17787ad03b1 0x766054822482ff 0xb2e20585db11fd 0x11e2172c3c505dd)) (q (w 0xbba1e2c2cb077a 0x104e46383f78f5a 0x1ccc10780071181 0x83419382ef0272) (w 0xbbc09c84a5064e 0xc9e20983f70332 0xb4c1db82d70b85 0x147c1f083670732))) (q (q (w 0x139c27483f30a8a 0x5440a28221084a 0x126c12986570152 0xbbc09c82370b52) (w 0xb040f8817f05c2 0x94e2e2832705de 0x152427580a90441 0x25c199839907c2)) (q (w 0x210c1f981a50416 0x171411b81f10936 0xbbc25281390b52 0xedc0b4820c876f) (w 0xb040bf813904a6 0x1622129c32705de 0xb1408683b780be 0x116e177832707ef)))) (q (q (q (w 0xce222fc49b09c9 0x4842e1894b061e 0x43422d845f0236 0x9c172824f0232) (w 0xb141608237118e 0xc9c0f8817f05de 0x1174199425384a6 0x1afc08c43278eba)) (q (w 0x114c19983398742 0xa5c105820d012e 0x4e425288c7051a 0x22ac47c409785de) (w 0x4e43cd83f3091e 0x762199c2ef051a 0x12dc19985c30242 0x97c27984f10a8a))) (q (q (w 0x83408c85a90b6a 0x4e424d828d052e 0xcce177827503e2 0x4620ecc49b03b1) (w 0xbbc48b845b9186 0x191c0ec445f804e 0x9d40f885b504be 0x78c43141d985ca)) (q (w 0x4840ec81f908c3 0x9c172845f0b86 0x94c2e280970666 0x9a0ecc17f05de) (w 0x7ca129c2ef08c2 0x8fc16e8591018a 0x146c131822306d2 0x13442698623096e))))) (q (q (q (q (w 0x48424d840d0342 0x4640be805f0152 0x7640bf84470676 0xe9c1d082e50b8a) (w 0x162408585b504a6 0x7e413a82ef021a 0x17c20640c584a6 0x162406285c903f6)) (q (w 0x9d42e282ef021a 0x7e42da82e50242 0x1bcc37a40c584a6 0x13c426a84b70816) (w 0xbbc0fd825f09e6 0x11c447841f38242 0xb1c177813911f2 0x17241d383a1004e))) (q (q (w 0x7e42da80c503e6 0xb94177827504a6 0x316129862502fe 0x316062845f0b85) (w 0x2fa0f9c1d90881 0x16e02d80570142 0x13ac0d08223043e 0x23fc0de853b09b2)) (q (w 0x11c40f985c90596 0x242c1608589046e 0x464090817d03ba 0xf1c1e883a10b86) (w 0x17140bf849b077a 0x31417782e5004e 0x171447583e4817f 0x87c0de805a83e7)))) (q (q (q (w 0x13ac20581a10446 0x8dc0f9854909b2 0x4841cd82c10b12 0x170c0be81dd1216) (w 0xe943dc809b0232 0x66409c849b085a 0x9c17285c502fe 0xb9202dc0c505de)) (q (w 0x17c0d041bd8152 0x6f411184e709aa 0x242c1608589046e 0x484129811903ba) (w 0xbbc172817f0936 0x226c1b341bd818a 0xee436c82d305a2 0x13ac28d82230236))) (q (q (w 0x8dc2a485430152 0xe6418782c103e6 0x170c04d860f0852 0x126c02d85c9037a) (w 0x9c0bf81990272 0x2fc06282ef05ca 0x26e22385c880b7 0xbba05fc78f05dd)) (q (w 0x145440940c582d2 0x162402f81a109ae 0x48424d832b0ec2 0x6f617781390b52) (w 0x6f4163810d10a1 0x78c36e842702a2 0xbbc0bf879b0b86 0x14cc35686aa83e7))))))) (q (q (q (q (q (q (w 0x16a421483bd1102 0x7e617781e30272 0x195c19d82fd0c59 0xcac0de8457088a) (w 0x7640bf82d703f2 0xfcc2e282ef05c2 0xe9c1d0805b03e6 0x7e61fb82ee837b)) (q (w 0x126c0fc82fd0941 0xfcc0f185c502fe 0x4e42d4812103e6 0x6f42da421f85de) (w 0xbbc02d821f051a 0xee40a28722837b 0xc8c02f82d30b12 0x151c28a82fd0bbe))) (q (q (w 0x123c220839907c2 0xfcc2e281d902fe 0x1c0419583c903e6 0xbbc0de85c303c6) (w 0xc941f1421f80b6 0x17140bf81f905fa 0x1c0419581f307e6 0xbbc0f181bd0b86)) (q (w 0x151435541bd843e 0x16d40fd825f09e6 0x4e42d48275051a 0x1f7c428421f85de) (w 0x94e17781e305ce 0xe6c0d0854107c1 0xeca16ec49b0242 0x170c1e4870104a6)))) (q (q (q (w 0xe9410f81f905ba 0x7cc1f981bd0b92 0x16a42e2817f03c6 0x6f6177813900b6) (w 0x4e40de83790231 0x16e177805b05c2 0xcec1cc84330135 0x7ce2f482ee837b)) (q (w 0x133c11b84490789 0x1ab41f084150592 0x102c1cd82cb09a2 0x234c1da41f988c6) (w 0x126c0f9835a843f 0x94e0cc805b02fe 0x138c31180c904c9 0x99605481fb0da6))) (q (q (w 0x185445183530fe9 0x164413285c908a6 0x16d4132c2ef0216 0xb141608237018a) (w 0x7640bf82ef04a6 0x94e17781390b52 0xb2e32584530671 0x3405080570d0d)) (q (w 0x8940d081b90472 0xed408d819b0dea 0x7ec0bf849b079a 0x8e41fc400d827a) (w 0xb241f283e10372 0x342e1839b03f2 0x118c02d817f0b1a 0x170a02bc13d0b8a))))) (q (q (q (q (w 0x17542c481f9001a 0x17140bf819900ae 0x13c426a8545096e 0x4640fd825f09e6) (w 0xb2c2e483a50b6a 0x9d424081d902fe 0xbbc129828d052e 0x93c391400d85ca)) (q (w 0x94c14b811903e6 0x1722006c00d05de 0x3425240578596 0x3602d88c700b6) (w 0x16e2e4839f01e5 0x1722050c33b0cc1 0x23d416040f38c2a 0x7741ff87fd0746))) (q (q (w 0xf44168811908aa 0x6641e783c708e2 0x1d020bfc2ef001a 0xbba0cdc2ef03ba) (w 0x66c23e81a18dce 0x1e220bfc00d02fe 0x11cc237819b0f2a 0xbbc170800d02fe)) (q (w 0xc4433882c082ff 0x7740cd840708e2 0x1b720dcc2cf05de 0xff40dc811907a2) (w 0x5fe177800d02fe 0x6e60bf81a108f1 0x6e40ecc3d10231 0xb040c2881a8373)))) (q (q (q (w 0xbbc0dc81dd001a 0x14e428a871283e7 0xbe40f983990756 0xef4160818507de) (w 0x484213832b0336 0xffc0ee885b0b86 0xbbc172800d0372 0x14ec275894883e7)) (q (w 0x7e624d83990756 0x1bd427385eb1101 0x5fc09c80430b92 0x4840fc88cf0b6a) (w 0x216c0cd83bd0b86 0x3417283ff03ba 0x7cc11b82ef0372 0x11f40a681188087))) (q (q (w 0x60c1f7417f8342 0xdfc2c882f90f32 0x1fdc2af85070f7a 0x12642e483870682) (w 0x1e2c200844908a6 0x4e400685a9052e 0xbbc46381690b6a 0x21cc2fc419b8086)) (q (w 0x6e63ae85c9070e 0x16e428c88730f41 0x2a43ae85c90372 0x16440f480c9029a) (w 0x16a40cc830d021a 0x231c0b485b50272 0x10c0cd81a105de 0x7a645683d48373)))))) (q (q (q (q (q (w 0x32413a80a90c91 0xc340dc85910586 0x7a42e481fb0242 0x16d4006819b0342) (w 0x10c2d488c702d2 0x87a0dcc2ef0272 0x2a40a684dd0732 0x170c0bf836b0232)) (q (w 0x7a42e481fb0372 0x4e400685a90332 0xbbc46381690b6a 0x5fe021819b0342) (w 0xdac32487fb100d 0x13d428f82ab0152 0x16a421681fb0a6e 0x32408c82750272))) (q (q (w 0x5fc16082990b22 0x5a42da819b0342 0x6e602182ef118e 0x9840f8877f0885) (w 0x4841d5853b097a 0x170c1cc83bd05e6 0x203c22985f70eba 0x3240dc85c9115a)) (q (w 0xb0413a82990b22 0x4e400685a902fe 0xbbc46381690b6a 0x10e021819b0342) (w 0x242405f87a90179 0x9c177800d094a 0x1eb405e417f8086 0x9c25282ef0337)))) (q (q (q (w 0xba0dcc00d0086 0x66417781b9051a 0x10c01384a5001a 0x3243848262805f) (w 0x9d406285b5070e 0x14e4283853b097a 0x1e3c36e83bd0756 0x484252800d07f6)) (q (w 0xbc1cc81390b52 0xa642c8817f0b86 0x6e61778043004e 0x1f9c02f88df07dd) (w 0x1a9422b87610b12 0xeac29d84d90372 0x184c36e8935077a 0xfec24d878f03c6))) (q (q (w 0x484252800d004e 0x4e402185a90b86 0xbc1d1839905de 0x1294013819b02fe) (w 0x36177800d0086 0x166c25281d7018d 0x12943ed82ef001a 0xbc06282fe805f)) (q (w 0x342cd84a50c8a 0x924318402f85de 0xbbc006859b0392 0x21b411b82648087) (w 0x16a4006859b0c62 0x8341778139005e 0x10c0ab887d1086 0x4e4006859b0a62))))) (q (q (q (q (w 0x464177802f0b6a 0xbc006859b0a62 0xbc17081a505de 0x21ac302402f85de) (w 0xbc14b8119094a 0x10e006859b05de 0x10c25282ff1115 0x166c14b8119051a)) (q (w 0x10e177802f001a 0x4ac439875d0ba1 0x3dc0d8886b0152 0x4e42d480af0a3e) (w 0x2be177800d0b36 0x17240ab88ad0fa1 0x2bc27a853704c6 0x16a42da85910192))) (q (q (w 0x46402182e10dce 0xa6414b82750272 0x166c177802f051a 0x342cd8639001a) (w 0x10e177802f052e 0xa5c00686390b35 0x1a1a057c2ef005e 0x57c0ac80810432)) (q (w 0xf8421d84370022 0x17ac2a2867b075e 0x1a8c32484f309e2 0xfcc09e82750a6e) (w 0x17141cd81fb0236 0x109443d812b0b86 0xbbc14684a501be 0x342cd80af0086)))) (q (q (q (w 0x172a008c02f017e 0x2062f5887108ce 0x119410c84b508a1 0x10ec21b81590696) (w 0x204279855d04be 0xe6c01782750902 0xf7c1be843a8103 0x20414385490ac2)) (q (w 0x9d40fd839b0022 0x46c1f9813d0b8a 0x109443d812b0b86 0xbbc14684a501be) (w 0x342cd80af0086 0x1722008c02f017e 0x123c008808191f2 0x37c212887b10ee))) (q (q (w 0xa5c05784a5017e 0xa34021800d0b36 0x46177802f0272 0x2be0af830107c9) (w 0x8e445085630956 0x48c1a280a90da6 0x151425b867b0876 0x14dc27984f10bd6)) (q (w 0x7ec23182750902 0xe9409285c30736 0x17242e2800d0b36 0x25c14b81190596) (w 0x10c017801105c2 0xa642c880c905de 0x16d417282ef005e 0x46177802f051a))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,1056815),(7,174243515532930815350438074963846827999279),(8,2072705),(9,96768768417927),(10,1135009371148263485),(11,516155),(12,8486322025807343861928),(13,1089999768187756719),(14,1094477526137757831),(15,1121499123901980838),(16,8560329705972183711912),(17,1024063),(18,46524764910038195076809870288705732625),(19,16913465473),(20,954875282531164297),(21,105563586273341),(22,6494010595658303021089),(24,13355929156955920621615),(26,73450951463264431780536494),(29,96768768565387),(30,96768768655499),(32,1094478076094898315),(34,102816619552903),(35,28724166703),(36,990911225570402443),(41,102816552321087),(43,76473745623122430280433778),(44,8892384591956231446653),(45,76171182131349936496001138),(46,8892380088356604084384),(51,1058442131310518411),(53,1040428282691068039),(62,134156727894237),(63,35363220289262872636243974),(64,1099002566376079474),(65,6368958884011645846577117779017768),(66,8892118864733064626318),(67,1058448729185837225),(70,8965964399369407094918),(72,133605830910135),(74,1085496716369961130),(77,124258908258418),(80,235859404849174),(82,11437526295343385591830),(87,1630361895557357579),(90,102816619552937),(91,188024206442553),(93,188024609095735),(94,1139543212648005808),(106,8965964399368870273158),(107,9298280512273448853643),(114,1058448728514699406),(116,6936696433977169428620),(118,66498926925102680015872140),(119,139101174456495),(121,1139547609016713330),(129,1121528813870399661),(130,12886179873),(131,9664208929),(135,106114483200145),(136,76171514199766513923522731),(137,1094503917571219660),(138,222104838832168),(146,1121523315976298665),(148,792729753027199111),(151,6899906540167461298326),(153,69822365953250156289835071),(155,1089998115900416135),(156,1581239),(176,96768768655505),(180,16980123835),(195,6457139636504540332166),(200,8523413677836462317741),(207,1121528813870055600),(208,136901614207105),(209,56523739179593322934091839),(212,463043378348817685419123589183),(213,8523238035801391882410),(219,1819489987075645487),(221,133605831155925),(222,97863179329587),(223,1080959577744744497),(225,1080990366621352080),(226,1499200),(233,1085494518957334697),(236,136905372803244),(242,1139547611231428795),(244,626472924476872042703459106993),(245,1080969475564880016),(246,102814672379947),(250,1053912687723397146),(255,869290946961080477),(256,9150666051479267565734),(260,1094478076094660755),(264,1058442131310518414),(265,1040432681274704047),(267,1089941484473925654),(276,16107307089),(278,842273747377414207),(282,100067236380735),(286,1116996073896149049),(292,96768768688289),(293,11879702673),(302,111829881506887999276015643),(303,1414163272303001642),(305,1414163272302936090),(307,106115422945453),(308,96768768655521),(315,11806492703664504217632),(319,1842040971433844776),(320,576519581544792126),(321,316950432973831394360954322976),(322,63144820787416098778774548763889852448),(324,869297544366497952),(325,131953610063895),(328,75262753556493017099337870),(335,7047012391),(336,102266796621887),(337,133605830647955),(339,8782736489774992637541603795533838),(340,127008760971398),(341,188032729415735),(343,129204361674891),(346,792351447360743394244156686368),(350,71032915140390865480040511),(362,378343605150040070),(365,1504258905759424519),(367,869295894830129201),(368,139104932995265),(370,1056822),(373,869297544366497947),(375,1572993),(376,1085473624679514269),(379,8633913996643887603884),(381,45634766307334),(383,9335137971074227364009),(385,136905372475561),(387,1630361895557537869),(388,183624683593798),(390,139101174431901),(391,1121528813870227632),(394,15570616391),(395,129207784546445),(396,9187564045974153863337),(400,9298240006267967234218),(403,76473745663677369062719657),(406,224307956056145),(407,106115489947808),(408,13577380161132188672017),(410,190223229730842),(415,16174686383),(419,1121528812863619241),(420,136901614297260),(422,1044940678881411161),(426,7708172342585058639872488351555610),(429,8855491093360565272618),(430,1490967),(431,9335174031210079256745),(440,1058472919313989746),(443,2031833),(454,139103053611165),(455,1666456664415027250),(458,1058470169796796554),(459,133605831188693),(462,11806479192865622130720),(475,9664061455),(477,8671010148973494411327),(479,199018786078762),(480,11806425149670160719904),(491,132503030849708),(492,9664602193),(494,1032515441575166157706788044826),(501,100617193595030),(504,132502896615563),(506,990908476791333003),(513,1139547611231649965),(516,76171182140358783877128334),(521,16912883841),(523,1693422187489157176),(524,235861485223991),(528,14832722058),(529,1085496714557980814),(533,12885418031),(535,896306371691534365523446489162),(536,940939013525417482116043071517),(540,11142342363015744405542),(550,113643749955256794804297784),(557,1121528813870096552),(558,1121524965713928361),(564,623996742166819330510323900585),(565,8633913992245169766538),(566,1139541010403442861),(578,4612208498113751253054),(584,134706416558269),(590,28992077886),(591,1139544860908806312),(593,10469466139),(595,626464155262989642046774902816),(596,869290946961080462),(597,213856219643910),(599,1523775),(600,222652312666118),(602,224853617901608),(603,3449143),(604,31435871654542306642878486),(605,4243147492207272329271),(606,3547451),(607,104579020093099399841464394),(609,3514649),(610,11806753945428643217456),(611,11585118287070851620893),(612,1139547611231617208),(613,14832722063),(614,12953460911),(618,3481903),(620,3547439),(621,1058470169796780170),(623,38689869460746876463071270),(624,38386042693122816755359914631568482326),(629,3547447),(630,3383611),(631,1094445086584299549),(635,9187527987487635800118),(636,576519583088377918),(640,3547457),(641,4722645736836559159318),(642,91280319496422626523734054),(643,3514715),(644,224306009833544),(647,869297544769167533),(648,9335174030110903435433),(650,3514703),(651,9335151511563212128460),(653,3449175),(654,139100771647627),(655,3514711),(656,3383643),(657,3416411),(661,1135040709243666560),(662,134156727894228),(663,1135039063196680234),(664,1121502422705234089),(666,3449191),(670,188024206712854),(674,3481963),(678,96721149956649935203401760),(680,4722875446256547799054),(681,3481969),(682,576523980396544026),(685,1085496718316552367),(691,136903225057464),(692,3449209),(693,132506923163821),(694,9298240006267967471788),(696,4612208498113751007292),(697,1121530463808970968),(699,4722659250934311682080),(700,3383667),(701,1139547611231617193),(702,28186771518),(703,28455206974),(704,576517383058341910),(705,1139547611231649960),(706,11437733460926311882774),(707,75263602093209058765250726),(709,623988277804297944960393756820),(711,9150666051479267565737),(714,105565331505215),(715,129758144512204),(719,8671005642625155195048),(720,14020088508102268911676),(721,1504281447962853390),(729,105565600006207),(731,8855491099955487432747),(745,70729023284838300075294767),(746,95667176218673),(747,14832836817),(750,136354877808745),(752,1094503917638443208),(753,27717009470),(754,131945757810705),(755,4722911482202137542712),(757,3481959),(758,1630361895557357615),(759,100617260703894),(760,4722911475605067776056),(761,4612194984016132833342),(762,4722875446807511941168),(763,1139547611231617196),(765,9298280541962477576307),(766,1094478076094898346),(767,38689795484596856347287584),(768,28723642430),(770,1139543212648366256),(771,11142315338119512449038),(772,1914087023149891622),(773,1094477525801844870),(774,576519582350196798),(776,139104596893867),(779,96718788228420168709439520),(780,3481935),(781,8634112154473641828406),(782,129758144512209),(784,1121496924341788841),(785,3416379),(787,4722929492201660964893),(788,16913244361),(789,1040432131049119914),(791,131953073455153),(792,1139516820342284448),(793,1040432131183337622),(794,3416445),(795,1121515066820493479),(796,106114751783084),(798,8671010152272834715817),(799,1139547611231650008),(801,12886392895),(802,1085473625686343855),(807,1094504467595583658),(808,3383631),(810,127558852821201),(811,2031705),(813,9298239979319126777888),(814,1044962120432017583),(815,1040432130981970062),(817,128658296430691),(818,6899906538516784439359),(820,9298280542513239957673),(821,102816686727315),(822,132505715417264),(823,16912711773),(825,3383659),(828,4722659247634904252433),(829,3449203),(831,76171219020309195453202601),(832,3121515),(833,8633918497494601515146),(834,3099395317538511470598),(836,3416435),(838,91277847263391892178780174),(839,235850747658262),(840,16643465271),(842,10402971706),(844,1139543212648243404),(845,765696606766293043),(848,139102985822269),(850,1139544862318485724),(851,103915594293390),(854,3416427),(855,10470162465),(856,4722888963653842223154),(857,1612416766616289350),(859,136352328261805),(860,9298280542513307254996),(862,1121515067424448672),(864,576520133112479786),(865,1094477526070509718),(866,1094477526070542490),(867,869297544030929050),(868,139104060383445),(870,14564253830),(871,136905573990569),(873,11437499272096421175318),(874,1666395091227172914),(875,378343605217148934),(879,1630371792169033826),(880,1121528813870252208),(881,373840555345526790),(882,9187523493234663153830),(883,136902151184556),(885,106115221495953),(886,27918336062),(887,8670987639222433071242),(888,4612194984014522073136),(892,1121523865061089449),(894,1040455771018903687),(895,1121523865060974759),(898,130306155282576),(899,127558852821192),(903,1085495065357672616),(906,235850210787342),(907,136902151053457),(908,11806425149669825175584),(909,139100771729565),(910,9187573055923462799573),(911,846779546028318867),(912,12282159242),(913,106115221553297),(914,4722659250934043246624),(915,851280946833744022),(916,133603012305043),(917,1121528811319795872),(920,9187523502581048852648),(922,136901546647657),(923,4722659250934311747616),(927,1121528813870399688),(930,562985691509030944),(933,1540414696908734471),(934,1094503917571096749),(935,138554573144173),(936,188023401283666),(937,1058452027854921882),(938,378343605217583122),(939,1094477526137757862),(940,139100906021032),(941,6899911046515867697290),(942,1139547611231748280),(944,132505379938449),(945,127558852821209),(947,1121528811319722141),(948,129205167079563),(950,4722888963654916128830),(951,842273746773524627),(952,1121523315305275561),(953,1139547611231658168),(954,842273747645841542),(955,188024206712920),(956,576523981134954558),(957,8966176069101918019757),(958,139104597278893),(960,119311039004816),(961,1777869),(962,1094478076094898330),(964,76171514199765411257778348),(965,1139544861915488429),(966,1085496716772614289),(967,139101174472872),(968,14832705692),(969,1121529913046376658),(972,106115489988765),(974,1094477525197996179),(976,188024206589974),(977,188024206590022),(978,102815612772491),(983,76473745663670221029163176),(985,1121528812863496361),(991,68613440138143526198296711),(993,10537361542),(995,1747432393037717551),(999,1085463729074946190),(1001,12550627462),(1002,129207784259722),(1008,13651113095330338922551),(1010,9335169526511208620205),(1013,98416425255046),(1014,1040432681274695830),(1017,1040450824424702118),(1020,6490952961510737668298525853024288),(1021,1121523315305357481),(1023,32342566145363964701524006),(1026,101167352037514),(1027,126456051392551),(1028,108208048433055081740124230),(1029,1121528814205796553),(1030,1139547611231699156),(1032,1042415336882670586874615447574),(1040,96217066496138),(1041,11745247375),(1042,102816283992218),(1043,842274297670393994),(1045,1094503917638443174),(1046,101716571013289),(1048,6862977020473640075402),(1049,1139539913509036205),(1050,842269349196808334),(1051,183625623142470),(1053,1657386792259166225),(1055,11879669928),(1056,842273747377676439),(1057,1139547611231781052),(1060,1135012671428460607),(1061,69822365957758153963716671),(1064,14295900304),(1065,130303873360038),(1067,1053944579802652841),(1069,1121528814205984944),(1072,1121528812594897041),(1073,9298280541963685331113),(1074,131957033476281),(1076,1067480117562171565),(1077,128104850071694),(1078,1139516820946280621),(1079,9187564045974489211056),(1081,15570763865),(1086,15906201768),(1089,1085496714625130601),(1090,14027415690),(1094,837770698042949747),(1095,13208337187768711438383),(1097,127008760971407),(1098,27717009467),(1103,1139543208688459933),(1105,1139547611231649980),(1106,4722884429816101527578),(1107,1085468127255675049),(1110,9335174031210683621558),(1111,139101174210617),(1112,116010960470195),(1114,129206173704365),(1115,38689869460746876731506730),(1116,8929061902373466005673),(1117,100066296062006),(1119,12886327359),(1121,1121528813870096557),(1122,1121523314097250473),(1123,16913399937),(1124,136905574031544),(1126,842269349196734606),(1128,508942496047685664),(1130,16174686353),(1131,8929264565456276480169),(1132,1139543209829384365),(1134,1121528813870317752),(1136,8965959894120512241802),(1137,6493974569610130817105),(1138,1085496718383227025),(1139,9335174031210683146397),(1140,127008761127081),(1141,1917003),(1142,203417369460786),(1143,1666395090622832695),(1144,9298244509318241558704),(1146,8707921672960839467182),(1147,11437733509854981980215),(1149,222655064268806),(1152,869297544366456986),(1153,76473745663680668939780263),(1154,1139547611298496696),(1155,1414228693312036890),(1158,139101174341777),(1159,139100771664029),(1162,9298244509318174343337),(1163,9298244509318174482601),(1164,8855504605810728960144),(1165,1040432681274458250),(1170,9298028311794029002913),(1171,1630366294208208938),(1172,76471457997153916479946886),(1174,1121528812863414441),(1175,1121502421832769696),(1176,136905372475549),(1177,13356005721448724783151),(1179,792320314938127972792055300143),(1180,12886081569),(1181,8633941003392606756911),(1182,842269349062525062),(1184,8855473083357954695207),(1185,76473745663680668939722921),(1187,8929264559408224190609),(1188,1396149973103861798),(1189,1121528813870252205),(1190,9187564045425672847533),(1193,1094477526070411414),(1195,103366643654707),(1197,235303877877822),(1198,842273746773426310),(1200,129205234262155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2045948,get4 s2045948 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2045948 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe162805d11e1 0x104a013c011004d 0x4446340438022 0x1b9c461801880bb) (w 0x4e416382c50e56 0x174021802705de 0x6bc07b800d0b36 0x25e006859b0086)) (q (w 0xb1c16281850dcd 0xbbc0eb8097004e 0x46205fc00d0b36 0xbbc02e80270f66) (w 0x92062c097030a 0xf8421d83610616 0x130c34483a907ca 0x13a427185eb0a8a))) (q (q (w 0x55c054822109ce 0x162408585910202 0xef40be8237021a 0x58c2da81fb084a) (w 0x216c2e1839b05ca 0x17140eb853110fa 0x31432281a102ce 0x126c006859b05de)) (q (w 0x9c02e80bf012e 0x58c21284710102 0x6840b383a10272 0x14c4322887d10b6) (w 0x166c0eb8097018a 0x9c02e82ef001a 0x6244378644804b 0x342cd82ef030a)))) (q (q (q (w 0x360128097004e 0x340d081d90f11 0x4446380270022 0x2a4281400d8086) (w 0x3424e4011801a 0x1db2013c4eb004b 0x15141ef860d0906 0x3417e80230afe)) (q (w 0x1763ce85c88087 0x1d8a04bc1670641 0x1f431f8583079a 0x1ebc24f40bf88a6) (w 0x3449b40c583ca 0x216c1ff83a4818f 0x61419740df8e7e 0x48e00686008243))) (q (q (w 0x1db209ec00d0be9 0x57e00683410896 0x17220bfc2290de1 0x76c1db41898c9e) (w 0x68621f85c88337 0x17220d2c4430b91 0x182c2e441b9873e 0x76621683a48393)) (q (w 0xada0edc43d0b91 0x3415c41e3801a 0x7ce00682b083cb 0x17220fcc42d041d) (w 0x3420e420d88a6 0x866006841a841f 0x122210fc00d090d 0x8142e44221801a))))) (q (q (q (q (w 0x89622a85c8840b 0xaca103c2070b91 0x3420f4253801a 0x996006861684c3) (w 0x1132143c42d0745 0x10b435c428d801a 0xace00685028563 0x172215bc6c30b91)) (q (w 0x342f142b98e3a 0xb2e00685e68593 0x1bb216ec00d0af9 0x342bf42e5801a) (w 0xbbe006860c85cf 0x1722180c7290b91 0x34218430b872e 0xc8600686268623))) (q (q (w 0x172209bc42d026d 0x343bc43258a5a 0xcce0068894865f 0x9da0ddc1bb0b91) (w 0x342704277801a 0xd1621684908673 0x17221a5c00d09bd 0x3400742098412)) (q (w 0xd4e2f085c8801f 0x172200ec01d0b91 0x1d5c2e443618bfa 0xdf623485c886f3) (w 0x19a21cbc8430b91 0x1d742e4439f885a 0xe963bd85c88747 0x15da1aac00d06a9)))) (q (q (q (w 0x228c2e443a9801a 0xebe26485c88757 0x172201ac0350b91 0x17221dac00d07ba) (w 0x3445b43b7915a 0xf2647085c8878b 0x22921e7c74d0b91 0xd7c2e443d5801a)) (q (w 0xf7648185c886bf 0x235a1f0c00d0be1 0x10b445c43e3885a 0xfde006867887cb) (w 0x1722151c2a30b91 0x1042e440d581aa 0xfe647385c88083 0xfee2e4800d09dd))) (q (q (w 0x15521fec9430b91 0x1b142e44407801a 0x103600687248817 0x1722153c00d054d) (w 0x10b44a34413901a 0x106e41585c8882b 0x172220ec00d0b01 0x34360441f8f0a)) (q (w 0x10ce00687f88863 0x172221bc00d09f1 0x254c2e4407d80fa 0x23604685c8887b) (w 0x10fe006852b0b91 0x1542220c00d0d61 0x1e4c2e44443801a 0x100e20185c8888b)))))) (q (q (q (q (q (w 0x1cda223c5f70b91 0x34141444b801a 0xcc600683308507 0x1722226c57b0b91) (w 0x44c2e444518ee6 0x6e216801a8227 0x17fa0fac00d03e9 0x18fc2e44453801a)) (q (w 0x24604885c888ab 0x85e006842d042d 0xa12140c00d0501 0x10b4155400d801a) (w 0xaae2168418850b 0x1722193c3270b91 0x2fc2e441e983d2 0x31606285c8817f))) (q (q (w 0x208206fc42d01bd 0x6cc42983ef007e 0x23b201fc13102ce 0x24e40f284fb0af2) (w 0x22407b80e3002a 0xe6401f871f0126 0x6d40e5818b031a 0x6240d981ad07da)) (q (w 0x4c409c885302ce 0x1fb411b81f1038a 0xfe32d85ba802b 0x364137872704e5) (w 0x1bc00480ab0406 0x4e412a409380e2 0x78c19984fa81c7 0x38c17f85c7038e)))) (q (q (q (w 0x24c2da8017020e 0x162409c85bb046e 0x20cc1f281188127 0x2ac3f68301050e) (w 0x1c403780090cd6 0x7962ee883a81c7 0x1f940bd88a70231 0x153c07181e50b8e)) (q (w 0x1fb433585b50666 0x162409c85bb0126 0x1c403780090156 0xeb444185c48127) (w 0xb5c2f585c70696 0x46400b82e70886 0x170c2da811b034e 0x19ac180823307ca))) (q (q (w 0x2ac02a85890fda 0x38e038806f0012 0x5c2da81a30edd 0x4620d1c0ab000a) (w 0x8cc3b7824d1062 0xb9a003c0ab000e 0x170c055c2d70c12 0x68c003811b0262)) (q (w 0x41c0e3840c834f 0x108c10885c70b12 0x4640d181390b76 0x1034080818683cb) (w 0x16ec002843707b2 0xbfe2e181a30272 0x16d42c882790895 0x61c46681010212))))) (q (q (q (q (w 0x1417f81c70b12 0xbfe0d181390b76 0x171c3e781cd0e1d 0x4640f285c505fe) (w 0x1c0988127046e 0x1dda0f2c1a7077a 0xb7428d847d06d6 0x69c1de81e50602)) (q (w 0x68c00381310b86 0x1a541018824800f 0x17320d1c0050b6a 0x9ec2a685c7113e) (w 0x112c28081b5038e 0x16242dd8025081a 0x68c12b8017046e 0x38c12681070232))) (q (q (w 0x4e42dd800700da 0x1514217805c800f 0xb9c2da869502ae 0xc8424282ef0862) (w 0x142e2874f05fa 0x1762e680230b8e 0x16d406e8311087d 0xb9431a85230c46)) (q (w 0x38e2c885cd0046 0x17320d1c0231091 0xa942dd41a78046 0xbe0eb802e83cb) (w 0x16c2152c1170cfd 0xb242b742ff8046 0xc8611d82b28623 0x10a1a5c23b0895)))) (q (q (q (w 0x16ea021c3db0cc6 0xd5413143a98752 0xd56064838b04fa 0xaa21c5c0270445) (w 0x197c098817303b2 0x6c2037c06f0006 0x169407b816307ae 0x1ffa0b1c8bb002e)) (q (w 0x4cc30d85ab05ae 0x16b417e81630236 0x16940b880f501ee 0x58e0ab80171176) (w 0x74c24c81850231 0xbbc2d583f3070e 0xd0417e83c50862 0x7642d6816302ae))) (q (q (w 0x5ce16484fa82c7 0x15320c2c2c90a9d 0x74e0128501020a 0x582064c0c9080d) (w 0x6920b0c12b03a2 0xcec0d043ad83e2 0xf5e11b840c878b 0x11021edc27b0895)) (q (w 0x87446c43e58682 0x9e613c83d48833 0x16d2211c2e90fe5 0x9427588af0da6) (w 0x5a42d480a9095e 0x2e410b442d8272 0x2a401380170da6 0x32c3aa442f802e))))))) (q (q (q (q (q (q (w 0x141c1b4838106fe 0xdb41a081230a3e 0x85c1c3801706de 0x6dc0f940cb802e) (w 0x19ec21d81f704b6 0xccc16e88fb09f6 0x166c37784070732 0x108406780ff00da)) (q (w 0x33e00b83870012 0x33c03280d101fd 0xbbc2e185c5026e 0x16ec1a08107065e) (w 0x27c05880a70166 0x5c21785a90196 0x10b41c381010b6a 0x16a405483208197))) (q (q (w 0x1940368929046a 0x7c4069810100d2 0x1712067c1070e36 0x1fac45f896105de) (w 0x7e2068c08f127a 0x3fc04780d1015a 0x34c38d8101019e 0x10b41a0890f0526)) (q (w 0x10b42dd83870196 0xaca065c105011f 0x4640f08723046e 0x2a42da801703f6) (w 0x243409c85a902d2 0x23e04786af0196 0x862065c08b0135 0xf040e084ff0aa6)))) (q (q (q (w 0x34622483ac819f 0x111411283991011 0x39c04481f8820f 0x69c29741f784de) (w 0x4860908118846b 0x11e43be83cd0231 0x3242da425b9192 0x6bc064c2a10b22)) (q (w 0x125c24a838710fa 0x96c15f82bb049e 0x322177c1690272 0x4640ec819702ce) (w 0x12341c98707063e 0x762064c3870f22 0x6bc01081190802 0x93c064849910fa))) (q (q (w 0x4e415f82bb08e2 0x86177845902d2 0x123c16084cd1231 0x3243c784988193) (w 0xe642af87e08577 0x16a43b182ab0b6a 0x4e43fd83cd06d6 0x4f42db835a8557)) (q (w 0xef4150859b07de 0x11f40da84cd107e 0xe4c1ba82c10626 0x32415d8791068a) (w 0x112422c80210556 0x4e4170822905de 0x5a408580f7021a 0x32614285a88043))))) (q (q (q (q (w 0x4e4142c2dd0a36 0x8425782a18cae 0x12bc142402182d2 0x80215dc1390557) (w 0xaf409981d9010a 0xaec14280f501ee 0xaaa042c10b0272 0x2141cf84cd0522)) (q (w 0x21601080f70272 0x21f40b3885b0469 0x46426681af02ae 0x2141b586570ff6) (w 0x37a042c02101ee 0xe7c08c85fb03ba 0x7e43a9805c81bf 0x38c48085910232))) (q (q (w 0xbfa02ec66f0272 0xbb438241f9855a 0x252c06f81dd084a 0xe7c02e8119078e) (w 0x84078810d0216 0x77632b828480bb 0x2142cd81f900ba 0x2042010c1390042)) (q (w 0xb7434d867b071e 0x101c1a080a90182 0xa841cf81210b52 0x17633780210272) (w 0x174042c053095d 0x163a02ec1390042 0x76408c839f122e 0xa46010805d03fe)))) (q (q (q (w 0xb4c2da84bb0b51 0xb1c11b81510772 0x18f409581cf0cae 0xa4409c8021073e) (w 0x8402e81ff0232 0xda414f85048257 0x43c1ec85d5027a 0x37c08c85c70682)) (q (w 0x16a4054821706d6 0x9426c82dd0a36 0x4ac2cd81dd073e 0x4e4010808500ba) (w 0x53443980c880bb 0xb0c16382970232 0x32609c82dd0a36 0x16a42da80a90da5))) (q (q (w 0x5a401080c9046e 0x4e416e84b700ba 0x8602e8169095e 0x1763188639058d) (w 0x2f437081d90ca9 0x59c0ec40bd878e 0x3260d881ad1126 0x46205ec45b0179)) (q (w 0x197a064c1310192 0x25206fc63304d6 0x7644b0816b110a 0x2564a581031186) (w 0x16d42d482790b21 0xb42095c4a30b76 0x16d20b3c373061e 0x1444158412b8256)))))) (q (q (q (q (q (w 0xf1c370834d10a2 0x2f4158416b8cae 0x1dc41e386e110a2 0xef411b8872817b) (w 0x153c0e3883b081a 0x32445f41c78592 0x2f42e38589038e 0x71449c86570ee2)) (q (w 0x9e6064859a84d7 0xfda05ac0b50191 0x24e42c485cb048e 0x17c1534291838a) (w 0x9410b8589013e 0xa420dfc199037e 0x24e421581bf017a 0x173205ec26b038a))) (q (q (w 0x24c1cc84af02be 0x6c406480b511d2 0x172c2cd81310426 0x24c3b882788127) (w 0x212a049c021017a 0x16cc02980f701ea 0x5ac0e385c6816b 0x2d42dd8589050a)) (q (w 0x2d604980211272 0x16a42c4823b07ed 0x2f62cd89390b76 0x24e0108093016a) (w 0x842d481e50509 0x59a05ac09306d6 0x57e33686e110a2 0x326109824d0191)))) (q (q (q (w 0x3242cd88bf037d 0xddc05a81c502be 0x8449c809306d6 0x85c04f82a68127) (w 0x1624142805f004a 0x16ea05ac9390b76 0x162446e823707ee 0x7ac05a836b0cae)) (q (w 0x6d401089390332 0x71c2dd40b58126 0xcfc2e389390b12 0x2d42cd80930042) (w 0x4c403788048193 0x24e414281c507ae 0x166c06481b50042 0x1262037c093016a))) (q (q (w 0x62c45a80150996 0x20fc08c865f10d2 0x20140a587210c66 0x24c00d8131055e) (w 0x56010806f117e 0x58c100812503dd 0x4cc0d9883503b2 0x3dc07880f50776)) (q (w 0x166c2d981a31176 0x1bc0f2842b002a 0x92c00ac0210126 0x4ac46681188037) (w 0x1f0c07f406f80da 0x1ac037806d0212 0x540b080210036 0x1ac0c3811880df))))) (q (q (q (q (w 0x58403780f50036 0x204200dc01500da 0xd0447783990152 0x16a40fd82dd0cf6) (w 0x8400d85950b6a 0x1be11d85ba80d7 0x9d4060838703ed 0xcd41bf8101020a)) (q (w 0x171c36b8719018e 0xd0410b836f06da 0x9428080470a0e 0x88c08f82b303fa) (w 0x16a416e84b70152 0x16a4035806f0b76 0x8400d85950b36 0xda40a2831480d7))) (q (q (w 0x85c28f834d10e6 0x166c0548341008e 0x8400d83c70b2a 0x16540ee85a900d6) (w 0xeca00dc0210036 0x11241de86a503b2 0x1ae2e582cb07c2 0xdfc2e5828d05a9)) (q (w 0x28c169806b070e 0xd0410b87a3014e 0xb2a035c2dd0ad2 0x171c2e580c70d42) (w 0x171a037c0250a02 0x1ac037808f08a6 0x1ae02385070a3e 0x195c03582470b95)))) (q (q (q (w 0x91c20b85cc80d7 0x1ac2e582dd0ad2 0x243ac80d680d7 0x20940ab820304e2) (w 0x45c2e386950872 0x4d401284d904ae 0x1ac04a801f0236 0x1be010801b038a)) (q (w 0x972049c1df033d 0xbe41f683350732 0x55c1a088b5031e 0xfc026802c816b) (w 0x23243be87d501c6 0x110421d84490732 0xb616e867b022e 0x31c04f80b90f41))) (q (q (w 0x7c412c8231056a 0x5742e280b5005a 0x171c2da843902ae 0x141c33d850109b2) (w 0x11c16e80250a3e 0x1bc446811b0126 0x71400a806b0682 0x1262016c0210036)) (q (w 0x9d42e68401011e 0x70422980c7098a 0x10e2026c94d0b8e 0xaa40ae85c70236) (w 0x1340ec85c50206 0x6c0e281370b6a 0x13601284d90a02 0x13c412820301d1)))))))) (q (q (q (q (q (q (q (w 0x404082827501a6 0x2542e38453018e 0x540128501009a 0x1ac010801b038a) (w 0x8dc010801b038a 0xfbc2e2404d805a 0x41425f82f905fa 0x11c20685070202)) (q (w 0x62c41f818f031a 0xb411b804d036a 0x6c0e281170682 0x7c1f1402d8042) (w 0xb41a48119025a 0x8400d81c500d6 0x58420a8118805b 0x5600d80150262))) (q (q (w 0x22fc00a802d0b35 0x48a00ac021002a 0x5cc0f9401b8d1e 0xb618885a08043) (w 0x672026c3f30431 0x57401284d900be 0x75c0f3859b0b12 0x16d400b85c5036a)) (q (w 0xe64169833880bf 0xefc05d80a90482 0x173417085cb0cae 0x4e42d4880706aa) (w 0x1ae00b859b02ba 0x9d4170823d1291 0x128c26382630b9a 0x57409c85a9002e)))) (q (q (q (w 0x2a4052406f81ba 0x1ac03785c4811f 0x141c28f859b0b8a 0x15bc16e84b70246) (w 0x1ab401284bd0592 0x462035c01705ca 0xbc41638299054a 0x1ac2c8810b0f32)) (q (w 0xb1c42b811880d7 0xd52037c10b05e2 0x94283856f097a 0x173400b81230592) (w 0x16a42e28419012b 0x2a42c240a58272 0x2ee0bd803d016b 0x2ec0d6811b011d))) (q (q (w 0x1b9c2e582dd096e 0x16a400b8237014a 0x1ac03785910272 0xb1a047c05f0b6a) (w 0x17c035808f0492 0x44409d40a58b6a 0x2ee09c82e110c6 0x46c05d86910715)) (q (w 0x5ec001803d0152 0x4e42d48017014a 0xe02f85b500d6 0xb0400182970129) (w 0x1ac0378591011e 0xe2da85c500be 0x16a42da80170169 0xb7425b82690272))))) (q (q (q (q (w 0x168a01ec5b5002e 0x154036805f85fa 0x5c2e281230a2a 0x23dc07f406b8b6a) (w 0x12dc2d4806b0362 0x1be2da801705ba 0xec0d784a902f5 0x19bc0fa403b899a)) (q (w 0x4e402980ef01a6 0x1ac2e3408f8182 0x23c001803b00d7 0x1ae001806a8077) (w 0x48c2e3851500bd 0x1ac02980ef005e 0x4e42e2805500da 0xacc0f6852e80bf))) (q (q (w 0x16a402980ef005e 0x133403740538272 0x27c02980030b8e 0x4e401d805f01fe) (w 0x14e02c80028077 0x1660d781570469 0x17340da81a70de1 0x8a42e385c500b2)) (q (w 0xec08685cd00a6 0xf2029c03b01ee 0xec0298169099a 0x8dc43686388077) (w 0xb6c258403d8076 0x56409281150b86 0x97c08c80370186 0xf4160827507aa)))) (q (q (q (w 0xf642c4823f0472 0x1644436810d0d22 0x145401d8237061a 0x171c01284bd0246) (w 0x76400b85c50006 0x16d409c85a903f6 0x22c4193403782d2 0xdc09c811900ae)) (q (w 0x5a4436805d0d22 0xec11b81390b52 0x15c439a85f2806f 0x5c13e85c70452) (w 0xf62e285b50006 0x8dc01e850f0231 0x164408680370b9a 0x4e42d486910216))) (q (q (w 0x69c016403d8076 0x171443185c70cde 0x73c29882750b9a 0x16a40858691007a) (w 0xb601b803b0272 0xb401b802f0005 0x6d40ea817e8007 0xc2e38085058e)) (q (w 0x8dc01b85cd005a 0xe09c85c50076 0xe8c11b81050895 0x9d43ac8293079a) (w 0x3ca016c6430b76 0x147c0f883650676 0xbe05481230566 0xb41d58451046e)))))) (q (q (q (q (q (w 0xdac2d481690c86 0x40403b8938805b 0x136430381e300aa 0x171c2a481c10a02) (w 0x63c20281950062 0x19741a485bb0b36 0xba401785a90272 0x175c20982d10732)) (q (w 0x11dc11b836b06ae 0x5c2e2820d0746 0xeac1cb831d07e6 0xde25181f48063) (w 0x5c01883cb071a 0xc61d583870b6a 0x83423b836b005d 0xee00b82370b52))) (q (q (w 0x115414d8387006d 0xf1c1e688650232 0x95c01880170076 0xdc1d08080806f) (w 0x18ca01bc20d04ae 0xc9201dc1ab1082 0x32c075403d8376 0xc5c47a82070546)) (q (w 0xc1421083e90012 0x14e04886ef0faa 0xdd202bc3cd0835 0x108c0e14059844a) (w 0x11e4112813906ea 0x7844978143029a 0x93c39586bd058e 0x147c023405d8202)))) (q (q (q (w 0x264054833b06ca 0x162c21e81c90b52 0x1a342e2405f8202 0xb9c1f7811b09aa) (w 0x11cc2da817702aa 0x22407081a50412 0x10441c8805f0116 0xbcc1b58105022e)) (q (w 0x3ec07e805500f6 0x1a40328009060a 0x4043c1802900f2 0x19b4215893905da) (w 0x16a2014c05d06ea 0xe8c11b824d005e 0xbcc1b5842b0052 0xa62cd805d06ea))) (q (q (w 0x170c40288070155 0xef423a83cd0292 0x17e00885a8805f 0xbc23c8237049a) (w 0xd6402481a503e2 0x414014835706a2 0x1742cd842b1272 0x1d3c17d83de8053)) (q (w 0xdbc0de85c5122a 0x47c1b3801b00ae 0x88c18a81f1100e 0x8dc0a285a90566) (w 0x45c223847d0df2 0xb9435680470a3e 0xbe21582dd096e 0x1440e088e30279))))) (q (q (q (q (w 0xf440a982d10b8e 0xba028c3bd07a6 0x40402886f906ba 0x8942158939020a) (w 0x166c01485bb0d9e 0xc541b3402980ba 0x16a405480470a3e 0x8941c88049100a)) (q (w 0x21cc23c83a30f06 0x50c0a5814d08fa 0x41449c859b0052 0x159c02c402980ba) (w 0x51c0a2807908f2 0x744036886b0362 0xa402e81011272 0x21ac37f81b0805f))) (q (q (w 0xbc49c81d100da 0x1732014c05d0052 0x16d41d485bb04f6 0x16ec2f28588805f) (w 0x354015402f805e 0xbda023c2750b9a 0x45c093822f040a 0x4b437283b880a3)) (q (w 0x70a02bc3cd049a 0x4e412780598dd6 0xc0c0cc87830226 0x66409c805880bb) (w 0xc0c127805d0ff6 0x124c1f381ac80b3 0xf740f488c90b36 0x4e4106835f076e)))) (q (q (q (w 0x249202ec303049e 0x166c298892f022e 0x39202ec05900ba 0x166c497805d01ee) (w 0x1d3c107405980b2 0xb242a785c705be 0xc0c38b824f0452 0x4e42cd81f900b2)) (q (w 0x174a001c0590006 0x1762e685c70baa 0x8343c188c90a2d 0xc0c02c8003089a) (w 0x11741d14003849e 0xb4105405986be 0xd4407986cd000a 0x11341dc842306ea))) (q (q (w 0x1640a28151049a 0xb60dd8412800b 0x113401680050741 0x112c00885a6800b) (w 0x934416859500b3 0xf9c0018029046e 0x9d401680050d92 0x3cc0f883570756)) (q (w 0x169a032c44d06a2 0x13da034c5bd111e 0x14d403488d10476 0xef408b805905ba) (w 0x10742e740598856 0x8cc2dd809f019e 0x6b42cd842b00b2 0x1941d183dd077a))))))) (q (q (q (q (q (q (w 0xfcc1f3827503e2 0xd4436483ab01e6 0xdac001802906ae 0x44c1fe802d0732) (w 0x11343c180050d32 0x16bc145822280b3 0xb7422984b71282 0x16ea032c42b0b76)) (q (w 0x9d416484fb04a6 0x21c1f385b3092a 0x934032859b105a 0xdd417983a3046e) (w 0x1434c811300b2 0x11341068783005a 0x17a002c0030052 0xdd41a881a503e2))) (q (q (w 0xc0d183a10846 0x11cc01e8145046e 0x2a420e402d800a 0x1401ec1a30b86) (w 0xb408985a90006 0x166a016c78306d6 0xba42e388c508a6 0x8941ba82ed1016)) (q (w 0xf340898479081e 0x45c2dd823b007a 0xb42d4878306d6 0xa400280030346) (w 0xf600285cc805b 0x8141e487690741 0xba02cc3010122 0x3d4336805f80f2)))) (q (q (q (w 0x8bc2f7814301fa 0xbd41768023049a 0x1440e8802e80cb 0x45c2b6803f0b36) (w 0xdd403281db0046 0x15c1268059044a 0x14016803d0f06 0x16d2028c0290006)) (q (w 0x16ec073866f0506 0xfac1f980f901ea 0x1443c4880b036a 0xdd41c8809d05da) (w 0xf40148479044a 0x15c02c829d0602 0x14016824d0f06 0x17a028c1170006))) (q (q (w 0xcdc11980fd01ea 0xf440a9814d0292 0x15c02c805107a6 0xb4126803d0046) (w 0x1400180290f06 0x188401f859a8047 0x11f431b814d06f2 0xa408b824d125a)) (q (w 0xb601180050006 0x1461a3831b0631 0x16ec2da823b07b5 0x2f202bc5cd0b52) (w 0xc643b0840f010e 0xf441a3805108fa 0x18dc2c34051822e 0x17e08b808702e2))))) (q (q (q (q (w 0x9bc0da80fb0251 0x7c42068275008e 0x17c2e280110ae2 0x1442e384530b36) (w 0xf42d485bb0476 0x89401681a300ae 0x1401186cf0892 0x12aa001c0290006)) (q (w 0xf92002c06300c2 0x12ba008c2150436 0x100a011c1a702d2 0x8c45f402988a2) (w 0xb4116875a805b 0x209c016403d895e 0x2b43e94047895e 0xf6257803d00a3))) (q (q (w 0x12bc01e8665008d 0x144257403d805a 0x146019807e808f 0x10d202bc7d3095d) (w 0xefc36a832900a2 0x79400b82fd0736 0x19ec1a082d70046 0x149c29286190a8a)) (q (w 0x3042e282fd066a 0xa1c1ca80570016 0x2e25780db074e 0x146429188eb0709) (w 0x3041a0800b0a7a 0x36c1d38287072a 0x814097400b895e 0xb425780470016)))) (q (q (q (w 0x10ac00a859c8017 0x170a00bc00b0046 0x12bc056807101be 0x5e005801700ae) (w 0xadc09781350b39 0x5c10280090e42 0x36406d842b0016 0x12ba004c023095e)) (q (w 0x5bc4ae800b808a 0x1dd200bc02d095e 0x12bc00b8273045a 0x5e016800b0012) (w 0x8ac113800b0351 0x24257803d002e 0x260118643005a 0x6e42ad80970231))) (q (q (w 0x256a005c003076e 0xbe42e683230a2a 0x72c45a839707b2 0x4642cf818b031e) (w 0x2c2e182d70006 0x15ac2e3400b8012 0x2e00181190016 0x7343e7887d084d)) (q (w 0x55c106852e802f 0x92c46680190102 0xc08c80170452 0x154004832b0742) (w 0x170c16b84370652 0xb9c30c85c505fa 0x1b42c440178012 0xec42e3883b0366)))))) (q (q (q (q (q (w 0x6623b8573077a 0x8343a7833f10b5 0xefc1f981570032 0x171417e839907be) (w 0x1b412581ae8033 0x1d3c0ab83310b12 0x2fc08182350b8e 0x154c00b81190032)) (q (w 0x2c17282e70d5a 0x195c00485bb0006 0x2a400d400b86d6 0xd0400a85c305ae) (w 0x2e00485a90016 0x147c398853d0005 0x88c25c84e9077a 0x8ec2e1880705ae))) (q (q (w 0x242d480a90b76 0x660048026802f 0x1732011c0090309 0x8413a827f072e) (w 0x86408e832d07e6 0x64011822304c2 0xef41e385c70382 0x5c00a80030e62)) (q (w 0x16ec11d80a906da 0x195c2cd836b0b52 0xed2005c0090016 0xe9441282750182) (w 0x240914017840a 0x8600480248033 0x93437c8149003d 0x94c09f8082803f)))) (q (q (q (w 0x2428084bd04ca 0x9600482c88047 0xd2a013c0090565 0x24111402d8012) (w 0x11600482ca807b 0xb92023c00905b9 0x2417340518012 0x15e004832e80ab)) (q (w 0x129a02fc00907c1 0x2415a40618012 0x196004840c80c7 0x1072034c0090a99) (w 0x24219406b8012 0x1be004844a80db 0x31a038c0090501 0x2400d40778012))) (q (q (w 0x1e600481d28037 0x42017c009005d 0x34c20540098012 0x11406880268023) (w 0x1fe11b806e80f7 0x81400e808d0461 0x12c20481968103 0x5941f881cb00ce)) (q (w 0x19e22483c48097 0x20e16b87150031 0x2160c1818b04e1 0x21e2d086811265) (w 0x314044c87d06c1 0x1a12045c759092a 0xcd41bf80cd0612 0x14f405180a70dae))))) (q (q (q (q (w 0xdbc00a85c305ae 0x147c28a834106da 0x2046c0190a0e 0x1bc0418033042a) (w 0x29c17e89270daa 0x14f42e280b70146 0x170c14384db05ae 0x16ec10e80150a3a)) (q (w 0x1ab400c851f0272 0x2342da80510d12 0x143e340018232 0x1b5c2cd80090106) (w 0x29c036806500de 0x14f42e280b70146 0x542e1804305ae 0x147c1a0836d06de))) (q (q (w 0x16d401284fb0032 0x16ec00085cd011a 0x542e140018272 0xd04002c01b05ae) (w 0x42d480a90013 0x16a405480048003 0x2341a085b5003e 0x61b586570002)) (q (w 0x600080b30011 0xfe4002c0310741 0x1bc27d827500d2 0x83411b807d004a) (w 0xdac08c8403075e 0x409c85bb0006 0xe2428440098cae 0x914121800d096a)))) (q (q (q (w 0x9403784fb0ade 0x5f400485cd04f6 0xdac09c85bb0232 0x4001836d06de) (w 0xda004c5b50cae 0x361d7820d0f16 0x1740e1818f0069 0xa540ff82c50b36)) (q (w 0x1644498810f0216 0x46400685cd07f6 0xdac2da80090016 0x2632b80010006) (w 0x7e3ac846d072d 0x34c00e802b00fd 0x209400f85cd0d2a 0x4e410285bb0232))) (q (q (w 0x95c32b80010006 0xbac480401d8012 0x99c11b802703e2 0x16a405481190016) (w 0x195c0018009003a 0x12c23540098002 0x208c09886a70422 0x64c47a401d800e)) (q (w 0x1dc27d8521097e 0x166c0dc81030b8e 0x171c15c8860803f 0xa6c002807c8067) (w 0x1622a820d07f2 0x742cd80770065 0x404000865706d6 0x9ec00489390172))))))))) (q (q (q (q (q (q (w 0x4e42dd85b50b9a 0x61c00980748067 0x1aca003c0071046 0x41c43040138732) (w 0x1c2cd80770b8e 0x170c16b801b0676 0x9ec26281b50066 0x13ec29a80050b9a)) (q (w 0x16ec0278025008e 0x4e449c81050232 0x2e4059810106d6 0x195c00080030012) (w 0x16c0e140058b6a 0xb142e3859b0ba6 0xa543b381ff0c5e 0x17341fd8591021e))) (q (q (w 0x2c0908119001a 0x4041b585b5000a 0x195c00080030012 0x4640698824800b) (w 0x3609c8205020a 0x9c0f882890231 0x1400685a90016 0x40400086570006)) (q (w 0x600480b90166 0x6f2002c27b0059 0x15c2e1400983e2 0x952005c001002a) (w 0x6e439080590bde 0x24410281390ed2 0x171c0dc85dc801b 0x1734030860500fa)))) (q (q (q (w 0xef422481b504f6 0x17c022806500de 0x400685cb0b6a 0x16ec2e582470016) (w 0x29c47d400d8272 0xcf41a783650702 0x6e10d827b089e 0x1a5407d87bf02f1)) (q (w 0x10420f83610d6e 0x6c2da80910102 0x86c25a81150aca 0x5040da818104ea) (w 0x194037851f0a0e 0x3400c805f008a 0x172c123800b0002 0xc92006c1390b76))) (q (q (w 0x6e0dc8353059a 0xc8c19588d50851 0x1d442e380a705f6 0x177416b806b0786) (w 0x147c28a85cb0b86 0x17b2012c3bd0032 0x19741d9859b0732 0x2bc18386e2805b)) (q (w 0xcec17181a10732 0xb4169836300e2 0x6c2e282fd0e96 0x1ab41de8449004a) (w 0x17c02285150a3e 0x16d42e5801900a2 0x172c12389390002 0x2c0068139038a))))) (q (q (q (q (w 0x53c0a58074804b 0x4640ba803906fa 0x10f441280fd0e42 0x81400880d30e36) (w 0x40449c8105004a 0x360058139001a 0x2a400c80a100f5 0x42e585a90482)) (q (w 0x1e02006c00d0016 0x252c04988dd0ace 0x6442cd4011801a 0x166a00cc9330732) (w 0xa6c0c5893b0c56 0x22c0dc85b50062 0x100c05f8611070e 0x960068003041a))) (q (q (w 0xce1bf80670441 0xb3c1de804d0b2d 0x6e0dc83250036 0x97c02981f10df9) (w 0xfcc0c4815702da 0x19bc00d8449043e 0x148431a85530066 0x13ec27e84ff09da)) (q (w 0x171c13d81c100c6 0x40c17c85b50b36 0x6e41e780910322 0xb4c016401b8b9a) (w 0x13ec32886730646 0x216a016c2fd073a 0x814044826d0306 0xcac11b802d0b6a)))) (q (q (q (w 0xf1c4a580111186 0x6436f402d801a 0x9ec03184fb0ce6 0x83412d40198b6a) (w 0xe640484035801a 0xb42e380190dbe 0x14400d86ad0b8a 0x4640e280250b9a)) (q (w 0xaa00cc00d0006 0x9c2da827512ae 0x2a411d800500de 0xd42dd85a90b9a) (w 0x2c001801904a2 0x18d40194005801a 0xfe403c40198a42 0x1f404582370742))) (q (q (w 0xc10684030052 0x56c258401b801a 0x1d1413b8023036e 0x8e010850104f6) (w 0x5c1d2828f0cdd 0x166c01185b5002f 0x1440be821d0ad6 0x1cc2c440238b9a)) (q (w 0x16d443080830e8a 0x24422282fd106e 0x46401183a10b8a 0x15430c82d70006) (w 0x1a011c5c30b9a 0x13c084859b036a 0x10fc017803f0e8a 0x6c2e685bb0b6a)))))) (q (q (q (q (q (w 0xa600680030232 0xa404880170741 0x29c3a8833b0046 0x11c035851b0146) (w 0x170c00d85cd00a2 0x400181190b76 0x8e002800b001a 0x170c2d480a900d5)) (q (w 0x14015c0010053 0xd5c07640058046 0x13c43088c30572 0xc2c18982d08047) (w 0x8941fa402d8c52 0x34180847b1236 0x13ec00c84fc805f 0xbc024891a8033))) (q (q (w 0x241c04d402f8602 0x6419d84ed06f6 0x8dc03b801f09f6 0x166c13d802d005e) (w 0x2440c882f90b6a 0x13c0e281b9079e 0x8c2e380250b9a 0x24e408280030232)) (q (w 0x166a00cc00d0202 0x16d400e827b010e 0x71449c8101001a 0x1e94341401f8b9a) (w 0xb6102803b01a6 0x7040178237001d 0x7c13d859b070e 0x171401685b5003a)))) (q (q (q (w 0x173401185c70032 0x8740e28119004a 0x3400183a70202 0x3e00281051272) (w 0x34106829b1209 0xdc436f85c48033 0xd9408d82d30012 0x13ac28d803d06ce)) (q (w 0x8402380270d5a 0x16ec2e3823b00a2 0x94400880190b9a 0x3c2d480a90232) (w 0x400a8003020a 0x1872004c005001a 0x1e341ff88e50026 0x1c2cd81c10b8e))) (q (q (w 0x3400b84c5036a 0x14d4010850100a2 0x87a003c5cd008e 0x1124430827b0e9e) (w 0x2440d084450b6a 0x1d4419d80070742 0x11c05886350a36 0x173416b806b00a2)) (q (w 0x464027801b0b86 0x240808001038a 0x2c00181051272 0x4014800d000a) (w 0x1e3c01840058012 0x1e09c8169076e 0x1e642d1819b0b35 0xa5408785c703fe))))) (q (q (w 0x8d2004c9310216 0x2143a981570222 0xe0c2da80c10d8e 0x242c8866f07f6) (w 0xb5400385cd0232 0xd9416c833d0686 0x18642d480a906ce 0x11c02a85230a36)) (w 0x400a800300a2 0x60028139001a 0x400281390055 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h48 h55 h59 h61 h76 h79 h90 h95 h97 h111 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2045948 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1259 u17 17),Z2788,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z421 1),Z1515,Z3177,(R u1 Z421 1)⟩,⟨Z777,(R u39 Z1868 39),Z3619,Z777⟩,⟨(R u18 Z1087 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3885,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1364 u59 59),Z2897,(R u65 Z130 65)⟩,⟨(R u12 Z515 12),(R Z1552 u90 90),(R u63 Z3266 63),(R u12 Z515 12)⟩,⟨Z935,(R u98 Z1950 98),Z3733,Z935⟩,⟨(R Z1155 u55 55),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4030,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u12 Z1404 12),(R (R Z2960 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),Z3436,Z618⟩,⟨(R u18 Z983 18),(R u45 (R u43 Z2076 43) 45),Z3803,(R u18 Z983 18)⟩,⟨Z1191,Z2653,Z4078,Z1191⟩⟩,⟨⟨(R u39 Z316 39),(R Z1470 u61 61),(R (R Z3017 u90 90) u114 114),(R u39 Z316 39)⟩,⟨Z714,(R u34 Z1802 34),Z3572,Z714⟩,⟨(R Z1044 u17 17),(R u43 Z2172 43),Z3841,(R Z1044 u17 17)⟩,⟨Z1225,(R (R Z2722 u55 55) u61 61),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1280,(R Z2800 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z440 65),Z1528,(R Z3200 u61 61),(R u65 Z440 65)⟩,⟨(R u79 Z805 79),(R u34 Z1910 34),Z3641,(R u79 Z805 79)⟩,⟨(R u82 Z1109 82),(R u45 Z2337 45),(R (R Z3909 u48 48) u112 112),(R u82 Z1109 82)⟩⟩,⟨⟨Z186,Z1370,(R (R Z2910 u119 119) u128 128),Z186⟩,⟨(R u43 (R u12 Z522 12) 43),(R u63 Z1566 63),(R u63 Z3273 63),(R u43 (R u12 Z522 12) 43)⟩,⟨Z949,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3739,Z949⟩,⟨Z1167,(R (R Z2615 u55 55) u59 59),(R (R Z4041 u48 48) u112 112),Z1167⟩⟩,⟨⟨Z275,Z1425,Z2965,Z275⟩,⟨(R u45 Z628 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3496,(R u45 Z628 45)⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3809,(R u82 Z1000 82)⟩,⟨Z1210,Z2680,(R (R Z4138 u48 48) u112 112),Z1210⟩⟩,⟨⟨(R u79 Z331 79),Z1481,(R Z3092 u59 59),(R u79 Z331 79)⟩,⟨Z721,(R u98 Z1827 98),Z3578,Z721⟩,⟨Z1057,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3860,Z1057⟩,⟨Z1231,Z2736,Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1286 u81 81) u90 90),(R Z2805 u114 114),(R u1 Z103 1)⟩,⟨(R u65 Z447 65),Z1535,Z3222,(R u65 Z447 65)⟩,⟨(R (R Z829 u76 76) u112 112),(R u98 Z1932 98),Z3683,(R (R Z829 u76 76) u112 112)⟩,⟨(R u82 Z1119 82),(R (R Z2376 u109 109) u112 112),(R (R Z3952 u48 48) u112 112),(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),Z2922,(R u1 Z205 1)⟩,⟨(R u12 Z571 12),Z1628,Z3325,(R u12 Z571 12)⟩,⟨Z961,(R u39 Z2021 39),Z3784,Z961⟩,⟨(R (R Z1180 u95 95) u119 119),Z2624,Z4049,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R (R Z1441 u76 76) u90 90),(R Z2991 u50 50),Z288⟩,⟨(R u79 Z646 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3538,(R u79 Z646 79)⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3827,(R u82 Z1011 82)⟩,⟨Z1214,Z2691,Z4155,Z1214⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1497 u95 95) u125 125),Z3112,(R u79 Z343 79)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1838 98),Z3593,(R u111 (R u79 Z754 79) 111)⟩,⟨Z1064,(R u43 (R u12 Z2233 12) 43),Z3874,Z1064⟩,⟨Z1235,(R (R Z2752 u119 119) u125 125),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1303 18),(R Z2880 u55 55),(R u65 Z126 65)⟩,⟨Z455,Z1542,(R (R Z3227 u125 125) u128 128),Z455⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),(R u98 Z1942 98),Z3718,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨Z1129,Z2488,Z4019,Z1129⟩⟩,⟨⟨(R u65 Z226 65),(R u12 Z1397 12),(R (R Z2935 u59 59) u61 61),(R u65 Z226 65)⟩,⟨(R u12 Z584 12),Z1632,Z3335,(R u12 Z584 12)⟩,⟨(R Z966 u81 81),(R (R Z2059 u103 103) u112 112),Z3791,(R Z966 u81 81)⟩,⟨Z1185,(R (R Z2645 u119 119) u123 123),Z4064,Z1185⟩⟩,⟨⟨(R u39 Z304 39),Z1452,Z3003,(R u39 Z304 39)⟩,⟨(R u79 Z656 79),(R u43 (R u39 Z1764 39) 43),Z3543,(R u79 Z656 79)⟩,⟨Z1032,(R u98 Z2157 98),Z3835,Z1032⟩,⟨Z1218,(R Z2699 u114 114),Z1218,Z1218⟩⟩,⟨⟨Z404,Z1503,(R (R Z3119 u123 123) u128 128),Z404⟩,⟨(R u111 (R u79 Z763 79) 111),Z1852,Z3613,(R u111 (R u79 Z763 79) 111)⟩,⟨(R Z1072 u81 81),(R (R (R Z2274 u76 76) u107 107) u112 112),Z3881,(R Z1072 u81 81)⟩,⟨Z1247,(R Z2779 u50 50),Z1247,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1273,Z2793,(R u65 Z24 65)⟩,⟨(R u1 Z423 1),Z1516,Z3194,(R u1 Z423 1)⟩,⟨(R u12 Z788 12),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3620,(R u12 Z788 12)⟩,⟨(R u82 Z1103 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3886,(R u82 Z1103 82)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1366 u59 59),(R (R Z2906 u119 119) u128 128),(R u12 Z146 12)⟩,⟨(R u43 (R u12 Z516 12) 43),(R u63 Z1557 63),(R u63 Z3268 63),(R u43 (R u12 Z516 12) 43)⟩,⟨Z937,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3735,Z937⟩,⟨Z1156,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4031,Z1156⟩⟩,⟨⟨(R u65 Z238 65),(R u12 Z1406 12),(R (R Z2961 u123 123) u125 125),(R u65 Z238 65)⟩,⟨Z624,(R (R Z1655 u95 95) u128 128),Z3437,Z624⟩,⟨(R u82 Z997 82),(R u45 (R u43 Z2077 43) 45),Z3805,(R u82 Z997 82)⟩,⟨Z1192,Z2655,(R (R Z4135 u48 48) u112 112),Z1192⟩⟩,⟨⟨(R u39 Z319 39),(R Z1471 u61 61),Z3071,(R u39 Z319 39)⟩,⟨Z718,(R u34 Z1811 34),Z3574,Z718⟩,⟨Z1051,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3842,Z1051⟩,⟨Z1226,(R (R Z2724 u55 55) u61 61),Z1226,Z1226⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1282 u81 81) u90 90),(R Z2801 u114 114),Z88⟩,⟨(R u65 Z441 65),Z1529,(R Z3201 u61 61),(R u65 Z441 65)⟩,⟨(R u79 Z806 79),(R u34 Z1911 34),Z3658,(R u79 Z806 79)⟩,⟨(R u82 Z1113 82),(R u45 Z2339 45),Z3912,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1375,(R Z2911 u128 128),(R (R Z189 u66 66) u76 76)⟩,⟨(R u79 Z550 79),(R u63 Z1568 63),Z3317,(R u79 Z550 79)⟩,⟨Z950,Z2011,Z3756,Z950⟩,⟨(R Z1176 u95 95),(R (R Z2616 u55 55) u59 59),Z4044,(R Z1176 u95 95)⟩⟩,⟨⟨Z276,Z1427,Z2966,Z276⟩,⟨(R u45 Z637 45),(R u98 Z1735 98),Z3505,(R u45 Z637 45)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3817,(R u82 Z1007 82)⟩,⟨Z1211,Z2681,(R (R Z4139 u48 48) u112 112),Z1211⟩⟩,⟨⟨Z332,Z1490,(R Z3094 u59 59),Z332⟩,⟨Z722,(R u98 Z1828 98),Z3579,Z722⟩,⟨Z1058,Z2223,Z3861,Z1058⟩,⟨Z1232,(R (R Z2747 u119 119) u125 125),Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1290 18),Z2859,(R u65 Z115 65)⟩,⟨(R u65 Z449 65),Z1536,(R (R Z3224 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),Z3684,(R u18 Z891 18)⟩,⟨(R u82 Z1120 82),(R (R Z2377 u109 109) u112 112),Z3960,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),Z2932,(R u1 Z206 1)⟩,⟨(R u12 Z572 12),Z1629,Z3327,(R u12 Z572 12)⟩,⟨Z962,Z2053,Z3786,Z962⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4050,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1444 u76 76) u90 90),Z2992,(R Z294 u66 66)⟩,⟨(R u79 Z647 79),Z1746,Z3539,(R u79 Z647 79)⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3829,(R u82 Z1012 82)⟩,⟨Z1215,Z2693,Z4158,Z1215⟩⟩,⟨⟨Z363,(R (R Z1499 u95 95) u125 125),Z3113,Z363⟩,⟨(R u79 Z755 79),(R u98 Z1839 98),Z3594,(R u79 Z755 79)⟩,⟨Z1065,(R (R Z2270 u107 107) u112 112),Z3875,Z1065⟩,⟨Z1236,Z2753,Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1306 18),(R Z2881 u55 55),(R u65 Z127 65)⟩,⟨(R u12 Z471 12),Z1546,(R u63 Z3236 63),(R u12 Z471 12)⟩,⟨Z917,(R u98 Z1943 98),Z3719,Z917⟩,⟨(R Z1151 u55 55),Z2499,(R (R Z4025 u48 48) u112 112),(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u12 Z1400 12),(R (R Z2938 u59 59) u61 61),(R u65 Z231 65)⟩,⟨(R u12 Z586 12),Z1644,Z3337,(R u12 Z586 12)⟩,⟨(R Z967 u81 81),Z2064,Z3792,(R Z967 u81 81)⟩,⟨Z1187,(R (R Z2646 u119 119) u123 123),(R (R Z4070 u48 48) u112 112),Z1187⟩⟩,⟨⟨Z306,Z1453,(R (R Z3013 u90 90) u114 114),Z306⟩,⟨(R u79 Z658 79),(R u39 Z1765 39),Z3553,(R u79 Z658 79)⟩,⟨Z1037,(R u98 Z2158 98),Z3837,Z1037⟩,⟨Z1222,Z2700,Z1222,Z1222⟩⟩,⟨⟨Z405,Z1504,(R (R Z3120 u123 123) u128 128),Z405⟩,⟨(R u111 (R u79 Z765 79) 111),(R u45 (R u39 Z1854 39) 45),Z3614,(R u111 (R u79 Z765 79) 111)⟩,⟨(R Z1074 u81 81),(R u45 Z2283 45),Z3882,(R Z1074 u81 81)⟩,⟨Z1248,Z2781,Z1248,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1274,Z2794,(R u65 Z25 65)⟩,⟨(R u1 Z424 1),Z1519,(R Z3198 u61 61),(R u1 Z424 1)⟩,⟨(R u12 Z789 12),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3632,(R u12 Z789 12)⟩,⟨(R u82 Z1107 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3900,(R u82 Z1107 82)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1367 u59 59),(R (R Z2907 u119 119) u128 128),(R u12 Z158 12)⟩,⟨(R u12 Z520 12),(R u63 Z1560 63),(R u63 Z3269 63),(R u12 Z520 12)⟩,⟨(R Z941 u17 17),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3737,(R Z941 u17 17)⟩,⟨Z1158,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4034,Z1158⟩⟩,⟨⟨(R u65 Z239 65),(R u12 Z1411 12),(R Z2963 u125 125),(R u65 Z239 65)⟩,⟨Z626,(R (R Z1656 u95 95) u128 128),Z3488,Z626⟩,⟨(R u82 Z998 82),(R u43 Z2080 43),Z3806,(R u82 Z998 82)⟩,⟨Z1201,(R Z2673 u50 50),(R (R Z4136 u48 48) u112 112),Z1201⟩⟩,⟨⟨(R u79 Z328 79),(R Z1473 u61 61),Z3084,(R u79 Z328 79)⟩,⟨Z719,Z1824,Z3575,Z719⟩,⟨Z1052,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3849,Z1052⟩,⟨Z1227,(R (R Z2726 u55 55) u61 61),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1283 u81 81) u90 90),(R Z2802 u114 114),(R u1 Z99 1)⟩,⟨(R u65 Z443 65),Z1530,Z3220,(R u65 Z443 65)⟩,⟨(R u79 Z811 79),(R u34 Z1916 34),Z3680,(R u79 Z811 79)⟩,⟨(R u82 Z1114 82),Z2374,Z3914,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1381,Z2912,(R (R Z191 u66 66) u76 76)⟩,⟨(R u79 Z555 79),(R u63 Z1571 63),Z3318,(R u79 Z555 79)⟩,⟨Z952,(R u39 Z2014 39),Z3763,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z4045,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z281,Z1429,Z2968,Z281⟩,⟨(R u45 Z638 45),(R u98 Z1736 98),Z3524,(R u45 Z638 45)⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),Z3823,(R u82 Z1009 82)⟩,⟨Z1212,Z2682,(R (R Z4140 u48 48) u112 112),Z1212⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1495 u95 95) u125 125),(R Z3096 u59 59),(R u79 Z334 79)⟩,⟨Z723,(R u98 Z1836 98),Z3589,Z723⟩,⟨Z1059,(R u43 (R u12 Z2227 12) 43),Z3866,Z1059⟩,⟨Z1233,(R (R Z2748 u119 119) u125 125),Z1233,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1293 18),Z2870,(R u65 Z117 65)⟩,⟨(R u65 Z450 65),Z1540,(R (R Z3225 u125 125) u128 128),(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),Z3686,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R (R Z2378 u109 109) u112 112),Z4017,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R u1 Z207 1)⟩,⟨(R u12 Z573 12),Z1630,Z3328,(R u12 Z573 12)⟩,⟨Z963,Z2056,Z3787,Z963⟩,⟨Z1182,(R (R Z2642 u119 119) u123 123),(R (R Z4056 u48 48) u112 112),Z1182⟩⟩,⟨⟨Z300,(R (R Z1446 u76 76) u90 90),Z2994,Z300⟩,⟨Z650,(R u43 (R u39 Z1751 39) 43),Z3540,Z650⟩,⟨Z1021,(R u98 Z2151 98),Z3830,Z1021⟩,⟨Z1216,(R Z2696 u114 114),Z1216,Z1216⟩⟩,⟨⟨Z400,Z1500,Z3117,Z400⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1840 98),Z3595,(R u111 (R u79 Z757 79) 111)⟩,⟨Z1069,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3877,Z1069⟩,⟨Z1239,Z2755,Z1239,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1341,(R Z2883 u55 55),(R u65 Z128 65)⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z1548 u90 90),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z922,(R u98 Z1948 98),Z3721,Z922⟩,⟨(R Z1153 u55 55),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4028,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1401,Z2947,(R u65 Z232 65)⟩,⟨(R u12 Z588 12),Z1646,Z3339,(R u12 Z588 12)⟩,⟨Z970,(R u45 (R u43 Z2065 43) 45),Z3799,Z970⟩,⟨Z1188,Z2647,Z4073,Z1188⟩⟩,⟨⟨(R u39 Z307 39),Z1464,(R (R Z3015 u90 90) u114 114),(R u39 Z307 39)⟩,⟨Z671,(R u43 Z1766 43),Z3559,Z671⟩,⟨Z1038,(R u98 Z2160 98),Z3839,Z1038⟩,⟨Z1223,Z2710,Z1223,Z1223⟩⟩,⟨⟨Z406,Z1510,(R (R Z3122 u123 123) u128 128),Z406⟩,⟨(R u111 (R u79 Z768 79) 111),(R u45 (R u39 Z1866 39) 45),Z3615,(R u111 (R u79 Z768 79) 111)⟩,⟨Z1076,(R u45 Z2294 45),Z3883,Z1076⟩,⟨Z1251,Z2782,Z1251,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1277,Z2795,(R u65 Z28 65)⟩,⟨(R u65 Z434 65),Z1520,(R Z3199 u61 61),(R u65 Z434 65)⟩,⟨(R u12 Z794 12),(R u34 Z1906 34),Z3639,(R u12 Z794 12)⟩,⟨(R u82 Z1108 82),Z2329,Z3903,(R u82 Z1108 82)⟩⟩,⟨⟨(R u12 Z159 12),Z1369,(R (R Z2909 u119 119) u128 128),(R u12 Z159 12)⟩,⟨(R u43 (R u12 Z521 12) 43),(R u63 Z1562 63),(R u63 Z3271 63),(R u43 (R u12 Z521 12) 43)⟩,⟨Z948,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3738,Z948⟩,⟨Z1161,Z2594,Z4035,Z1161⟩⟩,⟨⟨Z244,(R u12 Z1413 12),(R (R Z2964 u123 123) u125 125),Z244⟩,⟨(R u45 Z627 45),(R (R Z1657 u95 95) u128 128),Z3495,(R u45 Z627 45)⟩,⟨(R u82 Z999 82),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3808,(R u82 Z999 82)⟩,⟨Z1202,Z2678,(R (R Z4137 u48 48) u112 112),Z1202⟩⟩,⟨⟨Z329,Z1478,Z3089,Z329⟩,⟨Z720,(R u98 Z1826 98),Z3577,Z720⟩,⟨Z1053,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3858,Z1053⟩,⟨Z1228,Z2733,Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1285 u81 81) u90 90),(R Z2804 u114 114),(R u1 Z100 1)⟩,⟨(R u65 Z446 65),Z1534,Z3221,(R u65 Z446 65)⟩,⟨Z817,(R u34 Z1917 34),Z3682,Z817⟩,⟨(R u82 Z1115 82),Z2375,Z3945,(R u82 Z1115 82)⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),Z2920,Z194⟩,⟨(R (R Z562 u76 76) u107 107),Z1606,Z3323,(R (R Z562 u76 76) u107 107)⟩,⟨Z960,(R u39 Z2017 39),Z3765,Z960⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z4046,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1438,(R Z2990 u50 50),Z287⟩,⟨(R u79 Z645 79),(R u98 Z1739 98),Z3536,(R u79 Z645 79)⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3826,(R u82 Z1010 82)⟩,⟨Z1213,Z2690,Z4154,Z1213⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1496 u95 95) u125 125),Z3111,(R u79 Z340 79)⟩,⟨(R u79 Z752 79),(R u98 Z1837 98),Z3591,(R u79 Z752 79)⟩,⟨Z1063,(R u43 (R u12 Z2232 12) 43),Z3873,Z1063⟩,⟨Z1234,(R (R Z2750 u119 119) u125 125),Z1234,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1297 18),Z2874,(R u65 Z125 65)⟩,⟨(R u65 Z452 65),Z1541,(R (R Z3226 u125 125) u128 128),(R u65 Z452 65)⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3716,(R u82 Z906 82)⟩,⟨Z1126,(R (R Z2379 u109 109) u112 112),Z4018,Z1126⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R (R Z2934 u59 59) u61 61),(R u1 Z211 1)⟩,⟨(R u12 Z575 12),Z1631,Z3333,(R u12 Z575 12)⟩,⟨(R Z964 u81 81),(R (R Z2058 u103 103) u112 112),Z3789,(R Z964 u81 81)⟩,⟨Z1184,(R Z2643 u119 119),Z4061,Z1184⟩⟩,⟨⟨Z303,Z1447,Z2997,Z303⟩,⟨Z652,(R u43 (R u39 Z1763 39) 43),Z3542,Z652⟩,⟨Z1023,(R u98 Z2154 98),Z3833,Z1023⟩,⟨Z1217,(R Z2697 u114 114),Z1217,Z1217⟩⟩,⟨⟨Z403,Z1501,(R (R Z3118 u123 123) u128 128),Z403⟩,⟨(R u111 (R u79 Z759 79) 111),(R u98 Z1841 98),Z3596,(R u111 (R u79 Z759 79) 111)⟩,⟨(R Z1070 u81 81),(R (R (R Z2272 u76 76) u107 107) u112 112),Z3880,(R Z1070 u81 81)⟩,⟨Z1242,Z2767,Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1363 u59 59),(R Z2884 u55 55),(R u65 Z129 65)⟩,⟨Z512,(R Z1551 u90 90),(R u63 Z3265 63),Z512⟩,⟨Z934,(R u98 Z1949 98),Z3722,Z934⟩,⟨(R Z1154 u55 55),Z2525,Z4029,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R u12 Z1402 12),(R (R Z2959 u123 123) u125 125),(R u65 Z233 65)⟩,⟨(R u12 Z590 12),Z1649,Z3341,(R u12 Z590 12)⟩,⟨(R u18 Z981 18),(R u43 Z2067 43),Z3801,(R u18 Z981 18)⟩,⟨Z1190,Z2652,Z4075,Z1190⟩⟩,⟨⟨(R u39 Z310 39),(R Z1469 u61 61),(R (R Z3016 u90 90) u114 114),(R u39 Z310 39)⟩,⟨Z677,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3560,Z677⟩,⟨Z1043,(R u98 Z2161 98),Z3840,Z1043⟩,⟨Z1224,(R (R Z2721 u55 55) u61 61),Z1224,Z1224⟩⟩,⟨⟨(R u1 Z420 1),Z1513,(R Z3123 u128 128),(R u1 Z420 1)⟩,⟨(R (R u79 Z771 79) u95 95),(R u45 (R u39 Z1867 39) 45),Z3617,(R (R u79 Z771 79) u95 95)⟩,⟨(R u18 Z1081 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3884,(R u18 Z1081 18)⟩,⟨(R Z1256 u17 17),Z2783,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
