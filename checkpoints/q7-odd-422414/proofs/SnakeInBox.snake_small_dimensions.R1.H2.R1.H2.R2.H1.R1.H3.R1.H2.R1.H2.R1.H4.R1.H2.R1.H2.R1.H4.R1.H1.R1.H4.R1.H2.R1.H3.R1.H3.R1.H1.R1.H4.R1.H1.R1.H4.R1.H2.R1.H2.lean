import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 917605) (lf 548875) (lf 548875)) (lf 4094042157) (lf 63227757748243) (lf 3424567)) (node (lf 114910844690577) (lf 3825639445) (lf 14832722075) (lf 3457383)) (node (lf 10671595675) (lf 35738222026781) (lf 7315742819) (lf 15369175064)) (node (lf 352291) (lf 15638143177) (lf 1941725) (lf 113261912113206))) (node (node (lf 11342585993) (lf 1360113478899417102) (lf 14564368595) (lf 3547567)) (node (lf 46731190542357) (lf 1396146674501828646) (lf 53332555800657) (lf 3178869)) (node (lf 121506572230805) (lf 581699) (lf 13429720636300764741676) (lf 126454307012636)) (node (lf 56628540203047) (lf 6241787981) (lf 3514795) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 1540279456911376406) (lf 3359055)) (node (lf 47832446984211) (lf 3825655861) (lf 860261) (lf 3342715)) (node (lf 87971601793174) (lf 56630687899719) (lf 7718330419) (lf 128653464518686)) (node (lf 3288670247) (lf 1504246261309030414) (lf 3326235) (lf 786499))) (node (node (lf 96217938927759) (lf 63225878470707) (lf 6510288983) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 4094124059) (lf 127558852821158) (lf 126453501706256)) (node (lf 53328528777241) (lf 5436416071) (lf 16443662549) (lf 100067235512366)) (node (lf 15637749897) (lf 62128917192781) (lf 3309863) (lf 14362124374)))) (node (node (node (node (lf 1368201) (lf 128658296356966) (lf 1368201) (lf 1368201)) (lf 7315234829) (lf 16309199059) (lf 3359035)) (node (lf 7674638256168252850316) (lf 7852171285) (lf 14765605018) (lf 3309929)) (node (lf 1286173) (lf 12685107381) (lf 7181459499) (lf 133051108442136)) (node (lf 434217) (lf 1663051) (lf 16443482301) (lf 15369420854))) (node (node (lf 13490266249) (lf 792729753094504590) (lf 14832836821) (lf 3260741)) (node (lf 117108525703317) (lf 101717107957927) (lf 1585320401323032608) (lf 3252619)) (node (lf 8117414155484147122316) (lf 696397) (lf 62129722695729) (lf 10603487262)) (node (lf 100617059377319) (lf 100344827939109294114947084) (lf 3293449) (lf 548928))) (node (node (lf 17043571204107) (lf 62126769446953) (lf 119311441649815) (lf 3539279)) (node (lf 118208171548823) (lf 3825655849) (lf 1908965) (lf 85771570872336)) (node (lf 1318945) (lf 12027736550504451858498) (lf 134706483716307) (lf 12214255651)) (node (lf 3288670217) (lf 936862535504150670) (lf 3440927) (lf 15704342595))) (node (node (lf 13892837519) (lf 102816619602099) (lf 6510288981) (lf 3440993)) (node (lf 7969714099905612644488) (lf 11584825526706189451290) (lf 127008761233574) (lf 85772107743256)) (node (lf 35736342700049) (lf 5973352521) (lf 7047159865) (lf 113261375242286)) (node (lf 90068884532266470469812234) (lf 101553310987325458780586000) (lf 3309867) (lf 14362214486)))) (node (node (node (node (lf 1630351) (lf 133056611369066) (lf 1630351) (lf 1630351)) (lf 15906218155) (lf 6241820755) (lf 3277117)) (node (lf 3422724115) (lf 16443154611) (lf 53332555702301) (lf 3285391)) (node (lf 51131384569883) (lf 12685058205) (lf 129207851638955) (lf 102265050841116)) (node (lf 1876137) (lf 13893214411) (lf 3195139) (lf 133053121708086))) (node (node (lf 2885804043) (lf 96218677297294) (lf 14832803989) (lf 3211591)) (node (lf 1237015) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 3473785)) (node (lf 18144022421519) (lf 1876169) (lf 1657386792527724592) (lf 10603724830)) (node (lf 127005875314855) (lf 13758980237) (lf 3490065) (lf 827456))) (node (node (lf 25840603750411) (lf 97318457409704) (lf 118761685926038) (lf 3277139)) (node (lf 12282224791) (lf 4362543129) (lf 57731273252903) (lf 102264245534736)) (node (lf 53328528793629) (lf 127008023060679) (lf 134156727894226) (lf 13825064995)) (node (lf 11879653543) (lf 1712209) (lf 3178789) (lf 13825212494))) (node (node (lf 1187857) (lf 102266796671155) (lf 119311441764505) (lf 3539297)) (node (lf 1269787) (lf 102816351084699) (lf 7584161865) (lf 100065759117336)) (node (lf 88521357631641) (lf 5973286921) (lf 206715166064696) (lf 15369355310)) (node (lf 129205167055019) (lf 114912791199944) (lf 3457327) (lf 15435874400)))) (node (node (node (lf 891803995751956616) (lf 15906349229) (lf 5973385237) (lf 3440961)) (node (lf 3422773267) (lf 16443154581) (lf 14832738461) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 129207784521898) (lf 117658213859356)) (node (lf 125356406571176) (lf 128656686547147) (lf 3326211) (lf 117660227125306))) (node (node (lf 24740957888523) (lf 35737416622121) (lf 48934106488855) (lf 3244363)) (node (lf 47830836387863) (lf 101167352037526) (lf 133056343867619) (lf 3187075)) (node (lf 1288047087694561294) (lf 125358554317000) (lf 7852679251) (lf 10603986974)) (node (lf 15503581351) (lf 8707854109071898132620) (lf 3424537) (lf 917568))) (node (node (lf 9961593097067841052682) (lf 1466419) (lf 1777753) (lf 3424599)) (node (lf 963870386419859607) (lf 101716906541208) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 35736342749201) (lf 14430101703) (lf 2007157) (lf 15435874339)) (node (lf 11879653513) (lf 62127843434569) (lf 3309861) (lf 128656685744206))) (node (node (lf 88520417992845) (lf 3825639475) (lf 119311374549144) (lf 3309923)) (node (lf 32437673615379) (lf 102816283967642) (lf 128108541542600) (lf 113259898847256)) (node (lf 88521290514584) (lf 15638012103) (lf 207815348928570) (lf 133052584837166)) (node (lf 1417261) (lf 114912656949392) (lf 3277107) (lf 15435874405))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1876080) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3288702989) (lf 12470512450370236071954) (lf 3473719)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 14161633435) (lf 3506535)) (node (lf 12550643867) (lf 35738221977629) (lf 7315742795) (lf 126454038577176)) (node (lf 417827) (lf 14564270217) (lf 1941693) (lf 117659958689846))) (node (node (lf 13490069641) (lf 1360113478899384334) (lf 14832804051) (lf 3178821)) (node (lf 10182981059645284720658) (lf 1396146674501828630) (lf 53332287299617) (lf 3277173)) (node (lf 103914386186381) (lf 614467) (lf 15906726093) (lf 128653330300956)) (node (lf 10846928735012546469922) (lf 7315529805) (lf 3547567) (lf 128655343566906))) (node (node (lf 112161729937549) (lf 35737416605713) (lf 1540278906820018198) (lf 3440975)) (node (lf 47832447049751) (lf 35737953558569) (lf 893029) (lf 3416479)) (node (lf 87971601793166) (lf 56630687948871) (lf 7718199347) (lf 10604118046)) (node (lf 3825541159) (lf 1504245711217672206) (lf 3391773) (lf 827459))) (node (node (lf 113810124972175) (lf 63225610002451) (lf 53332287348761) (lf 3318163)) (node (lf 119309428007061) (lf 3959840811) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 35736342732817) (lf 5973286983) (lf 16443662517) (lf 102266258800686)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 3326247) (lf 15369683030)))) (node (node (node (node (lf 1630345) (lf 15435956326) (lf 1630345) (lf 1630345)) (lf 11879686315) (lf 16309215443) (lf 3440955)) (node (lf 7674638256168252850312) (lf 12416622771) (lf 14094516378) (lf 3244397)) (node (lf 33537051025429) (lf 103916399599773) (lf 7181262891) (lf 86871887822876)) (node (lf 10773348927599370633250) (lf 43435877294091) (lf 134156258083004) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 16443449557) (lf 3293509)) (node (lf 117110136348821) (lf 101717107957911) (lf 1585320401054597152) (lf 3375481)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 62129454063665) (lf 95668115193886)) (node (lf 11745435815) (lf 14027432139) (lf 3326217) (lf 13825065024))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 118211661586583) (lf 3211601)) (node (lf 12282175639) (lf 3825655833) (lf 1941733) (lf 86871082516496)) (node (lf 18144022470681) (lf 118211393167559) (lf 134706483716275) (lf 12482723875)) (node (lf 7046832169) (lf 114363102478478) (lf 3473695) (lf 917571))) (node (node (lf 13892968591) (lf 133602945179827) (lf 5973385241) (lf 3473761)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 1908841) (lf 86871619387416)) (node (lf 53328528744465) (lf 7047094345) (lf 206715971502168) (lf 117659421818926)) (node (lf 102816082665643) (lf 101553901283135817486237712) (lf 3326251) (lf 133055269191766)))) (node (node (node (node (lf 1368215) (lf 16241279088) (lf 1368215) (lf 1368215)) (lf 12685025453) (lf 7852433491) (lf 3350935)) (node (lf 5570207763) (lf 12685090997) (lf 1567303803253391388) (lf 3375473)) (node (lf 51131384569877) (lf 12684992669) (lf 129758144512202) (lf 10469507100)) (node (lf 1482925) (lf 129206509478091) (lf 3227907) (lf 12482773050))) (node (node (lf 5033287691) (lf 1450033) (lf 9003002018649834406036) (lf 3293511)) (node (lf 17044108140563) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3506553)) (node (lf 17044242358287) (lf 1745101) (lf 1657386792259289136) (lf 10603749406)) (node (lf 15503532199) (lf 14832771277) (lf 3522833) (lf 1876032))) (node (node (lf 43432789794827) (lf 97318457409680) (lf 972895731106496662) (lf 3293523)) (node (lf 14429708439) (lf 101717107974297) (lf 1612345848116297798) (lf 9664200720)) (node (lf 18144022437905) (lf 14430052551) (lf 134156727894194) (lf 14362001443)) (node (lf 12416524455) (lf 53331750412365) (lf 3195173) (lf 13825253454))) (node (node (lf 44532435656719) (lf 133053122248883) (lf 119311441666201) (lf 3162467)) (node (lf 17044376608787) (lf 103366643826858) (lf 7584161833) (lf 102264782405656)) (node (lf 88521357631633) (lf 7047028745) (lf 942187) (lf 126455514972206)) (node (lf 102266259734699) (lf 941365585509941392) (lf 3506479) (lf 15704342624)))) (node (node (node (lf 1188989886728896521) (lf 1433647) (lf 7852499029) (lf 3473729)) (node (lf 5570256915) (lf 1499191) (lf 1810589) (lf 3506545)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 1941613) (lf 10469769244)) (node (lf 1368103) (lf 1679437) (lf 3350935) (lf 12483035194))) (node (node (lf 42333143932939) (lf 62125695688745) (lf 47834326425623) (lf 3293515)) (node (lf 47832447000599) (lf 100617260679318) (lf 133056612303075) (lf 3219847)) (node (lf 1288046537603203086) (lf 1630279) (lf 7852679219) (lf 10604027934)) (node (lf 15503646887) (lf 1695823) (lf 3490073) (lf 16241279040))) (node (node (lf 10671497359) (lf 32439284441139) (lf 53332287348821) (lf 3473751)) (node (lf 1253401) (lf 1531963) (lf 128108608643271) (lf 9664462864)) (node (lf 53328528793617) (lf 15503843527) (lf 7852679253) (lf 15704342563)) (node (lf 15637815465) (lf 62128917192783) (lf 3326245) (lf 13825343566))) (node (node (lf 114909770817679) (lf 4094074931) (lf 119311240331416) (lf 3342691)) (node (lf 32437673615371) (lf 1548349) (lf 128108541542568) (lf 117657945423896)) (node (lf 88521290514576) (lf 13490512009) (lf 2007277) (lf 102266795671606)) (node (lf 3288703019) (lf 1728595) (lf 3309875) (lf 15436914790))))) (node (node (node (node (node (lf 1171593) (lf 16241279077) (lf 1171593) (lf 1171593)) (lf 7315267629) (lf 14430150867) (lf 3506487)) (node (lf 7674566190327676371080) (lf 4094074901) (lf 14765670602) (lf 3539303)) (node (lf 12550660251) (lf 35738221912093) (lf 7315742763) (lf 128653061865496)) (node (lf 811043) (lf 15638012041) (lf 1810621) (lf 12214599734))) (node (node (lf 11342651529) (lf 1360112928808026126) (lf 16443416787) (lf 3195205)) (node (lf 10182981059645553156114) (lf 1396146674501730326) (lf 1585320401323098192) (lf 3309941)) (node (lf 8117414157133615939732) (lf 680003) (lf 15906726061) (lf 10469900316)) (node (lf 10847144907794660253730) (lf 5436448781) (lf 3383707) (lf 12483166266))) (node (node (lf 112161730035853) (lf 62126769446957) (lf 119311441748167) (lf 3457359)) (node (lf 10671562903) (lf 35737953558553) (lf 958565) (lf 3383707)) (node (lf 87971601760398) (lf 12027664488512367419458) (lf 63228563054643) (lf 133051511095326)) (node (lf 2751782921) (lf 114912858300615) (lf 3359007) (lf 1876035))) (node (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 5973401673) (lf 3375457)) (node (lf 119309428072601) (lf 3959840795) (lf 1044962122311188646) (lf 9664593936)) (node (lf 53328528777233) (lf 7047028807) (lf 16443416757) (lf 11677466670)) (node (lf 1400875) (lf 62128917192777) (lf 3162411) (lf 126458199326806)))) (node (node (node (node (lf 1237135) (lf 133056342933606) (lf 1237135) (lf 1237135)) (lf 12684992683) (lf 133055269994707) (lf 3473723)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 1810525) (lf 3309933)) (node (lf 33537051025421) (lf 12685107373) (lf 130307900334283) (lf 95667980976156)) (node (lf 1417385) (lf 58829174300683) (lf 3162371) (lf 128655075131446))) (node (node (lf 110511187435657) (lf 96768768688270) (lf 14564368533) (lf 3342661)) (node (lf 116560313385109) (lf 101717107859607) (lf 1859683) (lf 3424633)) (node (lf 1302559) (lf 1679561) (lf 1657386792527921232) (lf 100066161770526)) (node (lf 127005338443943) (lf 14832738507) (lf 3211535) (lf 14362001472))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 118761685926086) (lf 3244369)) (node (lf 14429659287) (lf 4362543157) (lf 2007269) (lf 95667175669776)) (node (lf 18144022470673) (lf 127007486189767) (lf 134706483585203) (lf 524323)) (node (lf 7046897705) (lf 114363102445710) (lf 3490079) (lf 16241279043))) (node (node (lf 113811198828687) (lf 133603213615283) (lf 6510288969) (lf 3490145)) (node (lf 7969822190145161576584) (lf 103916399648923) (lf 7584161895) (lf 10200834072)) (node (lf 53330676293657) (lf 5436416009) (lf 206715971502136) (lf 11677728814)) (node (lf 129204361732267) (lf 114912858316945) (lf 3359023) (lf 827488)))) (node (node (node (lf 1630359) (lf 11879686285) (lf 6241853525) (lf 3375425)) (node (lf 1812127763) (lf 12416622741) (lf 1810645) (lf 3441009)) (node (lf 85835946946058649289785356) (lf 851282596235411612) (lf 129758144512170) (lf 10469531676)) (node (lf 1876141) (lf 15772262603) (lf 3285391) (lf 12482797626))) (node (node (lf 2885902347) (lf 35737416622125) (lf 1761367) (lf 3342663)) (node (lf 47830433718291) (lf 101167352135830) (lf 133606435250403) (lf 3539321)) (node (lf 1288047087694594070) (lf 1876173) (lf 1990771) (lf 113260301500446)) (node (lf 12282355879) (lf 15906513101) (lf 3277077) (lf 15435874368))) (node (node (lf 43433863536651) (lf 97318457376912) (lf 118761685827734) (lf 3342675)) (node (lf 118209782210711) (lf 101717107875993) (lf 1612345848116297766) (lf 9664225296)) (node (lf 35736342749209) (lf 15503794375) (lf 134156727763122) (lf 786467)) (node (lf 15637749927) (lf 62127843434573) (lf 3227941) (lf 15369617486))) (node (node (lf 82209907429036952849072140) (lf 133053390684339) (lf 119311374647496) (lf 3228003)) (node (lf 17044376608779) (lf 103366643826842) (lf 108807456308923179341512744) (lf 10201071640)) (node (lf 88521357598865) (lf 14027399367) (lf 942139) (lf 128654538260526)) (node (lf 128654538801323) (lf 114912791199888) (lf 3522863) (lf 917600)))) (node (node (node (lf 1188989886728962057) (lf 26941189316623) (lf 6241820693) (lf 3506497)) (node (lf 5570453523) (lf 31339772698647) (lf 14832803997) (lf 3539313)) (node (lf 86322065875085) (lf 1441187618913386528) (lf 62129722712141) (lf 10469810204)) (node (lf 30239724216359) (lf 6241755211) (lf 3449251) (lf 12483076154))) (node (node (lf 42333143965709) (lf 35737416622097) (lf 1540279456911474758) (lf 3342667)) (node (lf 30238650327059) (lf 1515577) (lf 1876069) (lf 3244411)) (node (lf 88521357615255) (lf 47834058006599) (lf 64329148555347) (lf 15369224222)) (node (lf 1035927981531660455) (lf 1504246261309063238) (lf 3522841) (lf 13825065027))) (node (node (lf 11745239183) (lf 63225610018867) (lf 5973401685) (lf 3490135)) (node (lf 48930482233367) (lf 4094124083) (lf 127008828350631) (lf 9664503824)) (node (lf 53330676293663) (lf 15503909063) (lf 7852679221) (lf 917539)) (node (lf 12416524425) (lf 53331750412305) (lf 3162407) (lf 133054732320846))) (node (node (lf 97317584773261) (lf 7852171315) (lf 14832787659) (lf 3359079)) (node (lf 10404224881745549475850) (lf 35738222026805) (lf 128108407095464) (lf 10201333784)) (node (lf 88521156264080) (lf 14564335817) (lf 2007261) (lf 12214337590)) (node (lf 4094009387) (lf 63227757764691) (lf 3326259) (lf 15704342629))))) (node (node (node (node (node (lf 1237129) (lf 16242221170) (lf 1237129) (lf 1237129)) (lf 7315365933) (lf 133605092925651) (lf 3522871)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 14765670554) (lf 3211625)) (node (lf 102265185861787) (lf 11658617006051033448476) (lf 7181459531) (lf 10201464856)) (node (lf 368681) (lf 8560262142083443769480) (lf 16443613373) (lf 12214640694))) (node (node (lf 13490135177) (lf 97318524477583) (lf 14295916693) (lf 3227973)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 1585320401323098144) (lf 3342709)) (node (lf 8117414157133615939724) (lf 811075) (lf 1067481769849749676) (lf 133051376877596)) (node (lf 10847144912192706764834) (lf 7315628109) (lf 3211529) (lf 133053390143546))) (node (node (lf 1171471) (lf 35737416572945) (lf 119311441748119) (lf 3490127)) (node (lf 100615985504407) (lf 4362543159) (lf 1876195) (lf 83572547584016)) (node (lf 87421510402190) (lf 12027736546106405347394) (lf 13651113095330339110962) (lf 11677319203)) (node (lf 3825606697) (lf 114363102478534) (lf 3408159) (lf 15435874371))) (node (node (lf 11745353871) (lf 92487031319405306755432466) (lf 5973401625) (lf 3408225)) (node (lf 6789122479188201341064) (lf 3959775259) (lf 127558852591782) (lf 133050571571216)) (node (lf 53330676293661) (lf 4899528713) (lf 1103514964915290292) (lf 11677491246)) (node (lf 32438747504683) (lf 62128917192721) (lf 3244331) (lf 128657222615126)))) (node (node (node (node (lf 1368207) (lf 15704391786) (lf 1368207) (lf 1368207)) (lf 11611234445) (lf 1744981) (lf 3522875)) (node (lf 1812111379) (lf 12148170901) (lf 53332555767837) (lf 3342701)) (node (lf 51129237069837) (lf 12685107357) (lf 130307900137643) (lf 100066027552796)) (node (lf 1482921) (lf 12175328511995280900106) (lf 3187075) (lf 12214730806))) (node (node (lf 1812062219) (lf 96768768655502) (lf 16443482325) (lf 3162439)) (node (lf 116560313417877) (lf 100617327796375) (lf 63229100089443) (lf 3449251)) (node (lf 18144022454295) (lf 1745097) (lf 1657386792527921200) (lf 102265185058846)) (node (lf 12282306727) (lf 15906480331) (lf 3457297) (lf 786496))) (node (node (lf 43433863553039) (lf 97318524493969) (lf 972895731106496662) (lf 3162451)) (node (lf 118209782161559) (lf 4362543145) (lf 1892455) (lf 100065222246416)) (node (lf 35736342749213) (lf 13893181639) (lf 133605898215603) (lf 548899)) (node (lf 7046766601) (lf 113813011087502) (lf 3522847) (lf 117661569302606))) (node (node (lf 927837191354318991) (lf 133603213631667) (lf 6510288921) (lf 3514795)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 62129454243881) (lf 95667712540696)) (node (lf 53330676293649) (lf 7047159881) (lf 206715971371064) (lf 11677769774)) (node (lf 129205167038635) (lf 114912858284177) (lf 3440943) (lf 1876064)))) (node (node (node (lf 1630375) (lf 15906250925) (lf 7852466261) (lf 3408193)) (node (lf 5570224147) (lf 16443187381) (lf 1810637) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 129758144315562) (lf 113260167282716)) (node (lf 1876149) (lf 15772278987) (lf 3293443) (lf 113262180548666))) (node (node (lf 5033517067) (lf 62125695688749) (lf 48934106587159) (lf 3162443)) (node (lf 30238650343447) (lf 828762948696850582) (lf 128658297356515) (lf 3162491)) (node (lf 1288047087694594062) (lf 1876181) (lf 7852679267) (lf 117658348077086)) (node (lf 127005875364007) (lf 14027432077) (lf 3326229) (lf 15704342592))) (node (node (lf 43433863667727) (lf 97318323159184) (lf 118211594469526) (lf 3359063)) (node (lf 14429905047) (lf 101717040857256) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 53328528793625) (lf 127008023109831) (lf 133605831098546) (lf 1876003)) (node (lf 12416589993) (lf 53331750412361) (lf 3260709) (lf 126457662455886))) (node (node (lf 82209907429036952849072136) (lf 1482805) (lf 119311374647448) (lf 3260771)) (node (lf 32437673631771) (lf 103366643761306) (lf 128108608430249) (lf 10201096216)) (node (lf 88521223381137) (lf 14564270279) (lf 876603) (lf 11677859886)) (node (lf 128655344107691) (lf 114912791167120) (lf 3162419) (lf 16241279072)))) (node (node (node (lf 10268844169) (lf 1360113478899417126) (lf 7852433429) (lf 3522881)) (node (lf 29139004497941) (lf 30239992635415) (lf 14832738461) (lf 3359091)) (node (lf 103914386186389) (lf 1441187618644951072) (lf 62129722712109) (lf 15369207836)) (node (lf 56628003282983) (lf 7315497035) (lf 3482023) (lf 15369453626))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 1540279456911474710) (lf 3391821)) (node (lf 47830836371475) (lf 35737953558581) (lf 827491) (lf 3277179)) (node (lf 720663361889681550) (lf 56630151028807) (lf 64329148424243) (lf 126454441230366)) (node (lf 1384489) (lf 1504246261309063182) (lf 3244315) (lf 14362001475))) (node (node (lf 13892722831) (lf 32439284424723) (lf 53332287348809) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 4094124075) (lf 127558852821190) (lf 15369109520)) (node (lf 35736342732825) (lf 1646665) (lf 13724904574675183108148) (lf 16241279011)) (node (lf 15637881001) (lf 62127843434513) (lf 3211559) (lf 14362083414))) (node (node (lf 114910844559501) (lf 4094107701) (lf 14832787611) (lf 3424615)) (node (lf 102815008792731) (lf 35738222026797) (lf 1925227) (lf 10201374744)) (node (lf 319523) (lf 15638077641) (lf 2007229) (lf 12214362166)) (node (lf 7315234859) (lf 47834460741651) (lf 3359031) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148240ac40b0899 0x92c3b248178986 0x8fc36948198482 0xef240dc8190d9a) (w 0xdf419c481d87b6 0xf3c1ba83ca903f 0x208e19d84d29043 0x19f2412c04b0441)) (q (w 0x20a630a88278d8a 0x18542e2c6c50b89 0x17ba416c1351057 0x20c633f882f8d5e) (w 0x13b43f84833843e 0x13b42378702906b 0x20e63628614906f 0x20ee3fa846f0e0d))) (q (q (w 0x187a41ec3ed0795 0x20fe18f861f8b46 0x210633f86af0b91 0x173418f85a10c39) (w 0x144c2a484849087 0x211e07882f4908b 0x1864424c6af0d59 0x1a52426c56d1097)) (q (w 0x11ea427c6ad0d5e 0x12d426f485186fa 0x2156239833890a7 0x1aaa42bc6c50bd9) (w 0x1abc33448598b8a 0x2176255885b8d5a 0x574255485f8ade 0x218e276856a90c3)))) (q (q (q (w 0x4e4432c5c50cc9 0x21a636286aa90cf 0x21ae2ce86ad0add 0x1992436c84910c5) (w 0x209c355486f8d8a 0x13b443184d310e3 0x1826362860890e7 0x62c31586630bb1)) (q (w 0xc7a43bc32b10eb 0x1a0243cc56f1096 0x15f4242487b8b3e 0x20e641c85ec90fb) (w 0x144a43fc8690bfd 0x1212440c57b072e 0x22042a48883872e 0x75427e48818afa))) (q (q (w 0x221e2058484910b 0x222644087e70afa 0x115c1be800d0799 0xe4419c834b089a) (w 0x22361d5881e9117 0x1334445488f879a 0x222444087e70ac2 0x222e36286929113)) (q (w 0x22043f3840b1111 0x6dc11187749113 0x13ac3c684e70336 0x15bc2b58809058e) (w 0x16742f686ad10c6 0x12ac33286690b4a 0xce2448c16f0496 0x1b8c1f6c3ed07de))))) (q (q (q (q (w 0xf1c02383d11122 0x224e2ac84cd079e 0x13341c8834f0671 0x224244ac87d0ac2) (w 0x11c02f86e307ce 0x139c0dd878c9123 0x218c2b78809058e 0x12ac334859d0d5a)) (q (w 0xfbc1bf86e302de 0xf341e883ab0672 0x1ab62ac84cd1122 0x203c2b0887d112a) (w 0x224644487f308c2 0x1aca356c6ad1125 0x202432e88630b42 0x1ab419d835b087a))) (q (q (w 0x22441fd84610ab2 0x22242b0880f0fe6 0x173e2d185ce8d5b 0x1754444c6a90d15) (w 0x189a448c18b0a42 0x148619585211112 0x1a6c2d8c66f0b61 0x224e0f882309113)) (q (w 0x1a4a44ac1a1043d 0x3c417b489790ae 0x226e11f831e9133 0x22762f886990b95) (w 0x1c9244fc33b079d 0xcec21e48a18602 0x229605882b49147 0x12aa356c8810d59)))) (q (q (q (w 0x1eda453c3e702d6 0x1152356c6ad1102 0x223c1e74881819a 0x139c0ef82b2911f) (w 0x56436d48a98362 0x15a429948ab82ba 0x1a4c18f84ab0ad3 0x139a456c6150cca)) (q (w 0x1ae42fb48af8372 0x22c606a81468bef 0x14ba459c2c70541 0x115245ac23b09e6) (w 0x19f245bc37506fa 0x14ba33ec52d1116 0x22e62b8884f909e 0x211a45dc89d026d))) (q (q (w 0x172c18d813705f6 0x17c42d2859f0c2a 0x2dc09c45a58bda 0xa2c13845ed82ae) (w 0x22f63048614908f 0x22fe38b83970e45 0x189a460c4211119 0x6dc27048c38d52)) (q (w 0x231e4158138918b 0xc3c3c948c9863a 0x233603681429197 0x19b2467c2d501cd) (w 0x234e30e88d18cde 0x1a6432248d58952 0x191e337864691af 0x167430048d98be6)))))) (q (q (q (q (q (w 0x237643284a891b7 0x18b246ac8d50639 0xd5c1e348df8b36 0x125c1c8848891c3) (w 0x2156238885491c7 0x88c2f8c59f0be1 0x1b142ff48e58c36 0x23a643f82a491cf)) (q (w 0x1852475c84b0add 0x23be15288ed91ce 0xa94478c5a10c09 0x1abc32c48f38b9a) (w 0x110447ac5c90cb3 0x23e6362865691ef 0x236c2e448fb8d56 0x14cc2d1869c91fb))) (q (q (w 0x173447882a691ff 0x240e2d185f49203 0x1104482c6590c85 0xb1c3c149078782) (w 0x6dc15d49098f5a 0x243624b83389217 0x243e3c284610f05 0x1732488c8f90cc9)) (q (w 0xb1c3d745a18b42 0x1b411645cd8f0a 0x99c2ca85f89227 0x1f8c0cc45958bae) (w 0x2456311832a8bf3 0x166e0c5859b0bb5 0xa06195828110e9 0x154a2edc6570881)))) (q (q (q (w 0x21d62638657899a 0x51a48bc8d30639 0x7c41154919820a 0x24760f885169237) (w 0x145248fc06d028d 0x239418e4921896a 0x249636286409247 0x24a61e089278cca)) (q (w 0x172a495c67f09ad 0x1674495492d91ae 0x24ae43d865a8b3b 0x4e2300c82f0c01) (w 0x1abc321482f91ee 0x24c60db84e6925f 0x1c82499c1b70461 0x1e9a49ac7a10602))) (q (q (w 0x135a49bc7270602 0x210c09c493989da 0x10c409080ae9277 0x1eb448387aa8243) (w 0x241e14780ae8863 0x24f626384cd0aa1 0x24fe111889d0271 0x1e8439f80f70e41)) (q (w 0xdf41d583f89283 0x1a5a4a1c3cd079e 0x11843b549458b3e 0x83410c8516928f) (w 0xcbc19983f88433 0x252e1ad83cc9293 0x1a7a4a6c23d063d 0x5c40a0469f8d8a))))) (q (q (q (q (w 0x6340c982d6929f 0x122c1d6839892a3 0xd6400c4953890e 0x255e202833892ab) (w 0xf3a4acc25905e5 0x77c1c3495b86b2 0x257e1e883cc92bb 0x2586145829305e9)) (q (w 0x8924b1c1050285 0x1ae42c646018c02 0x62c00185d112cb 0x25a6275856c92cf) (w 0x1b424b5c55b0add 0x25b63cb872f00c6 0x2ba4b7c46f0add 0x185418e4971885a))) (q (q (w 0x88441c831c92e7 0x163c2c6800292eb 0x163e00a83cc8b1b 0x25de152887f0ae1) (w 0xc6a4bcc20b03ed 0xbd430a897b85f6 0x25fe45e831a92fb 0x26063b082c70ec9)) (q (w 0x7ca4c1c105090d 0x183a4c2c10300d6 0xb2c2b745a38b46 0x261e16387aa8c1f) (w 0x13624b7c2cb12dd 0x131c25c49898342 0x262e03481448973 0x14524c6c59f0c05)))) (q (q (q (w 0xf3a4c7c1e50a36 0x23b44594991872e 0xc7a4cac31f1327 0xc043d54997858e) (w 0x266e27685709333 0x14cc445c88b0c81 0x167e2cf861a933b 0x25524cfc017045d)) (q (w 0x1a5a4aac1d103b2 0x1a5e18f859f8b3e 0x1cc24d0c3e70a65 0x125448649a3858e) (w 0x159a4d2c485121b 0x23b415149a78856 0x8b24d5c31b1353 0x8b24d6c20d0426))) (q (q (w 0x263434049af83a2 0x2636212840c8d03 0x8824d8c3ef02f9 0x41417c49b3912e) (w 0x193e35c864e936b 0x18da4dbc5590add 0xe5c24546378d72 0x26ee27585709373)) (q (w 0x138a4bdc97b05e9 0x8f437244e386b6 0x86c11f89bd8eee 0x26f640d89bc937f) (w 0x1a44e0c013028d 0x27161a584549387 0x122a4e3c483028d 0x1abc33f49c98816))))))) (q (q (q (q (q (q (w 0x27361ab83ce9397 0x115a474c8e90ad9 0x274600989cf802e 0xf2a4e9c4290671) (w 0x5c1e449d580da 0x1a43d549d7801e 0x1906434864093b3 0x1152434c19304ad)) (q (w 0xae43be48c19182 0x115a4edc2bd0596 0x63416c49dd86b2 0x2786233856e93bf) (w 0x94e12a818d04a5 0x95626b86810549 0xf3a340c9b30a61 0x23fc2fa49b380da))) (q (q (w 0x23fe46d82a28beb 0xcac00189650c45 0x278e256855292cb 0xbe24f2c26f0575) (w 0x131c25b49e784de 0x245e48b84a6896f 0x1a6a4f4c3e70955 0x102c22849eb8cde)) (q (w 0x125c1ca848893db 0x220642a888093df 0x1024243842f0aa1 0x27ce1cb83c693e3) (w 0x11424fac463094d 0xc7a4fbc45706ee 0x1b3a4fcc2a311da 0x27f63b089fb8096)))) (q (q (q (w 0x14ec2cac5950315 0x102c40949ff84fa 0x23d421f4a018aea 0x21942534a03826a) (w 0x122c1d68486940b 0x282605c8134940f 0x139a505c26f0aad 0x1542506c37f06ea)) (q (w 0xe642424a0f896a 0xa8c47e81389423 0xa442a685669427 0x23ae475831a942b) (w 0x15aa50bc10505e9 0x137c2a884eb0ab2 0xefc49384a49433 0x24442554a1b87b6))) (q (q (w 0x193250fc441143b 0xfa61f4832b1186 0x12aa326c3990915 0x288609b88c390ca) (w 0x15c2511c04d07ba 0x2176276846f10ba 0x8c2512c35708ad 0x148c28949af935e)) (q (w 0x512514c393144f 0x27ac3364a2b82ea 0x27ae1c8883c8cdb 0x50a516c26f0aa5) (w 0x1cac0318a2f81fe 0x50a518c14902ba 0x5743b24a338202 0x12ac49383bc946b))))) (q (q (q (q (w 0x23c6478865c946f 0x28ee2208a398546 0x28f6366816f0ec9 0x4d451fc8fd0545) (w 0x290e0b387649483 0x291621f88f50271 0x14b2523c8c30269 0x23dc09a4a4987b6)) (q (w 0x1c32525c0c311ef 0x15842a84a4d9486 0x29461eb84aa949f 0x1bba529c1510e19) (w 0x14345274a5582ae 0x176e36285da94af 0xae2362c16d0ec9 0x296e0d78a5985aa))) (q (q (w 0x14b251aca350e55 0x5dc0224a5d8cda 0xcaa52fc0870116 0x294c09a462d8c5a) (w 0x1bba529c0f10206 0x21c42b84a61819e 0x17fa531c4ed09a6 0x19f426945ff90de)) (q (w 0x21be16585708cfb 0x299605d816d143d 0x19f627683db0cf9 0x121232ec66f0cb9) (w 0x18843034a67892a 0x113400a84508c0f 0x29ae1e883c694d3 0x29b61e58011078d)))) (q (q (q (w 0x129252bca5714cd 0x13b4533c52d0cda 0x2074445852c94df 0x181c1534a7187b6) (w 0x1b34031872a94e7 0x29de1ed853094eb 0xacc53cc0130569 0x29f6291833894f7)) (q (w 0x4d252bc77114ae 0x102453e4a7f8186 0x1caa52bc77114ae 0x1ae43114a81820a) (w 0xce2311c32b0ce6 0x198c3524a838812 0x2a16195855f0c56 0xae2543c4ed09a5))) (q (q (w 0x196421f4a8983ae 0x189c1954a8b8cd2 0x2a3600b84e08c4f 0xd6c2744a8f89be) (w 0x137c44284e89523 0x2a4e00783cc910b 0xcaa52aca550e55 0x12b42a8462b8c56)) (q (w 0x237c2f14a958ab2 0xe544d248df8656 0x148254bc7710672 0x216c2b54a99840a) (w 0x2a764c0831a9537 0x29d60ae816f14e9 0x34c54fc05b0289 0x5bc39586cd1543)))))) (q (q (q (q (q (w 0x12a2551c14902ba 0x2a9e1df8aa5924e 0x191434c85cb026d 0x2aa602683c10c8b) (w 0x1c32494c9290955 0x55c50f4a319462 0x30c1514aab8172 0x20743208862955b)) (q (w 0x2a7654e87648c83 0x2abe3b98a870eed 0x1d944c082d114c1 0x15c4425831a94c3) (w 0x1c340b38a369563 0x1da408f834307b6 0x220c2c587650712 0x12542198485090e))) (q (q (w 0x251c3b98a570eee 0x158454b876b0eda 0x24bc33f4ab3952e 0x1ddc557881d0cff) (w 0xe243b48343125f 0x121444184ad0eda 0x2acc21584290aa2 0x2ace54b87730ed6)) (q (w 0x34c3958157148d 0x24bc19d84570162 0x121c377838901e2 0x11642148855090a) (w 0x1dc43b48a6907b6 0x2a5c559876d0666 0x2ad63bb8551095a 0x2a5c55a84951105)))) (q (q (q (w 0x2ad42158a68956b 0x14ca54bca971566 0xd0c40e4ab387a2 0x293c1ca8338956b) (w 0x2a5c25a85130ee2 0xd5c2264a9794ae 0x2ae647d843c956f 0x4da55dc2d111d5)) (q (w 0xcec1e04abd809a 0x2b06162831e957f 0x149a2b3c4cd0acd 0x132427d45278996) (w 0x13e626484f889f7 0x269a27ec4c909f9 0x133450a49a7899a 0x13d626084f4942b))) (q (q (w 0xd222afc4c50abd 0xc8c1c743498642 0x7a60c081e8871f 0x992133c18304cd) (w 0x5fc0d142658306 0x100e19284028347 0x6920d3c17f034d 0xc841a341a582fe)) (q (w 0xd161908344868f 0x12ca258c1850961 0x32c52d44b3830a 0x276e16889da94b7) (w 0x29924ffc4c513fd 0x165c0014a6588c6 0x16662cc80028b2f 0xa2c8c5910005))))) (q (q (q (q (w 0x17440c540038b26 0x17462e9818a8b27 0x62a2e9c5d50315 0x17640c545d58bae) (w 0x175e312832a8317 0xea2195c6290655 0x1af42bc43a98c7e 0x189635f85788bb3)) (q (w 0x15e2314c6c10af1 0x1b0c2e145798d6e 0xea636183a88b87 0x16ba2dcc6af0b71) (w 0x19bc2dd45af8d32 0x16ce31085b28b77 0x19ca2dec6210b79 0x1ae431746218d72))) (q (q (w 0x177635c85dc8c5f 0x15e22f2c6b90bc9 0x1aec2c845798d72 0x174635d85d08b23) (w 0x19d22ebc6bb0bad 0x1aa4001463f8d52 0x174e35485d28007 0x19da313c6a90c4d)) (q (w 0x1a442ea466f8d22 0xcae348832a8bab 0x18ca2d4c6630b51 0x198c31d46338cc6) (w 0x194e33186528c77 0x18aa2cbc6630b2d 0x184c2d5462b8cc6 0x16de30985b68b57)))) (q (q (q (w 0x178a2e0c6130b81 0x184c2f545e38c26 0x17f630985fc8bd7 0x12c22ccc6130b31) (w 0xc9c25944b1864e 0x12c625f84b08967 0x12ea259c4bf0965 0x109450a44bb898e)) (q (w 0x184e1da8526897f 0x288a331c18313fd 0x1dc4541467382b6 0x11743154675952e) (w 0xa3c056467788ca 0x1a4655c8862815b 0x293a34cc1bb04e1 0x1abe19c86a98812))) (q (q (w 0xc6a35bc00f0575 0x8340fa46b98602 0x14c235dc2f905ea 0x1afe18e86bd8b3e) (w 0x10fa360c5970bf5 0x29b2361c56f11f6 0x24141e149ff8722 0x288e32283c2942b)) (q (w 0xbd255cc1370e55 0x2fc2cc4ac381fe 0x14c2563c139158b 0x77c27e4ac9928a) (w 0x228e1fd88a29597 0x2b3618f884b0ae1 0x13ac567c19b09cd 0xefa569c33b15a3)))))))) (q (q (q (q (q (q (q (w 0x1341ef86458c8a 0x2b5e023813695ab 0x14c24f1c25913c5 0xf7c1df8ad98a06) (w 0x251430a8925009a 0x2e45014adb8c36 0x2b7e1ae845695bb 0x1caa361c0bb0d85)) (q (w 0x222c1de4ae181aa 0x4d43954ae38a5a 0x2b9e058845495cb 0x1b0a574c0bb087d) (w 0x1a1c27a46c38596 0x4142444aeb8ba2 0x1dd2577c72b15db 0x14ec2b64af18ae6))) (q (q (w 0x2bce46d88490546 0x29b257ac40514d1 0x19dc33c4af78906 0x2bee078848695f3) (w 0xe2457ec0f10911 0xfec1c4848495ff 0x2c0e0788a7e9603 0x2c1618f859f0a65)) (q (w 0x115a583c33b08ad 0xd2440e4b098022 0x13ac0cd84e09617 0x2c3e0e684f4961b) (w 0xce2588c0c908a1 0x192224fc49d093e 0x5b418d4b138c3e 0x2c5e0648454962b)))) (q (q (q (w 0xef258cc1bb09d1 0x8cc18f4b1b8692 0x2c7e5518764963b 0x157a590c4b50a25) (w 0x1542591c5710506 0x15aa592c561080e 0x158c2a94b239646 0xe841ce83bc964f)) (q (w 0xef401985989653 0x25c2014b2b8782 0x1952596c43d0882 0x110404b84031656) (w 0xebc1cc4b2f887a 0x15ac587856e9663 0x2cce02d8142961f 0x2cd631386610925))) (q (q (w 0x12141ca885514d1 0x115a59cc771166f 0xe3a59dc35d019a 0x2cf61e083bd0066) (w 0x295259fc3b10109 0x2b7a52ac0d3019a 0x3245724b4181ae 0xe9c54c4ae58162)) (q (w 0x2a66276852d0a66 0x1d9c3b784ff0eee 0x2d162058a689687 0x295a526c49b1499) (w 0x295e23e8b2106aa 0x2d1e18d88d3094d 0x24325a4c0cd089d 0x1dc42268b3906a2))))) (q (q (q (q (w 0x4dc02985989673 0x2fc19e85cf0c5a 0x12ac5238a370ce2 0x1cac247849102a2) (w 0x3c408181050e1a 0x123424284870712 0x2d2e3a387670ede 0x1d8400f81bb0031)) (q (w 0x294c53f86cd0162 0x286c3958047009a 0x121c1c480f1020a 0x6ec2734b4d890a) (w 0x2c625a7c56b09d6 0x2d4624082f70a22 0xbc45a9c1bb0575 0x16145a8848b0a2e))) (q (q (w 0x59c3864b518b02 0x2d362438b4d0206 0x2d4429c80b1087d 0x1dd42ba8763169e) (w 0x2b3c4594b518ae6 0x15bc2b8853b09d6 0x2d44567c7611302 0x181c2e78765169a)) (q (w 0x212433288f90ce2 0x1d8c5a584a50cd2 0x2d363bb83db0aea 0xe2424283551219) (w 0x24945a6833b103a 0x1dc45a584a50cca 0x1ddc1ed85750ec6 0x2d460828140969b)))) (q (q (q (w 0x218405881490e56 0x2d56468843f0956 0x2d5e35586b311f2 0x6ec52d84fd09cd) (w 0x2d525acc40d065e 0x2b3c3b24b558cba 0x2d663bc8b59159f 0x21841c4848d15dd)) (q (w 0x235c334881d094a 0xcec21e865b0cb2 0x2d5c5aa860516b2 0x1ddc1ed8b4d07f6) (w 0x1d8c3b2876b128e 0xea2577c7790aea 0x1634248838b0076 0x184431580b5060e))) (q (q (w 0x164c2ea818b087e 0x924294853909e2 0x15c44b582870402 0x212418d831f0ade) (w 0x199c334861f11f2 0xb4425586710cca 0x1d9457786ef02da 0x1d9c3b7877707b6)) (q (w 0x15d44a3876b0e8e 0x14e4431403b8ef2 0x19a447c8849087a 0x21ec55740b58cca) (w 0x10f4348865b0a6e 0x2d42528b4b07f6 0x1dcc1a1877707b6 0x1d8c4a3876b0076)))))) (q (q (q (q (q (w 0x18f201dc7790aea 0x159a05acb3d1656 0xe241df43a98522 0x4140a38489008e) (w 0x14a605880c30e56 0x121c0828a530e55 0x23e4294843f07f6 0x19c433285cf124a)) (q (w 0x199e29c843e8a53 0x6ec577c35509d1 0x29ca5a6c4b51697 0x286427486b50336) (w 0x9643b083550186 0x12d454b85571416 0xa445a682709433 0x12d454b85570aa2))) (q (q (w 0xae41aa8aca94e7 0x3445a6c4e909c2 0xcec58c4b558376 0x218433288f9087a) (w 0x251c3b58b550e56 0x270258cc3fb096a 0x19d41aa84e9001e 0x270625a83950906)) (q (w 0x2c8428c852503e5 0x270653984b51382 0x1cac43080c31515 0xfec58c87611382) (w 0x1d944a3876b14e6 0x121c50c8a809383 0x29ce2758a8e9433 0x2c645ab89810ae2)))) (q (q (q (w 0x1d944e08a1907f6 0x251c3b5877707b6 0x15424e0c03b096a 0x299a50cc4b50afa) (w 0x146c275877707b6 0x11f452b8b2110a6 0x251c4e0848d1432 0x6ec4f249c18076)) (q (w 0x291c29480b10ec2 0x5443bb83db0956 0x40c082870d0e56 0x15dc3b1848701e2) (w 0x173c09a4a578eea 0x295c3b54a818162 0x295e4e0803b128e 0x2c6615e89bb09cd))) (q (q (w 0x6ec4f282b3002a 0xe6c1cc4b5984de 0x106c0828b350912 0x1294278872b02ce) (w 0x15c42b788610956 0x2d643b089810a52 0x1ddc3b283db16ae 0x1dac1dd87670ede)) (q (w 0x1dd42bb8763128e 0xec52b83fb1382 0x5445028a7e8a53 0x193407881050e56) (w 0x15f42aa826f0ec2 0xec4a3876b0776 0x125c24685770ec6 0x1dd4294849b0e1a))))) (q (q (q (q (w 0x162417a464d9382 0x161417a45898aaa 0x129a52bc26f140b 0x26f418f4a8b9516) (w 0x5d43b2898116af 0x1bbc39581410292 0x10fc05880bb0186 0x19c4332861f11f2)) (q (w 0x1d843bb83db094a 0x19341fd847f14ae 0x15dc3b18529091a 0x251c3b589c10eea) (w 0x2a5432045298076 0x12141c48777125e 0x14a43b983430ee6 0x19063b589470076))) (q (q (w 0x2cbc21e841310c5 0x19a449288f91092 0xd0c1ed84a50cca 0x24be08182f48c9b) (w 0x1904246864d0eed 0x14d44a387470ece 0x1dac29487730076 0xe2455a87768c83)) (q (w 0x18ec59e49c18912 0x19342598b290cf2 0x1d9c3bb8aaf07b6 0x21ec46b85350e8e) (w 0xd0c1fd843d0cb6 0x235c4e0463b8ee6 0x14c4b2464d8cb6 0x4dc594848f07ae)))) (q (q (q (w 0x54405f84a70956 0x414386872b14a6 0x1d8c32680f10206 0x1d9c3b7863b0aee) (w 0x235c32f85cf0e8e 0x10f432c86690cb6 0xec3b9834307f6 0x1dac29489470c82)) (q (w 0x123452684a68077 0x10f432c86690076 0x1dcc1a1864107f6 0xee4a3876b0a52) (w 0x14a619d80b108ad 0x1cac0a88a37148e 0x40c08283890e1a 0x18ee243848501e2))) (q (q (w 0x35c0dd8b190571 0x19a43038849159e 0x1d9455184ab0ce2 0x17740d1464186ba) (w 0xb1c2c984d50c9b 0x92410285370aba 0x14cc29688630ae2 0x19a441389451092)) (q (w 0x1d9425586650cd6 0x19043b984ed163e 0x1ddc1ed87470ede 0x12a24e0c03b0ef2) (w 0x249433586931686 0x113c19d83bd11ae 0x1c343958151019a 0x40c08283890ee6))))))) (q (q (q (q (q (q (w 0xf6c24384851672 0xd7422a4a4d8eee 0x295e146827294a7 0x1152551c2f905ee) (w 0x148c19c8b1986a6 0x15cc3ba84590ee2 0xd4c19c4b398ef2 0x2ce428983951102)) (q (w 0x10140668a530972 0x11a423786ef149a 0x1dd44e0845908da 0x1de42ba85730ec6) (w 0x1caa4e0c03b0ee2 0x1ddc1ed80d3148e 0xddc22b80b114aa 0x11642bb8775152e))) (q (q (w 0xf6c3bb4a4d81e2 0x102c5a284590c76 0x2d142438a4d0ec6 0x18ee01d89c10816) (w 0x1a9c40b83291645 0x71c141859b0d1e 0x14cc4318571040a 0x19ac33489451092)) (q (w 0x81627684a514ce 0x544347c8dd0269 0x2c4064872b01ee 0x116423784510dde) (w 0x1c343bb83db040a 0x102c50c849b0ee6 0x15d42bb87790eea 0x270624687470ede)))) (q (q (q (w 0x1dcc5238ae1159d 0xc6c06f885d0216 0x11cc0588a610dde 0x2c7c22684570eca) (w 0x218a50cc77707b6 0xd4455787730a6e 0x209c4248a190676 0x19a430f85bd0c0e)) (q (w 0xf6c25286710cca 0xd4c5a44a198eee 0x286422c846f0dde 0x144c32084b89433) (w 0x1de42b987750b02 0x2202320c77707b6 0x11bc37783530ee2 0x1c3450c847d0c82))) (q (q (w 0x1de448684970936 0xec31d848d0ee2 0x1d8416582a28c83 0x155250cc25904de) (w 0x181c50c8a4d8afa 0x2c425286ef0ce2 0x113422b845908e6 0x24341a983db091a)) (q (w 0x1d8c320840b0eee 0xec3b8863b1382 0x18ee4248b228077 0x19062b1826d0aa5) (w 0x2706275833b09bd 0x10f250cc3430879 0x122252ac8f907f6 0x10345084a618732))))) (q (q (q (q (w 0x2a5e13782b294cf 0xc7a567c0af01dd 0x166c3534ae19302 0xee01d876c9673) (w 0x24525a4c0d314a5 0x14c231bcb3d0c6e 0x5cc5994b5b9116 0xa2c13a4b338202)) (q (w 0x6ec5aec2bb0572 0x12aa5b0c0d116bf 0x11c55f4b6388b2 0x294a5b2c14708aa) (w 0x2bec53f4b6781ae 0x207a5b4c3fb15f7 0x121240fc4290766 0xe545134b6b881a))) (q (q (w 0x2db613982f2944f 0x12aa5b7c02b01d9 0x19b42544b7191a6 0x2dd605b813496e7) (w 0x2bf25bbc3b30671 0x9bc17a4b79891a 0x2df608282f696f7 0x20a311c6230965)) (q (w 0x28bc3954b7f807e 0x5240b3815d0e1a 0x2e061378a7a945f 0x12cc310c6210b25) (w 0x18c0b981429707 0x2e1e1ab84de970b 0x2ae25c4c4211105 0x2daa55cc04700d2)))) (q (q (q (w 0xe4c19c4b8b8722 0x2e3e10881f2971b 0x10be21784251105 0x2e2a574c46315d1) (w 0xd6c1e74b8b8666 0x2b1a5c9ca751723 0x28ba563c13701ea 0x2c0754a2f94ea)) (q (w 0x3c455c4a75802a 0x2e5e3368530972b 0x10f25ccc49f0911 0x10a45c44b9b868e) (w 0x2e7625f858a9713 0x2e7e1cb8b950911 0x24345d0c00d116d 0x12a433885cf173e))) (q (q (w 0xf444e68771163e 0xec3b4839711c2 0xe5c5364ba38eda 0x14b458f8b72974b) (w 0x146c3b9877709da 0x12e42898ba507a2 0x1da43b683971746 0x2bdc2444b1f8076)) (q (w 0x24345b9c3971106 0x1dc41cb83c7069a 0x227a5d1c03b0ed2 0xfec078843d1572) (w 0x227e1cb88830912 0x206c18f81bb1301 0x24345d3c3ef141a 0x1dc43b28b93113e)))))) (q (q (q (q (q (w 0xe5c33885cf0c3e 0xf44252866511f2 0x2e8c3bb803b0ed2 0x29bc3bb4b938ed6) (w 0x144c28d8ba507a2 0x2e4c3b984b9072e 0xec3b48b1f128e 0xd5c5494a6f8eda)) (q (w 0x216e42d84a6963f 0x2bc25c9c5d70c61 0x166a537c77914de 0x4da5d1c2450492) (w 0x14fc1514ba981e2 0x2eae06181388a7f 0x274a5d6c40b0aa1 0xdfc1e343ad875a))) (q (q (w 0x289c33a834d10a6 0x268233ac4b5072e 0x1b3440d84e709d6 0x25141e6805f001e) (w 0x268601d87690cd6 0x15c25d7c4eb09cd 0x1d844c088b315a2 0x2b463b2825904de)) (q (w 0x15642b78b4f1301 0x4343864b4f8aaa 0x206c24d8075122e 0x17c55c84890d9a) (w 0x28bc1e78047172a 0x206c5704ab98eca 0xeac5d3833895c3 0x2b445a784091572)))) (q (q (q (w 0x187c3b889a107a2 0x19c430385b30b9e 0x1d9451786691092 0x19d43ba85770ec6) (w 0x1da41ad803b0ed2 0x17c4a54a2f8076 0xf441f386cd1573 0xec3b48a2f094a)) (q (w 0x28be53787770eda 0xe5c19d8a6b0409 0x12b425b8aaf09fe 0x212443185590aa2) (w 0x1dbc3328669104e 0x1dcc3bb85350e8e 0x2d141c8885494d7 0x1bbc366805f0796))) (q (q (w 0x129436283d107ce 0x1ddc3b88a6b094e 0x1b1601d87690816 0x28c63b281671461) (w 0x13542c9829d0c99 0x14cc280851f038e 0x1d1c3b782050a5a 0x17c366420589da)) (q (w 0xf441f383cd053b 0x10f4141833b040a 0xfec4318571087e 0x23e441389451092) (w 0x1994335866914d6 0x13b429a803b0ed2 0x1dd2102c7770ee6 0xf2c3b183970aee))))) (q (q (q (q (w 0xf9c366805f1462 0x81425384a507a2 0x1dac3bb803b0ed2 0x29bc3b68a2f0d8a) (w 0xa0e1c9883c840b 0x81422c8b45128d 0x19c2102ca6f0eda 0xccc23a4393907e)) (q (w 0xa34138451f865a 0x1b1617d8a9c8c9b 0x12aa3a3c62b0d49 0x20f6296876f8cda) (w 0x257a517c4610955 0x23e444f495f8676 0x12ac33886650b9e 0x12345b983d10eda))) (q (q (w 0x227e01d8769040a 0x139a518c1bb1521 0x29be0dd8a6b86b6 0x2a7626f83811109) (w 0x294a54dca9b0955 0x1714006866516c6 0xe5c1e883cf173e 0x814246876d16e6)) (q (w 0x2abe01d876906ae 0xe444718b95079d 0x1dc44e884050672 0x4c22a4b4f86ae) (w 0x1994255845916c7 0xf441bf8b4f0b8a 0x12ec5c384e9163e 0x1da43b68357155e)))) (q (q (q (w 0x251c44f4aaf8076 0x2bc4557876b0eda 0x146c52e4aaf8ef2 0xe5c1e885130956) (w 0x1ddc2768af116e6 0x12343b6803b0ed2 0x2abc3b984b9040a 0xed419c4a5d8ef2)) (q (w 0x22dc2e78ae4963f 0x122419c869d01e2 0x2dcc1cb8a271686 0xec3b4848d0ee2) (w 0x11bc57a86ef15e2 0x1dcc3bc894708da 0x128422c8aaf0972 0x81452e84150eda))) (q (q (w 0x29760618a028943 0xf34557c3d1148d 0x2c4069800d0e56 0x2b960788357144a) (w 0x1d8409a885912dd 0x34c05880d70e56 0x11ec2ac834b08ae 0x2b9425b8b250aa2)) (q (w 0xe4407888550dde 0x116424284871106 0x1db43b88b450816 0x1da42508205091a) (w 0x2bdc24246ef8076 0xa72572c39111c6 0xa761e689a113d2 0x1dc45728339069a))))))))) (q (q (q (q (q (q (q (q (w 0x1da4102848d0eda 0xd6c14e49a18076 0xec3b487770eda 0x162c5ac86c4853b) (w 0x1dd42bb8763076a 0xf1456846c58cea 0x2b82568c4850aaa 0x102419c8b5907de)) (q (w 0x15dc3b186c515a2 0x19a430f86071092 0xa741e884ab0ce2 0x814246876d0ee2) (w 0x19d43bb87650eea 0xa7601d87690942 0x15bc3b18b591301 0x12ac33488490aee))) (q (q (w 0x15642b089a107a2 0x1dd43b68777053a 0xec3b484a10cea 0xa76377876d128e) (w 0x27a433ac66d0a65 0x1b3440d86c587ce 0x1d8e1a783cc8d9b 0x27ac19c877587de)) (q (w 0x26063b8840900be 0x158419c805f0ee9 0x260424285510722 0x12dc3bb84ed0d9a) (w 0x12343b68771113e 0xec3b484a1040a 0x1bbc3b5829d0ee6 0xee3b686ef128e)))) (q (q (q (w 0x14ca102c855162d 0x2ccc51a429d89da 0x290c386876d0076 0x1db451e876d0076) (w 0xd2c226403b8076 0x2dc509444d8816 0xf9c5cb89e88943 0xe040ed84fc8d9b)) (q (w 0x1da61d880428ddf 0x7c411781b9096d 0x1dce06981468ee3 0x1e3c529829d0f15) (w 0xf742558459121e 0x234430d89450f02 0x27a23bac7850c3a 0xd6c4a18a53121e))) (q (q (w 0x1b3c3c284ed0f16 0x227e1ac84548eef 0x25141f387770a65 0x1e1430e88d10c36) (w 0x5d43c786cf0eea 0x15443c84775863a 0x15641fd84ad0a7a 0x13b4431843d09a6)) (q (w 0xd643c58783121e 0x23e41e6833b06b6 0x18644248615104e 0x8bc3b0453d8f1e) (w 0x1e2a3bbc233047e 0x14cc27584ed09ce 0x243c255866b128a 0xf6c3c749438f0a))))) (q (q (q (q (w 0xb441c984aa928f 0xe9420c82809303 0x46408b81c70406 0x16c0628144822f) (w 0x5b4367872d0de2 0x4660a4816f02ba 0x250a101c23d0ef9 0x80c3c7877d0232)) (q (w 0x1d84367878507ba 0x16c00780110f02 0xa0621a806900ce 0x62c2d482d10039) (w 0x7f413f81c306ce 0x88411180770782 0x16cc492831d063e 0x19c4332861f1206))) (q (q (w 0x1e1c3a481190956 0x11643be820307ba 0x4422a87810d9e 0x1e14006806900b6) (w 0x4661408783008e 0x115c22c833b1251 0x7c417c428188a2 0x4640338760874b)) (q (w 0x1066009822e8233 0x80e11982030ec2 0xe842eb85a70035 0x129c1b58413039e) (w 0x15c42b780e10956 0x21242dc88d1087e 0x185430c861d11f2 0x1e1c3bf82d1063e)))) (q (q (q (w 0x73e3c1846302da 0x1bc406980b10f0a 0x1e3a2d4c77d018a 0x1dde3be81190eee) (w 0xc6a2d4c5a90026 0x1bc40a4861f05a2 0x1c3c3bd830102ea 0x16a40a2877d02e6)) (q (w 0x12aa4d0c6cf0232 0x14f43c04a3588de 0xf44168831b128e 0x1e140ba86f1146a) (w 0x1c3c3bd83010292 0x16a40a2877d02e6 0x268433886cf0232 0x1084447453d820a))) (q (q (w 0x16a64ee835908aa 0xc043ba824b0f1d 0x4043bd870f02fa 0x1c408c813d020a) (w 0x23444f447758a7a 0xc0418e861d0f1e 0x28cc082870f0ef6 0x3143c186f108c6)) (q (w 0x1dd40a2820301a6 0x1e143be853d0232 0x1dd60b4877c8407 0x5143ba80c50de1) (w 0x46429e82030292 0x5400989428407 0x5241f3877d0496 0x80c0a380d30286)))))) (q (q (q (q (q (w 0x73a29ec78f0232 0x1df4058853d0eee 0x31437880d30026 0x1e1408c8203028e) (w 0x73e1cb83ca8233 0x80e23782d1168d 0x166229ec8390441 0x164a3bac0f901f6)) (q (w 0x8c23bbc2350472 0x6e427489438a22 0x8d411c818a9343 0xbdc14682f8946b) (w 0x290e167859a947b 0x1542568c10305ed 0x8ba570c42b0842 0x6b42734ae580ba))) (q (q (w 0x2bd60998a1e95e3 0x2b8258bc1f105ed 0x24444304b33896a 0x2d3e00b82309687) (w 0x25e611789790461 0x1382417c0b9105d 0x1b41e64b59835a 0x2e5624684a696e7)) (q (w 0x135259ccb390abd 0x249c1df48299052 0x11dc1978478924f 0x11e63a38b2288ef) (w 0x8ba3a3c7890331 0x13b45664b2380ca 0x21c426b4acd847e 0x2e5e27688718ae2)))) (q (q (q (w 0xce25cfc1ad0455 0x1a942af4ba7869a 0xe7c2964bb184fa 0x1a0c32383d5077a) (w 0x1c2a5d9c8270d26 0x17c1e44bb582ca 0x17c1e64bb786b2 0x24342434bb986b2)) (q (w 0x2ef614882729777 0x13a4275819b12ed 0x17d41114bbf89be 0xce421484868beb) (w 0x23be477831e9783 0x122c244842316ed 0x1544148827096ef 0x23041e64bc38aae))) (q (q (w 0x2f16424856c9183 0x155a5e3c40b0aad 0xa4620585510522 0x155a5e4c1fd12cd) (w 0x2f2e205829104e2 0xae25e0ca071781 0x3940be4bcd836e 0x23be16288ee979f)) (q (w 0x2f460d082bb0f09 0x2f4e18081630639 0xd644ee842108a9 0x2f5e11f87f497ab) (w 0x2e3e28c8b8f0a25 0x13a25ecc87f0545 0xdd45bb4bdb86ae 0xce25eec3cf0796))))) (q (q (q (q (w 0xe5c28c4bdf86a2 0x67e0cf896697c3 0x164a5f1c51b0a2d 0x2e4c1a24be58bca) (w 0xecc1fc4b938642 0x2f9e481821e8767 0x1fea5f4c2610541 0x2fae26384c9170e)) (q (w 0x2892560c23f1581 0x23061ab89cd1182 0x139a5f6c839043d 0xde422a4bef86ae) (w 0x239c1504bf18702 0x120c22b4bf38c2a 0x3c00884e897eb 0x2fe611f897497ef))) (q (q (w 0x11525fdc2fb12e9 0x126c2444bfd88b2 0x542744bff8202 0x300e0f28be29803) (w 0xae2602c55910c5 0x108c2064c0781a2 0x302e0d087f09813 0x303619c84091775)) (q (w 0x23aa607c0691295 0xf7c5544c118ab2 0x304e3cb86d10e5e 0x305602780570d95) (w 0x305439a804b0dad 0x305e1a183c0982b 0x20f260cc3df0a65 0x302c3c2483d87b6)))) (q (q (q (w 0x249e49384aa9817 0x30c21f4c1b87b6 0x1cc40ad86d2983b 0x3dc38b4c1f8f5e) (w 0x24ea610c7970e6a 0x30c5094c23816e 0x309e1ed83be984b 0x1f6c40583430785)) (q (w 0x30ae11f87aa9853 0x2ad42cec59d0c85 0x15c3984c2d8686 0x2d6c40e4c2f8f56) (w 0x146428a83890a36 0x201c0cc4b5b87b6 0x30ce3cf81989863 0x30d606280670289))) (q (q (w 0x30de116800f0455 0x1cf40cc4c3983d6 0x30f60f581989877 0x1ecc0cc4c3f8f66) (w 0x6d406582ba9883 0x2c4407281449887 0x216e42d856e81cb 0x74c14582a905ad)) (q (w 0x31161ad80189623 0x1eb2623c4b509d1 0x1382624c7b50686 0xa4c1794c4b896a) (w 0x75c0e9822a989b 0x31460ba8a9e989f 0x2db2629c82709a9 0x7b44bc4c55861a))))))) (q (q (q (q (q (q (w 0x149428a4c578462 0xbda62dc1ed18b3 0x313262ec1eb135a 0xf9c3ed4c4d8516) (w 0x31c0724c5f87ba 0x318623786e881cb 0x2172631c87b09ad 0xd4c23d4c6587ce)) (q (w 0x31960b58c6498cf 0x31a60698067028d 0x6d415d4c6b820a 0x31be1ee84aa98db) (w 0x2584638c27305e9 0x31d61a1878098e7 0x20c04583b70089 0x3b44b880e698ef))) (q (q (w 0x13824b8c0c5004a 0x7c428c4c7989d6 0x31f62648a8e98f7 0x31fe237816b0d99) (w 0x2fdc640c1b9045d 0x32160d58ae49907 0x93c0d5805d0451 0x32265f98318990f)) (q (w 0x7220cc00d0831 0xcb41fb401d86e2 0xccc1f943f587ea 0xfde1ed84a887e7) (w 0x8fc645c4ed0a5d 0x10f448283bc991b 0x2b461878ad0920b 0x1d02647c5750e89)))) (q (q (q (w 0x20fa648c7450ae6 0x40c2434c938466 0x77c1c084fc992b 0xe041bb8852992f) (w 0xd541ca86ae9933 0x88a357c4b50e7a 0x1aa453e4c9b91b2 0x12d43578b210e7a)) (q (w 0x1abe1358b268d53 0x1aa2361c4670d85 0x6e40f946a986aa 0x13f264ec55304da) (w 0x158c64e4c9f865a 0x21244d1856c993b 0x13a40c98c9c9943 0x13a264ec6a9096a))) (q (q (w 0x32842f746998d32 0x1cb43658241043e 0xe145fb81bb010e 0x15643a184fd06fe) (w 0x7bc39586990aa6 0x30ec105820f03da 0x66c27581e5193a 0x214c25a84e903aa)) (q (w 0x1a9c2af46998d52 0x15b411b859b08d6 0x1aac29788b50ae2 0xa8430188e7128a) (w 0x4c07586eb0596 0x13a40cd873b0e52 0x6e4395446b8e5a 0x9ac145828f08d6))))) (q (q (q (q (w 0x9dc2b1855304b2 0x13f454e8c3b070a 0x14d439e85250e86 0x214c27481d509d6) (w 0x1a6428a851b0d52 0x119c379446b896a 0x1aa623386f08d33 0x1bf2395c37f09f9)) (q (w 0x1bea45ac46108ce 0x1baa64ec7df08de 0x22d464e4ca188de 0x1be423187ce993b) (w 0x329613a82b29947 0x8ba235c46b0e89 0x2dd2653c1db03aa 0x12342434b758296))) (q (q (w 0x50c00681409953 0x1b2c0b787389957 0xf6c3c048ab9156 0x29c0774cad8f1e) (w 0x32c602b8780995f 0x10b621680a708f5 0x2352659c3db0955 0x184a46ac30102ce)) (q (w 0x22ac60f4613842e 0x760e2801c9157 0x31420e2c53b1761 0x35c6364bb1818a) (w 0x2aae2318aaa983f 0x67a4b8c18f12e1 0x5b4101419f82fe 0x314610885268407)))) (q (q (q (w 0x2d72636c00d1611 0xe342c64cb5836a 0x214c25a8a8c871b 0x2f761cb8bdc951b) (w 0x32de36483dd0e2d 0x1ce265cc34309ad 0x5843894cbb8956 0x138457784fc997b)) (q (w 0x33060638140997f 0x68a661c1f30a29 0x6d46034cc58bbe 0x1b6c1ef87d0998f) (w 0x332e035858e9993 0x2022666c4ed1019 0x10942284ccf89da 0x334e06782b499a3))) (q (q (w 0x1da5e2c5591789 0x131c0cc48899112 0x335e134819899ab 0x1e0a308c5d50c21) (w 0x13b42b646a98d52 0x2e460358b9099b3 0x166266dc1f1186d 0x122266ec0f501e6)) (q (w 0xc2c66b4cdf8206 0x8c2670c2f905ee 0x9bc1794ce380ba 0x29ee66b8a7a99cb) (w 0x2a5a673c0150571 0x335c15a4a7994f2 0x18b2674c013035e 0xddc4e94ceb9746)))))) (q (q (q (q (q (w 0x139a4e9c45108ae 0x33be25b8ced86ba 0x33c6007800d0571 0x14ba679c1b50461) (w 0x17446624cf58a36 0x33de0db82b2998b 0x335a654c3fb1951 0x33e615a82b90362)) (q (w 0x1cd267dc0d70571 0xd0c5974cfd8686 0x119c05d8976965f 0x9841514cff8596) (w 0x31346278cd484c3 0x77c00a8cf89a03 0x340e0d884e109d2 0x662682c30905e9))) (q (q (w 0x1f540cc4d078ffe 0x1f5c0d087809a13 0x343641882229a17 0x1352418c83109a9) (w 0x129c3fb48339066 0x13c3ee4d0f8ae6 0x15d42b987a29a23 0x30c05b86fa9a27)) (q (w 0x9560d082549a2b 0x1bcc39780b90f31 0x1bc405c87829a2f 0x55c36d4d159a2a) (w 0x1fbc0cc415382a6 0x1fee3fd81989a33 0x236611088d9077d 0x102c50389d3090d)))) (q (q (q (w 0xde41c088149a37 0xdd41be881486f3 0xde41d68b449a3b 0xeb620584871392) (w 0x219e1fb805710cd 0xd0c68fc0570785 0x348e06182a49a43 0x88c10f80311791)) (q (w 0x319e63384569a4b 0x2d1406b885515c2 0x2f1c3f782f11796 0xaf44218abc9a4f) (w 0x33c43e886db1156 0x6d4118806b00ba 0xb1c6124d298e72 0x53c0238c6d0fbe))) (q (q (w 0x29fc06189009a57 0x8c40cd89d10fbe 0x40c38d814f1a56 0x3c469487851786) (w 0x30dc11982590e72 0x21f42a84d298aae 0xf5457c84b290fb 0x21241de8a8710c6)) (q (w 0x182c1a188d710f6 0x349c17487df0c1a 0x14543e8838903ca 0x1fcc356887d144e) (w 0x14d43f687c10aee 0x3c42ac855704b2 0x21f63fa85510af6 0x66c57cc0cb0571))))) (q (q (q (q (w 0x135c64e82bd0b9a 0x21244e588630ada 0x34ae26787f5106a 0x7e4696ca5b1a31) (w 0x173416682cf0316 0x2a1c41386ab0ada 0x327433b86790966 0x1ebc3aa87ed0f82)) (q (w 0xf542b184cf106a 0x15646958643077a 0xe243e887df0686 0x1fdc2bb86ad0fea) (w 0x205c2974d2f8aea 0x1a2c17e82ff1746 0x121c33d863f10fa 0x21cc1fd84ad0966))) (q (q (w 0xef41ea8d2f0d22 0xe2469586430d2a 0x20d43d787550fda 0x15f42ac84cf0fea) (w 0x1ab43e887df0686 0x1a2e2ba87f70aee 0x8c43c281a10075 0x13540cd8c6d01ae)) (q (w 0x1aac19d882708ae 0x1fd441a856b10e6 0x1a2c2058559099e 0x15f44228511095a) (w 0x1fdc2bb87f30af6 0x349c28a46918aea 0x121c53484590d22 0x21141ca868b0816)))) (q (q (q (w 0x15d43fb857b0afa 0x298a345c5770fe6 0x9c416880d7160e 0x162c42a828d0dfa) (w 0x1fbc240850d072a 0x120625687f50f5e 0x126c4e980d3020d 0x29a42408485092e)) (q (w 0x2f642b844818fde 0x2c406b87850b9a 0xb6c3f784811a36 0x1fd441a85770fe6) (w 0x155412c8bad099e 0x1a2c2ba87f70816 0x120422c8a688903 0x12062ba87f70816))) (q (q (w 0x66c0da82a70f09 0x1db42cc8231017e 0x2ec439c8d2100a6 0xef41e18cc9008e) (w 0x2ecc30386470c5a 0xd0c54386850d06 0xe241cb85110fa2 0x1fcc3aa87ed0f82)) (q (w 0x133c3fa88350aee 0x155412c8551095a 0x327434585750fee 0x12043ef846508ba) (w 0x52415e897e8d23 0x31407480eb05d2 0x41c48381e50602 0x3c401385170e36)))))))) (q (q (q (q (q (q (q (w 0x26942c084950936 0x1fbc34884850916 0x1ebc2bb87f305b6 0x15d43fb855504b2) (w 0x120464e84590d16 0xaf460385cc8d23 0x212426a85710336 0xba4306860b10f6)) (q (w 0x1c6c08381e50602 0x160424d80f10a2e 0x1ebc16d84850916 0x154425687f5106a) (w 0x15d43fb855504b2 0x15dc3f986910d16 0x104c23c460b899e 0x1aac1de843d07b2))) (q (q (w 0x209c5d986470cba 0xd0c54388730d06 0x182c1c483970fa2 0x1f042a884ad0d22) (w 0x1fcc2ba87f70fda 0x133c3fa88350aee 0x182e24087df0d16 0xb4415c80cb0df9)) (q (w 0x66c15e85cd0c1b 0x21ec35584d70ae2 0x1ebc21e865b11f2 0x1f7c26787f5106a) (w 0x1a4630583fb0902 0xa341068d2d04e1 0x2b8c28d858b0a2a 0x154c33c867707aa)))) (q (q (q (w 0x1fb43e084ad0966 0x1ab63fa87f30fee 0x2ec439c80531589 0xef41e184431992) (w 0x2ecc323865d0c5a 0x11743568a870d06 0xd7c1a18691193a 0x11f41cb83390fa2)) (q (w 0x1f043f78389072a 0x1fcc16d87550fda 0x133c3fa88350aee 0xfec24087df0d16) (w 0x15d43fb860b0812 0x157c17e82e88d5b 0xaf42b681c510e7 0xf0c0a4803701da))) (q (q (w 0x2fc2cc8053026e 0x2ec400f87390eea 0x18b431b86a51992 0x1f041dd8bb30cee) (w 0x15dc2ba87550fda 0x117422c87f50f5e 0x1a142d185cf08ca 0x209c35586830c8e)) (q (w 0xfb436d487d8162 0x29b41e885330496 0x21f4221497f8fde 0x1a4c4bf87d10686) (w 0x1ebc34188270cba 0x1f7c26787f5106a 0x1fdc305840907f6 0x120464e86ad0aea))))) (q (q (q (q (w 0x168c4398d2a90fb 0x3c4296869d0d2a 0x19dc351848907aa 0x96428d858103ca) (w 0x144c28c86790cde 0x134c25684b30aa6 0x1fcc3f687c10686 0x1fd441a87af0aee)) (q (w 0x1174356868b099e 0x1fdc43e84810fbe 0x1ac41046778aea 0x1a2e5138b8f0672) (w 0x34439cbd10075 0xcec0cd83cf00d6 0x12b42a78a8709aa 0x21f433b87d10d16))) (q (q (w 0x15dc3f982db0fde 0x102426787f5106a 0x15d43fb860b0d5a 0x209c43984d48cef) (w 0x153c035800f001a 0x1a2c1e78693095a 0xcec1a187d112fe 0x1fbc35686770d22)) (q (w 0x1ebc2bb87f305b6 0x1f7c26787f5106a 0x1fdc30584090902 0x1a5c64644818aea) (w 0x74468c460b847e 0xa34116823118ba 0x3222146c2f905ee 0x1ebc3c285cd0342)))) (q (q (q (w 0x306233bc7af047e 0x92c3e8831b0b3e 0xa3436d806b02c6 0xbac33b876d190e) (w 0x13b43d7825905da 0x346417d85cd0fea 0xc3c38d8309061a 0x2472146c4810f36)) (q (w 0xc6233bc3a50906 0x1db411f81a11052 0x155425684b70cee 0x1ebc267828d0aa6) (w 0x17343c287f509da 0x1e6c2c1857f05f6 0x2fb418c428d8902 0x7c43b6823f0342))) (q (q (w 0x15cc3f9851503ca 0x160c14687f70972 0x12043cd84cf05f6 0x17343c287f50f5e) (w 0x15b429b84d4851b 0x1a2e42489cb0cef 0x1a5410f898f0a5d 0x15cc3f9868b0bde)) (q (w 0x13b426787f70972 0x1a463fa87af047e 0x141425685150fe5 0x21ec29784d50a36) (w 0x9641508603128a 0x12043cd81e505e6 0x8fc14685cd09da 0x1e140d087f50f5e)))))) (q (q (q (q (q (w 0x20a62ac89e28d5b 0x272c2b688b309aa 0x17bc439c84911b6 0x68434886ad043e) (w 0x1fd427687af047e 0x1fda356c5cd0f0a 0x15b445984d51052 0x212446d89cb0d16)) (q (w 0x1e143fa84ed0f5e 0x53c53f468b8b9a 0x2f1c38d87390fbe 0x15cc3fb8103020a) (w 0xbcc07881f10fe6 0xf343e8482985ea 0x1f7c36d834300ba 0x14b440a824b07a2))) (q (q (w 0x13b43d785010a5e 0x33d243ec33b0fea 0x7c461b85150466 0x14dc43e87f692ff) (w 0x21ec3f984d709aa 0x15c42b6845912fe 0xa8430188e70d56 0x12043cd882904b2)) (q (w 0x1e143fa84ed0f5e 0x1ab43b6828d0b9a 0x1a2e34586950b92 0xbcc30382591165) (w 0x12dc26a81f10d0a 0x1e6c267868b095a 0x1fd427687af0902 0x1ab43b6828d0f0a)))) (q (q (q (w 0x22ac34b8c188d17 0x17403387d10db6 0x224c61b823300d6 0x1f7a34bc7af03e2) (w 0x34a40a78c250816 0x964023871b0e72 0xbdc1188ad116fa 0x12dc3c287af05e6)) (q (w 0x1fcc2b987f7099e 0x1db4345819b0d2e 0x13b42e6828d0d5a 0x21f6240879b0fea) (w 0x1ce41258adb063d 0x19c3e886db1156 0x25fe3d7806b00ba 0x2d1454384390fbd))) (q (q (w 0x96422c85010546 0x251441485710a5e 0x171447388271092 0x1ebc30a86190c36) (w 0x1fdc26784b70f0a 0x25fc11782330ae6 0x13b414686970fe6 0x1fd42e684810f36)) (q (w 0x1a2c0cd86ad0eda 0x93c4b188aa851b 0x8cc146831f0292 0x34643d7897f045e) (w 0x1fcc2b987f70c82 0x1a2c0cd8697096e 0x133c3fa84ed0b9a 0x1ab43b6887d03d6))))) (q (q (q (q (w 0x1fd2146c4810f36 0x3462345c1b50d2e 0x19045c081eb03ae 0x25fc3fb8231045e) (w 0x1a2c3f984b70ae6 0x1832345c1b50fea 0x1ebc0da868b057a 0x1a2e0aa8acc8c1b)) (q (w 0x1ce437e8c9d05a2 0xae460380d70196 0xa34306876d0f5e 0x12043cd87f509da) (w 0x32743454697899e 0x34406587390dfa 0xd4c4ab468b81ae 0x116464e8a6908aa))) (q (q (w 0x2d4439c46ad959a 0x1bf4356814902aa 0x1fcc25c8a270fde 0x1a2c4f287f70ae6) (w 0x18343b68697057a 0x1ebc3fa84cf09da 0x1ab6240879b051a 0x3464414c1ef18b1)) (q (w 0x15cc3f986ad14b6 0x279413487f70972 0x1a5c15e868b0576 0xa34306876d0f5e) (w 0x12043cd87f509da 0x2f14516468b899e 0x7bc10f84b70bde 0x1a5e1868ce503ca)))) (q (q (q (w 0x2c9c0f284ad1065 0x2e0434b8d19189a 0x1db411f869104de 0x12043cd84ed0c1a) (w 0x66c3fa87af099e 0x1836146868b035e 0x12e42b988290fe5 0xaf45c08ce90fee)) (q (w 0x133c3f7868b0c1a 0xa3614684810f36 0x224a240c1ef19c9 0x18362058c6d13a2) (w 0xc6a345c23f0639 0xae2348c2c502aa 0x97c153469799d2 0x1ab602b87d084bf))) (q (q (w 0x1fda419c057127d 0x17f4353487d8aea 0x26fc40d87b88bfb 0x25fe0eb825092c7) (w 0x22404281d904a1 0x278e1378554931f 0x26a616289a91581 0x1f3a4efc19313bd)) (q (w 0x32744c04a639616 0x8ba4c0c6fb0fbe 0x32343d64ac18356 0xe5c3e74ac58fd2) (w 0xef2571c51315b7 0xb4458a4aa5954a 0x15c44258318960f 0x14dc1f086229617))))))) (q (q (q (q (q (q (w 0x21244a2856d0a66 0x11a418c86190c36 0x30d439b462388da 0x2b8a58ac14902ba) (w 0x14cc29783db0a36 0x1f9c256861b128a 0x2b8e3ef87e909da 0x2e0a5a8c1f115a1)) (q (w 0x1bea5c1c57505fe 0x1b6258ac16d162a 0x5bc5e2c7371762 0x3fc6554bd182ba) (w 0x188e3118b0a97b3 0x1bec5e88ae30639 0x1efc3ef862305a2 0x2c2e3f484ed0fc2))) (q (q (w 0x1bea427c84f0ad9 0x2f160ae816f178a 0x2b8c18f8bd182da 0x296c53d4ae38fbe) (w 0x1f8c28a81ef14f7 0x31642928a7a98b3 0x1bec5c187991913 0xb3c48482d1059a)) (q (w 0x1f845858ae3057a 0x1f9c25687530fc6 0xf8454c84a895c7 0x11a4236862d1617) (w 0x19e4585862a9707 0x11a423685370966 0x251446885710ada 0x186430d861d1092)))) (q (q (q (w 0xb3417e84ed0636 0x15d4259867b0b36 0x1f7c58a8cdb0f32 0x8fc12282490ed6) (w 0x1f843df8ae30466 0x1eb43f487e70ea6 0x17c4cf83cc95c7 0xc7c25185709617)) (q (w 0x157c5d186a699eb 0x15c42b68469050e 0x2f6438c4d278636 0x5240ae81670e6e) (w 0x2422695c31f1a53 0x34aa696c2bd1702 0x1f3a2cfc52f0b3e 0x14b452483d11616))) (q (q (w 0x187c4248d269a5f 0x34be697869d0d2a 0x92c3b586d9162a 0x34b42cf8233047e) (w 0x1eb42bb85010f32 0x1d4c3f084ed0fbe 0x1fa457184af0fd6 0x34c601881e895c7)) (q (w 0x34ce126824f0bf1 0x34c610f8d310445 0x2be2528c46d14a1 0x6e45484d358376) (w 0x32fc0c68d029523 0x10645e64d03836e 0x34e60d3821e9a6f 0x32fc0ed81df1a6d))))) (q (q (q (q (w 0x12b469dc8c5036e 0x17e269ecae30fca 0x96c593859b03f2 0x66c0d688b304b2) (w 0x1fac27584f309c2 0x1f843df85750c46 0x1fa43f284ad0ea6 0x2b8c258867b0f06)) (q (w 0x242418f861511ce 0x6b63ef8b151a7a 0x66c2348be90abd 0x13cc65f85710ada) (w 0xbfc17e859b037e 0x18644738849035a 0x1d4c3f0831f0c2a 0x2c543f487e5095a))) (q (q (w 0x34f448487830fbe 0x12c433786a30cf6 0x69445941ad95c6 0x96c18d861511ce) (w 0x6b41248ba305fa 0x1f84258867b0bc6 0x86c3f48ae30ea6 0x24243c187df162a)) (q (w 0x6b63cc85771a7a 0x79428c8b5b15b5 0x137c0cd833b043e 0x2b8c3f284ad09c2) (w 0x205a12dc7e90fbe 0x79c2cd4adb83fe 0xb3416382cf1a72 0x215c12d84eb0c46)))) (q (q (q (w 0x1f7c3a987e10f7e 0x6b43b5823f0f32 0x19ec2f187e70fd2 0x2f125adcae30962) (w 0x2d6c30a831d160e 0x6b43b5823f0fbe 0x33d42994b5b8fd2 0x215c42486150d26)) (q (w 0x66c16f821f0bde 0x6fc16784f3197e 0x2d6c17f82fd0b36 0x1d4c3f084b10cf6) (w 0x1f7c57187e5095a 0x6b43b5823f0f32 0x6b63cc85770fd2 0x22cc0cd8bf71125))) (q (q (w 0x185417988e704b2 0x242428a831f0b06 0x1f8c68181f10f06 0x34a457187e5095a) (w 0x13ac12d4b5b8fbe 0x1f7c3f087bf0c46 0x1f9c5ad876b10ae 0x32fa12dc7e9035a)) (q (w 0x34c42cd819b037e 0x25a427046238bd6 0x34c4311819b050e 0x2c3410f45eb8bd6) (w 0x17ac10381fd0b3e 0xc7c30c884904b6 0x1f9425687530fc2 0x19ec3ef8d2905b6)))))) (q (q (q (w 0x2d6c3b58ae30962 0x215c3f481ad0fce 0x7e40658cf884b7 0xb4416686fb0c46) (w 0x215c12d82bd1212 0x12b43a987e30fc2 0x12c433d82db0fca 0x1f9c5ad876b15c6)) (q (w 0x2d2c19c41f9835a 0x18ac3e7840f1452 0xf841f283db1212 0x7e430a88ad1a56) (w 0x12b43f187e10f7e 0x6b469487e90fca 0x12c433c87e70fbe 0x336c3b541f995c6))) (q (q (w 0x1f9c0fc8233047e 0x13820fcc1ad0fd2 0x12c6275825b8372 0x340c48485010b3e) (w 0x2b8c3f284ad0fc6 0x1fa40fc87df035a 0x66c63c859e8bd7 0x14243f5821f1a5a)) (w 0x12b442b85730a02 0x6b43ef8ae30fca 0x17ac3b587e903f2 0xa13)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652362),(14,1188999232510689289),(29,1425454),(86,116560246276245),(90,6774587275089417742384949163737106),(114,64987511270063823201181838),(139,212523165492200682788326650029407069528578917757329434),(140,12215115830),(144,121508115734677),(169,79167052046361),(197,14905419600110310195234),(207,2089335797133173826439968242941962),(209,1324087980348211239),(210,1324114368627277863),(211,1324114369164148775),(214,963872581483151425),(226,222109201236019),(231,129206576603278),(244,10994736881380184383498),(252,963828601018040385),(257,436899745752383513),(258,8412683683694915084441),(268,129206173802669),(297,11879694480),(298,31435871654542306642878486),(301,127558852821167),(303,11437247068317056942099),(304,11437499272096421175318),(306,11289920813158069854226),(307,11289920815357093109778),(320,532377691032703401500782886926),(321,1058459725644046478),(326,843872),(328,133605831139509),(334,1657386792192180272),(405,14794739153262386675778),(418,1468220762757857351),(419,1468229558850879559),(420,1468229559387750471),(444,133606300901577),(454,117571983916580067761995794),(455,1486246156249423882),(457,1589806406348177440),(466,1058448728716075162),(468,134706416484531),(470,1094502817858248858),(473,121510062260368),(500,2028478670243140771177216585777168),(502,1026937277300465809),(505,959381633421082768),(506,14027440272),(507,12987016787981905813536),(513,1522279351851835410),(524,11812593815),(534,977391082450165909),(535,134705946730703),(536,529900599740840194489595379726),(550,1094493471136932041),(565,1058472916629209118),(571,14564376728),(572,7626468292737746201264895734382658),(576,8966176069101918019757),(591,125359158263965),(592,16926990841650492131713038),(600,127008761045097),(601,194621209395299),(603,15705358563),(604,16242229475),(605,16242262243),(607,16443400371),(625,1044962122311262374),(634,13282160193960348811304),(636,15638249672),(637,15638249640),(638,15638003880),(644,15237974429635944390704),(655,14564376781),(656,269902968788159846498022473772),(659,130307833036972),(660,118211593429015),(670,1445681871819456526),(671,93696068076206599713513494),(687,1675403390463148084),(691,134706416484532),(692,13577312593941759467568),(700,213862662881338),(708,8966113030801762697370),(710,1751936541212688394),(711,114363102060686),(712,1769950939722170378),(713,14315123789751604543522),(714,2312442300355490579888528234397714),(715,1823994135250616330),(716,1842008533760098314),(717,15089887040847405711394),(718,1508763056686546982),(719,35560641977649476175531317892213047344),(720,3514655),(721,3547451),(722,750248187656341085507639566350),(724,1026938926433222798),(725,3350793),(727,3481873),(728,3514641),(729,3547409),(731,3350805),(732,3449113),(733,3514649),(734,3547417),(736,3350811),(737,3416349),(738,3383583),(742,12214599737),(743,3547423),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,14499591248083033849922),(748,217710953578554),(749,1860035030454681622),(750,3186983),(753,3350823),(754,3186987),(758,10551974489564368805902),(760,3481903),(762,34155991687194967395319822),(763,3186995),(764,963869287847886934),(766,3055923),(767,2892087),(768,1400645325454360590),(771,3547447),(772,3383611),(773,34156139364739694954143776),(774,1094503916497232047),(775,1693417237471748121),(776,11695686131284848214050),(777,130307833077937),(783,3547457),(784,13097638680886774136866),(786,219909976834106),(787,14647165200672710262850),(788,224308023345210),(789,14942313105852063088706),(790,15052993570294320398402),(791,3187015),(793,3318087),(795,55497419007051623021921723318199173186),(797,15533833911803967111252),(799,3252579),(800,133605830910133),(802,24181431311140196295327758),(803,3514703),(806,103916332564659),(807,3187027),(809,3318099),(811,133606032556210),(812,3449175),(814,3514711),(817,4316799350066922192914),(819,12618099930801560543254),(822,3023201),(823,3285347),(825,3579064710499651502097),(826,1589832797848731696),(827,113652235430503057126260774),(830,34156139364757839647727686),(831,2941263),(832,34156139261147557071765518),(837,11806425149670160719904),(839,29319845686869884500394006),(840,11806208974138932191257),(843,8412557571909225906326),(844,837753099548024890),(847,3383667),(852,963870386016690230),(854,927794302950825999),(855,133605830877365),(859,100617260548239),(860,11806208973589243494429),(861,1053945129088696474),(862,1445717610041311280),(863,34156139261156903793066016),(864,1382641371768307722),(865,522465391034163225),(866,34155991763778151360233489),(870,34156139337730741036646417),(887,15638143153),(917,15638077608),(931,819754099772031030),(945,114363102470286),(948,111611974123661),(951,1661881594719895584),(952,8375664079363223412878),(953,118208171557006),(954,15089733922307694649371),(955,117269494144196338226946082),(1021,1035926881885814886),(1034,133605160050886),(1035,1639370194860736556),(1036,95665095319569),(1037,95667176218673),(1038,12322934001327489499206),(1039,125359158403281),(1040,113813011112078),(1041,1612398074985767010),(1042,11142049619144025038865),(1043,3383655),(1044,129207784399021),(1045,2629919),(1046,1445673074652561430),(1047,26599578080260235488075790),(1048,1364647868610920486),(1049,23878056036510077672480790),(1050,126451421356128),(1051,8486186883179208253529),(1052,2629935),(1053,10201464921),(1054,34156139369260888915304480),(1055,1950094376537817120),(1056,2941215),(1057,1292568830941724704),(1058,9039999100585275785418),(1059,102266998014131),(1060,3449209),(1061,3088705),(1062,176479401738296),(1063,4280153591239116521520),(1064,119311240405144),(1065,1094503917638443206),(1066,1026940026482163865),(1067,3383599),(1068,3088671),(1069,4280081524847911829536),(1070,34155954870285606431490073),(1071,4280081522648351703072),(1072,12986944725439260139551),(1073,1693417239149863000),(1074,2892063),(1075,279803768724178316658479456278),(1076,99517681959056),(1077,231454982996024),(1078,1896079222381535320),(1079,1693410640401981465),(1080,3837386686476415598630),(1081,1042418959159218454018518343718),(1082,16309330098),(1083,2028448957264014187371642338213922),(1084,4280040977605710970912),(1085,3481959),(1086,16241131579),(1087,3088695),(1088,1026938926232289433),(1089,129207381934287),(1090,1040456873416392902),(1091,133605428486346),(1092,111526358554691710335696904),(1093,3023183),(1094,1026940026280878283),(1095,8412692695292820635790),(1096,269902968788123804504984715298),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,3023151),(1100,103366643761179),(1101,11806425149669892284448),(1102,2482463),(1103,118761685901462),(1104,702623118883528763),(1105,1540347084392824919),(1106,101167352135703),(1107,12987016787981636935697),(1108,1040440377856114857),(1109,10604380193),(1110,124523528821360612035919904),(1111,127558852591791),(1112,968374535870169230),(1113,1396151622304153638),(1114,10201276503),(1115,118211527385238),(1116,4169450606598625361968),(1117,1364608281359892494),(1118,2629947),(1119,914316493377355804),(1120,8523422700980246069390),(1121,1292586425275514912),(1122,1044962122311065775),(1123,1445673074652528654),(1124,19647258394216945615552526),(1125,103914385440826),(1126,932341340871843994),(1127,55314591967526261657600136),(1128,3514721),(1129,2892097),(1130,29319845686888028321480733),(1131,3481935),(1132,24181431311148993462222862),(1133,3449143),(1134,1292586425543950368),(1135,10884029409635961733186),(1136,1040449725382910154),(1137,13893214362),(1138,1445681871819423758),(1139,3383607),(1140,4280113030251879383062),(1141,4280040977605979471904),(1142,2629943),(1143,19647073926779507122053142),(1144,2810167),(1145,1292563883072208918),(1146,2810143),(1147,26599578080260235488083990),(1148,3383639),(1149,3088727),(1150,2547999),(1151,1896046233139953686),(1152,1292563332980850710),(1153,3547439),(1154,26599578134329822517215302),(1155,116560246309013),(1156,117659958689849),(1157,1040432131183337622),(1158,15302631624),(1159,117659958714422),(1160,2892119),(1161,932341891634380959),(1162,14315123807345938333762),(1163,29319845722916825407553568),(1164,102815008735374),(1165,1058448728581857446),(1166,1062978718233223343),(1167,932341340804694166),(1168,1094504467595583658),(1169,19647258394225192422604814),(1170,3383631),(1171,29319698112943136232964110),(1172,29319698112943135964528654),(1173,2941271),(1174,2744607),(1175,103366643826845),(1176,1044962120432017583),(1177,1040432130981970062),(1178,8486340029205837258813),(1179,8929061886975671803965),(1180,1612350795918393382),(1181,19647110820264355939139598),(1182,16309330130),(1183,14508844000472858901004302),(1184,8486340030308973068315),(1185,8670992143371077992590),(1186,3481969),(1187,819708463931842614),(1188,14295900304),(1189,127007553347726),(1190,11806208971939372072977),(1191,716158662750707862),(1192,12416630957),(1193,128656954998938),(1194,7933032294136094572686),(1195,1026938926702100680),(1196,103366643761203),(1197,118211393175694),(1198,65289669010057027776749704),(1199,113808983597127),(1200,102816753819802),(1201,95667175694383),(1202,247613398103517356855681761290),(1203,247607957051759260403119570954),(1204,206723823337528),(1205,1693416687716180024),(1206,6862832853051513225232),(1207,1693417238075727897),(1208,6789163015433742418073),(1209,1855518784631472160),(1210,19647258394225192691040270),(1211,3837319114888812216342),(1212,1053944579131490446),(1213,96720965453179301778620448),(1214,124526259304315772796862496),(1215,101716705263788),(1216,64683139546934621331914784),(1217,120960373448863),(1218,7637726759670443630735),(1219,113254932619319),(1220,13208332681418425950255),(1221,113810192195734),(1222,134706416500947),(1223,62870562861605474578579596),(1224,129206509420686),(1225,1445691218205229094),(1226,19647110851799450076364832),(1227,1441187618577842208),(1228,927784408285929501),(1229,1693415589211209784),(1230,1508768004556062768),(1231,109413219557518),(1232,8671010157771131052174),(1233,86865244250142),(1234,125358420082888),(1235,134706416525492),(1236,279794095952431733781381193750),(1237,19647258430258388293386262),(1238,103915594293390),(1239,96218677321870),(1240,7711671378445182664856),(1241,932356186829086879),(1242,102816283967647),(1243,206724628414520),(1244,129206710821018),(1245,206723823108152),(1246,95667175825457),(1247,79169199677487),(1248,127008760471623),(1249,113810661957786),(1250,972895730905194646),(1251,950371132476932238),(1252,133605092835482),(1253,3449191),(1254,1040449725315760270),(1255,118211594215574),(1256,14430126247),(1257,8412710711340798935190),(1258,936862535503962271),(1259,114363102478503),(1260,87420771614784),(1261,91269531901977),(1262,118211594543254),(1263,12416557208),(1264,1693417237404647449),(1265,1099011913835569335),(1266,1094477526070509718),(1267,1094477526070542490),(1268,12987016787981636993041),(1269,113813211979918),(1270,133605160050838),(1271,15772262554),(1272,133605831123098),(1273,129206576603334),(1274,12986944727638752886809),(1275,118211594494102),(1276,19647110851799450076315670),(1277,6715263390866586460175),(1278,6715398548333900587023),(1279,13960339661),(1280,118211660873787),(1281,26599578134303431016529942),(1282,121508585685146),(1283,14094540954),(1284,10551929440923711389721),(1285,1094498968359362743),(1286,127007620407462),(1287,1099011915513651410),(1288,1053963273178300620),(1289,16926990841650492131688462),(1290,1544778107864006670),(1291,103366643826847),(1292,12618036865563303231567),(1293,34155733486843123370377230),(1294,1544788004408262688),(1295,29319698144468883111936022),(1296,29319698112917294823981070),(1297,23879015370781403396653070),(1298,1040449725517127830),(1299,15772434637),(1300,129207784562893),(1301,716156463458951310),(1302,1099011914909311159),(1303,1585320400987488288),(1304,127008761307319),(1305,87971601817742),(1306,122105197422654854925770786),(1307,29319698112943136233275424),(1308,1544765462205054998),(1309,26599578080273431238426646),(1310,102816485294234),(1311,1292563883072307222),(1312,16926990841650492131721238),(1313,123616354697175890374524962),(1314,26599578134303431016497166),(1315,29319698112917294823981078),(1316,13577312604388730871887),(1317,26599578080272879938953242),(1318,133605495554226),(1319,133605831123154),(1320,1585320400450560032),(1321,127008090284182),(1322,1860102650487038022),(1323,133053592027315),(1324,824251651682672790),(1325,12282306713),(1326,26599578134316075467399194),(1327,515044718053547157649987059848),(1328,1053963272909848730),(1329,55501881419451628801568643782382534728),(1330,29319661219450040407744537),(1331,73148646153821141134328012),(1332,14497276114),(1333,127558852665510),(1334,13960339658),(1335,127558852665527),(1336,34156139369260888311283782),(1337,15503999081),(1338,972886933268275348),(1339,13577312604388260962352),(1340,1094477526137757874),(1341,8412557571909225906329),(1342,1067482319605629128),(1343,10551929453568162258970),(1344,1950141653927059482),(1345,1094500067938238664),(1346,289712427268365160154757873716),(1347,1612350795918622790),(1348,824256049930616982),(1349,29319845722928921511723030),(1350,133606435258599),(1351,15571149026),(1352,127008761307311),(1353,114363102445735),(1354,133604756594787),(1355,1094477526137757862),(1356,61146779980865764650456421484267634754),(1357,4280113052794082689056),(1358,1040456873416532166),(1359,87971601760401),(1360,118208238706833),(1361,1089973926376063130),(1362,29319845686895725909688352),(1363,29319845686895725909377038),(1364,24181431293125797785845777),(1365,3579060207452397232153),(1366,11437373169657520209951),(1367,63169953139549035506647062),(1368,3837319119836950233120),(1369,1657439569421598768),(1370,100949475365906288218857546),(1371,1040450275608510671),(1372,127007553347729),(1373,4280040977605979275289),(1374,10551893412126692425745),(1375,1504311682318065678),(1376,96768768680078),(1377,846779546229530781),(1378,13577767467951028092975),(1379,8296213655892576140887563882962958),(1380,1914091971287842864),(1381,15638003897),(1382,34155954829744963448070176),(1383,534854176828936409132123234440),(1384,12550750365),(1385,127000640020519),(1386,34155069322960886986653713),(1387,1288108110657085466),(1388,13577312603837364265008),(1389,1639370194860736555),(1390,26599578134303431016529945),(1391,127008023134358),(1392,133605831155925),(1393,117654657196118),(1394,96768768655505),(1395,118761685827607),(1396,12618009843415447429145),(1397,2271889873848535090615370251567138),(1398,120959836577951),(1399,127008761258150),(1400,1044962120431952041),(1401,15532676481198953259030),(1402,1967611635298214628990811881299983),(1403,116012437069979),(1404,101167352037529),(1405,86446313615642172389064735),(1406,14765604891),(1407,14764564507),(1408,14764630091),(1409,10552235715936553009183),(1410,34155991687204313848217632),(1411,1441205211435073561),(1412,118211594076303),(1413,936862533759131793),(1415,113652309221987349571502152),(1416,12416606375),(1417,2744641),(1418,7895994646814563770401),(1419,1058449279075868826),(1420,118761685852310),(1421,827042477460455760500823244872),(1422,1441249191900151840),(1423,1067478470241165512),(1424,1094504467595583690),(1425,932341891634348177),(1426,133605831139541),(1427,133605830860978),(1428,1504253408134668358),(1429,1012735900393213761054998544402),(1430,103375628089503363965288518),(1431,465561775529117575319551556915063255744546),(1432,130307833053387),(1433,1094503917571219669),(1434,30226576963107594317611036),(1435,8670996656319238914201),(1436,289712427268365146958739079202),(1437,127008023134361),(1438,100957481266335730660638790),(1439,62871706699349633019265160),(1440,127008023134391),(1441,12654903332112488210463),(1442,16309223639),(1443,29319845722916825407619104),(1444,127008090284191),(1445,127008761258167),(1446,1040455771018805398),(1447,109413152407694),(1448,129205167055005),(1449,127005875388566),(1450,127008761110687),(1451,11806699912678475235360),(1452,1044962122311000233),(1454,1089973376687325334),(1455,1089998115900416150),(1456,1089998115900416159),(1457,118761685827751),(1458,827009236169709322316370542671),(1459,127008090284215),(1460,86446313061697219199238175),(1461,1089992070465749194),(1462,8929070911221921120426),(1463,65288783422205408773849233),(1464,1445708812606111776),(1465,936862535235526815),(1466,10551785325185745502233),(1467,1026935627563204762),(1468,13556752411),(1469,1094478076094898330),(1470,103366643761311),(1471,53199119357155448965939336),(1472,133603213639863),(1473,555401974442465665476982119105130593271840),(1474,932332544577454225),(1475,1044962122311327951),(1476,129207180632271),(1477,1089992070465708237),(1478,8670996651920655474888),(1479,1058470170803519662),(1480,127007486197935),(1481,30226318708691662164000839),(1482,1585388571379564576),(1483,4169428079803187527718),(1484,1026931779137937562),(1485,846849518089030855946956030024),(1486,1062970472500002995),(1487,1040428282691272873),(1488,118211527385231),(1489,123616834470152191827386402),(1490,15772287183),(1491,8523422699330979070151),(1492,1288114707726852110),(1493,10551929453568162258958),(1494,134156727894231),(1495,127006881923177),(1496,10671562897),(1497,13245271208861257801798),(1498,5829873742162616893457),(1499,968388282987135121),(1500,118211460325521),(1501,125358420066458),(1502,134706416238771),(1503,69823804902827260046139414),(1504,1026940026146586778),(1505,1094498968359354550),(1507,133605831139506),(1508,2028404386888390116774549011972106),(1509,1094498968694898870),(1510,1040432681274695830),(1511,977382834770772112),(1512,963823652343128097),(1513,11806208973588706598929),(1514,118211795869846),(1515,52780920610863),(1516,102815075917981),(1517,1040455773166624934),(1518,1058471270650429582),(1519,8523422700980582056135),(1520,129207784562858),(1521,129206173646957),(1522,11031603344631304355874),(1523,1950085030084952102),(1525,125908511481958),(1526,1445681871819456550),(1527,1044962121573064870),(1528,128107534688406),(1529,1445686270402904102),(1530,968385533603700886),(1531,15503999119),(1532,34154552751084675411476494),(1533,57124143269719434202447886),(1534,118210788769881),(1535,13557293213),(1536,127008760971415),(1537,129206173147179),(1538,1693488157649854552),(1539,101167352037535),(1540,133055739773139),(1541,1035927976296177703),(1542,1094500067468443802),(1543,127007553347743),(1544,9039300948623043788832),(1545,4178636939804741314811721683304474),(1546,927828394320977935),(1547,12322888959833724805134),(1548,13577312602188029493265),(1549,34155733468823776722681870),(1550,12617969311018801094687),(1551,118209782366383),(1552,7600896314770914394139),(1553,160949132097932079029763121166),(1554,26296202859679909463449614),(1555,12322934001327489499150),(1556,100953792367898544210264078),(1557,927803650880184367),(1558,279805884750272098667825020966),(1559,927828388952268815),(1560,1089970077414260850),(1561,837768498281513018),(1562,96218006151321),(1563,11812593834),(1564,102816149790893),(1565,810742502202261534),(1566,8412557569709665771688),(1567,6899893027719043416128),(1568,98967590600768),(1569,100617260753049),(1570,8523328098446211137672),(1571,1094503917571063974),(1572,1035945567341568064),(1573,1094503917638443174),(1574,102816753819818),(1575,101716571013289),(1576,130307833036971),(1577,1860043827621675046),(1578,8929066404873380405418),(1579,837765749569536142),(1580,4787230566592463205745147621089366),(1581,129207784300717),(1582,842269349196808334),(1583,113256207884305),(1584,702645111263797276),(1585,1914087023149891622),(1586,4169428084750050074641),(1587,8006855318472156709014),(1588,118209245339802),(1589,118210050777247),(1590,14430126223),(1591,12986944725439192760337),(1592,8929070911221921120410),(1593,8929070911222122463386),(1594,7600878270131204579382),(1595,53199082463666751791022216),(1597,1058470170803527855),(1598,15504023778),(1599,4169450602747650056209),(1600,127005405601934),(1601,127008761053359),(1602,96768768680081),(1603,96218677321873),(1604,4766930825828261539997351782064214),(1605,1657386792527913008),(1606,13577312604388663500847),(1607,133051510644766),(1608,133056611729438),(1609,1950155949793017888),(1610,120960373448861),(1611,15638143161),(1612,1094503917571219657),(1613,1508732266602610702),(1614,14362542169),(1615,15638044840),(1616,711652310518538270),(1617,7896134288640320413774),(1618,8929061902373466046630),(1619,128104850071694),(1620,10335526995),(1621,10738720922),(1622,927841585306673206),(1623,65288783476248604570755208),(1624,7600878243190485016591),(1625,12987016787981637378080),(1626,1089973376687399062),(1627,7600761199081552486428),(1628,13208337187767973437478),(1629,12987219445016529469470),(1630,702614872478982169),(1631,127008760987814),(1632,824246703410593945),(1633,8707921672960638042284),(1634,247604330274309425914276274210),(1635,101167352111263),(1636,927820695659610193),(1637,114363102257303),(1638,1089997561312190569),(1639,1053968764226060393),(1640,1103500670391722134),(1641,968375087236792473),(1642,124806650757288),(1643,8412557571359201657000),(1644,1693417239149862968),(1645,129205167063215),(1646,15089733908563597959195),(1647,120959836577949),(1648,68915671624569631903293594),(1649,96218677297297),(1650,1094478076094898346),(1651,109413756493990),(1652,8412557571909225906343),(1653,18777373889419200718953653516160606242),(1654,127558852731046),(1655,1053969871388991654),(1656,12349530255),(1657,100617059385486),(1658,931027627445534798088143044656),(1659,1040432681274720431),(1660,69823878640316744065187990),(1661,118209849516198),(1662,7600770183740147687454),(1663,468422193693638681),(1664,8375664084311025746090),(1665,8523422707026218115247),(1666,102816485359770),(1667,1053941280395296874),(1668,927840490828922958),(1669,8486430115490425069607),(1670,1616818657659502606),(1671,12987597757831394820128),(1672,8929151935873978343439),(1673,15704998003),(1674,963870386016215063),(1675,7896044219949998620695),(1676,98967590600800),(1677,1094500068206264470),(1678,133605092892873),(1679,12322780866295170981919),(1680,100949106358957323512569887),(1681,11437373169657520111647),(1682,411077715929231053555777641852316439298066),(1683,4192975677697207061583966878203139248256991264),(1684,7896048690010092216353),(1685,792346309573511938610876055600),(1686,1094492369745264697),(1687,10747477178806559888176670440366365192700876112758405819809824),(1688,747805852612901954708832616486),(1689,7896017208799139078230),(1690,127005942538393),(1691,1040432681274704047),(1692,747804643539490373091471999016),(1693,127008761110703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ae69685730fd5 0x6b428486151a56 0x12c2284c1f90fbe 0x34bc57187e5095a) (w 0x1d4c3f085730a02 0x8cc0fc87df1a52 0x340c484824b0db2 0x1fa4284823f0ed6)) (q (w 0x12b457187e5035a 0xbf452141ad8fc6 0x8fc18e889b05fe 0x13846538cbe83f3) (w 0xb24160859a8963 0x140667384e88583 0x1402284c0570e6d 0x14062708cbf03be))) (q (q (w 0x2cd20d6c1ad0f59 0x12ac18083a708d2 0x234419f831d07ee 0x1a7434d881d0c3e) (w 0xf6c4568533124a 0xe243cc83970f9e 0x146c28a851303e2 0x2c5427687e10f7e)) (q (w 0x32c37d46238fbe 0xaf4168819b0572 0x187c413831f09aa 0x188c297869d0d26) (w 0x1f7c58a84ed035a 0x213233ccd3b0fca 0x34b45168d2b0ab2 0x15dc2b987990fd6)))) (q (q (q (w 0x13b43ef86790fce 0x19e63d68d3b0fca 0xf6c40e89c10a65 0x188c3f283970f9e) (w 0x249428d85130712 0xc7c30d89450c2a 0x188e3f387df162a 0x1b644e0c065039d)) (q (w 0xf441ed83e70f9e 0x1f9c31185311487 0x2c5418f861b128a 0x34cc58546238fbe) (w 0xf6c1f387cf0db2 0x96c3f24ae387a2 0x2b8c29984eb09da 0x15cc3cc87eb0c82))) (q (q (w 0x186c4a286230aee 0x24243ef8b15063e 0x1bea12dc7ad0cf2 0x188e15e82d118b2) (w 0x140429984d10fc9 0x1f3c0cd83db103a 0x7941c48397043e 0x249442b85150a26)) (q (w 0x14040d885f88cf3 0x2b142a987e504d6 0x19e428d85250af6 0x2b8e3ef85750fd6) (w 0x19e63b586790fbd 0x66c1118047039d 0xf441ed85010f9e 0x146c56285310fca))))) (q (q (q (q (w 0xc7430d89450cf2 0x215c3ef876b17a2 0x68465f87e49617 0x7cc10f818d0336) (w 0x2c363b5851503ca 0x14bc5adca730fc9 0x2c345e2c51b158a 0x1b625f4c7830ed6)) (q (w 0xf441f38a2914be 0x15c429987cf193a 0x78419d84eb103a 0x32fc27484e103b6) (w 0x66c0d080470fca 0x7bc1c4821f0442 0x1f7c28a851303ca 0x2f1452fc92510ae))) (q (q (w 0x186c424894517d2 0x1e0c48483190c32 0x1dac42b87ad1616 0x4d439b4b0b84b6) (w 0x1bec05880c7178b 0x226c15e82d10572 0x87c34e819b0c3e 0x171417082df15c6)) (q (w 0x2b8e3ef8bd110ae 0x1a7430f86231a55 0x1402311c7df0cf2 0x2b143f285018376) (w 0xb4453d86fa8cf3 0x1a7430f8d2b057a 0x188c28d85250cf2 0x1dac3f18ae30f32)))) (q (q (q (w 0x2bbc19c46238fbe 0x68420487e50cf3 0x1fac45985510336 0x15d416e85230af6) (w 0x1dac3f18799161a 0x167c3058b5a94f7 0x21244a28a5f0a36 0x34a469586190c36)) (q (w 0x188c3c1890914f6 0x1eb442b88e71616 0x182e3ef825b0ed6 0x3224311c397171d) (w 0xaf416887cf0df6 0x2f44456831f07b6 0x297e30a87df0fc6 0x297c4848bd11135))) (q (q (w 0x1dac3d6860b0c2a 0x182e3f387df04b6 0x4d40cd80b113c9 0x3c40f28737043e) (w 0x15fc17a82f3142e 0x1e643f58a2d04de 0x215c2e285770ae6 0x164c2ee8d3894bf)) (q (w 0x1dac5e88a5e94f7 0x27ac5414a5f8fbe 0xf9c3e785510db2 0x15b4299881d0ab2) (w 0x2bbc27484eb0676 0x8840cd804709c2 0x1f8c2818505043e 0x167a4f5c5730fd6)))))) (q (q (q (q (q (w 0x21243b589eb14e6 0x34ac30d89450c32 0x167e3ef85770f32 0x1f9427681a109a9) (w 0x1e0c484859f13d7 0x215c492882714be 0x96c3b587ad035a 0x17ac3cc459f8c16)) (q (w 0x1f7c5e8889b0aee 0x15dc3cc45eb8c2a 0x182c2cf85ea94bf 0x96e3d6825b0ed6) (w 0x224a2cfc0b10269 0x27cc3e745eb80d6 0x3312305c3d107b6 0xc7416682cf05fe))) (q (q (w 0x14cc34e861f063e 0x2a1c26a833b0c16 0x1fac25a87e509da 0x6b43a987e10aea) (w 0xbca541c76b162a 0x160c29281db19ae 0xe2419d891d1262 0x1f3c1ed8c270782)) (q (w 0x24cc2f5822b008e 0x7c43ef87e3036e 0x66c6808a968bd7 0x13b467284d5061a) (w 0x7c42f587e50972 0xa6c3ef8a830f32 0x1f9c4138925035a 0x19436c45eb8ed6)))) (q (q (q (w 0x1f8e1e883e7079a 0x12d429984ed0fc9 0x2a0e2ba87eb1486 0x18bc1c4839714c5) (w 0x13c428d8915123a 0x14c42548491091e 0x2d4452187190a66 0x1f843df84b9099e)) (q (w 0x298e3ef8a830f32 0xf84541c3db1725 0x15c4299841708da 0x1f942768a870ada) (w 0x25144688a63096a 0x186430d861d1092 0x1f7c4848b15063e 0x6b43f0876b0bd6))) (q (q (w 0x209c492825b0f5a 0x17c0e745eb8fce 0xf9c3e786d914c7 0x27aa562c3d107b6) (w 0x2b6c69c49eb896a 0x18b431585e30d1a 0x13cc2788469074e 0x14cc29884ab0952)) (q (w 0x186c30e894511a2 0xc7c15e8d3495b7 0x133c562898115b6 0x1f9c3f087bf0972) (w 0x2b6e3ef829b17a2 0xae41a280c70a11 0xaf431a846d0442 0xc7c0fc84ab05be))))) (q (q (q (q (w 0x1a6c30f88d1063a 0x182c4c085330d3a 0x1f7c5e887530fc2 0x32c64e41f98676) (w 0x279454b82bd159a 0x13540cd81f90f32 0x12d43f284ed150e 0x215c0d68bd115b6)) (q (w 0x7e63ef87e7104e 0x18dc284c35b0f9d 0x87c0cd834909ce 0x1a34317881703fe) (w 0x11a41d3862b122a 0x12ac25484eb09e2 0x1f843df85330a62 0x34a4267892510ae))) (q (q (w 0x18744a288d1158a 0x15d43cc8d2b0c36 0x1f7c3f387eb0972 0x7e43c1890913d6) (w 0x96c3d681ad0bd6 0x2e020fcc7e7104e 0x182e18f85eb857a 0xf441ed8ccb0f9d)) (q (w 0x6dc4f280cb1302 0x34a412d84b70976 0x34e2346c7df0f5a 0x13cc278846911be) (w 0x14cc255851d0a0a 0x18744a288d10a62 0x17ac69547838c36 0x133c3f087bf0f06)))) (q (q (q (w 0xa6c3ef8d29096e 0x13fc25d85770f32 0x88c02383cc8bd7 0x2f123c1c19b09ba) (w 0x2c435d80f1020a 0xf6c3e7878313ca 0x1a343b585eb07a2 0x12ec42b85c504de)) (q (w 0x34a412d84ff096e 0x1eb40fc85770f32 0x29ac25b45eb8fbe 0x2c6c3e781b90d1b) (w 0x13c423489150c5e 0x12ac28e850309d6 0x1f843df85310a66 0x1e0e27f84b7099e))) (q (q (w 0x1f8c26e84db0d19 0x12dc3c183db0f9e 0x142226dc7df09fe 0x66c31784e71636) (w 0x13c4234821f122a 0x1474281850509d6 0x1efc29885330956 0x13fc25b84cf0fc2)) (q (w 0x136e26d876b0fbe 0xf9c3e78ab90db1 0x234426d83d107b6 0xc7c30d861d128a) (w 0x1e6469485eb1212 0x215c3d687df0aee 0x7e427f84b7124a 0x182c48441f984b6))))))) (q (q (q (q (q (q (w 0x14263d6831f09b7 0x2f4418e82ff1121 0xf8467a82cd059e 0x1f9427685330a5e) (w 0x1f842ba87eb096a 0x185412d87ad0ea6 0x1f7c0fc86ab0d26 0x34d437d451d8fce)) (q (w 0xaf448482d10972 0x1e646948d2b0a12 0x96c3d687df0a3a 0x297c284c1f90c2a) (w 0x34a426d8d2a8a3b 0x18543d687df0a3a 0x142427f84bb03f2 0x1840a141f984b6))) (q (q (w 0x13b40d184d484b7 0x66c59187ce89b7 0x6b454384d5067e 0xe9c290433f89da) (w 0x8fc641876a8a13 0x14760fc82330f5a 0x2e0a290c4690a11 0x234426d85710bc6)) (q (w 0x18744138849128a 0x13b430a86190c36 0x209c2ee84da8bd7 0x349c17e86ab0b26) (w 0x8fc12285eb0636 0x12aa2f5c4ed0492 0x2344349860b9706 0x177426d8683104e)))) (q (q (q (w 0x17ac1668ba30b26 0x136e124823f048a 0x15c429685210951 0x21244a288d1067e) (w 0x186430d861d104e 0x13b43f087bf0c2a 0x2514468860a8a43 0xbf435886b31746)) (q (w 0xb1c290831b1a4e 0x13b42ba8a4309b6 0x1f843df851d0fca 0x91411981ad0ea6) (w 0x2c543f3824b0db2 0x7e411f876b0fbe 0x15d43f5451d8f5a 0x1482305c4b50bd7))) (q (q (w 0x1b6412282331486 0x8fc3b58b150496 0x182c3f287ad03f2 0x14863f387df0a3a) (w 0xcfc25583db0689 0x234431a8b83150e 0x1acc5d18827128a 0x349c17e86ab0d62)) (q (w 0x1f843df85210636 0x1b6411981ad0ea6 0x8fc3b58b150496 0x15d427687ad03f2) (w 0x1f7c28e860b0fca 0x290c26d433f8fce 0x1f942ba833f058e 0x1f843df851d0c16))))) (q (q (q (q (w 0x2c543f381ad0ea6 0x7e411f876b0fbe 0x336c3cc41ad8f5a 0x8fc3b58233035a) (w 0x6b63f387ad03f2 0x32142fc433f8aee 0x7ac2b987eb0c82 0x8cc19f8799186e)) (q (w 0x92c36c823f0ed6 0xcfe0d687ad03f2 0x12dc1a2c1b915c9 0x8fc3b58233067e) (w 0x1eb40fc824b0db2 0x309a0d6c1ad09fe 0x1ac4bc41f98712 0x1ac0da822e867f))) (q (q (w 0x147630382a089b7 0x16320d6c1ad0fd1 0xe5428b452181f6 0x1a3600b83ce8c17) (w 0xa9a37dc24b1831 0x15644b447538336 0x1e0e2bb87e68ed7 0x23fa3f0c3e119d5)) (q (w 0x1f8e09a85c905ba 0x1e6240bc5dd0b25 0x66c15048df8bd6 0x20841d983ca91ff) (w 0x24261ed885c8767 0x1632290c0f90a41 0x1a8c2af4969817a 0x260602885968d47)))) (q (q (q (w 0x19e625a85610cf1 0x8824f5cd150e6d 0x85c28b4a43913a 0x1e0c3cc4a5f8416) (w 0x29ae25a86ae8f07 0x157a33cc5230cf1 0x105e2b68571082e 0x882562c1a91949)) (q (w 0xc6a56dc23d009e 0xb1c3874ae3858e 0x1b0636082669617 0x348a586c23d132d) (w 0x40c6704b1591fa 0xc2df80fc9647 0x4e444e82248b7f 0x2d6e1fd89e2913b))) (q (q (w 0x8ba5c1c3d1010d 0x20ac09b4b9380d6 0x3f42e08654978b 0x110a07ec09b0806) (w 0xea2e0c321064a 0x8bc01d4bd183e2 0x11c0cd821d17d3 0x264360421d8466)) (q (w 0x1ac64046c18306 0x316661b803a9833 0xb0c63cc247063d 0x30c51f8a7e9903) (w 0xc1e3088306947f 0x3aa308c3431311 0x317401d4c898056 0x33160f88ce2994b)))))) (q (q (q (q (q (w 0x287a670c19b1125 0x338e19e845f07ae 0x129a675c06b0461 0xf6c3724cf588c2) (w 0x26aa681cc5f0dae 0x8b2693c2c50176 0x34ae0f58d29849a 0x1bc2658ccb10e59)) (q (w 0x1bd2696c2c705a2 0x1baa697c2c70596 0x34ce21a8d150176 0x2e469cc0570271) (w 0x93c0d4822e9a7b 0x29f45c685129a7f 0x2e36629866494fb 0xb3c16683050315))) (q (q (w 0x314e11f889b063a 0x2eba6a0c27d0d81 0x24f44034baf8676 0x350e246885a927b) (w 0x2eaa6a2c5a50449 0x1f726a3cc1d11ea 0xbca6a4c7d90ae6 0x15cc4094d4b83ea)) (q (w 0x353e16386ce9a9b 0x172a6a8c8d31619 0x15cc3c84ac99592 0x2cc62878b309aa7) (w 0x203a53bc23f14ed 0x15cc3dd4d558ae6 0x1eac02786d29aaf 0x1ffe2b987fe9ab3)))) (q (q (q (w 0x356e40685731011 0x19c42554d5d8686 0xfdc3368a489abf 0x358611f8c2e8cdb) (w 0x19d61ed867507ed 0x358e1fb88d31135 0xc1a5d4c5cf1751 0x359613f81fd0386)) (q (w 0x359e248848f0c59 0xc6a6b4c5c51159 0x12342544d6b8606 0x35be2b987e69adb) (w 0x305a26bcd0d09ad 0x218264dc1a11936 0x13042b54d0d87a2 0xaf415c44c5898a))) (q (q (w 0x88c18f819b1ae3 0x23b64768d229ae7 0xc7a6bac3050b25 0x226a6bbc15d11da) (w 0x6ec622484b9096 0x311600f80cb00be 0x1e325f3c23f17cd 0x29c0734d539aa6)) (q (w 0x29c18881249af3 0x2dbe16a8b6e9af7 0x10ca5cac8d11729 0x9ec360443388b2) (w 0x180630082a69afb 0x1b226bfc50b077d 0x12da6c0c16702de 0x23e45974d838376))))) (q (q (q (q (w 0x68465c4d85924a 0xb1c23085709973 0x36261a184d89b0f 0x1d1a6c5c2c70f01) (w 0x59c5a34747858e 0xc4c1888c32968f 0x20043e588769b1b 0xb5c07648778eba)) (q (w 0xff61fe89649b1f 0x1eda6c8c1510e25 0x15dc3c94d579aae 0x36562ba87929b27) (w 0x341a6cbc20b0331 0x20426cccc330aee 0x366e68987a70aee 0x1f626b7cd6f0fd5))) (q (q (w 0x203a6cec7970aee 0x1e926cfc80919b2 0x1cba6d0c7a119b2 0x1b226d1c7410aee) (w 0x8826d2c15102b6 0x199448189251afe 0x15dc3c64d7f8ce2 0x2ed43654da78ef6)) (q (w 0x15c3974bb59b4a 0x146c3404da58f2e 0x53438d468183ca 0x1c1c0b687b8829b) (w 0x5740ab86f49b53 0x5740b686ea9b57 0x55c0a886e89b5b 0x1bac0b0870a9b5f)))) (q (q (q (w 0x200c0cc41619b5e 0x230e1ed88c29b5f 0x1be26d8c3431015 0x15dc3db4db388de) (w 0x1b7c0cc4db58f26 0x36de27687b48dbf 0x20ea6dcc46f0de5 0x129c2548db307b6)) (q (w 0x56c0b586ea9b77 0x1b2c0ab86c69b7b 0x15dc3d24dbd9b7a 0x344f24dbf901e) (w 0x370e1e889f29b83 0x37163d085771011 0x115a4e7c9cf0571 0x2a7422a44dd89ba))) (q (q (w 0xd5c5f5854f1b8f 0x16a26e4c4cf144a 0xccc23d4dcb80be 0x373e1e888e09b9b) (w 0x37463ee83dd0dcd 0x371a6e9c0571835 0xf325f5c35717d6 0x4c65f4dc78e56)) (q (w 0x2fae2678bea9bab 0x11526ebc4c909bd 0x28043d24dd986ae 0x319e63384509bb7) (w 0x159a6eec357111d 0x14ca4d3c9a719a2 0x334627683e70482 0x1b126efc6930a65)))))))) (q (q (q (q (q (q (q (w 0x76c2704de18482 0x22ec1104de38362 0x1b241f387249177 0xf441e68d029bcb) (w 0x37a60dd8c069bcf 0x1b9a6f5c0d1153d 0x86c4b14d119a22 0xeb626483ac92c7)) (q (w 0x3632699c29b1a65 0x130c2844d8d861e 0x19e626686788a13 0xefa23cc4c508f1) (w 0xcbc1f94ded87ba 0x108c1998a6087e7 0x662211c953081a 0x82c0fa4a618422))) (q (q (w 0x33f667e873e9bdf 0x1b426f8c33b1321 0x37d63738df38aea 0x1bca6fbc8830fb9) (w 0x37ee3848df98aea 0x37f638285770de5 0x1e626ffc0d11315 0x17043df4e018d32)) (q (w 0x1f9c23387048b83 0x246e0d4891a8fcf 0x1e6a158c0cb0561 0x1c0a3ccc79908c2) (w 0x21b2701c7e508ce 0x53439c486d88c2 0x32ea0a6cbb50db6 0x1acc2e788d10272)))) (q (q (q (w 0xcec5734bb58d6a 0x2b160c78ac495cf 0x2f6c5f581d51ba9 0x118468c41d5970e) (w 0x323c3974b878bf2 0x30cc2ba8c3097d7 0x323e2ba87a09867 0x21f43cd4cbb901a)) (q (w 0x37562ba87a490fb 0x11843fa4e059026 0x17ac3cc4e078fd2 0x1f9a2f5c87d08c2) (w 0x1fca700ce010aee 0x382e3cd8e098aee 0x2b32706c15b13d1 0x36b43984e0f85a2))) (q (q (w 0x5ac3694e119b56 0x87c6b0822482d7 0x1e4c0b686f29ac3 0x28ae0308a2a9c27) (w 0x30fa411c8271045 0x322270ac2f91a0a 0x146c2c54c8985aa 0x25ce17d89729c2f)) (q (w 0x386617b8c510b15 0xd2e1a588e30671 0xbd45fdc1e517f5 0xd0c51b4e1b85f2) (w 0x1ffe3ff88069c3b 0x2a2a5f6cbed0639 0x122c24483fb091a 0x387e3b785329517))))) (q (q (q (q (w 0x1bd2710c5750f75 0x11440d6416b82d6 0x1cc2711c45908c2 0xaf415a4d919b22) (w 0x389e20385549c4b 0x38a638285730e11 0x1c2a715c5750f2d 0x36466c8816702ba)) (q (w 0x38b63d5815d0e69 0x1cfa717c49b090d 0x4a2718c7b502ba 0x5c46604e33851e) (w 0x31e61678c789c6b 0xc5271bc0470109 0xdec0754e398212 0x31243d5437b86ee))) (q (q (w 0xfec24684849893 0x5bc0b686c69c77 0x388671087928d8f 0x360438981650da5) (w 0x1cf40ae87b29b03 0xff620083fc9c7b 0x10061cb8b7713e5 0x12e271fc7630671)) (q (w 0xe5c4c88b8f06b6 0x390e0da833e9c83 0x39163a18e0f0dd5 0x8bc11881d71879) (w 0x392608288b09c8f 0x35c0da806716ba 0xadc67c82749c97 0x13f464b818f031a)))) (q (q (q (w 0x158471342b78992 0xccc1d78b6a992f 0x226c11f88e499f3 0x2a766eb8a9c9c4f) (w 0x2c126ebc23f0a5d 0x34cc4f54e4d8496 0x34ce0828caa93d7 0x1be2727c0c91455)) (q (w 0x5a43834e5188ce 0x3144c54e538dca 0x395e60784b69cab 0x11272cc61f0d71) (w 0x856042808b042a 0x205272dc9450df5 0x1bec3714bdf97be 0x397e1198b049cbb))) (q (q (w 0x144a730c35b1321 0x1df2731c4c70996 0x3422a4e659a5e 0x53c3644e678022) (w 0x54c39c4e6982b2 0x1f420a9cdbd0dfa 0x5743db4dbd9c5a 0x5bc36b4e2d8fe6)) (q (w 0x1d02735c7d10f56 0x52c3984e6d9c5a 0x1ba2737c7130dea 0x5b43824e7182aa) (w 0xb2c5df4e738f6e 0x1a4405b882c977f 0x1bf40b486da8d23 0x237455e41698d8e)))))) (q (q (q (q (q (w 0x53c73846c787ba 0x39d61a988809ce3 0x1fca73bc4c718f9 0x53c39c4e739ce6) (w 0x36466c887af0e36 0x1d0a73cc8f30269 0x164a73dc73507b6 0x35c58c4e7d859a)) (q (w 0x39fe11f83189633 0x5a60b4816b0f5d 0x5ae1388847195d 0xc7a423c8a10f71) (w 0x57c38548a19a5a 0x32be7378e710dd6 0x30f2737c1e51175 0x10645294c3d84da))) (q (q (w 0x3a060668a529ce3 0x30f617b8c3d05e9 0x22ba741c03f03e9 0x6e42744e8586ba) (w 0x2dc69c4e8786ba 0x3a2e2568b8e9d13 0x21ca746c233186d 0x12b44184873858e)) (q (w 0x3a3e0ac8abc9063 0x3a4640581a10f1d 0x24ea479c8f31a71 0x1862749c04d0496) (w 0x13c2fa4e958b72 0x1ee4369896307be 0x3a6605b88f29d2f 0x3a6e38581630d95)))) (q (q (q (w 0x1fd2746ce8d063d 0x1c1274ec72502ce 0x1cb2404c80910ba 0x2e3274fc78502ba) (w 0xf6c4044b8d895a 0x1eac49d87349d43 0x3a96415868a9d47 0x3a6a240c30d0901)) (q (w 0x341184e699cd2 0x3467942af855e 0x3a6e116803a99e7 0x27ae68a89eb0e59) (w 0x20ba673c01719cd 0x23d42214d1580ae 0x1cfc612878a91eb 0x13409c4ea78fca))) (q (q (w 0x3aae02581389d53 0xea756ca2b0075 0xc6c15e82331a6e 0x227a757c31d0d16) (w 0x15c1e0489f81ae 0x3ace1d583f09d63 0x4e275ac92d184d 0x230c69c4a439486)) (q (w 0x3ade0e1821e9187 0x107620e808f12c9 0x259644d8e9501bd 0x25401a81c31791) (w 0x4e409b82230442 0x2f2613f85cf1206 0x88404a80350b31 0x171442b8d39026e))))) (q (q (q (q (w 0x3adc53d4e9580ae 0xc7c5e4831c94f7 0x23c09a4bc98c3e 0x35ca047c0b301be) (w 0x1b9a059c61f1206 0x5b4384816f1762 0x361a6b9c15d0e8a 0x35cc3dd4eb789d6)) (q (w 0x1fe03f812a9ae7 0x1fda75cc2c70f21 0x115c3f54ebb9ae6 0x3af60588ebb1412) (w 0x6455a81b91019 0x1c2442a801f0fd6 0xcec2e789251d7a 0x28dc33886650162))) (q (q (w 0x11c01d84ab148e 0x1fdc60d8dd307b6 0x204c3ee8ad50dce 0x4046cd8745072e) (w 0x38bc64a838901e2 0x116475d8807134a 0x2ad62108333065e 0x1f7423c8ab91999)) (q (w 0xf441ed83e507c2 0x19944f484ab0dce 0x1f342e485c51092 0x333441e44799d76) (w 0x3afe0b980429d7b 0x23621d4c3a90b15 0xe243ee8d111ba2 0x1de411e8489072e)))) (q (q (q (w 0x5cc0f281f10dce 0x3fc5ec82f70fee 0x7c44d74ec18f76 0x3b061878ec09d87) (w 0x2b440fa8c6b0819 0x3fc55a8ec11c5e 0xbdc10883a89d83 0x3fc760830b05ea)) (q (w 0x159c2c5430b956a 0x3b160c985251d83 0x51c763c0c50e11 0x1eec42f804705a2) (w 0x1fdc2ac8c1b07b6 0x492764cebb0b16 0x3af275fc1291d7e 0x146c28687f709be))) (q (q (w 0xe2422c8ebb1d92 0x204c19c838106ee 0xf6c5b84ebd900e 0x1c243fb8b071d93) (w 0x3b2e22c880710aa 0x3af417d87bb081a 0xe5471787dd1026 0x366c5ff8101072e)) (q (w 0xc2e55a8ebb0616 0x24c43c88b691839 0xd0c2e788f9101a 0x12ac51b86710cca) (w 0x204c6e983db0076 0x1f7419c83770702 0x201c6cd8397072a 0x2da61c484591d76))))))) (q (q (q (q (q (q (w 0xbd417b850f0751 0x3b362068c949d7b 0xc2c3a28ab516d2 0x4e2185c7f70fd6) (w 0x3b2c3ee4b698b9e 0xc3c6cd8395072e 0x143454e4ecb85f6 0x21742ac880d0b16)) (q (w 0xe5c3ee83db10be 0x3b3e40984591b36 0x3af417a8c510751 0xb44767810315a2) (w 0xce442a83770e12 0x3b2c3fb8ab5100e 0x3aec18587bb1026 0xb1c1f3885e9d7b))) (q (q (w 0x334c0bb87910dce 0x159c21682970256 0x11ec2c583a90ab2 0x3af419683af0762) (w 0x1fdc3dd88131d96 0xc2c55a84591d76 0x12ac1ed87dc8617 0x187440688d111c2)) (q (w 0x204c168889b1c1e 0xce442a837d0e12 0xc72216c459100e 0x1854111831f1aca) (w 0x22ec2e585c50be2 0x334e11f8057026e 0x1fda6b2c30b19bd 0xc4c762442d885a)))) (q (q (q (w 0x10b429185169d7b 0x10b66cd877903e6 0xf6c42e8e851019 0x1fdc4f982d10fba) (w 0xdf41c088130e12 0x3b16403833910aa 0x162c2b3818f09f9 0x2142765c523065a)) (q (w 0xee40ef81e101ce 0x46c08f81231862 0x6e42738ecb0622 0x3b142918a270972) (w 0x11143dd8ebd085a 0x12145b58489088e 0x2ad41858d651b36 0xf444a5430b9d76))) (q (q (w 0x203430e88d10956 0x1c241688e0f1136 0x18c75d814502ea 0xa241f08a848773) (w 0x12ac25384f10836 0x212446885710ade 0x226c4b286190c3a 0x2c4763828985a2)) (q (w 0x3aec3e688050772 0x31c54f43b98ef2 0xb443c8870902ea 0x19c430f889b058e) (w 0xee43ee83db0956 0x1c221dcc7791d76 0xee61dc846f1762 0x12142028a270671))))) (q (q (q (q (w 0x1fda216c807121a 0x3a544b9444787b6 0x146c1cf862d0b16 0xefc299853106ca) (w 0x103c21284471d62 0x15c5e4869d0c92 0x1f343af823f1d76 0x2bf445d439f900a)) (q (w 0x140c408851703ca 0x259628d83891d76 0x4dc28582e70c51 0x240c2e78e950442) (w 0x2594298869d0d26 0xefc75d875f0f9a 0x24a61ed89288a17 0xc7453b82fb1c2d))) (q (q (w 0x19c4335861f128a 0x25961ed823f0956 0x17f413349739ae6 0x2c414445fd8abe) (w 0x11dc707880d144a 0x1fdc22c87cd100a 0x18ec30c4a9f81b6 0x31143528c53199a)) (q (w 0x12c3c889810dce 0x4dc3f580c3017e 0x1d1442a8479026a 0x260c39380f10e12) (w 0x366c1858bbb153e 0x1f3440288071712 0x103c199832f0ebe 0x10a44b987dd0842)))) (q (q (q (w 0x1fdc6b984590856 0x15e448a44799026 0xdf41bb89f28c77 0x2096120882492e7) (w 0x171433288610f75 0x6d44494a9f826a 0x278c14b8e46956b 0x23e421f4afd9702)) (q (w 0x108a6b2c6ab07f6 0x6d415c4d7385e2 0x222e44583be9d8b 0x10fc5adc55916b5) (w 0x3b2e16982b49d8f 0x3ac2767c8f50275 0x88c01d4ed18676 0x3b560c782569da7))) (q (q (w 0x3b5e37a80bb0ef9 0x280a732cd2d1cc9 0x10c276cc3fb01e2 0x224c01d44319892) (w 0xe2407886449db7 0x288a76ec4851776 0x12145dd838901e2 0x2ea65d484889dbf)) (q (w 0x1ebc3cd86b90e35 0x2dc0aa88ee9dc3 0x1444b4813491df 0x5543484ee3829e) (w 0x3b9611f8b048d23 0x1eaa615cc2b0fb5 0x2e421f4ee79b16 0x18d45cd4ee988ce)))))) (q (q (q (q (q (w 0x34a60f68d289dd7 0xf0a776c1551411 0x10ee323813b0876 0x2242777c33b09cd) (w 0x9fc18281c3007a 0xc7411180750a62 0x240c2d986931136 0x58c32489250c3e)) (q (w 0x16ce17d82f6807b 0x233e01280cb119d 0x22c08e800d01d1 0x4da08ec01f011a) (w 0x14ac25548439086 0x18543328571063e 0x3bc62e485c51092 0x1dbe1ed876f0a61))) (q (q (w 0x34ac7468047118d 0x15c29e48c783d6 0x2af229ec23f1136 0x2afc2734ef38b8a) (w 0x3bd610e82a4957f 0xf2c1e68391174d 0xf9c2544ba787da 0x3a360f88e8c9def)) (q (w 0x3be629183951239 0x2baa77dc1b919d5 0x3bd409c4aeb8396 0x3bf600f80189deb) (w 0x9b461e847f0aa9 0x337409b4c3d831e 0x16ae2d58d669dff 0x18b2780ca870f69)))) (q (q (q (w 0x1e2a781c45b08be 0x14e45964f059336 0x3c1e32a843d0826 0xf661ec83d50c59) (w 0x25e2784c0131125 0x39947824f0b9322 0x3c3e2ba877a9e1b 0x10f419483ff0169)) (q (w 0x15dc49288f91b0a 0x2d61a184ab0cca 0x724100828512cd 0x38418f808f01be) (w 0x90c1238e7c8393 0x19aa121c31d0636 0x91e03a84ab0b5e 0x1ee2142c107090d))) (q (q (w 0x36ba1ffc7f502ba 0xa4c1158c4f0426 0x171444c8abc989f 0x313c119831f0c2a) (w 0x1ac3ed82bd0456 0x1b94033874302b2 0x9a40da8e4700ba 0x22663dc88031d8a)) (q (w 0x204c44c81f11aa9 0x6d415d81b513ca 0xb4c16a8dae9133 0x7260e4831a989f) (w 0x22646aac1d70831 0x3444c4e7d9b5e 0x2bf41fd8adc9e23 0x15cc4b0881301e2))))) (q (q (q (q (w 0x1fa43a1846702aa 0x224c4078c1f01a2 0x200c73e87b91e22 0x1c1c44c82ab055a) (w 0x20b418d4afd989e 0x39f618682f2905b 0x22641558afd03d6 0xabc0da82b30557)) (q (w 0x4c54b4afd9132 0x203c44c82ab1a9a 0x1e4a155cafd03e2 0xb1c44d4899858e) (w 0x1eba57ec7910f76 0x15dc3cd4d4d9b56 0x3c4611f821e9b57 0x366a789c37d07f1))) (q (q (w 0x23043f54f15839e 0x3c6617e818a9e2f 0x201c05880c31e2d 0x22ec17089749e2f) (w 0x2f165e2831c9e37 0x15c78d82df05ce 0xac022808c9e3b 0x3c8611f8f1c9e3f)) (q (w 0xb7c7524f238ef2 0x3c9611f8f1b026e 0x2cfa445c88b0a61 0x3b346cd4b3f8756) (w 0x201c24f833913de 0x3ca650e843e9e4f 0x11c795c9a11019 0x306c796c33b0686)))) (q (q (q (w 0x1184797c779120a 0x1f741ed87bb073e 0xfec75d83971026 0x31445684f318712) (w 0x3cc46cd830f0b16 0x1fdc21283331732 0x1fac7938807093e 0x201c24f84869e63)) (q (w 0x162c1088ebe9e67 0x3afa79ac30f15a2 0x1de279bc58b0a4a 0x25947974f2d9e5a) (w 0x1f7422387bb0bd6 0x3cd46cd83971026 0x1fdc21383fb1d76 0x1d145ff83890666))) (q (q (w 0x3ccc79384251e62 0x3c9e403849f0fd6 0x280a797c49b19bd 0x1fac2f58b5d0162) (w 0x3cc675d8b670376 0x29763f585eb14b9 0x2d8c3ee82311e45 0x2974733835d139a)) (q (w 0x1eec25c8f310f22 0x3c43d38ebb0a32 0x204c24283fb0912 0x29743c84f239b36) (w 0x1d141858f229e67 0x3cca791c49b17fe 0x126c1858ebb1e62 0x2c465a4f3181e2))))))))) (q (q (q (q (q (q (q (q (w 0x17ac52e8a030f22 0x1fac79884b9171e 0x2ffc3a28ebb1b36 0x12141fd848901e2) (w 0x11bc45c4a5d8936 0x8bc3848e650466 0x2c6473a8b63199a 0x2034403828d1cce)) (q (w 0x26141e748b986a6 0x146c45c8812930b 0x12e4513842d0a26 0x101475e81f30616) (w 0x3c8c24d848514ba 0x111c58248b99b36 0x13ac11988130fba 0x261406687bb1cca))) (q (q (w 0x294c5b38e851ce2 0x3af40f988b906ba 0x12147918a5d080a 0xc2c75d8d9b0912) (w 0x120c53448b98936 0x1de252ec49b0616 0x1fdc790885d1e56 0x111c3a287bb1cca)) (q (w 0x220440980d30e12 0xd4c7338b1908aa 0x201c52e8e2f12ae 0x126c18587a71d76) (w 0x22e41cb87dd072a 0xcbc206430b9b36 0x2976717830b1e4e 0x19147908f2d146d)))) (q (q (q (w 0x111c3dd87f70bd6 0xe243d38ebb1026 0x1fac6cd83970fba 0x297407881010e8a) (w 0x20a185c8b90616 0xb4442f48b9849e 0xea52ecdfb1b72 0x8c401d4b6399a6)) (q (w 0x159405584329ce3 0x93c3c98c3310c2 0x15c4688df50076 0x14c4445869b009a) (w 0x220c1c4879707b6 0x8cc3cf849b134a 0x366c3d285250a36 0x5dc00f80e88157))) (q (q (w 0x280c6fa80b11a2e 0x17ac3c9815d0d9a 0x1084202842711be 0x4045f580ab07f6) (w 0x1e9428d823301e2 0x49403e80428157 0x2ac71784270252 0x15d424d8d9b0a4a)) (q (w 0x1e8203ec3330616 0x13b401d833b115e 0x374c055ca3709d6 0x2fac2f5815d1536) (w 0x4041c483db14d2 0x1e4c24389a50f2e 0x1564212842f0856 0x366c03e858b0f4a))))) (q (q (q (q (w 0xc2c2ba879f0936 0x13f4742407d90fa 0x7cc513818f0972 0x162c5b585170ace) (w 0x3af419c8523072a 0x2aa219c79f0936 0x17ac0ae8a9b19a6 0xe241ed8a6917d6)) (q (w 0x26943cb80f10202 0x10bc2158793090e 0x1e9443e8559084a 0x126c6cd81090b16) (w 0x2ae3a5879d0f3e 0x143c3cb8c3716c5 0x3c43a5879d072e 0x6ec25c8b8e885f))) (q (q (w 0x30c3bd8b5d036a 0x237c2f58a030162 0x10bc24283fb080a 0x3c40808beb02ba) (w 0x1a6e43e8d9b0212 0x1e45f58dd31d35 0x3cdc3cb80430292 0x143c2f58129024a)) (q (w 0x10142138389072e 0x1e4c34d8e2f0912 0x14943d2857b10fa 0x10cc199807d0156) (w 0xc2c2ba849b1b36 0x2c401280e880f3 0x57456e8a031bf6 0x101446f85eb10fa)))) (q (q (q (w 0x306a03ec3fb0842 0x843d283f11c6e 0x1e5c19986731bea 0x860ae8d9b1106) (w 0x8422c8a690bd5 0x21f43cf89a50712 0x46c0918beb00fa 0x232c0788101023e)) (q (w 0x14ca010c49b1b1a 0x1ac401d8945047e 0x13ac0ed8d870456 0x22a427385110ef6) (w 0xd0c3d081b3110a 0x1e941ed89050676 0x17ac13a887d0f2e 0x10141c4839711be))) (q (q (w 0x84717848907f6 0xc443cf849b1b36 0x15d403c8d8d1196 0x33407340218616) (w 0x139c6fd81e103be 0x1dec25c869106ba 0x7cc60f81ab144e 0x2dac28b8beb04ea)) (q (w 0x3c4080811f0236 0xce429189ef072a 0xc4c4658d8d0042 0x366c03c82fb0622) (w 0xc2c2ba879f0936 0x7cc24185168043 0x1dec06b8c1f08ae 0x39d41a98dfb0d22)))))) (q (q (q (q (q (w 0x3c4196879f1b36 0x37d402388b880f3 0x334c56a8c1b0076 0x1d2c3ce87a50bd6) (w 0xe5c3cb887d02ba 0x366c03c8b6b0712 0x2fac01480f1065e 0x40408d812304ea)) (q (w 0x841978ebd0212 0xc4417d849b1b36 0xc2c2ba8d8d1196 0x2c1c46988608053) (w 0x103203ccdfb1b72 0xcbc196879f1cea 0x384c5b88b0680fb 0x1e9443e8db907b6))) (q (q (w 0xe5c3cb807d1bf6 0x232c0148e2f0912 0x15d424d8d9b05f6 0x3afa014c0210616) (w 0xf6c52e40ab8202 0xe5c021879702ee 0x366c2448129024a 0x10e0558beb02ba)) (q (w 0x261442f83db0f2d 0xd4c6fd8db905a2 0x120c206807d0a2e 0x291a08dc32f1b36) (w 0x39d407385eb0162 0x37d40118a5d02ee 0x1e5c1c483db15aa 0x3c408d8883090a)))) (q (q (q (w 0x2ac5f5815d0086 0x1e4c2b382970532 0x162c3d2887d0ab2 0xc2c2ba879f0052) (w 0x841978ebd065a 0x2082014c49b1b36 0x15ec0144043872e 0x46e03e8e2e8157)) (q (w 0x10bc3cb82330edd 0x10345b585eb1106 0x1e4c0ae811b1cea 0xcb43cf810910fa) (w 0x146c24d8021065e 0x15d46cd80290f4a 0xcb473a411b8616 0x25ac1d08b348247))) (q (q (w 0x1e746dc820300f2 0x186442485750f2a 0x37ec0aa82d10636 0x187c122831e80f3) (w 0x13cc2ae8671060e 0xf6c41e8a5d0956 0x37ec168874b0f3a 0x29b2094c5751b72)) (q (w 0xe5c4108b6b1742 0x57403c81290f2e 0x42408d887d0f26 0x841af832f0936) (w 0x366c01487a50a36 0x1e82014c30b0aea 0xd4c023803b1342 0x103460d896510ba))))) (q (q (q (q (w 0xb446dc816d07b6 0x1f443e87931bf6 0x1e94010832f0936 0xe240808e2f0156) (w 0x2fac5ff83970f2e 0xc2c2ba8d9b0052 0x5c421380ac8043 0x32541d78cab1d7e)) (q (w 0xbdc108849b19be 0x8418780ff05ea 0xea4212858a8053 0x1e6187849b192a) (w 0xc3c07f82f50052 0x79446c40298042 0xfdc5e4867080fb 0x308a055c057047e))) (q (q (w 0x12c45d40ad858a 0x46e2338e0e81ff 0x15c5e486490a15 0x3aec40287cd0ebe) (w 0x9d616389948253 0x96a185cccd0a65 0x3c47374311820a 0xe3a189ce1b05e6)) (q (w 0x3a9409b442f87aa 0x386c18980f105f6 0x16ac00e4313847e 0x1dc25484ab06ce) (w 0x16bc46882230782 0x186c30e8857124a 0x2b0a00ec3dd0c2a 0x2cc6af4077861e)))) (q (q (q (w 0x14ec2a186c286cf 0x1fe040807e8867 0x14f431e8037071d 0xf5674a8d1f07aa) (w 0xa92217c42f1a3d 0x564755450b858a 0x12c472894c8af7 0x14ec2b745ab847a)) (q (w 0x3ac22d7caad08c2 0xc7c30a892507aa 0xbac2c543d5847e 0x4dc1c48b788d37) (w 0x19c42e28c2707ee 0xf6c05988ad0c92 0x162a366c23f00ae 0x296c66b830d0a4a))) (q (q (w 0x125c73a890c8edf 0x9a44d3876f0f3f 0x22e60d680cf0626 0x289c00c81bb0971) (w 0x232e0678855088a 0x294c19c84b9144d 0x33c20288cb1632 0x305400f8b371197)) (q (w 0x35242ba87971172 0x1e7c06786cd0fba 0x298461b48b9835a 0x6644d6858b042e) (w 0x3b1416a82d3134e 0x12fc3b748d3819e 0x1e4c46580090576 0x30bc1ed85750502))))))) (q (q (q (q (q (q (w 0x33c6ab87ab0f76 0x232e0d688d30076 0x237e0c982d30d2d 0x6643b781ef1cf9) (w 0x2fac52d88df134e 0xec46588b91922 0x6b4067879f11a6 0x30cc3668bd09173)) (q (w 0x1ecc3ea873d0a2a 0x6440ca84cb0ffe 0x1ada465c197098e 0x1dbe0d680cf0ede) (w 0x6642768e5f1871 0x34ec15e82d51ab6 0xf6c366803b1d8a 0x1dbc25d8d571a92))) (q (q (w 0x6b43cf80cf134e 0xb4c13482b491a7 0x234c3b78c9091bf 0x22e43cf88df134e) (w 0x1dbe0d680cf1196 0x83428a8b5f0971 0x269c61985250b16 0xb4c6cd81ad019e)) (q (w 0x22e43b78cf105aa 0x6b406788cb0f3e 0x125c291858a8edf 0xbbc01081068f3f) (w 0x27bc1ca879f0a2e 0x2154733479f8a46 0x139a3cfc9a70f3e 0x121425c8445001e)))) (q (q (q (w 0x125c1ca8a2709fa 0x63c733885508e6 0x2ea4338479f8f3e 0x306c25584970712) (w 0x22e61ed845910aa 0x1e7c6a48c911cce 0x267c01d479f808e 0x1e32465c233047e)) (q (w 0xb1c5438791095e 0x13b44568b05104e 0x8cc11f8be8895f 0x5c6ad84af11a7) (w 0xf6c22a833b14a6 0x15c41638d52895f 0x21247438d5b09da 0x12ac02b86690076))) (q (q (w 0xf6c25784591172 0x12ec6ab8d491922 0x1aac2d744af8f3e 0x16be32f88f90c0e) (w 0xfec29c8d43090d 0x29fc07885af183a 0x19da2d7c4611de2 0x2eaa33bc6850d6a)) (q (w 0x345245cc0c311ea 0x35320abc34302ae 0x1bf439c88df82aa 0xec402248e59c22) (w 0x21c10781f4930b 0x1d0c11f8730932b 0x26b64b18532933f 0x24b669c892d1a3d))))) (q (q (q (q (w 0x1fba52ec0570e7d 0x33243fa4a619c7a 0xdfc7594ac39a06 0x52404188aa95bb) (w 0x2d7e07885b2966f 0x3b2a5b1c1f10a29 0x4d43a14b7184d6 0x2de630f85cf1136)) (q (w 0xea5d0c5c50b3d 0x2fc09a4ba9849a 0x74c4b081989847 0x334e05d84409873) (w 0xeae1e783ab0799 0x1fc2549c0171525 0x544f24cdf851a 0x3c4c84d15802e))) (q (q (w 0x139c50684fc9a2f 0x15fc5bd4d439152 0x12dc50585530906 0x350c4c88a0b84de) (w 0x4c00683cd079e 0xaea6a1cd1504de 0x282c68a826f1a2e 0xaec00781bb079e)) (q (w 0x282e68a826f1a86 0x352a68bc00f1b81 0x158c2bf89df1c8e 0x278a6a1c26f0aa6) (w 0x119c14b89611db2 0x350c25b88a905b2 0x279405887d504de 0x1be43d581550f9e)))) (q (q (q (w 0x22a408d87d693c7 0x2dec4b0820d1a12 0x171477680f113ce 0x224c01d889b0c2a) (w 0x1f3c39a815513c6 0x32c06b80d10df2 0xaf468a826f13ca 0x1eac3ed8d171702)) (q (w 0x28b44188f108237 0x20c6626829703ca 0x13b441884811a11 0x1f6c5c087ab0fae) (w 0x6d401d81af0336 0x20c6505811b0376 0x15b40f28be70d69 0x15642bf8ce509da))) (q (q (w 0x1f5c41884b70aa6 0x66c0da81bb0076 0x282c3ed87ab0236 0x46e1378b81057a) (w 0x30e432bccd50cad 0x74c13789e7041a 0x278437a42938526 0x171442486150636)) (q (w 0xa4c5bd48318b92 0xa4e13782b50576 0x1cc2454cb5b1dd1 0x278e2e78b79026a) (w 0x57c3a08cc10e09 0x226a3a0c149029e 0x64c62a484d909a 0x343c23087f69417)))))) (q (q (q (q (q (w 0x5e40464b5b891a 0x1c2473a81ac96f3 0x2f9e19680b70186 0x3aec61ccafd1025) (w 0x4e42e286150536 0x2f9e3ff8be71d76 0xf32626c46110c5 0x1ffc02586e707da)) (q (w 0x15c6a4834f065e 0x35225f3cbe7008e 0x21741e883db079a 0x204c0238d2f051a) (w 0x3bc262ace291d76 0x355c697828d08de 0x315409c8e291026 0x1ffc73a8e29016e))) (q (q (w 0x31561a9832d1d76 0x149a2c3c58705e5 0x6b2660cc511416 0x3a1c6ad4c5598aa) (w 0xec25d81ad18aa 0x6e45774c5597ce 0x181c77a831e9a13 0x361c77886b50c3e)) (q (w 0x33341468461058e 0x30c75d88131aae 0x12ec6848d0f9ab6 0x2f9e62a8be70076) (w 0xf6c21180f10d1d 0x141c5434c558776 0xcec1aa8a371ab6 0x6d402380270032)))) (q (q (q (w 0x2e401d81370e12 0x315405580f10162 0x1d7c6a4842307b6 0x355c40988050f9a) (w 0x173c3fb8461091a 0x2d6c33288270ce2 0x3aec5f387911ade 0xf441854c559022)) (q (w 0x8bc1e684e90466 0x308a185c1b500d6 0x314c5e4898101e6 0xd3c185803b047e) (w 0x187c2e7894518aa 0x2d6c39386710cd6 0x1f343af84bb0936 0x3aec4098811100a))) (q (q (w 0x2f9c3c88d571ade 0x356c2828c8c96b7 0x20440cd81bb1e22 0x308e2f889451026) (w 0xaf41688af90e11 0x11c013801895f3 0x4d409b87090162 0x226c30a85c51412)) (q (w 0x260262ac81315f2 0x314c09a8137017e 0x3154611861b0b96 0x204c40287cd0ebe) (w 0x8bc649869c9847 0x6d4035830b15f2 0x1c9c0788c230076 0x299c7668487069e))))) (q (q (q (q (w 0x35bc2068d5716b6 0xcb475d88130976 0x366c5f38791065e 0x17463286e68617) (w 0x6d474380191ab6 0x299e06b88130976 0x383c6ad81bb09c9 0x355c1688a670076)) (q (w 0x38a422c83830fee 0x35c73a8b1917e2 0x2f9c3c8830b06a6 0x3aec40987ff0976) (w 0x8140be430b865a 0x441cc842317fe 0x5040a3806900b6 0x9ca533c10501a2))) (q (q (w 0x2be635d81f50326 0x3146658e2f1361 0x51c0a1840d0846 0x2a8c57c806718d6) (w 0xc2c3a2810514ce 0x366c3ff832d065e 0x26c64248d868617 0xc6c3fb8ccd0c32)) (q (w 0x26342c582fb1522 0x204c25d8bbb0846 0x355c1638d6f1d76 0x299e3ff830b121a) (w 0x8cc1258ae50dcd 0x17140cd8615063e 0x32440618a7f1cf2 0xb1c53380f1020a)))) (q (q (q (w 0x3aec4098cc11aae 0x299e6cd8d6f0f22 0xc7c68782330689 0x2b966ab8ebb058e) (w 0xc341778c871861 0x171430a8ae496b7 0x324456a8a7f0dce 0x108c4c1838901e2)) (q (w 0x2e2c2068b6b1a92 0x204c6cd8a670666 0x1ffc185890d1d76 0x2a8a533cd6f0f22) (w 0x2be60828ae595f2 0x29fc2e2861515f9 0x2be46488ae501e2 0x366c6b78a670076))) (q (q (w 0x299e3c88ebb1026 0x11e430a8ba1089d 0x28446ab8afd06b2 0x3aec4098339080a) (w 0x299c3ff830b121a 0x366c57c8c910076 0xd641c883c8889f 0x12c6a486e707da)) (q (w 0xccc3ff804700ae 0xc4c52b83a888f3 0x30e2572cd9b1aae 0x11e409b85c50c2a) (w 0xec5338ebb089e 0x3c46cd8af91922 0x11e41d78ae4889f 0x2eec24484050672)))))))) (q (q (q (q (q (q (w 0xec57c8c91089e 0x243475d88131b36 0x113e53387ff0616 0xccc5de8d050acd) (w 0x8bc20c879e88f3 0x2c1442e82330e12 0x356c66682c707b6 0x30c474387f70356)) (q (w 0x355c23c858b0612 0xebc0f58c6b1a92 0x12ec2448aa311c6 0xc2c4868ebb1026) (w 0x113c53387910ffe 0x2d6c76044799b36 0x1c2406684ae8f3f 0x1fdc6ad83db10ba))) (q (q (w 0x352440987ff1d0a 0x2b966ab8791058e 0x12ec5728e8709f1 0x113c533830b1d76) (w 0x11e623c8d9b020a 0x13e603583590755 0x11e62278a6708f2 0x92c20c8dcb0dcd)) (q (w 0x33341e88b050466 0xd640ea82c7079a 0x10145088d5700d6 0x299c22784790672) (w 0x3aec40984bb0f22 0x113e3ff830b121a 0x162a23cc0d717a9 0x34fc6cb83090aca)))) (q (q (q (w 0x333423086c50dce 0x11e46b78d3b0fee 0x204c25d83390a4e 0x33ac0f587ff121a) (w 0x1ac0da822f0466 0x13e45c545659b36 0xc2c4868ebb0aca 0x399a2b2c44f0ffe)) (q (w 0xa34723876f08f6 0x307c1348435036a 0x3b1472583331d76 0x12ec7438d5b01ae) (w 0x113c3ff830b1026 0xaca3b7c5651b36 0xc24134858b052e 0x324456a86e70f3e))) (q (q (w 0x2dac07881050712 0xccc3b7842319f2 0xc2c4868ebb1026 0x113c0da8d9b0ffe) (w 0x28da3b7c5651a92 0x11841a1883d0a06 0x34ec3fb8d5b199a 0x28442028d6f088e)) (q (w 0x204c40884bb0672 0x1ffc185890d1d76 0x1dbc2b28d49089e 0x1dbe02b83128acb) (w 0x116466683d11c3d 0xe4444f81d514da 0x1e7e75d88131716 0x108c7338bcf19e1))))) (q (q (q (q (w 0x51c65580290772 0x4a43a2810501a2 0x1fdc3cf8d4907b6 0x204c25d8d57047e) (w 0x113c3ff830b121a 0xa62b2803b1b36 0x2844576839f1921 0x204c6cd8d490732)) (q (w 0x355c19c85650076 0x1ffc185890d0052 0x5c6b88acc873f 0x2ae41e68d5b002a) (w 0xf9c37383b980be 0xec75d881307a2 0x1fdc2308d570aca 0xce41cf84791ade))) (q (q (w 0x1ffc1858029089e 0x33341ad84de8f3f 0x11843cf8e1f09d6 0xe7c23c8d6f0fee) (w 0xa419c8d57047e 0xc2c22785650076 0x3aec40987ff0976 0xc2e5f9889a8053)) (q (w 0x66c0d08cbf1ab5 0x9641398275031e 0x22546ad439f8976 0x11e602b8bc8889f) (w 0x23ac2b2c8f90ccd 0xc6c6b787e70c2a 0xb440af80b101ae 0x296c0d78e290572)))) (q (q (q (w 0xc346838d5705f6 0x15cc18787230612 0x51a333cd9b0052 0x414648479f80d2) (w 0x1c8c6ab8741029e 0x366c0148573061e 0xcbc2028bba8e83 0x123410187f29023)) (q (w 0x4143cf842294cf 0x3ba421f8c910162 0x35bc3f389e10a72 0x38a401485731b36) (w 0x50402d817c8847 0x309c4074ad5828e 0x15cc6a480570fe6 0x203a572c3890052))) (q (q (w 0x2f6c22c8d5b159a 0x2b546488ae5113e 0x35c15d82ed0912 0x23e44248a670846) (w 0xc6c30a8619124a 0xb540e98e2902be 0x12ec01d8667057a 0xc346838d5705f6)) (q (w 0x366c18787230612 0x3522176c0290ae6 0x33ac64384ed1cba 0x307c74382eb1ab6) (w 0xbb40d48d570976 0xa42b9830d1a0e 0x186c4a28d9b0612 0x355c17d82d10636)))))) (q (q (q (q (q (w 0xa42b9880f0e82 0x1c140678a5885d7 0x341c17681a905d6 0xc240148573061a) (w 0x296c68342eb9b36 0xc240148573061a 0x35746a444239b36 0x13ac082891f118a)) (q (w 0x3ba42b880b11922 0x23e4424843d087e 0xc6c29c86150c32 0x38a43f382d111d6) (w 0x1d041758d6f0846 0x366c6ab82fb0976 0xbae17680290ae6 0x1e346b784331a4d))) (q (q (w 0xc3c391815f05d6 0x355c17d80290ae6 0x25bc3f942ed9b36 0x324405b89ab0a76) (w 0x186442482ed18d6 0xbac3c682c50636 0x15cc187872302be 0x366c6ab82fb0052)) (q (w 0x15cc23787f285db 0x13846ad44238052 0x13ac459819b0342 0x108c47585710a76) (w 0x239c42482ed0076 0x57c18d86150c32 0x355c17d84bb058a 0x1e346cd830f0e46)))) (q (q (q (w 0xbb6014857305d6 0x3524407833b07a9 0x13ac6ad8bdb09ce 0x15c40d6819b0342) (w 0x239c42480c31166 0x14ec30a86191356 0x12ec0a788eb0636 0x1c8c17d87c90eb6)) (q (w 0xbac3c682c7061e 0x366c6ab80290ae6 0x12345a387f287ab 0xc3c3918d5705f6) (w 0x108e01485731b36 0xec1ea8af91921 0x1fca1eacd9b05d6 0x11c3718d491bda))) (q (q (w 0x2c40a38a2b123e 0x14ec30a89ab124a 0x1c1417d88eb0636 0xe2408283d505da) (w 0x1e34163842315da 0x355c014857305d6 0x59c3f943d59b36 0x28c01c81148847)) (q (w 0x16dc2cd8cdd0b32 0x2184253836b1ace 0x234405e85710fe6 0x32444d585c31092) (w 0x156c30b86190c3a 0xc6c1ea853b0aba 0x1ff4163842311d6 0x355c17d87c90eb6))))) (q (q (q (w 0x341c0df830f0e46 0x1e346cd8309061a 0xa42b982ed05d6 0x18b41f184a88073) (w 0x17144688eff1ace 0x11a418d86150c3a 0x203a1eac2c708da 0x359c31684a907c2)) (q (w 0x18742e288d11dfe 0x11b4234831b0c2a 0x1d6c3fe87f3058e 0x1c8c6ab82fb0f92) (w 0xe4175878d061e 0xf8e6cd80290ae6 0x14ec2698ae71355 0x356c6cf84ed0a6e))) (q (w 0x1864413884916b2 0x118418d81ad0c2a 0x12ec653880f058e 0xc346838d5705f6) (w 0x15cc175878d0612 0x366c01c84590052 0x15cc3f983e3008e 0x3e38052)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231652362),(14,3579405733429425312275255603168833065829146638),(16,16241868957),(20,16242262130),(28,133056611983448),(29,1425454),(30,3735528645998027023593271840337698645522653198),(33,129206509445262),(59,102816283877533),(60,1090000864746561693),(62,51684530623402246461054990),(63,66498631664601462463430801),(71,708186330525489717430808944659),(85,153824247165833033334017361607349995044895),(86,19647073926776208520060942),(89,1072111387911702669827462397966),(90,155185875094005305429377127046689518272544),(114,64987511270063823201181838),(126,34457485285851971472023562),(127,14508844018487257410519057),(139,212523165492200682788326650029407069528578917757329434),(140,12215115830),(141,133603213631566),(142,534852967607878815681713741969),(144,121508115734677),(145,125358755618969),(148,40213609284890992586139119821389160479),(166,86871888756769),(169,86871620321313),(171,255044967790932804961032200217),(176,711654513232846881),(180,10201727009),(181,534846318737317434148089176200),(197,14905419600110310195234),(207,2089335797133173826439968242941962),(209,1324087980348211239),(210,1324114368627277863),(211,1324114369164148775),(214,1753174),(226,222109201236019),(228,239478555724302879372056982676053456799775627191435274),(231,129206576603278),(234,127008761372879),(244,10994736881380184383498),(252,12323339334091253866510),(257,436899745752383513),(258,8412683683694915084441),(266,62871669612204502599975048),(268,129206173802669),(270,3288653839),(289,960738188240665845361017094161),(291,240186966941090537341242687500),(297,11879694480),(298,31435871654542306642878486),(301,788217906391629969),(303,11437247068317056942099),(304,11437499272096421175318),(306,11289920813158069854226),(307,11289920815357093109778),(314,2398324455052759318560),(320,532377691032703401500782886926),(321,1058459725644046478),(322,990907379225968796),(324,155187536689869548607595287931056277364758),(326,843872),(328,133605831139509),(329,1094477526070411414),(334,1657386792192180272),(341,102816619552880),(343,824257149844930711),(344,828762948696850585),(347,599233407466489758337000063126),(352,15089887043596923011106),(373,133056611983543),(374,133056611983385),(387,247606446115881701997610811420),(389,279794095989347741577211330592),(392,842269348324434065),(393,463043376060961994285355622414),(405,14794739153262386675778),(415,1053956124741853350),(418,127005405601937),(419,1468229558850879559),(420,1468229559387750471),(421,8412683688093565903002),(435,30409133005207465284405285924620206094),(444,133606300901577),(445,7416487435122425118868),(454,117571983916580067761995794),(455,1486246156249423882),(457,1589806406348177440),(463,4908922535034818820172118640418848),(466,1058448728716075162),(468,8929287102147990094003),(469,113813212414094),(470,133606300901530),(473,995409330659524750),(476,329432215317598901471346964071102613413920),(490,9135466940611762047319906901783174592294497165326),(492,123314603015258981840576578),(497,8929278077903820816415),(500,2028478670243140771177216585777168),(502,1026937277300465809),(505,117112015798416),(506,14027440272),(507,12987016787981905813536),(510,2332724718724998253256492586385418),(511,7516463135),(512,8670996649171406602394),(513,1522279351851835410),(523,13873626945170107203636),(524,11812593815),(526,2028471240184721324206693776793610),(529,1053900591283314717),(534,73148683074331435402330226),(535,55501962298995931146417939957531533322),(536,569517103203079228234748051470),(541,8701861847966236941350088009269262),(547,1089933789570408527),(550,1094493471136932041),(551,747788932374568455754297499690),(565,1058472916629209118),(571,14564376728),(572,71946493708433412669367604883407241247),(576,1094503914618151085),(591,125359158263965),(592,16926990841650492131713038),(599,2698708711205002506548819256752057146336354336),(600,1040455770481934478),(601,194621209395299),(603,15705358563),(604,16242229475),(605,16242262243),(607,16443400371),(610,25233760344),(619,31435871654537908059422734),(621,113811735838895),(622,8523418197380820164758),(625,1044962122311262374),(634,13282160193960348811304),(636,118211393200303),(637,15638249640),(638,15638003880),(640,15503999159),(644,32947139713123221101887532),(645,11437274089914821189654),(654,1950089428668399654),(655,14564376781),(656,14351864159359312584731),(659,130307833036972),(660,118211593429015),(670,279798327561762288056119066655),(671,93696068076206599713513494),(687,1675403390463148084),(690,15237537589268316872726),(691,134706416484532),(692,13577312593941759467568),(700,213862662881338),(701,10551830369978246414353),(707,1103512213384478890),(708,8966113030801762697370),(710,1751936541212688394),(711,114363102060686),(712,1769950939722170378),(713,14315123789751604543522),(714,2312442300355490579888528234397714),(715,1823994135250616330),(716,1842008533760098314),(717,15089887040847405711394),(718,1508763056686546982),(719,1288112508703596570),(720,3514655),(721,3547451),(722,750248187656341085507639566350),(724,1026938926433222798),(725,19647110815764054913835025),(727,2332756908188481746584409844482079),(728,3514641),(729,102815746965565),(731,3350805),(732,3449113),(733,3514649),(734,3547417),(735,19949415999091713996111882),(736,188030850195478),(737,3416349),(738,3383583),(742,12214599737),(743,3547423),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,14499591248083033849922),(748,217710953578554),(749,1860035030454681622),(750,3186983),(753,3350823),(754,3186987),(757,133055269781593),(758,10551974489564368805902),(760,3481903),(762,34155991687194967395319822),(763,3186995),(764,963869287847886934),(766,35365286459710967164330002),(767,2892087),(768,16624574905800796888285198),(771,3547447),(772,3383611),(773,129758144340138),(774,1094503916497232047),(775,1693417237471748121),(776,108202661326189092844003375),(777,130307833077937),(783,3547457),(784,13097638680886774136866),(785,1058470171139063982),(786,219909976834106),(787,14647165200672710262850),(788,224308023345210),(789,14942313105852063088706),(790,15052993570294320398402),(791,3187015),(793,3318087),(795,55497419007051623021921723318199173186),(797,282282369181013649247013716026),(799,3252579),(800,133605830910133),(802,24181431311140196295327758),(803,3514703),(806,103916332564659),(807,3187027),(809,3318099),(811,8966149043105503215784),(812,3449175),(814,3514711),(817,4316799350066922192914),(822,34156139369260889183739936),(823,3285347),(825,3579064710499651502097),(826,34155991763780352463994912),(827,15938504850823717519398),(828,9039999101135031689382),(830,34156139364757839647727686),(831,2941263),(832,71635164107590728847581198),(837,11806425149670160719904),(838,113813010833550),(839,29319845686869884500394006),(840,2398346975798534291481),(843,8412557571909225906326),(844,837753099548024890),(845,9003074078441150505131),(847,3383667),(849,1801504180029521972),(852,963870386016690230),(854,927794302950825999),(855,133605830877365),(859,100617260548239),(860,11806208973589243494429),(861,1053945129088696474),(862,1445717610041311280),(863,34156139261156903793066016),(864,34456821090472030252523530),(865,522465391034163225),(866,34155991763778151360233489),(867,29319845682366284873023505),(870,3712052373635774729948498405621791),(879,810742502202146832),(887,15638143153),(893,13577312602188029632529),(917,15638077608),(931,6715425585332478287929),(937,1396207697397170198),(945,114363102470286),(948,111611974123661),(949,206724629602360),(951,463043376061025054576750100511),(952,8375664079363223412878),(953,118208171557006),(954,15089733922307694649371),(955,117269494144196338226946082),(961,128657223270486),(972,117660227149882),(975,113810125045910),(1008,153824247165813226898073070772647151149090),(1009,151046518514938761147261861910),(1021,1035926881885814886),(1023,16242262245),(1028,4746653345615912741081569579958304),(1032,125358755717274),(1034,133605160050886),(1035,10884029392041627942946),(1036,95665095319569),(1037,95667176218673),(1038,12322934001327489499206),(1039,125359158403281),(1040,113813011112078),(1041,1860096054491144290),(1042,11142342353119804121105),(1043,3383655),(1044,129207784399021),(1045,2629919),(1046,19647258430245742634549270),(1047,26599578080260235488075790),(1048,86746035890013440546635808),(1049,23878056036510077672480790),(1050,126451421356128),(1051,8486186883179208253529),(1052,2629935),(1053,10201464921),(1054,34156139369260888915304480),(1055,1950094376537817120),(1056,2941215),(1057,19647110820264355939172366),(1058,9039999100585275785418),(1059,85769423659067),(1060,3449209),(1061,13909353974072781168672),(1062,35063018201395003558060064),(1063,4280153591239116521520),(1064,119311240405144),(1065,1094503917638443206),(1066,1026940026482163865),(1067,3383599),(1068,3088671),(1069,4280081524847911829536),(1070,34155954870285606431490073),(1071,4280081522648351703072),(1072,12986944725439260139551),(1073,1693417239149863000),(1074,2892063),(1075,279803768724178316658479456278),(1076,99517681959056),(1077,231454982996024),(1078,15532680989749537415255),(1079,1693410640401981465),(1080,3837386686476415598630),(1081,127248408100490533937799206),(1082,16309330098),(1083,33853022344527157685223464),(1084,4280040977605710970912),(1085,3481959),(1086,16241868896),(1087,3088695),(1088,1026938926232289433),(1089,129207381934287),(1090,1040456873416392902),(1091,133605428486346),(1092,111526358554691710335696904),(1093,34156139261164601313984526),(1094,1026940026280878283),(1095,8412692695292820635790),(1096,269902968788123804504984715298),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,3023151),(1100,102258474164279),(1101,11806425149669892284448),(1102,14206428078128464511811598),(1103,118761685901495),(1104,11806735945873540644896),(1105,1540347084392824919),(1106,101167352135703),(1107,12987016787981636935697),(1108,846824436014648203379814424601),(1109,10604380193),(1110,124523528821360612035919904),(1111,127558852591791),(1112,968374535870169230),(1113,1396151622304153638),(1114,10201276503),(1115,118211527385238),(1116,26297162157928485549760526),(1117,14508844018487257410519054),(1118,2629947),(1119,914316493377355804),(1120,8523422700980246069390),(1121,279803768576604364068803043350),(1123,3793243927188003799253202512371734),(1124,19647258394216945615552526),(1125,896294398756134961),(1126,932341340871843994),(1127,824251651280019604),(1128,3514721),(1129,747675611052908593),(1130,29319845686888028321480733),(1131,3481935),(1132,24181431311148993462222862),(1133,3449143),(1134,1292586425543950368),(1135,83565098557465),(1136,1040449725382910154),(1137,13893214362),(1138,10604445729),(1139,3383607),(1140,4280113030251879383062),(1141,4280040977605979471904),(1142,11843201539279130247199),(1143,2398324453952576544793),(1144,2810167),(1145,195611453197918226425913270294),(1146,1292580927314640918),(1147,26599578080260235488083990),(1148,3383639),(1149,3088727),(1150,2547999),(1151,1396207697464320050),(1152,1292563332980850710),(1153,3547439),(1154,26599578134329822517215302),(1155,116560246309013),(1156,34155954870285056675676185),(1157,1040432131183337622),(1158,15302631624),(1159,117659958714422),(1160,2892119),(1161,932341891634380959),(1162,14315123807345938333762),(1163,29319845722916825407553568),(1164,102815008735374),(1165,8670811988390934077609),(1166,1062978718233223343),(1167,932341340804694166),(1168,1094504467595583658),(1169,19647258394225192422604814),(1170,3383631),(1171,29319698112943136232964110),(1172,34155733468823776454246414),(1173,2941271),(1174,23879015370789649801011222),(1175,103366643826845),(1176,1044962120432017583),(1177,1040432130981970062),(1178,8486340029205837258813),(1179,8929061886975671803965),(1180,1612350795918393382),(1181,19647110820264355939139598),(1182,15369650290),(1183,14508844000472858901004302),(1184,8486340030308973068315),(1185,8670992143371077992590),(1186,3481969),(1187,819708463931842614),(1188,14295900304),(1189,127007553347726),(1190,11806208971939372072977),(1191,716158662750707862),(1192,12416630957),(1193,128656954998938),(1194,7933032294136094572686),(1195,1026938926702100680),(1196,103366643761203),(1197,118211393175694),(1198,65289669010057027776749704),(1199,113808983597127),(1200,102816753819802),(1201,9664077871),(1202,4949452671064026619587861047271456),(1203,247607957051759260403119570954),(1204,117570471175457090184601610),(1205,1693416687716180024),(1206,6862832853051513225232),(1207,1693417238075727897),(1208,6789163015433742418073),(1209,129207180583113),(1210,19647258394225192691040270),(1211,3837319114888812216342),(1212,1053944579131490446),(1213,96720965453179301778620448),(1214,124526259304315772796862496),(1215,101716705263788),(1216,122406174417886809864421391),(1217,120960373448863),(1218,111611974221965),(1219,113254932619319),(1220,13208332681418425950255),(1221,113810192195734),(1222,134706416500947),(1223,62870562861605474578579596),(1224,129206509420686),(1225,1445691218205229094),(1226,579418809022215563668775616648),(1227,1441187618577842208),(1228,927784408285929501),(1229,1693415589211209784),(1230,1508768004556062768),(1231,86864707313694),(1232,8671010157771131052174),(1233,86865244250142),(1234,125358420082888),(1235,1103514964042612886),(1236,279794095952431733781381193750),(1237,19647258430258388293386262),(1238,13577452218725958287407),(1239,96218677321870),(1240,15532626937756841943095),(1241,932356186829086879),(1242,102816283967647),(1243,206724628414520),(1244,129206710821018),(1245,206723823108152),(1246,95667175825457),(1247,79169199677487),(1248,1058460275534323857),(1249,113810661957786),(1250,972895730905194646),(1251,950371132476932238),(1252,133605092835482),(1253,3449191),(1254,1040449725315760270),(1255,968389380955103382),(1256,14430126247),(1257,8412710711340798935190),(1258,936862535503962271),(1259,114363102478503),(1260,87420771614784),(1261,91269531901977),(1262,118211594543254),(1263,12416557208),(1264,1693417237404647449),(1265,130872049396638320183951382),(1266,1094477526070509718),(1267,1094477526070542490),(1268,12987016787981636993041),(1269,963870386419859479),(1270,133605160050838),(1271,15772262554),(1272,133605831123098),(1273,129206576603334),(1274,12986944727638752886809),(1275,118211594494102),(1276,19647110851799450076315670),(1277,6715263390866586460175),(1278,6715398548333900587023),(1279,13960339661),(1280,118211660873787),(1281,26599578134303431016529942),(1282,121508585685146),(1283,14094540954),(1284,10551929440923711389721),(1285,1089973926376087722),(1286,127007620407462),(1287,1099011915513651410),(1288,1053963273178300620),(1289,16926990841650492131688462),(1290,1544778107864006670),(1291,103366643826847),(1292,12618036865563303231567),(1293,34155733486843123370377230),(1294,1544788004408262688),(1295,29319698144468883111936022),(1296,29319698112917294823981070),(1297,23879015370781403396653070),(1298,1040449725517127830),(1299,15772434637),(1300,129207784562893),(1301,788217356233130129),(1302,1099011914909311159),(1303,1585320400987488288),(1304,127008761307319),(1305,87971601817742),(1306,122105197422654854925770786),(1307,29319698112943136233275424),(1308,1544765462205054998),(1309,26599578080273431238426646),(1310,102816485294234),(1311,26296202859679909463449626),(1312,16926990841650492131721238),(1313,14508844018487257410486286),(1314,26599578134303431016497166),(1315,29319698112917294823981078),(1316,13577312604388730871887),(1317,26599578080272879938953242),(1318,133605495554226),(1319,133605831123154),(1320,1585320400450560032),(1321,127008090284182),(1322,1860102650487038022),(1323,133053592027315),(1325,12282306713),(1326,8486213898727913283599),(1327,129206173704365),(1328,15369224225),(1329,129206576603281),(1330,29319661219450040407744537),(1332,14497276114),(1333,1094503917570941109),(1334,13960339658),(1335,127558852665527),(1336,34156139369260888311283782),(1337,15503999081),(1338,972886933268275348),(1339,111225344855148633803726895),(1340,1094477526137757874),(1341,411078048925822023393198867443441444667426),(1342,8670996659617572446408),(1343,10551929453568162258970),(1344,1950141653927059482),(1345,2292159902540120177943358770577479),(1346,289712427268365160154757873716),(1347,1612350795918622790),(1348,824256049930616982),(1349,61056435924611024069853206),(1350,133606435258599),(1351,15571149026),(1352,127008761307311),(1353,13960339623),(1354,133604756594787),(1355,1094477526137757862),(1356,61146779980865764650456421484267634754),(1357,4280113052794082689056),(1358,127008761389254),(1359,4908625403732359422215206635520022),(1360,118208238706833),(1361,1089973926376063130),(1362,29319845686895725909688352),(1363,29319845686895725909377038),(1364,24181431293125797785845777),(1365,3579060207452397232153),(1366,11437373169657520209951),(1367,63169953139549035506647062),(1368,3837319119836950233120),(1369,1657439569421598768),(1370,1058448729051619470),(1371,1040450275608510671),(1372,127007553347729),(1373,4280040977605979275289),(1374,10551893412126692425745),(1375,100953866267494516076961806),(1376,96768768680078),(1377,13825605713),(1378,8929061902373466005673),(1379,8296213655892576140887563882962958),(1380,1292595222710714416),(1381,15638003897),(1382,34155954829744963448070176),(1383,534854176828936409132123234440),(1384,12550750365),(1385,127000640020519),(1387,1288108110657085466),(1388,13577312603837364265008),(1389,11142189240628413808657),(1390,128107132076235),(1391,127008023134358),(1392,133605831155925),(1393,1441187618913443872),(1396,12618009843415447429145),(1397,2271889873848535090615370587144226),(1398,120959836577951),(1399,127008761258150),(1400,1044962120431952041),(1401,15532676481198953259030),(1402,1967611635298214628990811881299983),(1403,116012437069979),(1404,8929278076804780114079),(1405,86446313615642172389064735),(1406,96722994613019821327376416),(1407,14764564507),(1408,14764630091),(1409,10552235715936553009183),(1410,34155991687204313848217632),(1411,1441205211435073561),(1412,118211594076303),(1413,819740898450939932),(1414,11806208971389616259089),(1415,113652309221987349571502152),(1416,12416606375),(1417,2744641),(1418,10588822942266880737311),(1419,1058449279075868826),(1420,118761685852343),(1421,827042477460455760500823244872),(1422,1441249191900151840),(1423,1067478470241165512),(1424,1094504467595583690),(1425,8412557571358597644445),(1426,133605831139541),(1427,133605830860978),(1428,1504253408134668358),(1429,1012735900393213761054998544402),(1430,103375628089503363965288518),(1431,465561775529117575319551556915063255744546),(1432,130305953980587),(1433,1094503917571219669),(1434,30226576963107594317611036),(1435,6493965560761608634401),(1436,289712427268365146958739079202),(1437,127008023134361),(1438,100957481266335730660638790),(1439,7564079388915934544008),(1440,127008023134391),(1441,12654903332112488210463),(1442,16309223639),(1444,127008090284191),(1445,127008761258167),(1446,1040455771018805398),(1447,109413152407694),(1448,129205167055005),(1449,127005875388566),(1450,127008761110687),(1451,11806699912678475235360),(1452,1044962122311000233),(1454,1089973376687325334),(1455,102815746203675),(1456,1089998115900416159),(1457,1062978719843836079),(1458,827009236169709322316370542671),(1459,127008090284215),(1460,1950076232918024206),(1461,1089992070465749194),(1462,8929070911221921120426),(1463,65288746528717261354746001),(1464,1094475326912929942),(1465,936862535235526815),(1466,10551785325185745502233),(1467,1026935627563204762),(1468,515036254908655010448426500232),(1469,1094478076094898330),(1470,103366643761311),(1471,53199119357155448965939336),(1472,133603213639863),(1473,6493907013966452818001),(1474,932332544577454225),(1475,963869287847886937),(1476,129207180632271),(1477,1089992070465708237),(1478,1589895470011703334),(1479,1058470170803519662),(1480,127007486197935),(1481,113811266068646),(1482,1932165742687092768),(1483,4169428079803187527718),(1484,1026931779137937562),(1485,846849518089030855946956030024),(1486,1062970472500002995),(1487,1040428282691272873),(1489,123616834470152191827386402),(1490,15772287183),(1491,8523422699330978586766),(1492,97318390079534),(1493,10551929453568162258958),(1494,134156727894231),(1495,127004733939783),(1496,10671562897),(1497,13245271208861257801798),(1498,113947088066166841755746318),(1499,968388282987135121),(1500,118211460325521),(1501,125358420066458),(1503,69823804902827259978784790),(1504,1026940026146586778),(1505,1094498968359354550),(1506,19647258394216945615585294),(1507,133605831139506),(1508,71946493676246668789299004826024402958),(1509,1094498968694898870),(1510,1040432681274695830),(1511,977382834770772112),(1512,129205167022126),(1513,11806208973588706598929),(1514,118211795869846),(1515,52780920610863),(1516,102815075917981),(1518,1058471270650429582),(1519,73450766964290252902662348),(1520,129207784562858),(1521,129206173646957),(1522,11031603344631304355874),(1524,96768164479022),(1525,133053390503966),(1526,19647258394225192691089440),(1527,1044962121573064870),(1528,128107534688406),(1530,968385533603700886),(1531,15503999119),(1532,34154552751084675411476494),(1533,57128054056024804384047118),(1534,118210788769881),(1535,13557293213),(1536,127008760971415),(1537,129206173147179),(1538,1693488157649854552),(1539,101167352037535),(1540,133055739773139),(1541,1035927976296177703),(1542,1094500067468443802),(1543,127007553347743),(1544,9039300948623043788832),(1545,4178636939804741314811721683304474),(1546,927828394320977935),(1547,12322888959833724805134),(1548,127007485984943),(1549,34155733468823776722681870),(1550,12617969311018801094687),(1551,118209782366383),(1552,7600896314770914394139),(1554,26296202859679909463449614),(1555,12322934001327489499150),(1556,100953792367898544210264078),(1557,113254932553775),(1558,279805884750272098667825020966),(1559,927828388952268815),(1560,1089970077414260850),(1561,1089973376486047912),(1562,96218006151321),(1563,11812593834),(1565,810742502202261534),(1566,604188189827517859368984289455),(1567,6899893027719043416128),(1568,98967590600768),(1569,100617260753049),(1570,1040445325658235025),(1571,1094503917571063974),(1572,1035945575864393792),(1573,1094503917638443174),(1574,13872474023115677769815),(1575,833266547921461360),(1576,130307833036971),(1577,8194885795656261540338457639125021),(1579,837765749569536142),(1580,11812552750),(1581,129207784300717),(1582,842269349196808334),(1583,113256207884305),(1584,702645111263797276),(1585,1914087023149891622),(1586,4169428084750050074641),(1587,968390482211307670),(1588,118209245339802),(1589,118210050777247),(1590,14430126223),(1591,12986944725439192760337),(1592,8929070911221921120410),(1593,8929070911222122463386),(1594,7600878270131204579382),(1595,53199082463666751791022216),(1596,1441187617638187025),(1597,1058470170803527855),(1598,15504023778),(1599,4169450602747650056209),(1600,11806208971389213605905),(1601,127008761053359),(1602,96768768680081),(1604,65288746528713412862705809),(1605,1657386792527913008),(1606,13577312604388663500847),(1607,126456320385126),(1608,133056611729438),(1610,120960373448861),(1611,133605092925618),(1612,1094503917571219657),(1613,255041945181199821217651351566),(1614,14362542169),(1615,15638044840),(1616,711652310518538270),(1617,7896134288640320413774),(1618,842268248410013742),(1620,10335526995),(1621,10738720922),(1622,927841585306673206),(1623,86871888822305),(1624,7600878300365559554063),(1625,12987016787981637378080),(1626,1089973376687399062),(1627,7600761199081552486428),(1628,108202698242195238399959087),(1629,133056343523430),(1630,702614872478982169),(1631,127008760987814),(1632,8929291613443661979830),(1633,8707921672960638042284),(1634,1058448728514674833),(1635,101167352111263),(1636,927820695659610193),(1637,114363102257303),(1639,1053968764226060393),(1640,13577312601639481630737),(1641,12617969311017995788313),(1642,124806650757288),(1643,8412557571359201657000),(1644,1693417239149862968),(1645,129205167063215),(1646,15089733908563597959195),(1647,1884256),(1648,1058448728514478119),(1649,3579060206902842753046),(1650,1094478076094898346),(1651,13356171447),(1652,8412557571909225906343),(1653,113811198918822),(1654,127558852731046),(1655,1053969871388991654),(1656,12349530255),(1657,100617059385495),(1658,1585320401323089952),(1659,1040432681274720431),(1661,118209849516198),(1662,8486430102296889712670),(1663,468422193693638681),(1664,8375664084311025746090),(1665,113259362132049),(1666,102816485359770),(1667,1053941280395296874),(1669,8486430115490425069607),(1670,12987449133545864831007),(1672,8929151952371149299727),(1673,15704998003),(1674,133604018970807),(1675,133603213631631),(1676,98967590600800),(1677,1094500068206264470),(1678,133605092892873),(1679,12322780866295170981919),(1680,100949106358957323512569887),(1681,11437373169657520111647),(1682,411077715929231053555777641852316439298066),(1683,26296534923593984359268377),(1684,1058442131310518414),(1685,842269349196734606),(1686,100065759207481),(1687,10201014327),(1688,747805852612901954708832616486),(1689,12550668447),(1690,127005942538393),(1691,1040432681274704047),(1692,10551893420373096783894),(1693,127008761110703),(1694,86441406191725022686732313),(1695,824254950418817166),(1696,35365286378646173804355594),(1698,31074314831330990329219108196030078990),(1699,26599578134316075467399182),(1700,133056612122702),(1701,8633923006042299809964),(1703,819734301381173264),(1704,13023694080254446665745),(1706,101716571005079),(1707,16242262080),(1708,927820692370874383),(1709,133056612319334),(1712,91281500151093737711550502),(1713,279803768724178326555694850080),(1714,1697973063901700118),(1715,123314123386407213708361757),(1716,86744596958403450326351904),(1717,11806208971939774726173),(1718,1585388571379499040),(1719,133056612188246),(1720,100616455241785),(1721,73148646126795143645651115),(1722,960671696029296936800586317853),(1723,240186664156269352916145717279),(1724,55617266144289887205113992),(1725,8117382631936224346265),(1726,34456821103986127669518346),(1727,106691651544554202632413198),(1728,85771571437601),(1729,128658095661223),(1730,68623707732133345900019043124610875426),(1731,13872419971122982297655),(1732,13208332681419566997542),(1733,927841584031473721),(1735,534845109737661303627906728072),(1736,10604478497),(1737,12483125312),(1738,12483190848),(1739,1026919682966642856),(1740,1053944579467083944),(1741,16242262202),(1742,128656686399566),(1743,13873005512194010202168),(1744,13872987473606244515896),(1745,128655343992862),(1746,7600896314764337471503),(1747,128655344189494),(1748,83570400698401),(1749,12483125344),(1750,711652310518341665),(1751,98967590600816),(1752,1035889492785487943),(1753,927825092632322126),(1754,15704997952),(1755,126451421356096),(1756,837753100084912186),(1757,12987435652984156684320),(1758,113260301500449),(1759,15704998000),(1761,129206509420625),(1762,128658297012326),(1763,1049452525919731854),(1764,8966158069548157657238),(1765,1026938926433222801),(1766,119310770569368),(1767,1040449725315760209),(1768,8929151952371149709393),(1769,279803768576604378913216659487),(1770,12483190896),(1771,13577312604388730609711),(1772,1040450275608486038),(1773,118211661480048),(1774,69823878775441777262977166),(1775,1855545175863590960),(1776,34155991763778151293124625),(1777,1040455771018895529),(1778,702640713217220636),(1779,891791900586811473),(1780,127005942538399),(1781,100616052662417),(1783,128654740144299),(1784,129206508961863),(1785,102264246001680),(1787,8929282598548227899470),(1788,102264782872600),(1790,128655343943704),(1791,113811735707807),(1792,1053959973032362073),(1793,1035945572240769113),(1794,16241868912),(1795,14362214489),(1796,15704260667),(1797,15704997984),(1798,12987016787981636984849),(1799,34155954829744962843967513),(1801,837753100084658209),(1802,6899884020519587233856),(1803,134155184078957),(1804,73753109063622956552773786),(1805,463043377573595008880301309966),(1806,255044967790932805512935850016),(1807,34155991763778153507848224),(1808,16241868864),(1809,115458788040793),(1810,100617260548153),(1811,34154552733070276633559054),(1812,133056611680280),(1813,113262180851790),(1814,128649974259743),(1815,14094147738),(1816,1035914782559707169),(1817,66497856869826268782346380),(1818,824246153520562329),(1820,851282596235411485),(1821,13556752467),(1823,8412670175095660576910),(1824,8929282591399792197774),(1825,1053956124741918895),(1826,391234995395751154465420607518),(1827,68915671633582329186009230),(1828,968376736504078478),(1829,1089989319606001823),(1830,34155991687204313848086545),(1831,968370137823649937),(1832,927825092095434830),(1833,684626315714240545),(1834,113810192195737),(1835,1053967121334788255),(1836,15975173134247602159645),(1837,15680241426590918516753),(1839,53499136950526345413591072),(1840,129208120107150),(1841,15772459210),(1842,12215058489),(1843,14497276047),(1844,711654512695713825),(1845,113259361976353),(1846,128653464518689),(1848,93469629595694),(1849,128653061865505),(1850,1026938926232314009),(1851,1892581),(1852,16926990787607296603275286),(1853,927828391167139870),(1855,11806425149670160793647),(1856,127008090284185),(1857,8633859946850014077069),(1859,127008761372847),(1860,86441110935733452277014553),(1861,1058456975590146147),(1862,96722736381154319414001696),(1863,10551893430268634284049),(1864,1035927977369919527),(1865,279798327561762279809043578897),(1866,8377647825138995449960361045000223),(1867,5313130711024602046502),(1868,195611453197918226425913270297),(1869,96768432914478),(1870,85769423691809),(1871,819741997962543137),(1872,4746653345615912741081569512849440),(1873,510079051633395754579089604622),(1875,4665484102188652763256395961466894),(1876,10551893412126692392977),(1878,716156463458951214),(1879,96722588789153246367678496),(1880,12322785372643577421855),(1881,114912791191752),(1882,10588940058398791647246),(1883,13873000935474913091639),(1884,1089971173032730681),(1885,16241279009),(1889,1058448728514699406),(1890,101167352111254),(1891,846824436014648203379881992214),(1892,11843318655411645177888),(1895,26297162157915291007500302),(1896,12323321301549594304543),(1897,1360182748199043086),(1898,99517681991824),(1899,819738700904136727),(1901,1058448727910498350),(1902,4624934146725851011709847447265294),(1903,4624934146725851007201300017569806),(1904,11806753962473153822752),(1905,529526884168629542562048714466003387629583),(1906,34155991687204313848209440),(1907,113261912113209),(1909,1010262438977979510750339252296),(1911,127558852329543),(1912,86744596958407848372928544),(1913,15237366406848918536209),(1915,12987016787981905428497),(1916,129206375112879),(1917,127007485976746),(1918,7305658334849832984718),(1919,1012721392766666868564733173774),(1920,13208904646819318382656),(1921,123314123386405015691821122),(1922,113647513365766309310562358),(1923,15054083459546891345990),(1924,1058448728514551950),(1925,7637843861508300521614),(1926,113647513365787751465287734),(1927,102266796138550),(1928,11142342363015744405542),(1929,119311039037584),(1930,1089985472926007438),(1931,599232802117798418224710410263),(1932,1000285777286429109445917474850),(1933,160950038534037874867708354574),(1934,23878683279857277890461727),(1935,4219246330294658387534535309074577),(1936,34155069282443334821085215),(1938,279794096099992167325771186190),(1940,29319698144469983294652438),(1943,13557522589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ce03380c5028d 0x1c141f18c91020a 0x366c014857305da 0x108e211872287c7) (w 0x12a21eac04b07a9 0x12444aa80451706 0x2c448a87d90736 0x4d4771804700ae)) (q (w 0x1d6c3fe80f1026e 0xbac3c687230f92 0x355c21183e30076 0xc34683802b061e) (w 0xbb43828d9b0612 0x1aea015c0290ae6 0x2344371802b04e6 0x18740d683d50b8a))) (q (q (w 0x11b42348c910c2a 0x1fcc57c868b08c2 0x108c1f1803b101e 0x1c8c175878d0072) (w 0xbec184830f1aae 0x1f243ad87fd1b36 0x113a015c0290ae6 0x18543ec885703aa)) (q (w 0x16bc44d853d035a 0xb1c0f28c911c5a 0x12ec3c68b6d15f2 0x8fc3f9802b1b36) (w 0x15cc4078d570076 0x372c37140398052 0x7546ad8cd101ae 0x1fcc40787ff0976)))) (q (q (q (w 0x34e20eac0290ae6 0x2f22175c6cd0162 0x1a7406b85a9008e 0x1d6c3fe87ff03aa) (w 0x203c6ab823f0f92 0x75601485731c5a 0x8fc1ed8d6905d5 0x356c0dd84e285d7)) (q (w 0x203c25d84eb09da 0xee2176c0290ae6 0x378470f86e307a2 0x7546b7846105da) (w 0x1fcc71682eb0fb2 0x15cc4078d57047e 0x8442c541d58052 0x260c17a84bf03ea))) (q (q (w 0x754648810516fa 0xac6cd803b0072 0x19c06881468073 0xebc2934211820a) (w 0x12240f584bf0b16 0xbae17b82f5090e 0x341c1598d550575 0xbb60da81eb05e2)) (q (w 0x33c41ed82bd1609 0x33ac11882331a92 0x324471682ed186e 0x356c27681b50422) (w 0x203c6ab84bb1a76 0xbac01485730fe6 0xbb66cd802b0072 0x13e46a484af1d41))))) (q (q (q (q (w 0x1ffc4d3858b1982 0xb1c2d781ad1d0e 0x40c6c8878d1922 0x203c6ab87f3020a) (w 0xe417584bb05da 0xa42b98d9b0056 0x20241278de68737 0x33400a800d0832)) (q (w 0x341c0d68e870736 0x324416381eb0b5e 0x4146c8878d16da 0xe4175810305da) (w 0x355c0158d9b0976 0xa42b987f3101e 0xbb677881348073 0xbd423780b701e2))) (q (q (w 0x366c73a82731c52 0x1ffc48684970056 0x1e3416385af035a 0xe424d872302ce) (w 0x15cc4078d570fe6 0x414638439b8052 0xac6cd839b1922 0x1b8c12586748737)) (q (w 0x203c035805d1a92 0x126c3918167091a 0x355c01485730fe6 0x35c64e86c4875f) (w 0x93c7628a5b0dc6 0x391c11882331b2e 0x13b40da83af045e 0x12ec1cd8d3b1ab6)))) (q (q (q (w 0x59c4078d9b0ffe 0x1fcc01c849b0e46 0xe6e6ab80290ae6 0x446b9820505b1) (w 0x51c3cf818d19e2 0xbd408280d103ea 0x754648810516fa 0x125c0158d9b0ffe)) (q (w 0x7561cd803b0072 0x22540cd8aef1ab5 0x226c30a8857043e 0x1e345b682c703ca) (w 0xe6c01d823f03aa 0x243424d872302ce 0x366c3ff84bb0072 0x1fcc4078d570056))) (q (q (w 0x324201cc0290ae6 0x366c0a4815d1a66 0xa42b987f31aae 0x8fc1cf8d4a83ab) (w 0x203c0158d9b0436 0xa42b9878d0326 0x134c1b48a82840b 0x2c146c385710746)) (q (w 0x13b464585370ab6 0x66c65f8d5b1b3e 0x203c3fe84bb04ea 0x18644248615104e) (w 0xb1c18f861b128a 0x32fa1cdc0290ae6 0xe6c29d8d9f0372 0x12ec18f86191092)))))) (q (q (q (q (q (w 0x1e34163818f0fe6 0x81401d80290ae6 0x2dc714439b9aae 0x66c2d48e79095e) (w 0x1742d7822f035a 0x3c40828c910832 0x1e3416387f30ffe 0x8cc407824b0dc6)) (q (w 0x366c01485730736 0xe40ea82050076 0x3ac0bc439f9aae 0x51c0438083103e) (w 0x106402e80450046 0xa3c24b890d0936 0xe7c17a82eb12c2 0xe6c119824b0dc6))) (q (q (w 0x366c3ff82050076 0x15cc4078d570056 0x75401c81930052 0xaf47788a08840b) (w 0xacc6b78e29193a 0x32440da8c1f1886 0xbd46a580f1020a 0x64c0ea820504d2)) (q (w 0x355c40787f30072 0xac01485731b36 0x37c089831a8053 0xe60da803a8057) (w 0x224043801f02f1 0x92c5648abc8113 0x81653c802883ab 0x1bd43d688a91061)))) (q (q (q (w 0x171432c86150636 0xe6e15e81350b92 0x23e44248ec70add 0xc6c30a861908ce) (w 0xe6c37587370e62 0xa417d82bd195e 0x32c0688103040a 0x33944f380f101ae)) (q (w 0x149a1cdc0b10052 0x30f4498858b193e 0x158c59381f5096e 0x34540c78193032e) (w 0x195c723439f8052 0x7d41d7c22f03ae 0xa468b8205055a 0x277c1cd82ef073e))) (q (q (w 0xeba1cfc0cb040a 0x2dec4b086bb041a 0xab40148d17073e 0x3512106c39b040a) (w 0x13b442642ad80ae 0xab6156873f0e86 0x1ee423083db10bd 0x6b459b82ad0f5e)) (q (w 0x33940f28def041e 0x240cc803b061a 0x46c68b81b50376 0x19045e38559099a) (w 0x66c15e8d830aa6 0xa410689e503a6 0x8341498105040a 0x35944f042058052))))) (q (q (q (q (w 0xa22106c5590aae 0x1e743d2879b02da 0x39cc144420f8f2a 0x1ff43e4880f0fe6) (w 0x6dc01d820f0aee 0x35470080b10a6a 0xad40638dfd1b6a 0x83e10280290566)) (q (w 0x83c25b820d0aa5 0x6b46fe8e0105a2 0xad405880d5018e 0x83610280291b6a) (w 0x74c16c8d83164d 0x83e06d820d0052 0x83e10780d10575 0x6b42308e090f31))) (q (q (w 0xa422c8b45055b 0x102c26e84b68737 0x360c2ab439f978e 0x360c2a943af8052) (w 0x23e4355856f0ab2 0xaec1cd820d057a 0x8141078dfd018e 0x31c5a943b98052)) (q (w 0x187c0da8b5687ab 0x262c35a814902ea 0xd0c2ac8d9d0ade 0xf5425b8dc50aa6) (w 0xebc1fd83b9087a 0xaec1cd839f035a 0x36d41078dfd018e 0x83415e82050052)))) (q (q (q (w 0x1d2c3ca85be841b 0x37c170802f0216 0x16f418d8139011e 0x10fc32f861f0b9e) (w 0x83e05c81551406 0xbc085874b0b7d 0x4e404780df05c2 0x1ad42e785bd026a)) (q (w 0x15542ac856f11d6 0x2e410783fb064a 0x8346d181550052 0x35c15d439b840a) (w 0xa5c16c81d3073f 0xe6c0d6840b0aaa 0x8146fe80291b6a 0x2d140144297857a))) (q (q (w 0xa5c22c8e0105b3 0xb441cd4297840a 0x36d46fe87831c02 0x226c6df439b840a) (w 0xc7c1198d370076 0x15642b786b50c3e 0xb6425b855508b2 0xb441cd8bc70816)) (q (w 0x368c0148db502aa 0xa5c1028dfd041a 0x15842048554852f 0xe6e24d8d9085b3) (w 0x36d4716815d1b55 0x1b442bb86e2875f 0xd3456b83cc8773 0xd362438a1101e2))))))) (q (q (q (q (q (q (w 0xa5c0658d830575 0xf8e621829687ab 0x36fa211caff0785 0x36fa227c6651966) (w 0x3c424483891ba6 0x15c22785c5026e 0x154c70582ad0afa 0x368c01483d5178e)) (q (w 0xf8c01d8205041a 0x113e712856e87c7 0x217c1e88a930575 0x382c2ac88a5057a) (w 0x2c41f18d9d055a 0xa41ea8bc70aa6 0x1aac22743e3840a 0x1564156843f11f2))) (q (q (w 0x1e0c2ab83fb0aa6 0x81401483d5178e 0xab479443d587c6 0xf521f1c7831c16) (w 0x368c1d782970196 0xa2102c205041a 0xebc6d1420d85b2 0x37f45d883b8852f)) (q (w 0xebc0b6816f1b46 0x1c8a1d7ce0b1b6a 0xe621eac7110aee 0x24ba227c041170a) (w 0x34cc6c844af861e 0xebe1d78149095e 0xc4225fc0db11bd 0x554056431182ea)))) (q (q (q (w 0x134e0ac85aa815b 0x1b1a26ec3371021 0x1304575415b82b6 0x4760bb811c89c7) (w 0xff2157c2f1055d 0xf7c0ea43fd864a 0xae0af802a83ab 0x72055c15d0155)) (q (w 0x11bc144401d809e 0x13e64868edc8513 0x48a293c1f10459 0x56474941238662) (w 0x7560ac81d48a6f 0x7215bc381056d 0x8f45e2401d82ca 0xd7425b43818096))) (q (q (w 0x2c42058bc708ae 0xa453f8135035a 0x11644db45ab875e 0x16be2058b450aaa) (w 0x69427a88c3068d 0x100c04e82a709a2 0x178c34486510c5e 0x359c315832b122a)) (q (w 0xd9425384910822 0x178e22c8cb289eb 0xbc5568d410add 0x195e0358ac08ca3) (w 0xc6c61f824f02f9 0x327421f865f0c3e 0x341421a83af045e 0x81473282fb05f2))))) (q (q (q (q (w 0x15fc2aa83fb05ea 0x50c17a80770052 0x19c0a380130162 0x107c04885fc80ef) (w 0x183c06f82a304fa 0x16f423380bb0596 0x23e4355865f0c0e 0x1de08280768bfb)) (q (w 0x285c17c830d03e9 0x1de03b81f5820a 0x1dc082843303e9 0x7d6080894e80ef) (w 0xee4333c9e91b7d 0x3ac0ba84591c16 0x19d606280af12e2 0x2ffc093844f0ed1))) (q (q (w 0x113e080849b02e2 0x32aa33ac18d0cea 0x1a2618a810102e2 0xc7c30e88d10cea) (w 0x19d60c6823303ae 0x113a344c18d0d11 0x2344637444f831a 0x2c34034861d1b3a)) (q (w 0x3c7c1bb83b90032 0x314705851f08ea 0x74c61a803b031a 0x11d21bbc45912e2) (w 0xebc074837706fa 0x83406282051b4e 0x19c0d5822886ef 0x187446886668d77)))) (q (q (q (w 0x1aec01d86c7961a 0x5d470582ad0772 0x1a2422780af06ee 0xebc0c681f70cea) (w 0x8146d382c7041a 0xab436383b886ef 0x32aa227c1751c16 0x39c05786758202)) (q (w 0x36fa227c0c5089e 0x36746e28343172e 0x645b9819b0372 0x3ac23a837b06fa) (w 0x19c0fa80af055a 0xea1bdc0c5086a 0xddc16b837b089e 0xb1c1068435075e))) (q (q (w 0xdde10280771b4e 0x187446886671c15 0xc7c1258dbe86f7 0xddc00f83b906f6) (w 0x8146d382c7075e 0xdde21a8077055a 0xbec1dc837b0635 0xa42b1858b1762)) (q (w 0x36721bdc197121a 0x2b344b28dc5181e 0x28ac12b8c36889f 0xed4705844f0076) (w 0x243419c8dbf06f6 0x369c16380c5075e 0x158c0cb818f040a 0xdee0c981f70052)))))) (q (q (q (q (q (w 0x113e01d8a2b0da1 0xc7c44d86b90496 0xf5465986710c3e 0xe666ce839917fe) (w 0x226c11989130075 0x18ac0e24667863e 0x12ac190841b0742 0x10f4262856f094e)) (q (w 0x23e442488d11166 0x185430c861d11ce 0xd3c00c819b0cce 0x36fc705839900d2) (w 0xdec196835f004e 0x158c0fb855507f6 0xb1c15683770326 0x10d41d78029041a))) (q (q (w 0x31403b82051b4e 0xac08083d4841b 0x123430f85bd090e 0x1b0c42d86b507f6) (w 0xae16280bb13c2 0x181c18d82dd0545 0x10fc32f85fd0c3e 0xac2ac855507f6)) (q (w 0x2ec1628e011c16 0xa429a820d1bfa 0x1dc6d38435075e 0x1e54315402b840a) (w 0xe8420d836b0316 0x5fc0e082dd04f6 0x129c262856f0ae2 0x199435582a50546)))) (q (q (q (w 0x10fc32f88f90c0e 0x804230843507c6 0xdde75683b8841b 0xdee3fe85770f39) (w 0x187c18d820d063d 0x1184163843f0cbe 0xe662bb8794841b 0x106c54243e38f92)) (q (w 0x129c25583610742 0x2124468843d0ade 0x185430c861d11f2 0xac6da44c588c2) (w 0x13b467f402b80ee 0x118442d40778342 0x83e233820e8ccf 0xebc1fd820d1c15))) (q (q (w 0x369c0158da30186 0xab2106cdb5040a 0x9ec4b34689886a 0x70404d802f02fe) (w 0xa941518c1d0402 0x23e418f8a7f1756 0x1aac30f85cf0c0e 0x1a24475856f0d6a)) (q (w 0xb1c10685550ab2 0xf8c1bd83af0052 0xac6d180c31b6a 0x335204dc2051b4e) (w 0x371a106c30d0612 0x22bc60c81db00d6 0x3c44bd468986b6 0x30c32f8a030c3e))))) (q (q (q (q (w 0x1dbc3c046bb983a 0x351a363c6bb0f1e 0x1b1e363877d185e 0x4e2012c02503c5) (w 0x93c1a241e39d6a 0x1ebc3b787388d9b 0x1c1621a84611c0e 0xec02b894709f1)) (q (w 0x92c1a286ce89f3 0x19c430f831d0466 0x12dc1d782051966 0x1e3c23080290aae) (w 0x17341d782c709f2 0x8140148555099a 0xcec5788e148e83 0x291c50f84eb01e2))) (q (q (w 0x11843dc83db1536 0xec46187b88f07 0x1df406187d98f06 0x12dc2ac83af0e82) (w 0x15542ab85cd08c2 0x1d0610280290136 0x1b3a3f3c9a30e59 0x3c466a86730d9a)) (q (w 0x13e417982f503d6 0x30c16387d889f3 0x1f9c3a082fb09f2 0xebc10285cd08c2) (w 0x26c2b184b70ab2 0x155c2aa84cd0056 0x173c69c44f98052 0x1e0c2b7803b0d6a)))) (q (q (q (w 0x1df43d780c308c2 0xdbc13d84e28e83 0x18542b6856f0636 0x5fc11a823f1092) (w 0x24ec61285c90b8a 0x30c02b8d3911e6 0x231c3668cd48f07 0x118470385370db6)) (q (w 0x2c0a366c0c3086a 0xbec35a82f50b9e 0xec36688eb0ade 0x217a366c4cf0f06) (w 0x1b344878785128e 0x217a366c4350e82 0x1b3439c84611cf6 0x15641d7820509f2))) (q (q (w 0x15542b18557096e 0xa4015809b0776 0x13e41968a1089f3 0x8d427144f98776) (w 0x15542be84f88d9b 0xbec17a44f98052 0x11fc502809a8e83 0x11843d7478389f2)) (q (w 0x1ff63288baa8fb3 0x110c2f083430349 0x23e42cb81891a46 0x60c04c86c111ce) (w 0xbec18d89ab0c2a 0x29fc01780f105ea 0x30c16d8d391756 0x62621a890e8133)))))))) (q (q (q (q (q (q (q (w 0x15c478281b9175d 0x19a447c8849087a 0x1e14659803b0cca 0xebc102878f0d8e) (w 0xfec1dd809b0056 0x10d4102890f09f2 0x185458e83448d8f 0x26429b85c50db6)) (q (w 0x1f0470387f10076 0x118414687050f5e 0xac21a83af0a6a 0xa427c83fb0136) (w 0x1ea204cc6c70186 0x1aac5d586510d76 0x197c47c85cf0c0e 0x30c04c8c1d1406))) (q (q (w 0xebc01485350d8e 0x13e41fd809b05b6 0xa3665987388133 0x22ba29bc6650e86) (w 0x25942b8803b09d6 0x217c33485591092 0x1d0c39c83db1966 0x23e421e833b19fa)) (q (w 0x1cc41fd83bb0a6e 0x14dc23087388a6f 0x13e401583af0132 0xb1c0c440998f06) (w 0xefc05f838c8313 0x1d044928ea90486 0x19c4332861f0b9e 0xf74339886101e2)))) (q (q (q (w 0x353c0c48785009a 0xb1c3c387490efe 0x6e402e8efc8313 0x2c43c5876f0076) (w 0x10f421f833b0686 0x1e3c659866511f2 0x1f9c3c681890f0a 0xebc04d83fb0056)) (q (w 0x26416384f91cca 0x10d4163890f040a 0x1ee20c4c2050132 0x307447c86651966) (w 0x6243be87af08c2 0x13e41fd80990fce 0x26601583af040a 0x15bc2b582c909e9))) (q (q (w 0x171442488db0cca 0x3c453f8a4b0b92 0x325424385590e26 0xebc29a83fb0aaa) (w 0x1df406187b10f52 0xa404d8461040a 0x199470687b88313 0x1df40c48c1d11f2)) (q (w 0x1ebc23086d3040a 0x30741fd8a4c8593 0x123467a866511f2 0xa43d784610592) (w 0xb26102877d075e 0x1104023833b0799 0x19942e788f91756 0x33d41f684610ce2))))) (q (q (q (q (w 0xebc24684950f5e 0x8143be80c30f66 0xe3616480990f56 0x6261c681890f5d) (w 0x2eac1f780470ec5 0x3c42e788e3181a 0xebc60e8a030cbe 0x8143be80c30f66)) (q (w 0xa404c87ab0592 0x20d20c4c7d90312 0x92c01d8b05115e 0xfb41bf86db0af6) (w 0x11c703876307a2 0x11842e683af1756 0x10d4102890f0186 0x17144be42c9869e))) (q (q (w 0x121c60684090592 0x26c0c483af11c6 0x81423080290b9a 0xdfe26883468593) (w 0x99c1bf809d0885 0x18cc35385f7082e 0x7040c5859b0b26 0xc6c18f827b060a)) (q (w 0x212432c8615013b 0x39e438d85c90b8a 0x3c40818a7f147e 0x243c2e680c30592) (w 0x14d410287ed0eaa 0x26416d8435075e 0x26c23284610312 0x11843f787d10052)))) (q (q (q (w 0x3bc457d42678132 0x1f4435d87db07f6 0xebc10287811b16 0x99c0c480990136) (w 0x15bc42c8a7e84f7 0x1554243855901e2 0xebc01486bb07f6 0xb2613381890136)) (q (w 0x217c19c83d10699 0x155c2ac8391096e 0x21d413d8555090a 0x1e3c778802905b2) (w 0x62413382050592 0xf4457b434d875e 0x15642bf885f05ea 0xe3655c86ce86ff))) (q (q (w 0x3baa27ac3d107ce 0x15c41818ba309e2 0x23e4424831b063e 0x19c433286690c3e) (w 0x12dc26784f510c2 0xd341fd837f0aa6 0x1d243c3878f0e1e 0x2641d782050592)) (q (w 0xa413d82670312 0xea1a6c09b095e 0xbcc0f2868914f6 0x1d2417d8317060a) (w 0x30621bfc4cf0f0e 0x1a2c18e803b0466 0x240c30f878f06fe 0x1e2c602855286ff)))))) (q (q (q (q (q (w 0x19a4424837f096e 0xb341d780290ce2 0x1e3c04d84af1616 0x38fa1bfc205058e) (w 0xf4436789ff00be 0x1e3c1bf84ab1c1a 0x21d416c834d058e 0x99c0c483af040a)) (q (w 0xb22133c02904f6 0x99c3c28189058e 0xc0c6ba4267840a 0x3d463c858d0486) (w 0x4e409b86cf017e 0x1dfc410804700be 0x293213dc7870e92 0x187c2e7827b08fa))) (q (q (w 0x1c3c4868cf50ce2 0xa43c487810f0a 0x62404c83af040a 0x9ee133849b091a) (w 0x1f042e786070ff9 0x30745018a8b0cbe 0x15541fd847f08fa 0xa429a856f0ab2)) (q (w 0x99c04d82db075e 0x62413d82c70186 0x17040178d7c8593 0xc6c5d58a7f155a) (w 0x187c2e7860711f2 0x14d416486b50d56 0xb6c21a83af0052 0x9ec16380c30136)))) (q (q (q (w 0xbc36042c98312 0x2eac53f8aad0606 0x187c2e786070636 0x208423e858885b3) (w 0x2eac53f804701e2 0x9ec04d83af0052 0xb2423087ef121a 0x274556434d84ce)) (q (w 0x171446d86151a46 0xd3416380c30b92 0x1c6c16c865f0d6a 0x11943f687c10eaa) (w 0xa429a82c908c2 0x26404d82db075e 0x9ec16382670936 0xb64338409d8312))) (q (q (w 0x1ef43e8871719ea 0x126c13d82c7013a 0x14d40c48267091a 0x26c16d83af0052) (w 0x264c18d409d8132 0x2e6c181827d09a2 0x1a941fd8b2d0abe 0x2cd42aa862f0c9e)) (q (w 0xdac2ac89150c56 0x15c42b783a10836 0x19c435a8cf50956 0xebc01485350cbe) (w 0x1ccc398872d0132 0xac04e87e70e76 0xfaa0c4c461040a 0x2e8c2cd864b1902))))) (q (q (q (q (w 0x123c1d08d670bae 0x99c1f2874284cf 0x1ccc3948cf50956 0x22ca133c4610e76) (w 0x2e6c06084d10cc6 0x3c1c1fd8365087e 0x15642cd85550c6a 0x21242b8856f0396)) (q (w 0x99c332866911f2 0x26c16d80290606 0x26439d87290e5a 0xc7c100860708c2) (w 0x1cc40c4861f0636 0x814015809d0fce 0x12bc3858739075e 0xae04d802b013a))) (q (q (w 0x155204cc21d1a45 0xc0447585590816 0xa401581ad075e 0x4d40588ade8137) (w 0x15642b786b50b9e 0x102c5e38555096e 0xa401581ad075e 0x6265a281ac813b)) (q (w 0x1164133c0290056 0x2cec25b409d813a 0x6b4732840b178e 0x9ee01482050056) (w 0x69213ec40b15bd 0x7042e885df13c6 0x1cec3948607054a 0xb24058827c8593)))) (q (q (q (w 0xb262678a170e5a 0x70406f80910b29 0x32415282a31bfa 0x368c3a5827d0162) (w 0xc7c1648da706f6 0xc1430f85bd0c0e 0x23ac35a82fb0606 0x11642ac809b0ade)) (q (w 0x2f1c1338555096e 0x6b41d785350816 0x27401482050056 0xd7454e409b84f6) (w 0x38bc1ea409d9692 0x12dc069827c8383 0xa401581ad178e 0x369c2d58da28593))) (q (q (w 0x16ac387434d840a 0x173c1a684af0e16 0x11642ac856f0d6a 0x6b420582670aaa) (w 0x9ec01482050056 0x3fa04dc09b0592 0xfb45dc40ff847a 0x33473285ae84f7)) (q (w 0xd742e484571092 0x102c50b87310b56 0xac0d68bc7096e 0x26c102877d0052) (w 0x6b420585550afe 0x216a164c0290056 0xb246da434d9cca 0x2c7c1e5409b8136))))))) (q (q (q (q (q (q (w 0x42c18d42c99042 0x187c2de80df0f5e 0x216c35a871b0dfa 0x116471783af0ade) (w 0x121c2468d1b0162 0x3c4503887510aa 0x15542ac82670136 0xa401581ad0816)) (q (w 0x99c50388551cca 0x21d404d80f10816 0xa4102802b035a 0x42e02786e48137) (w 0x8161a1859d182d 0x1fc2133ce130f35 0xb4437943659c62 0x2d640ed8b9e86f7))) (q (q (w 0xebe695803a86ff 0x1d0a1f5c1d11511 0x49c6c843ff87fe 0x22643bd44d18292) (w 0x1e3c16387b889eb 0x14de168885c89f3 0x1ed437a89090f71 0x31922aac7af0f56)) (q (w 0x1bac3a186cb0596 0x157e39c873f0e5a 0x22ea2b5ce450e7d 0x33222bdcc1512c6) (w 0x2a5a2c4c3bf184e 0x6a60d4891b03ae 0x383a2cac6ad0e71 0x1f5c3ed86f91b66)))) (q (q (q (w 0x1d0c02b87da8b3b 0x16be16589088b57 0x37aa2efc2c71355 0x302424545f782e6) (w 0x19fc49c46338912 0x4146da464b8782 0x194620480288c9f 0x1b41e58ccb138d)) (q (w 0x5f418782ea8cc7 0x25e44d9808108fa 0x247c4e180150832 0x25e2175c06d0cc6) (w 0xbac08284830d1a 0x38bc0be42eb80da 0x332c20c80810cff 0x193c48f88cd0866))) (q (q (w 0xe5c41089a48c9f 0x193e03687b30c9e 0x1a3600980151e15 0x10cc00a899105d5) (w 0xbae327806d123e 0x144c18a85490b15 0x95c5c583b5031e 0x25e462b808107f2)) (q (w 0xf3c1ac8017045e 0x120c23f86631042 0x1b408281010c9e 0x41434642eb85d6) (w 0x1b41758143028a 0x11fe6d887da85d7 0x15263c580c30e7d 0x65c0c881951865))))) (q (q (q (q (w 0x6ae0d5803a8c9f 0x10fc3c580bb0e05 0x58c36d46639432 0x1a366c0871b0f5e) (w 0x1a963dc83db0f55 0x1a32353c3db0f49 0xc8c31b46ad803e 0xc6a35dc3bd073a)) (q (w 0x326c40544c5898a 0x31d42a446c78fb6 0x33f421f843d183a 0x322c3eb4549887a) (w 0x2862382c53107b6 0x12123a0ccb31222 0x6642b185510a1a 0x10a2b1c5250996))) (q (q (w 0x5c4519476380d6 0x1f6616886ea8f07 0x62208bc369022d 0x30ea0c4c45908c2) (w 0x2dfa1b4c24d049e 0x305a3fec05d003e 0x9523ffc4ed133a 0x3c12404c3430186)) (q (w 0x90464d48118d52 0x265c3c64831809e 0xa743da48598f6e 0xa54074429d8f72) (w 0x2c5c01d429581da 0x218612c809a90bb 0x10ea44cc9990e2d 0x3b44273443b8b42)))) (q (q (q (w 0x1b940ac8bc8914b 0x1d7440087cb12c6 0x53c39248a98f72 0x8fc29848c58e86) (w 0x237e1688712918f 0xc6c2548117094d 0x170c30a8665063a 0x45e18085c70b8a)) (q (w 0x97a2e3c8df0dd1 0x14fc21f425f8182 0x26a46fc8f911ce 0x1422484c02904da) (w 0x2224299491186de 0x1d21b8c36f06e2 0x16c44688ef7021e 0x11c4228407587ce))) (q (q (w 0x59c37a410f880e 0x1c6a203c6e90dfa 0x28fc39c415f82be 0x25cc53e45b18f0a) (w 0x2e244b983389113 0x11c67087929227 0x181c2f682a504c2 0x1b4a130c0b70b9e)) (q (w 0x229c0e7891b80be 0x12ac1e887b90d4a 0x1df423782610ce2 0x98637a84bf1cca) (w 0x14ec0e780470941 0x12fc35a896f0d4a 0xdb420e44a187a2 0x4d407080df00a2)))))) (q (q (q (q (q (w 0x12842e785bd0bda 0x1ec425584a70742 0x12fc237874d0f52 0x26040e2436d816e) (w 0x23c151896f12d6 0x16f430388490bda 0xdb433886690b9e 0x12fc05b82610076)) (q (w 0x1bd4237874d0f52 0xa2130ce650efa 0x399a1b6c0d50526 0x335c0f78b23179e) (w 0x146c03c441d8f66 0x258c3d78c7f02fa 0x107416a86f50f72 0xae415d82930282))) (q (q (w 0x16c36980670076 0x22c400788b101aa 0x35fc254407986da 0x59610d81651032) (w 0x1ee40b2805b0da5 0x2ffc352848d0e26 0xeec02387af15da 0x59627f8db50712)) (q (w 0x1ee44b183df0ffd 0x13a41b6c7b50da6 0xec007801100b6 0x27643d6804700ce) (w 0x107425a836c883b 0x19c01d89d9008e 0x31b21b6c7ad00b6 0xdb61b6841d8816)))) (q (q (q (w 0x25cc51080f10801 0x12864f983d108b2 0x258c33589450539 0xe5c244848d0952) (w 0x12fe3d789f307a2 0x12fc07884611441 0xf4425088150f5a 0x17c4f987af0076)) (q (w 0x1cc43d9804700d6 0x3c0088c4706da 0x116440a87ac8943 0x172c46b8a21182e) (w 0x1cc402386a5026e 0x311c3d587b506da 0x12fe250800f0022 0x3c0c1c78a151431))) (q (q (w 0x118450c48198c7a 0xf4c60b86430cb2 0x1e4c3ba80fb1032 0x1ec445c877d13ca) (w 0x129a40cc74d0f52 0x173c3328139086e 0x12341e18649124a 0xfec24584870712)) (q (w 0x11c25f80f11032 0xdb4398800d09fe 0x31243d587b50f5a 0x3c0088c47083a) (w 0x4ea21bc7af0942 0x196c2e788d70846 0x305a211c4410cbe 0x128632d88d70d4a))))) (q (q (q (q (w 0x12fe3d587af0f5a 0x1ee46268a95150d 0xe2421d86b30d06 0x12fc50c83fb090a) (w 0x1eb422c8423025e 0x31243d587af0f6a 0x156466c87b8897f 0x158c21d858b0d66)) (q (w 0x12145b7811f0712 0x4bc1fd877d090e 0x11842118a190186 0x1ebc3da87ad0292) (w 0x3a462487ab1b22 0x17c25f80ed057a 0x23940a487311156 0x140088c47083a))) (q (q (w 0xdb4023800d001e 0x1ed43d684a1086e 0x22ac02f87ab0f5e 0xdb4623841d086e) (w 0x4be023800f0022 0x4ba211c2d31881 0xdb421b8d910936 0x144c3408518825f)) (q (w 0x10de0808e3486db 0x10ee5998c990671 0x34ac4848c850331 0x31409f44a18a4e) (w 0xe5c3db413f80b6 0x17c1e787bb0ae6 0x3ac6448422897f 0x269428984270a4a)))) (q (q (q (w 0x1bd43d983391226 0xf441e287af1556 0x12e43d6828314c6 0xd3c005801500be) (w 0x12fc014833b06b6 0x1e7c0828e20878b 0xf161e2873101a2 0x108e0a48dff11c9)) (q (w 0x12fe1dd811b1b25 0x1ecc1cb84091349 0x158e24f88828a4f 0xfb425f85270f6d) (w 0xf145d287b307de 0xf141dd811b1b6a 0x10242b18106878b 0x1e7a25fc32f17ba))) (q (q (w 0xfac12b452781a2 0x7b44c880150ac7 0x1ac0da8ceb045e 0x208c34941ed9b6a) (w 0xa744c887b509da 0x12b4710812f096a 0x29b41e889630f72 0x7b401d8623072e)) (q (w 0x1ac55a41ed9b6a 0x7944b182208d03 0x1ee240cc4b90a32 0x206453784eb135a) (w 0x4dc2e589450be2 0x4140a687310096 0x18cc1e880f10206 0xec1cb811b14da))))))))) (q (q (q (q (q (q (q (q (w 0x7b436983bb0d02 0x46c014414d878a 0xf140f6814d1033 0x1a04014414d8776) (w 0x2f220f6c3bb0236 0x149a1e2c23d0096 0xeec40c4527820a 0x4d405f819e8d03)) (q (w 0xc1448185cf1e22 0x1afc34e80510606 0x1b9440d85310626 0x1b5436c86c90dc2) (w 0x3fc28d803b0dba 0x144c28c81e505e2 0x3fe078803b0972 0x28344c88acb19e1))) (q (q (w 0x29b40dd835b14de 0xf4407f46d9872e 0x18cc0818e6914da 0x10c1fc40ff872e) (w 0x1d0c1b6804707f3 0x289c07f86cb047a 0x29b41e886d90972 0x7b401d8681072e)) (q (w 0x149c1dd811b029a 0x146417882ba81ff 0x18cc25c8017002a 0x46c1cb86d91322) (w 0x3a20f6c05f0776 0x37bc4ca46818842 0x20664eb82b88dbb 0xa21e4c3c9002a)))) (q (q (q (w 0x3fc1dd811b03da 0x7b6454874281ff 0x22aa411c4610879 0x2062453c1491bfe) (w 0x1fc21e4c3c9001a 0x335a3f2c7e5145e 0x132415c82bb03be 0x22a670786fc9033)) (q (w 0x24be0ca83350089 0xa22c7c00d0b1d 0x2cfc5db49318816 0x17c1ac888107da) (w 0x5246f58a61003e 0x35e24a7c0cb17aa 0x10a403f495585a6 0x2141f680a901d2))) (q (q (w 0x1fe5bf803f0426 0x64054834f08e9 0x6640d788cf16de 0x3644530895500fe) (w 0x17c00f894f1bfe 0x1fe0658149114e 0x6043ce87951791 0x240c48b822105c2)) (q (w 0x129c33885cf026e 0xb9c16f8380914f 0x1ac12943819e36 0x109c340425380be) (w 0xab45668dc48d03 0x234467a48cf9b7e 0x1cba4a7c2210be6 0x118448b88a705be))))) (q (q (q (q (w 0xe043cd48a7929e 0x16a21c0c7390db6 0x6546cc494f883a 0x120c52749618322) (w 0x36624b3cc0d0672 0x26c135826f14b6 0x227c70049718052 0x21242b8897b88b2)) (q (w 0xb440aa889b0c32 0x301c6d189711bfa 0x36fc6da84eb03be 0x9ac1378d99035e) (w 0x25ea4b8c0290136 0x25ee014809b04de 0xb444bd84231599 0x9bc6df8db51bfa))) (q (q (w 0x924bec0290136 0x29bc6e2897d05aa 0x6bc26d803b12e2 0x26c135826f1b32) (w 0x26bc01d40258052 0x371452d897d05ab 0x940ed825314de 0x9bc13581f71b32)) (q (w 0x212a012c0290136 0x13ac6d1857102aa 0x25f46e28a6f1bd2 0x277c6fe897b05a2) (w 0xec0128dbf1b6a 0xa404d826f1c86 0x2c141f38e0a84a7 0x368c0ac8d35057a)))) (q (q (q (w 0x13ac3958e570772 0x6345378a31188a 0x390c01d823f004a 0x26c1378dbf1b6a) (w 0xe1a0acc2530052 0x233a013c34f004e 0xec6da889f00fe 0xa404d826f1c86)) (q (w 0x2b32425c15904a6 0x212c15e845900fe 0x36d4721803b057a 0x36fc0ac8dc504a6) (w 0x212e014809b04de 0xf4470582ad1c3d 0x25c66df8db5047e 0x9c1e4839112cd))) (q (q (w 0x390c01d889f12e2 0x13b40c684fb096e 0x212c6df81591b8a 0x940ca825300fe) (w 0x9e014809b04de 0x37841dc805f111d 0xe4419c834f1c16 0x13b4721803b0792)) (q (w 0x1fc4258dbf1b8a 0x9bc012819504a6 0x9c57084590136 0x960ac84b70052) (w 0x941e88e1f1c15 0x13b403f802708b2 0x8fc12981591b8a 0x36d46df8e430076)))))) (q (q (q (q (q (w 0x96014809b04de 0x11d2013c23f1c3d 0xea0accb89129e 0x14cc013823309b6) (w 0x94e255866b128a 0x10841dcc0d713b9 0x5621e4c85108ee 0x941be83c90196)) (q (w 0x1fe03f842282b3 0xec0f98be3118d 0xf3c45189a483e7 0x25140f9806b0ec6) (w 0x12ac332866b11f2 0x1fc0d6814d0312 0xf440ac889f072e 0x12d466f41f3804a))) (q (q (w 0x26942048339144e 0xec4de83808793 0x1d8c1f7804700d2 0xe061cb83c90086) (w 0x11c03481ed0075 0x7b6021876307de 0x289c4c8854f0d6d 0x10fc19c833b0162)) (q (w 0x26941fd8409087a 0x19c433288f903da 0x6b40c481f30956 0x1fc1e88381072e) (w 0x940ac889f029a 0x7ce422858a83db 0x11c03489bd114d 0x1234486804307de)))) (q (q (q (w 0x149426d803b03e6 0xe040f68a5f0432 0x534012807f072e 0x5660ac889f035a) (w 0x41c2768b611975 0x38142f5863304a6 0x8401283971c42 0x41a03fc87d00fe)) (q (w 0x16a445b840100d2 0x8403f80d706b2 0x2e9401283d102b2 0x12e4444407f804a) (w 0x35c5ea811b0db2 0xeec03f80ff113e 0xe5c731407f804a 0x96012807f02b3))) (q (q (w 0x10f203fcc9d1575 0xf3438b41ed91f2 0x37945dc871683e7 0x86639283d107b6) (w 0x1c5a129c4190075 0xf441ed8de51572 0x2ec420343818e4a 0x2c5a1e4cd9102da)) (q (w 0xf243464421820a 0x108e0cd88d28793 0x6b223bc18f10d1 0x11c45c44db94d2) (w 0x4c60046b78676 0x171c63286e88db3 0x365c1278a5b0d92 0x6d438f822f0462))))) (q (q (q (q (w 0x1b246f28e4c8ec7 0x33c402e82bd108b 0x1abc38d83c90ec6 0x1c9469d872109da) (w 0x37942768e4c8d5f 0x2fdc02e87210d92 0x1d8e38d83c90e4a 0x1c62422c8450e49)) (q (w 0xc7c10c86191362 0xf24585870f160a 0x212e39284ed0e36 0x6244c88cb30e2d) (w 0x21cc33484a107aa 0x8cc469819b002e 0x1c7c27688451096 0x1c6c1e4870f0e4a))) (q (q (w 0x12863578b0b0ec6 0x1c84258c1b90961 0x1abc58587630942 0x12c65fb84b08943) (w 0x1c5c1ed8189004d 0x212c1e486af804a 0xec11f84ed0e36 0x2d323b1c7250942)) (q (w 0x77c65f484b8376 0x2c9c16b486989c2 0x222643481b31622 0x2bc48382990aa5) (w 0x1c6467f86e901d6 0x137c1978a5309d6 0x2400b8885153a 0x2224387871f0336)))) (q (q (q (w 0x1d8c39086d91096 0x52463b86c88533 0x187c4a2889b0df6 0x1c6a374c6b50d62) (w 0x1c5c38c86e91b0e 0xd74275818d03b6 0x138465f800b06b6 0x1c3c585829909d2)) (q (w 0x1c845fb86d91096 0x1c94250803b0ec6 0xf441ed81f28017 0x2e005871283e7) (w 0x7861c281e109f9 0xa6615e82b91615 0x181c18f80991755 0x2c2a04cc61f0b9e))) (q (q (w 0xe1615e85c71a6a 0x11642308e670359 0x17c38b44a18e36 0x23441e48cb3108a) (w 0x13b425085710d66 0x2112250c7130e36 0x139c38584eb00b6 0x3c0088719184a)) (q (w 0x9bc636870f0792 0x26c1ea82590a9e 0x2c2508721096a 0x128602387130e36) (w 0x33458288cb08a9 0x31840d682190792 0x1c4c38d845908c2 0x7cc46985328433))))))) (q (q (q (q (q (q (w 0x2a1c26a833b0336 0x1aac3588827128a 0x12b427682190ae2 0x1284389871b0016) (w 0xc7c21188b283e7 0x187c303870f0433 0xf54338825904de 0x1c4c38d84ab0136)) (q (w 0xf2438d44238942 0x108a374c7130943 0x12d4374871b0702 0x3a040d6400b8016) (w 0x2c22c846118c2 0x7cc390400b8e36 0x1abc386400b8016 0xf2414c84ed036a))) (q (q (w 0x2c2c1c280cb0e42 0x1c6c389800b0b8e 0x118426d400b8e4a 0x197c60e41f388b2) (w 0x397c11740998132 0x1c4c14c8ee50e1a 0x1c5c06684ed07b6 0x5c1ac87210e4a)) (q (w 0x33422a8e6714a6 0x11642308c61035a 0x15d438842998e36 0xe1600587270703) (w 0xa6638984a10531 0x51c15d82f10461 0xd9a211c067036a 0x524023871b07ba)))) (q (q (q (w 0x1e7c65581470e2e 0x41411e80d10532 0x8443868bb10d92 0x1286764889a86cf) (w 0xa6438d87250792 0x149c38b44db8e26 0x1c4c1b385c709b6 0xd9c211870c86cf)) (q (w 0x2c393838101a2 0xdac1f08b3486cf 0x25ac2b884ab094e 0x186430e884911a2) (w 0xf241b5c23f063e 0x1c5438e871b0e4a 0x2c2c14c800b0e4e 0x1c921c0c71306ce))) (q (q (w 0x19c430f831f0496 0x1b43648cb70956 0x51a1e4c29900c2 0x15d438881051e12) (w 0xf2400587270052 0xd9c585871b0dd2 0xd9e1c0870d0e26 0x32cc1e881cf0e2d)) (q (w 0x187438d88d10956 0x2c1c280291d1a 0xe0638987250532 0x171c58580cb1d89) (w 0xe063898381057a 0x12e400588290051 0xe1469a80cb0d2e 0x1c7c15e85c71616))))) (q (q (q (q (w 0x1c921e4c7130016 0x1c9c38a871d06d6 0xdae38d82990016 0x1c4c1c0870d0792) (w 0x32cc45f84888703 0x187458b88d10b0a 0x15cc09b8e8d01e2 0x1c941c28ef10052)) (q (w 0x1c9c1b5870d0e36 0x1c2c38982990016 0x2e1c0804706ce 0x2c15e8cf11615) (w 0xd9c6c887130702 0x9c43268e328017 0x11c1138abe8533 0x1e1467f86fc844f))) (q (q (w 0x714329840286cf 0xe064dc802886d7 0x209445d80750be5 0x376203ac04b0482) (w 0x116423087eb019a 0xe165d287dc8483 0x23442558cb307a2 0x226c30e80290793)) (q (w 0x1eec168816d0ef2 0x1fdc384881308de 0x2ac24681288847 0x20143e6875f07b6) (w 0x1de43dd823f0fee 0x201c1f7890c8253 0x68415e8d7689b7 0x109c4068a750fd6)))) (q (q (q (w 0x136c441835b06b2 0x26441e589130672 0x1fdc40380430506 0x1de43dd823f0846) (w 0x943c88029072e 0x1f7402f81290fba 0x118422041298252 0x4a440944db8686)) (q (w 0xe242468aa68253 0x1212293c48b090e 0x17141c486651ada 0x149c07881370c8a) (w 0x1f34247863a8b8f 0x18ee01484ff100a 0x142459a81ff00e9 0x231c1b88415074e))) (q (q (w 0x8f41f389e91dee 0x19c434e88130096 0x20143e6875f078a 0x1eec75d87f70ef2) (w 0xa427f81290dce 0x1d145d8842280eb 0x324206412980ea 0x2f4a1b8c1410a4e)) (q (w 0x4043d38727003a 0x34441f98371020a 0x20143e68e550fba 0x108c75d87f701b6) (w 0x8f41e880750e8a 0x1de43dd81290dce 0xfce09483f486e3 0x24dc08280c50f3d)))))) (q (q (q (q (q (w 0x1d43a284230f76 0x11c09e88c087eb 0x12344ba848916d6 0x145c25484b903ca) (w 0x187428d88d10a26 0x25241fa868b0d7e 0xfcc01483971026 0xf4475d87f7100e)) (q (w 0x1eec09486e7047a 0x1d141b881710ef2 0xe1209ec42300ea 0x10541b78b35003a) (w 0x3bdc29989e9074e 0xa440983e70d7e 0x186c30e894511a2 0x4a4373823d063a))) (q (q (w 0x36c3bc88050f9a 0x1eec75d87f70846 0x81c488413d827a 0x27a44638533082a) (w 0x8f4338869d1dee 0x8449b437187ce 0x9468880b2870b 0x3aec2118afd018e)) (q (w 0x1b9c11e80750e8a 0xdc430f87790f76 0x1fdc3e684ff1026 0x4a4373813d1d76) (w 0x1d601487790f76 0xbec03a84210709 0xe5c54541298f76 0x1fdc75d8a9f01e2)))) (q (q (q (w 0xf9c4e086e6827b 0x1fdc120813d07a2 0x1e9a09ec0c300ea 0xb84078823d962e) (w 0x1d423083db153e 0x1f743fb824185f6 0x4f675d80c3027a 0x187c15e8e8d0709)) (q (w 0x32cc0588671179a 0x1eec75d80750482 0x943ee424188c2 0x4f43c887f70482) (w 0x4f609487451026 0xe1477c835d1101 0x1fac03a87bb100e 0x13cc2c9413d827a))) (q (q (w 0xc0c1828849082e 0x15e439386190d42 0xb6c0f88ad11d1a 0x1c243dd82d1070a) (w 0x1d4402875f027a 0x4f675d881309fe 0x1a740cd82c30a39 0x335c2978cc50f22)) (q (w 0x7540df84ef0dce 0xc0c18287dd0b26 0x1c9c12c851b072e 0x31ec2bc823301e2) (w 0x2c5c56882f316c6 0xe1416d81f119b6 0x13fc40388050ebe 0x1eec03a8c5b05f6))))) (q (q (q (q (w 0x203409487451026 0x2242094c13d0972 0xc743dd413d8746 0x4c0068892837f) (w 0x90616582a483ab 0xdc640380f117b9 0x1d121f9c46719a5 0x1d4023806d026e)) (q (w 0xfd478b813487eb 0x1f741fa8f14882f 0x45c46a83d107b6 0x123424d87f70e4e) (w 0xb6c40287cd0ebe 0x3c5208bc7bb1026 0x24405143f580ca 0x11bc10485b7022a))) (q (q (w 0x294465985091ace 0x185c30e85c311a2 0xc7435f82e9091e 0x84393893711aa) (w 0x20143e688ad0c12 0x13fc13b87bb1026 0x111c051c7f705b6 0x204c03a83f50fba)) (q (w 0x13143f5411585b6 0x1fdc1fd8405058e 0xfb444187910252 0xf4405187dd004a) (w 0x20143e68117022a 0xa413b87bb100e 0x28e11982571862 0xef4113833b1341)))) (q (q (q (w 0x22b4197892509fa 0x1f7456187f70ace 0xe2408b83970b16 0xa462d85170972) (w 0x82c109824d042e 0x204c03a80a30326 0x1c22051c7bb0466 0x10942f58e23019a)) (q (w 0x15642b388eb12de 0x146c2c582c71092 0x1afc18a87910c32 0x4a40108ac5063a) (w 0x1fdc0c6818f00ea 0x1fdc1f388130f76 0x1b9c0eb82331026 0x45c16d8075049e))) (q (q (w 0x28e01480a30466 0x1d401482e10479 0x3f208ac2fb01e2 0x93c61840fd805e) (w 0x242a08bc075049a 0x11bc38441298516 0x18dc31783488413 0x11a42488a99122a)) (q (w 0x234425584a914a2 0x186c30e8925128a 0x3b12113c3db0c2a 0xb1c3848791019e) (w 0x1d435c8b07057a 0x306403a423d9d76 0x10b448989c48517 0x201c14584b9144e)))))))) (q (q (q (q (w 0x1d420c8029072e 0x1c9c11e82270fba 0x1f343d383850042 0xa427f8ebb100a) (w 0x9ca11ec4350f76 0x336c11e428b804a 0x8f640980750052 0x34dc3ee87411019)) (q (w 0x13141638791004a 0x3aec03a88050f9a 0x1ae40db8eb8862b 0x11c30f880d045e) (w 0x28dc50d86710686 0x12341c483db1966 0xe04243848b0fba 0xac21a4c31507f6))) (q (q (w 0xb1c3848791036a 0x3aec03a86b9160e 0x32cc2468df68563 0xef60148ebb19ea) (w 0x96417481e5186d 0x19c430f85a30562 0x204c18a83fb077a 0x1e9c1c2807501e2)) (q (w 0xd22158c0210e4e 0x1e9c15880751d76 0xac60108727070a 0x18741fd88d10779) (w 0xac415e831b098a 0xe1475d88050f9a 0xc6c1e4861c8563 0x17ac40982b1059a)))) (q (q (q (w 0x1eec0148ebb070a 0xa466d823d0fd6 0xf6c409423d80ea 0x8f418481168563) (w 0xd261098ed4862b 0x146c49281f91239 0x1eec02386bf115a 0x1d41a48c311d86)) (q (w 0xbec11980291d76 0x8f415883150426 0x3bec25c41f99026 0x7e43ee839718f6) (w 0x7e603a802903e2 0x317c3ee8ef31159 0x1b9c07f88130f76 0x8cc75d811716da))) (q (q (w 0x1d1458b80f1047a 0xa40f881f916fa 0xe7431d40ff80ea 0x37441df815b19c6) (w 0x33ac02386e70fba 0xa9c0cd8893198a 0x17242e588db11ae 0x9a43c880c314fe)) (q (w 0xb6c75d843501fe 0x1d14179825901e2 0x40c39381f116fa 0x1d401481f9162e) (w 0x1ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1787965338231652362),(5,1277980),(14,53337301812014360908795231627752177681),(16,16241868957),(18,1695927),(19,279805884528870633537433624608),(20,1982698),(21,15704932439),(28,12282290222),(29,1425454),(30,3735528645998027023593271840337698645522653198),(33,129206509445262),(58,16241770610),(59,4169428079252425007129),(60,7932942225441410990144),(62,51684530623402246461054990),(63,64683139682034363480145945),(68,62870636585529175610343564),(71,708186330525489717430808944659),(76,217903744076362339420958097439),(77,1917106),(78,127008761372831),(81,73146542747529954183086106),(85,18777373921610477701906416211834716191),(86,2398324453952106733582),(89,1072111387911702669827462397966),(90,155185875094005305429377127046689518272544),(114,64987511270063823201181838),(126,34457485285851971472023567),(127,1089973921812062295),(133,648579924294492175),(135,1094492921246458006),(138,133048557871131),(139,1089970077749616754),(140,12215115830),(141,133603213631566),(142,65289668897444495090720913),(144,121508115734677),(145,14430052505),(148,8523229028602338467990),(151,133606434529344),(158,269902968788146322503121567778),(159,720663361889706129),(166,117661637206080),(169,86871620321313),(171,255044967790932804961032200217),(172,15772459215),(173,3579082724898160984081),(175,702614322790277145),(176,711654513232846881),(178,48060077580415186497962031),(180,10201727009),(181,534846318737317434148089176200),(196,16308248665),(197,14905419600110310195234),(207,2089335797133173826439968242941962),(209,1324087980348211239),(210,1324114368627277863),(211,1324114369164148775),(212,8966176068551893704873),(213,11342766126),(214,1753174),(223,11807006140960126402592),(224,1053957774009122844),(226,222109201236019),(228,239478555724302879372056982676053456799775627191435274),(231,129206576603278),(234,129205167054999),(240,1908873),(241,279803768244540444497489870862),(244,10994736881380184383498),(246,1860035030454779974),(249,14093656153),(250,87421711753366),(252,1089975026222776417),(257,436899745752383513),(258,31435871731116696058249230),(260,1089954680358576217),(262,124807254859944),(263,56218260714879989416452121),(264,102816619552927),(266,62871669612204502599975048),(268,6491138638913927324678317725335584),(270,3288653839),(275,53337565505628477092069851643871756317),(286,133052719054945),(288,1396146123604959254),(289,960738188240665845361017094161),(291,240186966941090537341242687500),(297,11812397102),(298,31435871654542306642878486),(301,788217906391629969),(303,11437373171306787553299),(304,71031107201812666079772703),(306,11289920813158069854226),(307,102264782405665),(314,2398324455052759318560),(317,1026938926769234065),(318,133606166683798),(320,532377691032703401500782886926),(321,1058459725644046478),(322,990907379225968796),(324,18943791099837590571101843931812536342),(325,133054799970483),(326,106391301806169801298804766),(328,133605831139509),(329,1094477526070411414),(330,7969808679346279465096),(331,128655343992865),(332,66497783087353573571510412),(334,1657451112078770224),(341,102816619552880),(342,128657223270489),(343,6899906540717217112215),(344,1089933788496666703),(347,73148609309874236937257110),(352,15089887043596923011106),(356,8744783628215493673102),(362,93469830922286),(364,589388002770738417019819339684221330645021),(373,113811198828608),(374,2292152472179026482149967310045206),(387,247606446115881701997610811420),(389,279794095989347741577211330592),(392,842269348257276049),(393,463043376060961994285355622414),(405,14794739153262386675778),(415,1053956124741853350),(418,127005405601937),(419,1468229558850879559),(421,8412683688093565903002),(422,55011733125134924416483360),(434,126454441230369),(435,6715299447154684911654),(436,6641625099887354978334),(437,4317051569790614134802),(438,581900130225930512271197724686),(440,8929282591396838916123),(443,70729023352407690131652624),(444,133606300901577),(445,837753097937174585),(447,1040455770481967273),(448,133055001518234),(454,8523332624587973640208),(455,1486246156249423882),(457,1589806406348177440),(460,12483125315),(461,14832353313),(463,118209782366374),(466,1058448728716075162),(468,8929287102147990094003),(469,113813212414094),(470,133606300901530),(471,842268247806033966),(473,995409330659524750),(476,118211594543287),(482,8782530966338704681682979587874833),(490,128655343976476),(492,123314603015258981840576578),(497,15704997955),(500,2028478670243140771177216585777168),(501,100617193595030),(502,1026937277300465809),(505,1540278906014588953),(507,12987016787981905813536),(508,8670911080778754556046),(510,284756435391235138336973930506),(511,10604118049),(512,8670996649171406602394),(513,1522279351851835410),(515,85772107784216),(523,5801368379446495413533911875313690),(524,11812593815),(526,16309215375),(535,55501962298995931146417939957531533322),(536,569517103203079228234748051470),(537,96217939001497),(539,100615985537177),(541,8966176092744169758924),(550,1094493471136932041),(551,56220917365828906513711120),(565,1058472916629209118),(571,12148154512),(572,71946493708433412669367604883407241247),(575,1035941171509780551),(576,1094503914618151085),(591,125359158263965),(592,279803768576604373966018437152),(599,12550815901),(600,15503999151),(601,194621209395299),(603,15705358563),(604,16242229475),(605,16242262243),(607,601709891897271851209110831246),(616,8117414156033902870561),(617,2398328957002448101393),(619,31435871654537908059422734),(621,12618036870511105531926),(622,14430150810),(625,277330306866150144393750085666),(634,102266795671609),(636,12214730809),(637,15638249640),(638,15638003880),(640,15503999159),(644,32947139713123221101887532),(645,11437274089914821189654),(655,14564376781),(656,14351864159359312584731),(659,63474287563835883835883534),(660,118211593429015),(667,34155954870285607035469849),(670,279798327561762288056119066655),(671,93696068076206599713513494),(676,846820507706706249576388157522),(682,8486430098996811202592),(687,8486322015910195494942),(689,824256050131812496),(690,15237537589268316872726),(691,134706416484532),(692,13577312593941759467568),(693,569500176249356255218192613406),(701,510079054068325436613569273882),(707,1103512213384478890),(708,100952906644960378473758734),(710,1751936541212688394),(711,13960339607),(712,1769950939722170378),(713,14315123789751604543522),(714,927828391099752463),(715,1823994135250616330),(716,1842008533760098314),(717,15089887040847405711394),(718,569514683359232170312969084960),(719,1288112508703596570),(720,3514655),(722,750248187656341085507639566350),(724,1026938926433222798),(725,927828392173494287),(727,34155954870285056608567321),(728,450657930411919904025178538010),(729,102815746965565),(732,3449113),(733,3514649),(734,3547417),(735,19949415999091713996111882),(736,188030850195478),(738,3383583),(739,63472184558449734371762190),(742,12214599737),(743,3547423),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,14499591248083033849922),(748,217710953578554),(749,1860035030454681622),(750,3186983),(751,2398346975799809409046),(753,12987485171139580911648),(754,3186987),(757,133055269781593),(758,10551974489564368805902),(760,3481903),(762,34155991687194967395319822),(763,100615985537169),(764,963869287847886934),(766,103669595281448314618511385),(767,2892087),(768,16624574905800796888285198),(771,3547447),(773,129758144340138),(774,1094503916497232047),(775,1693417237471748121),(776,108202661326189092844003375),(777,130307833077937),(783,3547457),(784,13097638680886774136866),(785,1058470171139063982),(786,219909976834106),(787,14647165200672710262850),(788,224308023345210),(789,14942313105852063088706),(790,15052993570294320398402),(793,133055269912730),(797,599197436979070296833927888925),(799,3252579),(800,133605830910133),(802,24181431311140196295327758),(803,3514703),(805,34155954793723863949950990),(806,103916332564659),(807,16242221242),(808,15705219283),(811,113811266068649),(812,3449175),(814,3514711),(817,846820506821127387566534443087),(819,4280081524847844720672),(822,34156139369260889183739936),(823,3285347),(825,3579064710499651502097),(826,10738720925),(827,15938504850823717519398),(828,9039999101135031689382),(830,34156139364757839647727686),(831,945844442769850512),(832,7859263322892843270280),(836,15503843503),(837,11806425149670160719904),(838,10470162465),(839,29319845686869884500394006),(840,2398346975798534291481),(843,8412557571909225906326),(844,837753099548024890),(845,9003074078441150505131),(847,3383667),(849,1801504180029521972),(850,113256207884352),(851,837722862441324602),(852,963870386016690230),(854,85772175745057),(859,60149335686491133622616095),(860,11806208973589243494429),(861,6774587281134563385326454354542662),(862,1445717610041311280),(864,34456821090472030252523530),(865,522465391034163225),(866,34155991763778151360233489),(867,4665464273989202817177778569732110),(870,2271889873847502041422045460684834),(876,15503999127),(878,70729835076710823032373384),(879,810742502202146832),(887,15638143153),(898,111229661834623443360555056),(917,15638077608),(928,279805582297415733729571758112),(931,6715425585332478287929),(937,1396207697397170198),(948,111611974123661),(949,206724629602360),(951,463043376061025054576750100511),(952,8375664079363223412878),(953,118208171557006),(954,15089733922307694649371),(955,117269494144196338226946082),(961,87421711753358),(972,117660227149882),(975,113810125045910),(1004,711652308370792478),(1008,153824247165813226898073070772647151149090),(1009,151046518514938761147261861910),(1010,12987543773460409483296),(1011,100066161795102),(1021,1035926881885814886),(1022,53199193202680189032800401),(1023,34155954825249611701420046),(1028,257522661221303457866307723295),(1032,931000430673260010152024014902),(1034,133605160050886),(1035,10884029392041627942946),(1036,8597025012095827361942),(1037,95667176218673),(1038,12322934001327489499206),(1039,125359158403281),(1040,113813011112078),(1041,1540284404713799750),(1043,3383655),(1044,129207784399021),(1045,2629919),(1046,19647258430245742634549270),(1047,26599578080260235488075790),(1048,279805581928444819058503049233),(1049,23878056036510077672480790),(1050,126451421356128),(1051,8486186883179208253529),(1052,2629935),(1053,10201464921),(1054,34156139369260888915304480),(1055,1950094376537817120),(1056,2941215),(1057,19647110820264355939172366),(1059,85769423659067),(1060,3449209),(1061,127008761110678),(1062,35063018201395003558060064),(1063,4280153591239116521520),(1064,119311240405144),(1065,1094503917638443206),(1066,1026940026482163865),(1067,3383599),(1068,11806970149549589790752),(1069,4280081524847911829536),(1070,1058449279075696686),(1071,4280081522648351703072),(1072,1916979),(1073,1693417239149863000),(1074,2892063),(1075,279803768724178316658479456278),(1076,127008761127078),(1077,231454982996024),(1078,15532680989749537415255),(1079,1693410640401981465),(1080,3837386686476415598630),(1081,127248408100490533937799206),(1082,16309330098),(1083,33853022344527157685223464),(1084,4280040977605710970912),(1085,3481959),(1086,16241868896),(1087,3088695),(1088,1026938926232289433),(1089,129207381934287),(1090,1040456873416392902),(1091,133605428486346),(1093,34156139261164601313984526),(1094,1026940026280878283),(1095,8412692695292820635790),(1097,1058448728514674830),(1098,11142297321521979711530),(1099,3023151),(1100,927827290380279867),(1101,11806425149669892284448),(1102,14206428078128464511811598),(1104,11806735945873540644896),(1106,827014072463315075702471385119),(1108,376367927897621389974788497440),(1109,10604380193),(1110,124523528821360612035919904),(1111,127558852591791),(1112,968374535870169230),(1113,1396151622304153638),(1114,10201276503),(1115,118211527385238),(1116,26297162157928485549760526),(1117,14508844018487257410519054),(1118,2629947),(1120,8523422700980246069390),(1121,279803768576604364068803043350),(1122,711654510548230177),(1123,13577312604387119996975),(1124,19647258394216945615552526),(1126,932341340871843994),(1127,579425459516229978646601130016),(1128,3514721),(1129,747675611052908593),(1131,3481935),(1132,24181431311148993462222862),(1133,3449143),(1134,1292586425543950368),(1135,1022573837773095336522956595222),(1136,1040449725382910154),(1137,13893214362),(1138,10604445729),(1139,3383607),(1140,4280113030251879383062),(1142,11843201539279130247199),(1143,2398324453952576544793),(1144,2810167),(1145,195611453197918226425913270294),(1146,1292580927314640918),(1147,26599578080260235488083990),(1148,3383639),(1149,3088727),(1150,2547999),(1151,1396207697464320050),(1152,1292563332980850710),(1153,3547439),(1154,26599578134329822517215302),(1155,116560246309013),(1156,15705006261),(1157,1040432131183337622),(1158,15302631624),(1159,117659958714422),(1161,1058471271321952460),(1162,14315123807345938333762),(1163,29319845722916825407553568),(1164,102815008735374),(1165,113809050566672),(1166,1062978718233223343),(1167,932341340804694166),(1168,1094504467595583658),(1169,19647258394225192422604814),(1170,3383631),(1171,29319698112943136232964110),(1172,34155733468823776454246414),(1173,2941271),(1174,23879015370789649801011222),(1175,15369207949),(1176,15705235667),(1177,1040432130981970062),(1178,8486340029205837258813),(1180,1612350795918393382),(1181,19647110820264355939139598),(1182,15369650290),(1183,14508844000472858901004302),(1184,8486340030308973068315),(1185,8670992143371077992590),(1186,3481969),(1187,819708463931842614),(1189,127007553347726),(1190,11806208971939372072977),(1192,12416630957),(1193,128656954998938),(1194,55315034689386229911437448),(1195,1026938926702100680),(1196,103366643761203),(1197,118211393175694),(1198,65289669010057027776749704),(1199,113808983597127),(1200,128658229903540),(1201,9664077871),(1202,4949452671064026619587861047271456),(1204,117570471175457090184601610),(1205,1693416687716180024),(1206,6862832853051513225232),(1207,1693417238075727897),(1209,129207180583113),(1210,19647258394225192691040270),(1211,3837319114888812216342),(1212,1053944579131490446),(1215,101716705263788),(1216,122406174417886809864421391),(1217,120960373448863),(1218,111611974221965),(1219,113254932619319),(1220,13208332681418425950255),(1222,134706416500947),(1223,62870562861605474578579596),(1224,129206509420686),(1227,1441187618577842208),(1229,1693415589211209784),(1230,1508768004556062768),(1231,86864707313694),(1234,125358420082888),(1235,1103514964042612886),(1236,279794095952431733781381193750),(1237,19647258430258388293386262),(1241,932356186829086879),(1242,102816283967647),(1244,129206710821018),(1245,206723823108152),(1246,95667175825457),(1247,79169199677487),(1252,133605092835482),(1253,3449191),(1254,1040449725315760270),(1255,968389380955103382),(1256,14430126247),(1257,8412710711340798935190),(1258,936862535503962271),(1259,114363102478503),(1260,87420771614784),(1261,91269531901977),(1262,118211594543254),(1263,12416557208),(1266,1094477526070509718),(1267,1094477526070542490),(1268,12987016787981636993041),(1269,963870386419859479),(1270,133605160050838),(1271,15772262554),(1272,133605831123098),(1273,129206576603334),(1274,12986944727638752886809),(1275,118211594494102),(1276,19647110851799450076315670),(1277,6715263390866586460175),(1278,6715398548333900587023),(1280,118211660873787),(1281,26599578134303431016529942),(1283,14094540954),(1284,10551929440923711389721),(1285,1089973926376087722),(1286,127007620407462),(1287,1099011915513651410),(1288,1053963273178300620),(1289,16926990841650492131688462),(1292,12618036865563303231567),(1294,1544788004408262688),(1295,29319698144468883111936022),(1296,29319698112917294823981070),(1297,23879015370781403396653070),(1298,1040449725517127830),(1299,15772434637),(1300,129207784562893),(1302,1099011914909311159),(1303,1585320400987488288),(1305,87971601817742),(1306,122105197422654854925770786),(1307,29319698112943136233275424),(1308,1544765462205054998),(1309,26599578080273431238426646),(1310,102816485294234),(1311,26296202859679909463449626),(1312,16926990841650492131721238),(1313,14508844018487257410486286),(1314,26599578134303431016497166),(1315,29319698112917294823981078),(1316,13577312604388730871887),(1320,1585320400450560032),(1321,127008090284182),(1322,1860102650487038022),(1323,133053592027315),(1325,12282306713),(1326,8486213898727913283599),(1327,129206173704365),(1328,15369224225),(1330,29319661219450040407744537),(1332,14497276114),(1333,1094503917570941109),(1334,13960339658),(1336,34156139369260888311283782),(1337,15503999081),(1338,972886933268275348),(1339,111225344855148633803726895),(1341,411078048925822023393198867443441444667426),(1342,8670996659617572446408),(1343,10551929453568162258970),(1344,1950141653927059482),(1347,1612350795918622790),(1349,61056435924611024069853206),(1350,133606435258599),(1351,15571149026),(1352,127008761307311),(1355,1094477526137757862),(1357,4280113052794082689056),(1360,118208238706833),(1361,1089973926376063130),(1362,29319845686895725909688352),(1364,24181431293125797785845777),(1366,11437373169657520209951),(1367,63169953139549035506647062),(1368,3837319119836950233120),(1369,1657439569421598768),(1371,1040450275608510671),(1377,13825605713),(1379,8296213655892576140887563882962958),(1382,34155954829744963448070176),(1383,534854176828936409132123234440),(1384,12550750365),(1385,127000640020519),(1388,13577312603837364265008),(1389,11142189240628413808657),(1390,128107132076235),(1392,133605831155925),(1393,1441187618913443872),(1396,12618009843415447429145),(1398,120959836577951),(1399,127008761258150),(1401,15532676481198953259030),(1402,1967611635298214628990811881299983),(1408,14764630091),(1410,34155991687204313848217632),(1411,1441205211435073561),(1412,118211594076303),(1413,819740898450939932),(1415,113652309221987349571502152),(1417,2744641),(1418,10588822942266880737311),(1419,1058449279075868826),(1420,118761685852343),(1421,827042477460455760500823244872),(1424,1094504467595583690),(1426,133605831139541),(1427,133605830860978),(1428,1504253408134668358),(1429,1012735900393213761054998544402),(1431,465561775529117575319551556915063255744546),(1432,130305953980587),(1434,30226576963107594317611036),(1436,289712427268365146958739079202),(1438,100957481266335730660638790),(1439,7564079388915934544008),(1440,127008023134391),(1441,12654903332112488210463),(1442,16309223639),(1444,127008090284191),(1445,127008761258167),(1447,109413152407694),(1448,129205167055005),(1450,127008761110687),(1454,1089973376687325334),(1455,102815746203675),(1456,1089998115900416159),(1457,1062978719843836079),(1458,827009236169709322316370542671),(1459,127008090284215),(1460,1950076232918024206),(1461,1089992070465749194),(1464,1094475326912929942),(1466,10551785325185745502233),(1467,1026935627563204762),(1468,515036254908655010448426500232),(1470,103366643761311),(1472,133603213639863),(1475,963869287847886937),(1477,1089992070465708237),(1478,1589895470011703334),(1479,1058470170803519662),(1480,127007486197935),(1481,113811266068646),(1482,1932165742687092768),(1483,4169428079803187527718),(1484,1026931779137937562),(1486,1062970472500002995),(1487,1040428282691272873),(1489,123616834470152191827386402),(1490,15772287183),(1491,8523422699330978586766),(1492,97318390079534),(1493,10551929453568162258958),(1494,134156727894231),(1496,10671562897),(1497,13245271208861257801798),(1498,113947088066166841755746318),(1501,125358420066458),(1503,69823804902827259978784790),(1504,1026940026146586778),(1505,1094498968359354550),(1507,133605831139506),(1508,71946493676246668789299004826024402958),(1509,1094498968694898870),(1510,1040432681274695830),(1511,977382834770772112),(1512,129205167022126),(1515,52780920610863),(1516,102815075917981),(1518,1058471270650429582),(1519,73450766964290252902662348),(1520,129207784562858),(1522,11031603344631304355874),(1524,96768164479022),(1525,133053390503966),(1526,19647258394225192691089440),(1527,1044962121573064870),(1528,128107534688406),(1530,968385533603700886),(1531,15503999119),(1532,34154552751084675411476494),(1533,57128054056024804384047118),(1534,118210788769881),(1535,13557293213),(1537,129206173147179),(1541,1035927976296177703),(1542,1094500067468443802),(1543,127007553347743),(1544,9039300948623043788832),(1545,4178636939804741314811721683304474),(1546,927828394320977935),(1549,34155733468823776722681870),(1550,12617969311018801094687),(1551,118209782366383),(1552,7600896314770914394139),(1554,26296202859679909463449614),(1555,12322934001327489499150),(1556,100953792367898544210264078),(1557,113254932553775),(1558,279805884750272098667825020966),(1559,927828388952268815),(1562,96218006151321),(1565,810742502202261534),(1568,98967590600768),(1571,1094503917571063974),(1572,1035945575864393792),(1573,1094503917638443174),(1574,13872474023115677769815),(1575,833266547921461360),(1576,130307833036971),(1577,8194885795656261540338457639125021),(1580,11812552750),(1581,129207784300717),(1582,842269349196808334),(1585,1914087023149891622),(1587,968390482211307670),(1588,118209245339802),(1589,118210050777247),(1593,8929070911222122463386),(1595,53199082463666751791022216),(1596,1441187617638187025),(1597,1058470170803527855),(1598,15504023778),(1601,127008761053359),(1602,96768768680081),(1605,1657386792527913008),(1606,13577312604388663500847),(1607,126456320385126),(1610,120960373448861),(1611,133605092925618),(1613,255041945181199821217651351566),(1614,14362542169),(1616,711652310518538270),(1617,7896134288640320413774),(1618,842268248410013742),(1620,10335526995),(1621,10738720922),(1622,927841585306673206),(1624,7600878300365559554063),(1625,12987016787981637378080),(1626,1089973376687399062),(1628,108202698242195238399959087),(1630,702614872478982169),(1631,127008760987814),(1633,8707921672960638042284),(1634,1058448728514674833),(1635,101167352111263),(1639,1053968764226060393),(1640,13577312601639481630737),(1642,124806650757288),(1643,8412557571359201657000),(1644,1693417239149862968),(1645,129205167063215),(1646,15089733908563597959195),(1647,1884256),(1649,3579060206902842753046),(1650,1094478076094898346),(1651,13356171447),(1652,8412557571909225906343),(1653,113811198918822),(1654,127558852731046),(1655,1053969871388991654),(1656,12349530255),(1657,100617059385495),(1658,1585320401323089952),(1659,1040432681274720431),(1661,118209849516198),(1662,8486430102296889712670),(1663,468422193693638681),(1664,8375664084311025746090),(1665,113259362132049),(1669,8486430115490425069607),(1670,12987449133545864831007),(1673,15704998003),(1675,133603213631631),(1676,98967590600800),(1677,1094500068206264470),(1678,133605092892873),(1679,12322780866295170981919),(1680,100949106358957323512569887),(1681,11437373169657520111647),(1682,411077715929231053555777641852316439298066),(1683,26296534923593984359268377),(1684,1058442131310518414),(1686,100065759207481),(1687,10201014327),(1688,747805852612901954708832616486),(1689,12550668447),(1690,127005942538393),(1692,10551893420373096783894),(1693,127008761110703),(1694,86441406191725022686732313),(1695,824254950418817166),(1703,819734301381173264),(1704,13023694080254446665745),(1708,927820692370874383),(1712,91281500151093737711550502),(1713,279803768724178326555694850080),(1715,123314123386407213708361757),(1717,11806208971939774726173),(1720,100616455241785),(1723,240186664156269352916145717279),(1725,8117382631936224346265),(1730,68623707732133345900019043124610875426),(1731,13872419971122982297655),(1732,13208332681419566997542),(1733,927841584031473721),(1735,534845109737661303627906728072),(1736,10604478497),(1738,12483190848),(1739,1026919682966642856),(1742,128656686399566),(1744,13872987473606244515896),(1745,128655343992862),(1746,7600896314764337471503),(1747,128655344189494),(1748,83570400698401),(1750,711652310518341665),(1751,98967590600816),(1754,15704997952),(1755,126451421356096),(1756,837753100084912186),(1757,12987435652984156684320),(1758,113260301500449),(1759,15704998000),(1761,129206509420625),(1762,128658297012326),(1764,8966158069548157657238),(1766,119310770569368),(1767,1040449725315760209),(1769,279803768576604378913216659487),(1770,12483190896),(1771,13577312604388730609711),(1772,1040450275608486038),(1773,118211661480048),(1774,69823878775441777262977166),(1775,1855545175863590960),(1776,34155991763778151293124625),(1777,1040455771018895529),(1779,891791900586811473),(1780,127005942538399),(1781,100616052662417),(1784,129206508961863),(1785,102264246001680),(1788,102264782872600),(1790,128655343943704),(1793,1035945572240769113),(1795,14362214489),(1797,15704997984),(1799,34155954829744962843967513),(1803,134155184078957),(1804,73753109063622956552773786),(1805,463043377573595008880301309966),(1806,255044967790932805512935850016),(1807,34155991763778153507848224),(1808,16241868864),(1809,115458788040793),(1811,34154552733070276633559054),(1813,113262180851790),(1815,14094147738),(1820,851282596235411485),(1821,13556752467),(1824,8929282591399792197774),(1828,968376736504078478),(1829,1089989319606001823),(1830,34155991687204313848086545),(1831,968370137823649937),(1832,927825092095434830),(1833,684626315714240545),(1834,113810192195737),(1836,15975173134247602159645),(1837,15680241426590918516753),(1840,129208120107150),(1842,12215058489),(1843,14497276047),(1845,113259361976353),(1846,128653464518689),(1848,93469629595694),(1851,1892581),(1852,16926990787607296603275286),(1853,927828391167139870),(1855,11806425149670160793647),(1856,127008090284185),(1857,8633859946850014077069),(1860,86441110935733452277014553),(1861,1058456975590146147),(1862,96722736381154319414001696),(1863,10551893430268634284049),(1864,1035927977369919527),(1866,8377647825138995449960361045000223),(1867,5313130711024602046502),(1868,195611453197918226425913270297),(1869,96768432914478),(1870,85769423691809),(1871,819741997962543137),(1873,510079051633395754579089604622),(1875,4665484102188652763256395961466894),(1879,96722588789153246367678496),(1880,12322785372643577421855),(1881,114912791191752),(1883,13873000935474913091639),(1885,16241279009),(1889,1058448728514699406),(1890,101167352111254),(1895,26297162157915291007500302),(1897,1360182748199043086),(1899,819738700904136727),(1901,1058448727910498350),(1903,4624934146725851007201300017569806),(1904,11806753962473153822752),(1906,34155991687204313848209440),(1907,113261912113209),(1911,127558852329543),(1912,86744596958407848372928544),(1915,12987016787981905428497),(1916,129206375112879),(1917,127007485976746),(1919,1012721392766666868564733173774),(1920,13208904646819318382656),(1926,113647513365787751465287734),(1927,102266796138550),(1928,11142342363015744405542),(1929,119311039037584),(1932,1000285777286429109445917474850),(1934,23878683279857277890461727),(1936,34155069282443334821085215),(1938,279794096099992167325771186190),(1940,29319698144469983294652438),(1943,13557522589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc24883630c75 0xb6c75d815b1552 0x7c45be874501e2 0x7e458b81030e4e) (w 0xc5615880750052 0x1eec662819b04e9 0xa475d80750dce 0x1ac1e742758466)) (q (w 0x1e421a4c39706b2 0x1b9c08b826904ea 0x1fac1a487dd062a 0x7e4179825901fe) (w 0x8f4014807503e2 0x8cc75d81be81ff 0x3245b24117847a 0x12ac22c85eb0412))) (q (q (w 0x185430e892511a2 0x3aec0788115022e 0x204a08ac2b101fe 0x23442558461044e) (w 0x3aec40287cd0c3a 0x84393802909fe 0x28a0fcc2b101fe 0x3aec08a811705be)) (q (w 0x7e407f87a7047a 0x28c16f81be822b 0x7e408a874501ee 0x1e9c11e82331d76) (w 0x45607f80210e4e 0x105c2e28615037d 0x79416f85190972 0x8cc75d80f70146)))) (q (q (q (w 0x8439387a7047a 0x1e44014839701fe 0x45e08a87dd004a 0x28c0f2801719d5) (w 0x1d1403689b306e2 0x4543ee8397022e 0xa411e80ff0f4e 0x12aa03acebb00ea)) (q (w 0x1964332844112be 0x139a051c5c90b8a 0x331207fc1db03a2 0x1d43fb41158372) (w 0xbcc1098d0080eb 0x45e0db822b19ee 0x139c1df84eb1339 0xe24369801107be))) (q (q (w 0x75c66b8a5f049a 0x8cc44980470f66 0x6dc67587ab0456 0x224c67881f10f72) (w 0x33cc48541bf836e 0x38820dfc1f1037e 0x6dc4858015188e 0x85c49041f9837e)) (q (w 0x320c0ed8d971882 0x1ecc62584b504d6 0x6fc71081f9036e 0x7e601481bf8eca) (w 0x7e40df8d171b69 0x75c54b8db48413 0x82c0fc81bf04ae 0x6dc104822f1266))))) (q (q (q (q (w 0x9ac04d42098eca 0x1d94126824f1882 0xd1410481f9037e 0x1d20dfc7650412) (w 0x52433a41f9988e 0x101c37e8dad0413 0x8f65e380748417 0x1e0213ac20b0de9)) (q (w 0xf02158c6cf009a 0x12c61243158c92 0x1fd441887d08097 0x1db43f887850db6) (w 0x13b41b343639586 0xd9e60587f10fea 0xdc638380bb0f1d 0x67469181c70445))) (q (q (w 0x172c2f885c911b6 0x1b9402786c6838f 0x1d21c2c3bb0f1e 0x12b42a283bd8aae) (w 0xe2403e43c987f6 0x1f6a03ec5130a2a 0xf7c4184385870a 0x13f40ef80ee87eb)) (q (w 0xe9401d41df83c2 0x2ec1058ed6874b 0x60c0bf8600880f 0x333c40741838302) (w 0x108678087b8882f 0x108e3d28a870f41 0x1d2085c10b0fb5 0x102c03a44259242)))) (q (q (q (w 0x9ae13580748817 0x1d2136c26d00e9 0x154403a442d8aa6 0x122e25a8074888f) (w 0x12ea25ac5350acd 0x152c03a44bb8a6a 0x13be2a78074898b 0x1d2139c53504e5)) (q (w 0x102403a44f38ac2 0x103629a840c8813 0x1d227ec54d00e9 0x272403a426f84de) (w 0x151629a898c8a3b 0x1d225cc5350971 0x279403a454b93e2 0x153e59280748a9b))) (q (q (w 0x1d22a8c85300e9 0x205403a45539642 0x158629a8b608aaf 0x1d22b3c53516d5) (w 0x113403a457995c2 0x168e5e58074889b 0x2d72148c29100e9 0x303403a45b78a6a)) (q (w 0x180629a8c728b87 0x1d2304ca8d00e9 0x2eb403a4617968a 0x18de5c080748c5f) (w 0x1d231dca2d00e9 0x2c9c03a465399ca 0x1abe5e180748d43 0x1d2306c60d00e9)))))) (q (q (q (q (q (w 0x347403a43ad875a 0x1b1e68d80748d7f 0x1d2320c64100e9 0x29ac03a437986f2) (w 0x19e633c80748d93 0x1d2373c535134d 0x283c03a46e99b92 0x1c2629a887c8df7)) (q (w 0xada385cc9700e9 0x14d45f542b78a6a 0x1c5e29a8e408e1b 0x17aa38cc5351c95) (w 0x221c03a45eb8a6a 0x120624080748e3b 0x1d2393c53514ad 0x21cc03a474597be))) (q (q (w 0x1d8e4f380748ebf 0x1d21d4c5350751 0x14d45c5476d9896 0x46e08d80748ef3) (w 0x2a8a149c29300e9 0x14d401447918a6a 0x1e9e43a80748053 0x18ca3ddc5351415)) (q (w 0x14d401046338a6a 0x6260c480748043 0x1d2327c5350c9d 0x9f403a41a98352) (w 0x10ee21d807484fb 0x32d2097c12f00e9 0x27b403a47cd8a6a 0x43e08780748fbb)))) (q (q (q (w 0x1d21c0c5350701 0x107403a44bf897e 0xa2e29a828a883b 0x3b4a03acb7100e9) (w 0x353c36945359036 0x11141c180188fd7 0x10b2222cc6708f6 0x254a106c20d0afe)) (q (w 0x240409d447b8816 0x15fe1f287e08277 0x1df23f0c3db146d 0x3a3401d47f782ce) (w 0x215477c8028900b 0x89c3c048078f12 0x3a343c787851226 0x1e1c01485731df2))) (q (q (w 0x53c21a87890efe 0x34b43878c6b0e5a 0x182a403c77d100e 0x21540f2860b8a46) (w 0xc0c18288a114f6 0x1df4345823f1136 0xa430f89030f1e 0x1d243c384a70ce2)) (q (w 0xec38784590f12 0x387a406c4cf100e 0x12aa409c4f107ca 0x89c46887811b86) (w 0x204c3158c530c3a 0x1e3c3be835d047e 0x1d243c380290ae6 0x123c21a84590efe))))) (q (q (q (q (w 0xec387880d0922 0x1e1438787f7100e 0x1bc4707878e901b 0x1df422c878910aa) (w 0x1e0453e80289027 0x8fc2768e1f07b6 0x204c19683330f1e 0x12e43c2877d02ce)) (q (w 0x201c01d880d0f16 0x3c3c38784590f12 0x20361968dcc900f 0x1de4409c9130051) (w 0x1e243c78cb30f02 0x1de6246880708b2 0x14c418284f10a11 0x359a278c31d0a66))) (q (q (w 0x11c2cd8929067a 0x3a340f8822d059a 0x8fc12482450076 0x1e041ed84f10466) (w 0x1e1c28f89130f1e 0x11643c4877f0e92 0xa43be848f035a 0x15d42b989450ef6)) (q (w 0x1de4338866b0c3e 0x1c3c3fb870f100e 0x245c0868246845b 0x340c158824b02b6) (w 0x3be4489878f0f02 0x1e1c36783c50076 0x19c43c4877f0e92 0x43622c8167094e)))) (q (q (q (w 0x14cc27681150f15 0x1164253866b128a 0x56c1198cda82b7 0x1e3c1ed80ab0076) (w 0x4343bf87490f0e 0x1df40b380291e1e 0x159a086c70f045a 0x56e1998395092e)) (q (w 0x56c489810d0f01 0x4363c488070052 0x1e1408681190e59 0x1e1c1e2877c821b) (w 0x1df20adc77f0e92 0x1b3c1f687810156 0x12a4338878f02b6 0x125424d870f02a2))) (q (q (w 0xf443bf87490f0e 0x5463c4848d0e5a 0x1e120adc23f0ef9 0x1afc759415182a2) (w 0x3a7c3be422d8e3a 0x13ac58242478232 0x1c440b3879a8563 0x69415043338f26)) (q (w 0x57e0b6815e834b 0x9d40af8cbd0f5d 0x1ed40b3872082bf 0x139c14e433d8fe2) (w 0x2df4349830d1032 0x23641df81e5124a 0x41403c86330712 0x4400680470a9a))))))) (q (q (q (q (q (q (w 0x19c3b28963001e 0x276402d86d307be 0x18cc440817c80f3 0x27bc46c838917fe) (w 0x1ecc014879103ca 0x222a1e2c1050282 0x1edc0b288d90a0a 0x3402383c5025e)) (q (w 0x19c3b289630022 0x276402d86d307be 0x1564317407980f2 0x1e2c5438863095a) (w 0x1e242ab87450676 0x10ec42a8f0c82cb 0x125424b878f02ca 0x212433288270f12))) (q (q (w 0x91c24684a70cd2 0x36142098a1882cb 0x1e121e2c8f907b6 0x91c22c8855069a) (w 0x12dc3c4862f0ab2 0x102c243848d140e 0x91c4a38aa4869b 0x113419d87810f0a)) (q (w 0x12341c4834d0aae 0x121c28e8a070672 0x1e2425b840b0a96 0x3994176878e869b) (w 0x2c439682470efa 0x3c42ab878508b2 0x168c24380cd1306 0x212282c40b08ae)))) (q (q (q (w 0x2a044e9450982f2 0x1e1425384970ce2 0x414396861708b2 0x1e242d1840b048e) (w 0x5941a6451d891a 0x274400a845909ca 0x1e2436383ad0c2e 0x14721a6c40b0f0a)) (q (w 0x28da1a6c34d01e2 0x13963c08785128e 0xcec30b835908b2 0xd3438e85050712) (w 0x2abc4a5434d848e 0x121c078848b1422 0x277419d84e48a0b 0xe24205824708ae))) (q (q (w 0x139630b84590e3a 0xe5c3c08cb30f1d 0x1e1430b84590e3a 0x1cb409a85c50cca) (w 0x1394058824701a6 0x1476205848701e2 0x147425b880d0a09 0x334069872d0f0a)) (q (w 0x185c22c84e50162 0x102c1a68247083a 0x14163c4890d09cb 0xd340b289d119dd) (w 0x14141bc84590f0a 0x59630b840b09ca 0xfdc332890f03d9 0xe3c194839d0806))))) (q (q (q (q (w 0x2cac019863d0caa 0x1dfc3a4881d0782 0x13fc0b281ad048e 0x243c65941ed87b6) (w 0x91c0f689250cca 0x104450c41ed82ca 0x2fc0f6878e8653 0x7b63c28165035a)) (q (w 0x10b423e864d0b15 0x146c2ac85530df6 0x1e141ed883d1536 0x122c21c82470f1e) (w 0xd0c3c5855109d6 0x7b419d8165035a 0x73413f830683db 0x226c3458027040e))) (q (q (w 0x19c430f83db14ee 0x1df4659866b128a 0x1e045a8878f0ec2 0x3c3c2ba80291026) (w 0x91c3a4878708b2 0x1e1408681090f12 0x40c1ca8b98839b 0x4343c48f0f0052)) (q (w 0x9ca086c1cd065a 0x73617a8125051e 0xa3e03381b90461 0xc7a183cca30fa1) (w 0xa3a196cbcd057a 0x12ec258434d83e2 0x1f421a6c03b069a 0x31ac01d4379877e)))) (q (q (q (w 0x100e0ff81e8871f 0x1d1c0d08343172d 0x18243c487fb170e 0x1334317863b0bf2) (w 0x65c0c88c410992 0x131c5b1803b032a 0x10e60ac87d50996 0x5d44c78bd9125d)) (q (w 0x11c02b87010e7a 0xd0c64d86df14ca 0x8fc73b87fb07ea 0x132c2638b630076) (w 0xcc419a83f11882 0x1fbc0ac87d507b6 0x65c0ca85f91006 0x11c29343318322))) (q (q (w 0x5040a3840d0292 0x1f5419b810501a2 0x1924758433582b2 0x12f45308c3b08f2) (w 0x64462087c50eae 0xd0c19a8195032e 0x2d8c01d87ef0ff6 0x5643ea84cb098e)) (q (w 0x6440cb81950bf2 0x8fc198878918fa 0x132c2638b630076 0x6540cb81911882) (w 0x1fbc0ac87d507b6 0x1cf2198c8030872 0x1f402380571c92 0x131c5b1803b047e)))))) (q (q (q (q (q (w 0x65c0c88c410996 0x5643ea83db032a 0x240c33b407d8fde 0x1d1c0f284ed112a) (w 0x39dc3fd81a10a2a 0x10e4198807d0f12 0x131c5b1803b047e 0x65c0c88c410996)) (q (w 0x1c7a03ec803032a 0x59c530838917fe 0x1fec1a18741120a 0x943ea860907b6) (w 0x17e45c383fb04e2 0x193c31787a7127a 0x132426684c700fa 0x6540cb81911882))) (q (q (w 0x247a03ec8030fde 0x1cf43ea803b020a 0x2ab450c80b10342 0x181c47c82a30542) (w 0x13b42b886b50d56 0x17e46208747170e 0x1e240c88197032a 0x26c12c88030ff6)) (q (w 0xfec0c881950c5e 0x1334014863b127a 0x65c03e8961098e 0x23ec2b8407d9cee) (w 0xce20c8c43f02b3 0xeac25d8a0d0812 0x3427489910b1e 0x184c34d419580fa)))) (q (q (q (w 0x4c19f841919d6 0x1cb44fe88c8832f 0x12c36943319356 0xaf4198877d0e62) (w 0xbec187817b159e 0x22ac05886411c32 0x12e4b1809b04b2 0x12c3c984f5119d)) (q (w 0x15dc27e81970076 0x6b4204888f0136 0x163c1d5800701b2 0x12dc1e7847d0906) (w 0x9400680151322 0x2644014807d1156 0x3ca2025c00d002a 0x22ac02587f308c2))) (q (q (w 0x26440d683fb0162 0x163c1e8800d002a 0x12c32883ec8097 0x3400a858f1322) (w 0x54009819500fa 0x6565a1843e8097 0x26420cbc2610e61 0x986025844b001a)) (q (w 0x12e13089310095 0x1c4770817d1a65 0x169c052801b0212 0x2442ea85d10b6a) (w 0x8041438373083e 0x38406f82a30396 0x16f430388a115c6 0x1b0c0c8865f0c3e))))) (q (q (q (q (w 0xfec05888b5087e 0x1ebc16287ed0eaa 0x9402587850dfa 0x6c06981ac8037) (w 0xf4450e401b8096 0x6b464e858f087e 0x12a048c3fb0162 0x24400d40a581a6)) (q (w 0x6e02580c5014a 0xcec22584430359 0x50a048c3fb0162 0x1a400a83cf0906) (w 0x6e00d81490096 0x1f42248471111d 0x29603e83388097 0x2152084c07d1119))) (q (q (w 0x1f448641cb80fa 0x98603e88808403 0x2212198c07d12ad 0x1f4447433580fa) (w 0x66603e8198866f 0x127a19cc07d103d 0x1f42d4433f80fa 0x107e03e88c087eb)) (q (w 0x170a21cc07d16ed 0x1f45e0444980fa 0x12f603e89a4893f 0x335a263c07d1775) (w 0x1f467444c980fa 0x133603e89d28997 0x1b1a272c07d0d2d 0x1f46ee44e980fa)))) (q (q (q (w 0x145603e8b988a0b 0xd2a200c07d0801 0x1f43a2434b80fa 0x149e03e8ede8a3b) (w 0xfb22a5c07d1b2d 0x1f413d43ed80fa 0xb2603e82c884f7 0x2f722a8c07d174d)) (q (w 0x1f421d455380fa 0x12fe03e84be8877 0x90203ec07d1225 0x156422342418176) (w 0x1efc06185c08acf 0x2adc00d8dd88b37 0x16a641187be8b4f 0x1f022dac5750f29))) (q (q (w 0x34cc39985c382ba 0x1f2c3d4889b0292 0x1ef437485a88bab 0xc941918321103a) (w 0xa8c05887c10f96 0x964473892511f2 0x16a430a85d48b53 0x26c01487a9058e)) (q (w 0x1a1430388b28bab 0x17543e381a109b2 0x9643d483270642 0x26222eac4ff0136) (w 0x22ca2fcc3270642 0x169c3de460992b2 0x11c2a987bc8c27 0x215c4928221103a)))))))) (q (q (q (q (q (q (q (w 0x7940a4831f0c2a 0xc845be8d33020a 0x343231dc23f0646 0xe5c2d388e108b2) (w 0x166c2fc87bd0f8e 0x23e441388d11a3e 0xc7c30a861d124a 0x1f0431d87330b86)) (q (w 0x1f2c11f83230642 0x184c2cd463b858e 0x249419183211a3e 0x209c2fc87c711f2) (w 0xa7c5a485c08c27 0x1ccc4da81e51e22 0x15bc12c84590c26 0x1f2c19283270a8e))) (q (q (w 0x1a7c47c8857058e 0xa7e41385f90f8e 0xf0c70d828b0f79 0x51c0a080470292) (w 0xa2e1918321020a 0x1ef422c89bb17dd 0x1ccc68f859b0c26 0xa8c0cd80b10516)) (q (w 0x1f1c14f853b1166 0x23e441388490bf2 0x185430c88e7124a 0x18ec17d83090632) (w 0x8fc1918321058e 0x17543e487a90f96 0x794304428b8ece 0x181c73f889505f6)))) (q (q (q (w 0x2a1c342861f1206 0x8fc19383210342 0x213a14fc2c70f96 0x1db42c984eb050e) (w 0x1d3c3e1819b033a 0x29cc297419d8f96 0x8fc3048603128a 0x109428d848b0f96)) (q (w 0x6743b3829f0f8e 0x10940f4851b0bca 0xb6c00081e503fa 0x1f1c16387cb047e) (w 0xbec3b387c9053e 0x1564539856c8003 0x122c1508259085a 0x1f020cec8db1092))) (q (q (w 0x13ac29985710946 0x1a4c0ce819b0eda 0x1f2c2f788571092 0xa8c06e86f68947) (w 0x10b4048825901da 0x15c42ac84590df6 0x212446d86590ada 0x1b52048c1490916)) (q (w 0x14cc1e880730116 0x7840ed80910d2a 0x1db465f886909d6 0x8840cd804703f2) (w 0x8fc00084a3043e 0x1f1c24582c70f96 0x5243e48767053e 0x13ac0f080908003))))) (q (q (q (q (w 0x66c0fc876d10d2 0x418c8619033a 0x122c16387cb047e 0x1f243b3829f0f8e) (w 0x15642d4842c8003 0x10b2039c48b0ada 0x79412c84250b0e 0x1db40cd8f110542)) (q (w 0x239c424807309d6 0xc7c30a861910ae 0xa7c3e3848b0002 0x1f2c3d4823f058e) (w 0xa2c3b385d50f92 0x1ce0d981f88003 0x191c048c81d0f81 0x1f1c2fc80dd8d06))) (q (q (w 0xc8c19085a30916 0x1f243e587670536 0x1e542ba80010732 0x42da419d8002) (w 0x10f423087c0843f 0xa2e3df83250642 0xa7e32d88d70121 0xc8c190819d0516)) (q (w 0x122c311419d8f96 0x17e43e487c70947 0x43b38399043e 0x196c43d819d0f7a) (w 0xc9419088228a5f 0x276245809c8a8f 0xe5c2c3c0430979 0x334436a80630816)))) (q (q (q (w 0x1f1c2fc88270d26 0x1f242a387bf013a 0x1d9c1cc821f0a5e 0x6743de80010f96) (w 0x25cc226409d8f82 0x11362058397097a 0x87c29787c90b36 0x1ef404e87330732)) (q (w 0xcda000c001033a 0x15e404ec06b06b2 0xd2430b8001096e 0x24ac145419d8002) (w 0x1f2c1938321150e 0x31ea0cec19d0f8e 0x16d40008029072e 0x2a1a0cec19d0972))) (q (q (w 0xc9c191832101ba 0x6743de87cb0f8e 0x1ccc14f859a81bb 0x1f2c1918321069a) (w 0x67600080dd0436 0xb1c40e8b131d19 0x1ccc3d485c30f82 0xc8c190819d18d6)) (q (w 0x15d43ca80290f96 0x3bec3de419d8002 0xa43ca81f1033a 0x67606e80010aea) (w 0x1904414837f0331 0x24210fc48b03e2 0x1ef2048c3230642 0x196c46b80911522)))))) (q (q (q (q (q (w 0x122c10f85a30516 0x24600087cb0536 0x11c02e88ab1445 0x41417887330462) (w 0x12c4277895301e2 0x1ef419183210372 0xf8c04d80010d12 0x606e819d0122)) (q (w 0x246245821f0b45 0xc841ed84611209 0x1ef206ec3250646 0x1dfc06e819d804a) (w 0x1f2c3df87c10002 0x2a1c5a087c681bb 0xc8440e86431396 0x43bf83270646))) (q (q (w 0x37420587cb0f82 0x87c1dc87bc843f 0x43bf80dd0816 0x87e21b86f681bb) (w 0xf7451b84591ccd 0x5040a481730daa 0x35419183211162 0x67408080010efe)) (q (w 0x1dfa0cec0010efe 0x28ca145c001004a 0x5cc1e1829f808e 0xf7432d86d511ae) (w 0xc8c1908905087a 0x1ef40ce87bf064a 0x118c10f428b8516 0x1efc000877f0516)))) (q (q (q (w 0x1f2a0cec7c1033a 0xc8401287bd0fc2 0x1dfc3d481670646 0x1b5210fc4610002) (w 0x26fc40e83db007a 0x1d9c3e5804700b6 0x1e540828c6b1162 0x942ba85730f7a)) (q (w 0x1d3c3e183230642 0x43bf80dd0f52 0x67438a821f0f7e 0x7543b3403d8f82) (w 0xa43de8795125a 0xc8405880250aea 0xf4399815d0646 0x1f04000877f0f52))) (q (q (w 0x19f43e5419d81ba 0xc9c1908b630a36 0x1dfc01287bd0052 0x3742ba87950002) (w 0x2cc11f87ca843f 0x15c68f86490517 0x943de821f0ece 0x1ccc0ae83230642)) (q (w 0x43bf87a9007a 0x3743e384b90f82 0xce4470419d833a 0x20743e5421f8b4e) (w 0xc72192c3230642 0x8cc30f8a2316be 0x224c1158649008e 0xc840db81f1064a))))) (q (q (q (q (w 0xf4399815d0646 0x943de87c10f52 0x15d43ca819d0052 0x376000877f01ba) (w 0x15c32480b10515 0x3743b38d1f125a 0x1ccc0ae80250f7a 0xc8c19087c1007a)) (q (w 0x6000877f0f52 0xf63a085391535 0x18cc19983890fc1 0x17ac38485750042) (w 0xf206ec1ad0686 0x162a01ec3db09da 0x8aa0cec42b093a 0xa40f88c5b0ac6))) (q (q (w 0xaac3d2428b8972 0xc7415785b28643 0xaf430a82b30572 0x8cc09b88430b8a) (w 0x7c4449822b008e 0xace0db821b037e 0x139c2e584eb1cb5 0x38ac6f9833b1d1e)) (q (w 0x6fc0db82b31826 0x86c0128575025a 0x22b438443238052 0x92c74783df0b8a) (w 0x946ca8e2b1be6 0x6d40ea828a864b 0xa41908323064a 0xa40da8cc50aea)))) (q (q (q (w 0x35c08380dc8517 0x15d419080210f9a 0x37664780251c56 0xcb2145c12d0516) (w 0x11c058861f11a6 0x32cc5108a470ce2 0xf6c0db821b037e 0x36e406785b68647)) (q (w 0xc8438483230bd6 0xa2c0db82b31c56 0x33e01285750052 0xf6c11f848f09e1) (w 0x1c246ea87110156 0x1e743a585730042 0x251430a80010aea 0x369409b85cb0b8a))) (q (q (w 0x15d40968d951c56 0x2ae067803b004a 0x33e0aa82c511e5 0x1dca0aac1ef0995) (w 0x16c0a3428b820a 0x414190c0d30567 0xc9e113889a864b 0x1e742b987090666)) (q (w 0x46ca85750e22 0x36543688bb106f6 0x1c5c7158dd5009e 0x8421a80290076) (w 0xcb602385751232 0x393c64785af1bf1 0x92c11786d10372 0x365427a831f0466))))))) (q (q (q (q (q (q (w 0x1c4411387191e1e 0x10d42ba879d0042 0xa41a48e2b0ae6 0x24642ba879b0002) (w 0xcb43d281450292 0xcb602385751232 0x22ba1a4c1070911 0x2fc428984b906a6)) (q (w 0x841a482010b02 0x11f426643598052 0x388c19d87e086ff 0x48c284439988ae) (w 0xe6419888b70046 0x1343688d29130a 0x1cbc6ea80471c56 0x846c887090aea))) (q (q (w 0xcb41ac83950712 0xa41ac83970052 0x273425c404d865a 0xec6d283970c46) (w 0xd6602385750052 0x1e42026c32d009a 0x5e410a43998906 0xee652e8d0a842b)) (q (w 0xf762ce80570ad5 0x6ec26f85110f21 0x64241845907ba 0x8c63388e508aa) (w 0xcbc5f8812306a6 0x30bc2ca8c15008e 0x8e1968029072e 0xd7422c81cb07b9)))) (q (q (q (w 0x325422b84511b22 0x165461780230662 0xe5c026839506fe 0x2742011c32d0052) (w 0x7c444981b50732 0x11c01480230076 0x6e425c4023809a 0x16521bfc89318f6)) (q (w 0x30bc472845907ba 0x289c1ccc26108aa 0xec196895b0972 0x11c026802306fe) (w 0x8521eec0170052 0xc9a1efc26110a2 0x1cec39a87430fce 0x20e444d43278002))) (q (q (w 0x15c3ed8ee71e22 0x148c28b81e5064e 0x16540058d9107be 0x294c4e88c2f080a) (w 0x5c00483dd0376 0x3cbc21a85730336 0xec196895b182a 0x11c026802306fe)) (q (w 0x78400c43dd8052 0x12121f1c35d09ce 0xe642c083530662 0xf8c25c8a270a26) (w 0xec196895b07ba 0x11c026802306fe 0x15c2ce40238052 0xfc46178327141a))))) (q (q (q (q (w 0x1362ca81610016 0xec08184350ae6 0x11c00a899103aa 0x35c0698013019a) (w 0x40c10a80290046 0x26440ea803b182a 0x1c0668047002a 0x586014802301a6)) (q (w 0x584193c60b0051 0x1360268214865b 0x1c06b84350ae6 0xec60a80cd0026) (w 0x544c880d303aa 0x94210ac0470046 0x31dc51384b901fe 0xcb40f7817902c2))) (q (q (w 0x305406680070206 0x264406981d50076 0x11c0148023002a 0x9461d482f482c3) (w 0xa40b089ef0429 0x2cc43c84215861e 0x35c244821504a2 0xa401180151322)) (q (w 0x8560b084dd008e 0x27bc10a849b0099 0x75401d8c1502c2 0x34c06b84350ae6) (w 0x26440668013000e 0x11c0148023002a 0x8cc11388a0800f 0x10646ea8d950e12)))) (q (q (q (w 0x1e7406b84350ae6 0x1cbc01087110296 0x3346fc857501a6 0x1c1ac8e2b0002) (w 0x8c06980151322 0x662003c0470052 0x7c47618c5d147a 0x339c5fa85168047)) (q (w 0xa43dd852501ae 0xea026c02903de 0xe4c77b414b849e 0x1dac216416182de) (w 0x66c04d848b0eda 0x212415182a504b2 0x289c21d41f191b6 0x163210ac48b0fba))) (q (q (w 0x249a128c00100aa 0xc3417b432d8712 0x6146c48758861b 0x3c4011418582fe) (w 0xd665d58a7f008e 0x1fd204cc15d0131 0x1a6a1bfc48d19ea 0xadc27343938a1e)) (q (w 0x8541ae81bb14a6 0x26c1378dbe8733 0x102c4e843a98052 0x124a1eec0d70a9a) (w 0x80c33089df1c72 0xf4c17d86270572 0x9ac51b858b07ae 0x1c2c3838da90a1a)))))) (q (q (q (q (q (w 0x72c20785790856 0x1fd41c48395014a 0x80425e833b002e 0x1f744fb845708b2) (w 0x1ee440083dd1bb6 0xea406b80250fb6 0x364451142038002 0x1d0c64a80f10712)) (q (w 0x80426384bd0676 0x2c244fb84571232 0xc945bc43dd8fb6 0x2b446818045064b) (w 0xe4c4bf816d124e 0x11641c187070fea 0x2c6409186e713be 0xe241ca80a5116e))) (q (q (w 0x35c01287db0f72 0x9a41d482ab000e 0x14621c9c2031baa 0x12e41c9848905e2) (w 0x375400383dd080a 0x80c01283a901ae 0x2cc19289bc8727 0x277c338897f008a)) (q (w 0x2c640918dbb0706 0x125c3fa8e9d116e 0x1ee4246849b0402 0xe4a192c2ab0076) (w 0x9415c83250732 0x37541d4800701ae 0x13418643258406 0x6bc154819902aa)))) (q (q (q (w 0x37541d48269064a 0xc9c1ef404d8406 0x134c11286e503ca 0x24643a188c50b4a) (w 0x5c007840508aa 0x1c3dc800913a2 0x66c25782ab0076 0x13415a82bd0576)) (q (w 0x13606b82031baa 0x33a0aac35d03f1 0x4c0aa40cf816e 0xa1c271415584fa) (w 0xaa643f856e8407 0xc961e884a90fe9 0xe0e2a986b713e5 0x90212dc17304b5))) (q (q (w 0x400143938342 0xe6600085968007 0x2cd21eec0010b31 0x419543df8002) (w 0xf8e000862a8657 0x18b2207c0011229 0x42eb44198002 0x11f6000858c8857)) (q (w 0x1dd2249c0010b21 0x40cf449d8002 0x13360008cdc833f 0x2cba269c0011a49) (w 0x44c044f18002 0x143e00089688a13 0x359a28bc0010a41 0x42df45218002))))) (q (q (q (q (w 0x151e00086c08a5f 0x2f222b1c001158d 0x4144456b8002 0x15e60008e948513) (w 0x7222c0c0011dfd 0x41f441c98002 0xf6600083d887d3 0xb6205ac0010169)) (q (w 0x423c42d98002 0x76000801c88f3 0x89a2bfc0010afd 0x41e242278002) (w 0xf1608187628003 0x7242f6802f0269 0x19c430f85cf0b7a 0x1e3c38384a7058e))) (q (q (w 0x2c406b80cd091a 0x1d7440084e9090e 0x57430b84590816 0x37c08984a68b1b) (w 0x17242e285b90cca 0xb1405b869116ea 0x9bc1cf411382ba 0x93c1488dae873f)) (q (w 0x22425b803b049a 0x149c1d883950b56 0x125c11684bd0dca 0x1f6c19d835d0ce6) (w 0x3340e589dd08ae 0x1c9408987070246 0x5742c680f10206 0x10743fa87b9025a)))) (q (q (q (w 0xe7c3c7861708b2 0x1d0a089c40b13a2 0x44e20e81130516 0x55a126c3bb0b11) (w 0x4b42bd415788c6 0x30c47a8a7e849f 0x2eac1e888dc8517 0x98c15342918706)) (q (w 0xa2c1fd84bc84c7 0xe0e205848686bb 0x2cfa1cfc47d081d 0x14fc2b743b1803e) (w 0x32a42534527858e 0x187447c88d1087e 0x11f42c9453f8c2a 0x162624586ae8af7))) (q (q (w 0x16363c9815d0e5d 0xa9a2c8c3db0b8d 0x118c41745978162 0x11fc1f945998686) (w 0x203403e459b8e0e 0x4a45e6407d8b4e 0x33400f82948253 0x16a605480a48b4b)) (q (w 0x169a2d9c6890075 0x292025c41f0096 0x7d4346435186a2 0x1fc202dc05b01a6) (w 0x107e3da86e102de 0x20e04583b70105 0x524069805b0289 0x5a40a48aa080b7))))))))) (q (q (q (q (q (q (q (q (w 0xec40e5405b80b6 0x52438e88e51156 0xec620e861700b6 0xec419f847311c9) (w 0xec602d8d910c2e 0x23946c88123067d 0x40c010433f80b6 0x16d602d8d910762)) (q (w 0x8402d830f1b21 0x72c02085b5024e 0x364419f83b10292 0x49e02d88e51156) (w 0x2940cc835312b9 0x21201fc041007e 0x3b4054803f1cce 0x7c09385a501d2))) (q (q (w 0x23946c888ab019a 0x1e6a01fc05b0292 0x16c45540418b1a 0x21400f88e4810b) (w 0x75c2a5408580b6 0xb5a093c22f0462 0x162c25a84fd0576 0x49c0eb897f0426)) (q (w 0x126400b83b50106 0x29a47338455014a 0x3b407480a90246 0x21401f81490b4a) (w 0x239406688ab1b22 0x8411640a980b6 0x524071812b061e 0xedc1f683391b22)))) (q (q (q (w 0xfc45584710396 0x38e02d88e50152 0x524073811f0871 0x102a074c8e51b22) (w 0x29c074858b096a 0x2140a480e301ce 0xdf419c80cd1b22 0x11c40e583b50212)) (q (w 0x16c47280a9007e 0x42419c8484810b 0x23940548471010a 0xf2a01fc03f00b6) (w 0x27dc052405b87da 0x1c440a7872e810b 0x2a6114803a814f 0x3652071c49b0705))) (q (q (w 0x29e0108575014e 0x1c8a073c1db0105 0x1edc73681670cea 0x6c0a240e98292) (w 0x3344ee410980da 0x4ae058827c823f 0x1a8a0a7c8df0cc9 0x27c1b983a10656)) (q (w 0x129c30785710142 0x1aac06f80e10956 0x181447385bb11a2 0x26c01482590546) (w 0xea04fc46f0596 0x9641e440a183d6 0x3860d08611054e 0x27d433385650cc9))))) (q (q (q (q (w 0x65e0cb87ae82cf 0x3f20f5c4b10075 0x282409c82e10222 0x216c35a84110b9e) (w 0x1bec2ac856f00fe 0x2e4168820f07f6 0x2e60f8866880ff 0xec746882b06b1)) (q (w 0x8e011803a81fb 0x236c32c8527087d 0x18540e4420f9092 0x8920e4c5bb0b42) (w 0x2f32114c18102fe 0x7b43c0422d824e 0x23e42a441ed8186 0x8c658a8baa845f))) (q (q (w 0x4a60db81290459 0x6b2116c4690831 0xcae05880c3042a 0x90c63c82ff1e31) (w 0x22b2121c47d0732 0x1e6219cc24b07ce 0x288219fc4590b4e 0x169c0258459008e)) (q (w 0xd662458d3a8097 0x2b8a1b9cf210076 0x7c409a861905c2 0x16a40ef437d9de2) (w 0x10ec245876d15de 0x794292842483bf 0x66c0d88f110332 0xfcc37a41b18d92)))) (q (q (q (w 0xaf469a837a8763 0x9242bd43b5863e 0xfdc338861f076a 0x3d418283030222) (w 0x2ac010871101e6 0x2ae3ce874b0f4a 0x187411388d1145d 0x1c440558eaf0223)) (q (w 0xf6c3ce84ff0042 0x2ae3d287970f36 0x11f2088c3db0221 0x1482113c0f501e6) (w 0xed63478a4708da 0x28841c5846d0459 0xed428780530c8a 0x9245d18593044e))) (q (q (w 0x2b8c18f83050606 0x843888111044f 0x13fc055877b09ea 0x1e6c1ed874b0f3a) (w 0x2ae2ba87a50f2e 0x15ac1c48649184d 0x4b46d2823f06da 0x8b61ed874b0f3a)) (q (w 0xcac181c0b9145d 0x2443bd84f5035a 0xf6c116803b06b2 0x2ac245879b0f4a) (w 0x2c3c20d8cf48123 0x2b8c1708a7e845b 0x7c41b6c6190b92 0x153c28e438b858e)))))) (q (q (q (q (q (w 0xede3ae8516876b 0x2124332822d10ed 0x17242e283d707a6 0x1a1c1db81371442) (w 0x133c16687770ba2 0xed40d6846100ae 0x1d742458a270876 0x8b611a82391002)) (q (w 0x289c0788b4b0891 0xbf427143b78916 0x212430a85710636 0x28842e485c507ae) (w 0x8d411683b7026e 0x11847908f1d0eba 0x289c21d83b5035a 0xec02b848b099e))) (q (q (w 0x8b604880ab06b2 0x13e42c483fb0131 0x168c0d684610f1e 0x2b8c38740998916) (w 0x3dc170861f1c5e 0x291c33883fb01e2 0x2641ed8cb3032a 0x122c2d181ad08c2)) (q (w 0x8b42d181ad03da 0x26604880ab0916 0x6b2116c3730fe9 0x168c19581f106da) (w 0x26411687850b9a 0x246055848b0122 0x93c0bb81bb03bd 0xec17082df1132)))) (q (q (q (w 0x2662458a2706b2 0x11246f1811d020d 0x2bbc65f83d11586 0x215c46881b1145e) (w 0x26475786150c3a 0xd6401d87db025a 0x5540d68a270876 0x24424587970fa2)) (q (w 0x1fc37c40998156 0x5540d684610132 0x1fe05580910fa2 0xcac0d6846106f9) (w 0x1fc3c08ee70b46 0x2443cb87d10fb6 0x9403fc0ab0916 0x3c3c061820e8123))) (q (q (w 0x6b42308cf50cd2 0x2661cb848d043e 0x4b404c80210691 0x1fc0488709072e) (w 0x122c54886228123 0x365403fc07f0122 0x7e40cd8d608123 0x19c419d82e71206)) (q (w 0x118451789291442 0x6fc0aa8c2f035a 0x1ebc3528793025a 0x24403f87ab0f72) (w 0x181c3a981f88133 0x291c338833b05ca 0x6b42308a2f143e 0x2643be85a30656))))) (q (q (q (q (w 0x1e4c35280910916 0x12a03fc07f0f5e 0x11cc20083d101e2 0xe5c2d3835711c2) (w 0x122c5c886228097 0x1fe03f83970122 0x1862048c4090b11 0x29a04ccae303e2)) (q (w 0x77a055c07f025a 0x41e24581bb144e 0x4c0d986a11b1d 0x289c21d81df02d6) (w 0x52400f81070916 0x4b44558d9111ca 0x292203fc0ab00fe 0xa2055c4c10986))) (q (q (w 0x6dc4bc410780fe 0x11c6d2803b023b 0x1e5c096840b0b8e 0xec023811c82d7) (w 0x171a08ec8c30272 0x4a40238bf709de 0x15c11f856a8253 0x47405881290076)) (q (w 0x28bc04d86710b9e 0xf6c0b581ad0f32 0x1d2c3cb879b0f4a 0x476083807f0f3a) (w 0x702094c40b1681 0x13bc19180f101ee 0x11846ce809b0752 0x4a669d8129035a)))) (q (q (q (w 0xec6ce8f210751 0x474083807f0252 0x4b414b807f1c16 0x30c1c5411d80fe) (w 0x5ae0d68da70253 0x7c20d8c4e90359 0x32cc13e86690162 0x13d43bd81890383)) (q (w 0x6b40618302843f 0x13d43d283db043e 0x47408387970ef6 0x29041708098843f) (w 0x26c13e82590162 0x87c0b58165058e 0x382c03f811d020e 0x1fc096829700fe))) (q (q (w 0x5fc788875c823b 0x87e012811c82d7 0x3c452383d10b1d 0x8b605885a708b2) (w 0x66c25385ff0549 0xeb41c18bef091a 0xb1c51280b1045a 0x169c0b2840b08b2)) (q (w 0x87c03f8da6849f 0x14ac3558d8685fb 0x2ab418f8a2f11ce 0x7c412c86190cd2) (w 0xb1c09487a50136 0x93c0d682fd0186 0x41c10f811d00fe 0x1fc14b807f1c16))))))) (q (q (q (q (q (q (w 0x1fc6da4107825a 0x66c2db4107820e 0x32c6d2823f0bea 0x13b409680dd0076) (w 0x1e5c1ed85370de6 0x89a06ec7a50f42 0x44406e877b09ea 0x1e5c1ed80210e22)) (q (w 0x1e943a5879d09fe 0x92c0b040dd820e 0x125416480650da2 0x941a484f5091a) (w 0x188c1cb85130042 0x4b425c87a501ba 0xa43848575020e 0x14cc103813c81bb))) (q (q (w 0xb3416783171916 0x1bb4381811d89da 0x4a616887070dfe 0x176206ec0dd1b29) (w 0x168c25b84ff0006 0x1c4407a80f301ae 0x3c420584e91c5e 0x2bd449440f38e96)) (q (w 0x1e6c09ec46107b6 0x943cb83430f4a 0x37407981ad0f42 0x38bc3884161820e) (w 0x64435a83fb05b2 0x1e6c06184611b0e 0x1dec27a87a509da 0x1e8407981ad02c2)))) (q (q (q (w 0x3ce07880dd020e 0x14fa0b0c0d709d1 0x3c418e89750266 0x1c941a1813c8323) (w 0x81e09689411842 0x306c1ed81330329 0x136416781a28267 0x235c43d831b1a42)) (q (w 0x197c32d84b30c3e 0xe6450c867b0bc2 0x1d74405847f093a 0x4ce07c80fb0266) (w 0xb4476280cb0df1 0x9140c84195857a 0xb3c0ca818b0076 0x13b41cc8ab1059a))) (q (q (w 0x1f6c3eb87d30ea2 0x12241fd83890266 0x6b4103849b1c5e 0x3dc07881610312) (w 0x337c14d80f901f6 0x9417382e10aee 0x3e607980dd020e 0x26ac05880c30361)) (q (w 0x28ba07dcb0b0e1e 0x19945718133995a 0x152432f88f90c3e 0xb1c558416188c2) (w 0x5841cb878d082e 0xfec0d68cdf08c2 0x126c71784890706 0xb9417080f901f6))))) (q (q (q (q (w 0x3c4079857701ee 0x3ce06e8107025a 0x3e630a811d0639 0x49a07dc3e71c99) (w 0x6d460f82b904d6 0x124121419181ae 0x3b140da81268093 0x68c13582ba8347)) (q (w 0x1f8c41641a3836a 0x14340ce80848363 0x12f417d8285072a 0x27dc57184b70402) (w 0x102c0b285a30fba 0xe243f0879a833b 0x115c22c84bd0676 0x1e9406b87dd13ee))) (q (q (w 0x6d601287970816 0x141c259866f0c49 0x288c2e489cb0846 0x2fc47b4201826e) (w 0x13fc2ec80030f32 0x1f82103c1ad0e96 0x62410fc83d0a06 0x14c10387a30f36)) (q (w 0xd0c3d284ed0402 0x1e843cb81b5035a 0x10740c84053804a 0x6d61ca84bc8323) (w 0x35c0878123010a 0x3c8479285950b3a 0x102c02681910076 0x68a042c025025a)))) (q (q (q (w 0x202c02e84db0162 0x6245178cb31a06 0x172432c802519be 0x10f2087c5c50cca) (w 0xe2424283fb1c0e 0x3c841bf847f1852 0x6b4012810f0076 0x235c2e48659010a)) (q (w 0x4dc2e286650b96 0x6240ca8ef08403 0x1f6c792803b19be 0x80601281370402) (w 0xec087859f0345 0xbb2087c04700ae 0x68c0c480b1032a 0x65601287db19be))) (q (q (w 0x172c2e2894501f1 0x1a2c45e82e881f3 0x62c13282ff03ce 0x4d405f85090bf6) (w 0x2b3416682cf01f2 0xec11f85950312 0x1f5c3e98751032a 0x804023810f0fb6)) (q (w 0x9414d8085035a 0x2160298577025a 0x337c0c483db1535 0xea425b862f0ab2) (w 0x2d207cc0251b3a 0x6b41568e0b07b6 0x367420b875b01f2 0x15dc0428dc50752)))))) (q (q (q (q (q (w 0x94079810700a6 0x38ec50c405381ba 0x1e92042c18919ea 0x2c40d8879b0b22) (w 0x171430a82c7033a 0x594205812d026e 0x32cc22c861681f3 0x62e0da81ca821f)) (q (w 0x6c43cd810f0f49 0x1854332819d0162 0x6560b282c7025a 0x115c25e80171285) (w 0x171409a80b113ee 0x11c02b803b032a 0x3e620585a301f2 0x118426d8cb31015))) (q (q (w 0x19643328cdf032b 0x7b409a85c90b8a 0x41c1dd80f9035a 0x3e606e805301e6) (w 0xec0358df11d9d 0x67644183fb1e4a 0x67422180471be1 0x1be20cec88307f6)) (q (w 0x2dc3ee89f70316 0xb1c3cb81b10162 0x62e2058165089a 0x1e5c77381ed0361) (w 0x2e8a0d1c0dd0f02 0x3684571831f050e 0x1dec27a87a50c52 0x1724424879d0e96)))) (q (q (q (w 0x1e120f3c5c50c2a 0x1e3c0ce848d19ea 0x171433285c90cb2 0xb1c0d8419d826a) (w 0x41c09a81e7033a 0x2e920cec4ff01ba 0xfb20d8ca2f07a2 0x1240e786cf097e)) (q (w 0x187c2e78137008e 0x1d243c281b10ce2 0x30c05f877b0f0e 0x62c0d681a3033a) (w 0x37402980f301f2 0x28fc0d64049825a 0x369c2d18259058e 0x14c02484b70136))) (q (q (w 0x12606e810701e6 0x2a2a029c05d0075 0x4f202ec13501e2 0x38c3d581ad1892) (w 0x1e4c07880f70e26 0x12b419d842081c7 0x64405885a308ae 0x173c413803b026a)) (q (w 0x16443388665185e 0x38c096840b021e 0x41c3d587b901ba 0x118405a40e38092) (w 0x3cc07181ac81e7 0x1d3406e87ab0d4a 0x1ebc08387b50f26 0x4bc25f40e38092))))) (q (q (q (q (w 0xfec145877c81ef 0x1c7444181ad029a 0xcec07b83ed0766 0x154c4c881cf01e2) (w 0x38c097812d072e 0x1246da804901ba 0x2a1c0328e8a8093 0x1961e383cb0676)) (q (w 0x41c024815d19bd 0x1a54000886c81bb 0x318a000c4610d26 0x136c218865b043a) (w 0x31243d584610f6a 0x640cd864a81c7 0xdd407180b10262 0x8cc045808307e2))) (q (q (w 0x1a942768001053a 0x36d4097801f0f72 0x5243d58c49014e 0x239408387b50e9a) (w 0x3743d7812d1156 0x20e024803f035a 0x4bc07b83ed039d 0x22ac04180a71b6a)) (q (w 0x12606e8049025a 0x20e48182290ad5 0x1e5a06ec249063d 0xb0c06e40e38d4e) (w 0x34a469f819881bb 0x3e60dd8cec81ef 0x114422a840506a1 0x176432805c820f)))) (q (q (q (w 0x1414338804716d1 0xe0c2468429094e 0x2c42d38459045a 0x172096c40b144a) (w 0x1761cb81b108c2 0x10ea098c1cb020d 0x2b74045413d8a3e 0x32fc28a801f03b6)) (q (w 0x5365778bf709c2 0xf3a074c0e90fe5 0x102425e418b969e 0x209c03283ed07de) (w 0x1961cb81b10cca 0x67602184bf0149 0x68e1fd848d0521 0xa9c15282790a8d))) (q (q (w 0x4d409c802f0342 0xfca017c5cf0c0e 0x39444cd41cf82b2 0x79e3ed87d7130e) (w 0x16602c84930b59 0xe5c084806d0b0d 0xd0c05586ba8213 0x117c22d83db07ee)) (q (w 0x43c5c685a28157 0xa8c049836a83db 0xe4a049c41301be 0x275206fc65f0c0e) (w 0x1b61cb806d07f2 0x25ba100c9d50075 0x1be44c380bb11be 0x2ec049896e840f)))))))) (q (q (q (q (q (q (w 0x2d433187030596 0x209c42481e7030a 0x19a42de860711f2 0x327425586710cca) (w 0x21bc3794093835a 0x2ba433186f8830b 0x89e138842c83cf 0x8a61c984ed0e0d)) (q (w 0x6f2116c4ed0b35 0x1ac01d41bd8436 0x6e60dc803a80d7 0xea033c0670075) (w 0x6dc01d422b8456 0x186030803a836f 0xea121c9b30075 0x1dc401d4249923a))) (q (q (w 0x99610d8b8e849f 0xea13ccb9f0075 0x247c01d4285986a 0xa46663803a8517) (w 0xea037c21b00dd 0x340401d42978c1a 0xb2669d803a853b 0xea167c21b1985)) (q (w 0x86c31142d999d6 0xb961a2803a85c3 0xea173c21b1d05 0xc4401d42e998b6) (w 0xbf6466803a85db 0xea155c2ab0075 0xabc01d430396c6 0xc4677d803a855f)))) (q (q (q (w 0xea108c2110075 0x195c01d43178866 0xbae175803a863b 0xea191c7fd0075) (w 0xda401d432b990a 0x6a60d4803a868b 0xea1a4c21b0db9 0x75401d43519726)) (q (w 0xd66634803a83ab 0xd8a08ac1150075 0x45c01d43638436 0xda610d8534822f) (w 0xea147c28f0075 0x96c01d409d813a 0x49e093803a84b7 0xea0c8c1910075))) (q (q (w 0x86c25141098212 0x3de07b803a8437 0xea0c5c18b0075 0xfc0d6403b80da) (w 0xdae0a48caa80db 0x6141f98ad30481 0x6720c2c6f30d32 0x6c4455805f0506)) (q (w 0x6b46c386b311a2 0x13b43988739089a 0x1243a1870d0e7e 0x1b419484f0833b) (w 0x23e44688cb3094a 0x15c435586b3124a 0x185c39b428389da 0x39ec141845908c2))))) (q (q (q (q (w 0x1d0c386819d0e6a 0x1f9c39f87390e52 0x1c320cec29b0092 0x5c1a843298092) (w 0x80412181090102 0x28a41cb82e10076 0x20ec255403b8972 0x5c0b881731bce)) (q (w 0x8cc1298be9028a 0x20630a8665063e 0x5c60cd823317d1 0x37ca01dc03b0339) (w 0x16bc07d8df91762 0x1e5c27680210666 0xb1c3cd87a10f4a 0xec0ce85751b2a))) (q (q (w 0x113403281ac8077 0xec07d86d100cb 0xa6c27a87930f36 0x99a0b9c7a109da) (w 0x5cc100c149050a 0x1d7c30c4173833a 0xa6c27a87931136 0xf32121c1a109da)) (q (w 0x1ac419d89451566 0x1e646c3896d10e2 0x90c01f806d02de 0x13b40b981a1047e) (w 0x1e843d2879309ea 0xec024829b0f36 0x11846f041738776 0x113403287ad0da6)))) (q (q (q (w 0x1a0402d406589da 0x1a3435684bd002a 0x4bc5ff8821079e 0x1b467f86f5072e) (w 0xbac0d080650292 0x1ed43d787b909da 0x295202dc19d0076 0x264433284bd0676)) (q (w 0x11841cb81b10086 0xec22681ad00cb 0xbae66f819d00d2 0x67417581490211) (w 0x18c6f888708213 0xcf434684ed0342 0x18e163839717fe 0x18c74e839717fd))) (q (q (w 0xc62031c06d08c2 0x135418086850c3e 0xb845ff84ad0e36 0x302c41a823f072e) (w 0xbac03187f10fea 0x67414d82c70212 0x4fa02dc05b02e6 0x87414040638202)) (q (w 0x1eb4362840b03da 0x3145d880b50da6 0x13b42d786f50312 0x1ebc3dc86a50f56) (w 0xa6c3c9874d0f6a 0x1bcc5d886d08213 0x38c276853701f6 0xc04005413f8f42)))))) (q (q (q (q (w 0x7cc1ac8ab10202 0x5c418f41738816 0xb7430f86071166 0x11846c38ab10d6a) (w 0x5c61638173035a 0x20fa0b9c4ed00ce 0x43c4e8867111a6 0x396439041f38816)) (q (w 0x24c3f287830ce2 0x67414d803b03e6 0x19c02d87d707b6 0x424163813f02e6) (w 0x24e0ce805b0076 0x4fe5618e4d0db5 0x1f7c37e8c9d039d 0x24e0498cde82e7))) (q (q (w 0x27dc73885110979 0x28042d180d313a2 0x1c920e7c0670f4a 0x23e430f80810d72) (w 0x2b0c5d8822d0cbe 0x6240e781ad016a 0x202c3ed806702e2 0x24c3d287f50eba)) (q (w 0x16c01d8109058e 0x57a040c19d0536 0x4bc5198145018a 0xa1410540938292) (w 0x5ca084c14902da 0x1f4441a8343050a 0xb1c08487f10fea 0x52401f806d0126)))) (q (w 0x67402d803b0102 0x7b407987ac8103 0x1a943d584ed0342 0x1d343da87af0f72) (w 0x49c29b0f26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,913634207547897744559163695138),(1,218255339962378),(3,14429347855),(5,1277980),(13,14161666199),(14,6510901100099409209559073666826257),(16,12483534963),(17,1058448727105191982),(18,1695927),(19,279805884528870633537433624608),(20,1917043),(21,15704932439),(23,8782565639842110285384908540207126),(28,12282290222),(29,1058472368752451639),(30,284760364990507753233357332512),(31,1761313),(32,102265185058849),(33,129206509445262),(36,1523743),(37,581901641863243754974549901343),(38,14429905008),(41,9731956782),(44,23575307996200166655909898),(45,1058472370162319415),(46,71032029291302974526840854),(48,87420906364974),(49,720663362091032721),(50,8670902037838190796832),(51,10671480878),(53,13892706350),(54,704545),(55,927828394321764399),(57,1058472919314014322),(58,824258247879999602),(59,4169428079252425007129),(60,842260551090184256),(62,1058472920455176344),(63,129208119935007),(64,1058472368751960110),(65,1072086299564922611997035716622),(66,7140254992527219401449136326303776),(68,62870636585529175610343564),(71,708186330525489717430808944659),(72,8671010163267883942002),(73,569514684613687320821631410208),(76,571962754934051680284775284758),(77,1917106),(78,977399330868158510),(79,579386165109964400255448588310),(80,102815948431406),(81,710640149700285549333606301718),(82,14228750536),(83,102265185525793),(84,792727004046802990),(85,500954136914040568625366293155679532867616),(86,2398324453952106733582),(89,1072111387911702669827462397966),(90,18943588268311194510422012578471624736),(92,13024441710228787355670),(103,23878683261842329021177881),(110,11806425149669825126432),(111,12654930353158818750489),(112,7261870192064704909931283600498710),(113,927843784329928762),(114,64987511270063823201181838),(115,70427492918818678030581896),(116,15704342561),(121,2312449739784044436121603673440288),(123,8670793972341076508718),(124,127558852731063),(125,34155991763765507513384977),(126,4766829272729370187430001906024479),(127,127006882013353),(131,1040450275608461462),(133,927820695592099855),(134,119309226369078),(135,106393404739511548918751264),(136,794791661286778406680201003037),(137,118210050277488),(138,1058472918575620142),(139,69823841746828046554710062),(140,12215115830),(141,102816619053134),(142,7464206540633027911417273931735074),(143,118211594543257),(144,121508115734677),(145,14430052505),(147,833264898251276334),(148,111229661591425212305875001),(149,127008022347799),(150,69823399115004331484774431),(151,129202213765184),(152,1040449725114032278),(153,106393073004354200043700256),(157,16624574865262352122691598),(158,1058472920589451378),(159,510074821684515387709254467616),(165,97318121644078),(166,4685796229607097609664205897801873),(167,874021033058849703535061688342),(168,8154402232967904018479),(169,86871620321313),(170,129208120172658),(171,31133418915283602346598425),(172,188573224206392),(173,819717258212679727),(175,10470228001),(176,38219483505852614038905192584080490528),(178,118209714733110),(179,2332717292596104332464664281817110),(180,10201727009),(181,1360122824748253219),(185,64683139628008211053215799),(193,247723820377620494),(194,7627032855660173533161111750656055),(196,7651205209),(197,932356184949768238),(200,118209781841966),(202,871613159300423935227727183894),(203,8670789456647290773568),(204,12081004712),(206,1058472368752803895),(207,255045873156951779398740230154),(209,319902149109166694050550820899509800001550),(210,767611684168065468537604784168),(211,1324114369164148775),(212,8670811988390463815726),(213,11342766126),(214,1753174),(216,12987566287609920151584),(218,129206710804680),(219,127005875298350),(220,15503515694),(222,1035927981128998959),(223,127005874454574),(224,38385819378638715629774103977136676896),(226,222109201236019),(227,86743637538542289527496718),(228,4784070647042639330752900292227786498428289034),(229,119311441690777),(230,544750443698991235197847158899),(234,129205166858286),(239,581901641457230741620535795826),(240,1908873),(241,279803768244540444497489870862),(243,56829162284100301369451494536578220087),(244,10994736881380184383498),(245,15503999022),(248,15533198904253286375446),(250,87421711753366),(252,1058472919313989746),(256,837756945758011425),(257,2373319253934111589751169952874530),(258,31435871731116696058249230),(259,68629021978484494576648507321936887863),(260,10671595553),(261,83567246057496),(262,851283145856974962),(263,127243685661941274161635350),(264,102816619421742),(266,1058472920454709362),(268,6491138638913927324678317725335584),(269,8671010159969348501551),(271,279806791481530298336880934944),(275,9003029023752843591794),(276,93697359303266760305074223),(277,96768433111086),(279,1022607993285230248612063797330),(280,26296202859673312393682958),(286,124259243802738),(288,1396163716931960857),(289,460548153169448542503459741728),(291,12214255649),(292,1062978718233223214),(294,12323073621712031006734),(295,8375664079362954739758),(296,14351922699557398528015),(297,11812397102),(298,31435871654542306642878486),(301,716158662750642222),(303,11437373171306787553299),(304,118211191816345),(305,11437499269896189689875),(306,1058470170803519535),(307,102264782405665),(309,100617462112370),(310,102816485367922),(311,102816619585650),(313,100067639189619),(314,10200817688),(316,1040428282355720238),(317,118211728760977),(318,127008022642802),(321,2312474500398587844059867726151714),(324,2312474499491893375747959319371798),(325,932332544376094766),(326,106391301806169801298804766),(327,127005002817582),(328,101167351980078),(329,842273745968218226),(330,7969808679346279465096),(331,1058464122482343982),(332,66497783087353573571510412),(334,8375664084310824402990),(335,87971601817615),(340,170981843468344),(341,102816619036718),(342,128657223270489),(343,6899906540715874902062),(344,70424098317036515861332000),(345,87421510402193),(347,70428452365695938834120819),(352,15089887043596923011106),(356,127008761110574),(359,8707921672960638025775),(362,93469830922286),(364,113810863341614),(370,127005405356078),(371,8633846428353745231919),(372,129207784284206),(374,842260551761535022),(382,932333094467485742),(385,1062978719843835950),(387,963883580156223566),(389,279794095989347741577211330592),(390,102815948423322),(392,127007485935662),(393,463043376060961994285355622414),(394,1945599024791339022),(395,87421510426670),(398,113811266019374),(400,118208171557009),(401,53199119357155449502834734),(402,1585381975316463648),(403,13758709875),(404,12483543155),(405,96768365830190),(406,61356564410153483244929038),(408,118211661627592),(409,102265050841121),(410,127008761249990),(411,977397681265098894),(412,15200626076825239683089),(414,126454307012641),(415,1040445325859037242),(418,6641625090540632915998),(419,1468229558850879559),(420,70729835063185730297724975),(421,968390482010366106),(422,1040434328931033134),(430,500188225372323113556076912666),(433,69520835506133849342664751),(434,126454441230369),(435,8486322012607902048303),(436,11142482000992471924750),(437,10671570977),(440,819738702582046743),(443,70729023352407690131652624),(444,12323352835543146250254),(445,837753097937174585),(447,1585388572386189344),(448,115462613713011),(449,120960708722802),(450,4665464295147507733390974425366575),(454,8523332624587973640208),(455,118210050646062),(460,222653386473482),(461,14832353313),(463,30226244885683268952932362),(466,1058448728715903022),(469,113813212414094),(471,842268247806033966),(472,12618257541394147573815),(476,569514684466311547505743290383),(478,124258908258418),(482,842273747042017394),(490,128655343976476),(492,15053052125886106181711),(494,224852409729034),(495,3689767695691845009436),(497,1824012830304206920),(500,247617025176164644919093821456),(501,100617193595030),(502,116562259992721),(505,1540278906014588953),(506,118211392749710),(510,284756435391235138336973930506),(511,10604118049),(513,10994750418568285085706),(515,6715299437806084169751),(516,14295916658),(517,14430134386),(518,117661972979827),(519,1747451636638908488),(523,128658296356969),(524,1837523629186318408),(526,14429577330),(527,126453501706273),(533,1769969634775760968),(534,134155586650226),(535,55501962298995931146417939957531533322),(539,100615985537177),(546,65592158768899718504431758),(547,134155586912370),(548,112163609067634),(550,129207046365298),(551,56220917365828906513711120),(565,1058472916629209118),(571,12148154512),(572,8782530970267713599941270992846879),(573,1053960524130369650),(575,1035941171509780551),(576,1058448729051603058),(581,129208120270962),(591,119311106113690),(592,279803768576604373966018437152),(599,12550815901),(601,194621209395299),(603,15705358563),(604,15436898419),(605,15705333875),(606,14094516424),(610,134705409581170),(611,14094499994),(612,842273747646120104),(613,842274297670369447),(614,1841990941372817435),(616,8117414156033902870561),(617,50180385232885341968731617219062284306),(619,31435871654537908059422734),(621,12618036870511105531926),(622,14430150810),(626,842274297670369430),(628,118207835979890),(631,124808731189362),(633,16443416690),(634,102266795671609),(636,12214730809),(637,15638249640),(638,134704335839346),(640,15503999159),(644,14942074387581001416719),(645,11437274089914821189654),(656,15052993577442286829597),(660,118211593429015),(663,2139975450332613459978),(670,279798327561762288056119066655),(671,97021979058146242017361942),(674,134704537428083),(675,4206118886174890352650),(676,846820507706706249576388157522),(678,842273746773524594),(679,124259244089458),(680,1040448076047851662),(681,129206509060238),(682,8486430098996811202592),(683,118761685827698),(687,8486322015910195494942),(688,1040433780786192499),(689,1012721393541430119660534341646),(691,124258907758706),(692,13577312593941759467568),(693,8782530966035846037480816169443342),(700,1022662088029581465168818470943),(703,2292159902540046377447467346436130),(704,123623216746345976574484494),(708,8671010161618616500338),(712,63472774930821286742712334),(713,14315123789751604543522),(714,927828391099752463),(715,1396198901304148006),(716,255044967754003262176997089294),(717,103371644007149794470060087),(718,569514683359232170312969084960),(720,3514655),(721,1017931725769457778),(723,127008090284239),(725,927828392173494287),(728,450657930411919904025178538010),(729,15503843374),(731,837770147146154099),(732,3449113),(738,3383583),(742,12214599737),(743,3547423),(745,14647165183078376472610),(748,217710953578554),(749,1860035030454681622),(750,3186983),(751,2398346975799809409046),(753,12987485171139580911648),(757,117660227362905),(760,3481903),(763,100615985537169),(766,103669595281448314618511385),(768,6936818046562150334579),(771,3547447),(779,14497276018),(783,3547457),(784,13097638680886774136866),(788,224308023345210),(791,134155586953330),(793,117661301424243),(795,102816686727282),(799,3252579),(800,124257364779122),(802,24181431311140196295327758),(803,3514703),(805,34155954793723863949950990),(809,846779546565165170),(812,3449175),(814,3514711),(822,34156139369260889183739936),(826,10738720925),(828,9039972078437486870642),(830,34156139364757839647727686),(831,945844442769850512),(837,11806425149670160719904),(838,10470162465),(850,113256207884352),(852,963870386016690230),(860,11806208973589243494429),(862,1445717610041311280),(870,2271889873847502041422045460684834),(876,15503999127),(887,15638143153),(898,111229661834623443360555056),(900,12483190880),(902,102265185525790),(915,103916064104563),(917,15638077608),(928,279805582297415733729571758112),(943,127243648840519516873482278),(945,842273747041992818),(948,111611974123661),(950,1058473471284396146),(951,463043376061025054576750100511),(968,842273197286178931),(972,117660227149882),(975,113810125045910),(989,842273197487636595),(1004,711652308370792478),(1006,118761685434482),(1010,12987543773460409483296),(1011,100066161795102),(1013,100065222270992),(1023,34155954825249611701420046),(1026,96722736381093845670412320),(1028,257522661221303457866307723295),(1032,931000430673260010152024014902),(1035,10884029392041627942946),(1043,3383655),(1044,129207784399021),(1049,23878056036510077672480790),(1050,126451421356128),(1051,8486186883179208253529),(1054,34156139369260888915304480),(1056,2941215),(1057,19647110820264355939172366),(1059,85769423659067),(1060,3449209),(1061,127008761110678),(1062,35063018201395003558060064),(1064,119311240405144),(1067,3383599),(1068,11806970149549589790752),(1070,1058449279075696686),(1071,4280081522648351703072),(1072,1916979),(1075,279803768724178316658479456278),(1076,127008761127078),(1077,231454982996024),(1080,3837386686476415598630),(1084,4280040977605710970912),(1089,129207381934287),(1093,34156139261164601313984526),(1098,11142297321521979711530),(1099,3023151),(1101,11806425149669892284448),(1102,14206428078128464511811598),(1104,11806735945873540644896),(1106,827014072463315075702471385119),(1108,376367927897621389974788497440),(1109,10604380193),(1110,124523528821360612035919904),(1113,1396151622304153638),(1114,10201276503),(1116,26297162157928485549760526),(1117,14508844018487257410519054),(1121,279803768576604364068803043350),(1123,13577312604387119996975),(1124,19647258394216945615552526),(1128,3514721),(1131,3481935),(1132,24181431311148993462222862),(1133,3449143),(1137,13893214362),(1138,10604445729),(1139,3383607),(1140,4280113030251879383062),(1142,11843201539279130247199),(1143,2398324453952576544793),(1144,2810167),(1145,195611453197918226425913270294),(1148,3383639),(1150,2547999),(1151,1396207697464320050),(1153,3547439),(1154,26599578134329822517215302),(1155,116560246309013),(1156,15705006261),(1159,117659958714422),(1164,102815008735374),(1165,113809050566672),(1169,19647258394225192422604814),(1170,3383631),(1178,8486340029205837258813),(1180,1612350795918393382),(1181,19647110820264355939139598),(1183,14508844000472858901004302),(1186,3481969),(1189,127007553347726),(1190,11806208971939372072977),(1192,12416630957),(1193,128656954998938),(1194,55315034689386229911437448),(1197,118211393175694),(1201,9664077871),(1202,4949452671064026619587861047271456),(1205,1693416687716180024),(1210,19647258394225192691040270),(1211,3837319114888812216342),(1217,120960373448863),(1218,111611974221965),(1220,13208332681418425950255),(1224,129206509420686),(1227,1441187618577842208),(1231,86864707313694),(1236,279794095952431733781381193750),(1237,19647258430258388293386262),(1242,102816283967647),(1244,129206710821018),(1253,3449191),(1255,968389380955103382),(1256,14430126247),(1259,114363102478503),(1261,91269531901977),(1268,12987016787981636993041),(1269,963870386419859479),(1271,15772262554),(1273,129206576603334),(1275,118211594494102),(1276,19647110851799450076315670),(1277,6715263390866586460175),(1280,118211660873787),(1281,26599578134303431016529942),(1289,16926990841650492131688462),(1292,12618036865563303231567),(1296,29319698112917294823981070),(1299,15772434637),(1303,1585320400987488288),(1306,122105197422654854925770786),(1307,29319698112943136233275424),(1308,1544765462205054998),(1309,26599578080273431238426646),(1310,102816485294234),(1311,26296202859679909463449626),(1312,16926990841650492131721238),(1313,14508844018487257410486286),(1314,26599578134303431016497166),(1315,29319698112917294823981078),(1316,13577312604388730871887),(1320,1585320400450560032),(1325,12282306713),(1332,14497276114),(1334,13960339658),(1336,34156139369260888311283782),(1337,15503999081),(1338,972886933268275348),(1339,111225344855148633803726895),(1341,411078048925822023393198867443441444667426),(1343,10551929453568162258970),(1349,61056435924611024069853206),(1351,15571149026),(1366,11437373169657520209951),(1368,3837319119836950233120),(1377,13825605713),(1382,34155954829744963448070176),(1383,534854176828936409132123234440),(1384,12550750365),(1388,13577312603837364265008),(1389,11142189240628413808657),(1393,1441187618913443872),(1398,120959836577951),(1399,127008761258150),(1401,15532676481198953259030),(1408,14764630091),(1410,34155991687204313848217632),(1411,1441205211435073561),(1415,113652309221987349571502152),(1421,827042477460455760500823244872),(1428,1504253408134668358),(1432,130305953980587),(1436,289712427268365146958739079202),(1438,100957481266335730660638790),(1450,127008761110687),(1459,127008090284215),(1470,103366643761311),(1482,1932165742687092768),(1486,1062970472500002995),(1490,15772287183),(1492,97318390079534),(1493,10551929453568162258958),(1496,10671562897),(1497,13245271208861257801798),(1498,113947088066166841755746318),(1503,69823804902827259978784790),(1511,977382834770772112),(1512,129205167022126),(1515,52780920610863),(1520,129207784562858),(1522,11031603344631304355874),(1526,19647258394225192691089440),(1531,15503999119),(1532,34154552751084675411476494),(1533,57128054056024804384047118),(1534,118210788769881),(1535,13557293213),(1537,129206173147179),(1541,1035927976296177703),(1543,127007553347743),(1544,9039300948623043788832),(1550,12617969311018801094687),(1554,26296202859679909463449614),(1555,12322934001327489499150),(1557,113254932553775),(1558,279805884750272098667825020966),(1559,927828388952268815),(1568,98967590600768),(1572,1035945575864393792),(1574,13872474023115677769815),(1575,833266547921461360),(1576,130307833036971),(1580,11812552750),(1587,968390482211307670),(1605,1657386792527913008),(1606,13577312604388663500847),(1607,126456320385126),(1610,120960373448861),(1613,255041945181199821217651351566),(1614,14362542169),(1616,711652310518538270),(1618,842268248410013742),(1622,927841585306673206),(1624,7600878300365559554063),(1625,12987016787981637378080),(1628,108202698242195238399959087),(1631,127008760987814),(1642,124806650757288),(1644,1693417239149862968),(1647,1884256),(1649,3579060206902842753046),(1656,12349530255),(1658,1585320401323089952),(1661,118209849516198),(1662,8486430102296889712670),(1669,8486430115490425069607),(1673,15704998003),(1676,98967590600800),(1679,12322780866295170981919),(1680,100949106358957323512569887),(1683,26296534923593984359268377),(1686,100065759207481),(1687,10201014327),(1688,747805852612901954708832616486),(1689,12550668447),(1690,127005942538393),(1692,10551893420373096783894),(1694,86441406191725022686732313),(1704,13023694080254446665745),(1708,927820692370874383),(1712,91281500151093737711550502),(1713,279803768724178326555694850080),(1717,11806208971939774726173),(1720,100616455241785),(1723,240186664156269352916145717279),(1725,8117382631936224346265),(1731,13872419971122982297655),(1733,927841584031473721),(1736,10604478497),(1738,12483190848),(1742,128656686399566),(1745,128655343992862),(1747,128655344189494),(1754,15704997952),(1755,126451421356096),(1756,837753100084912186),(1758,113260301500449),(1759,15704998000),(1762,128658297012326),(1767,1040449725315760209),(1769,279803768576604378913216659487),(1770,12483190896),(1771,13577312604388730609711),(1775,1855545175863590960),(1776,34155991763778151293124625),(1780,127005942538399),(1781,100616052662417),(1785,102264246001680),(1790,128655343943704),(1793,1035945572240769113),(1795,14362214489),(1797,15704997984),(1803,134155184078957),(1806,255044967790932805512935850016),(1807,34155991763778153507848224),(1811,34154552733070276633559054),(1813,113262180851790),(1815,14094147738),(1833,684626315714240545),(1834,113810192195737),(1836,15975173134247602159645),(1840,129208120107150),(1842,12215058489),(1843,14497276047),(1845,113259361976353),(1848,93469629595694),(1852,16926990787607296603275286),(1853,927828391167139870),(1855,11806425149670160793647),(1856,127008090284185),(1860,86441110935733452277014553),(1864,1035927977369919527),(1867,5313130711024602046502),(1868,195611453197918226425913270297),(1869,96768432914478),(1870,85769423691809),(1873,510079051633395754579089604622),(1875,4665484102188652763256395961466894),(1883,13873000935474913091639),(1899,819738700904136727),(1901,1058448727910498350),(1906,34155991687204313848209440),(1907,113261912113209),(1911,127558852329543),(1927,102266796138550),(1928,11142342363015744405542),(1929,119311039037584),(1943,13557522589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c44a82e30615 0x185442b823f0342 0x43c3f241099136 0x234408487d707b6) (w 0x16c01d889b0c3a 0x3964342410f8102 0xcec08089890e4a 0x115c4fb84ad093e)) (q (w 0x28042d1861701a6 0x166a0b8c7a50536 0x2ec4405822911e2 0xd0c05a88711586) (w 0xb1c0c48171035a 0x3a44405875d0f4a 0x67408787db0536 0x16c01d8093058e))) (q (q (w 0x4243fa410f8102 0x24c163810f0fe2 0xee040805b0076 0x2cf412f80030c71) (w 0x1a0c5d986070c8e 0x81449c80330d0a 0x312427681a1185a 0x1ebc3dc86a50f56)) (q (w 0xe3c9874d0f6a 0x1e5c73f82dd1165 0x1ad41a1861f0c0e 0x13b40d08d8710e2) (w 0xcf2019c461058e 0x24e0a4841f00c6 0xcc74e80630dc9 0x5bc0b6820b0126)))) (q (q (q (w 0x1b40018149033a 0x16c040803b007e 0x11941cf403389fe 0x30402a8bb308ba) (w 0x95426b8cb910e2 0x1f4441a823f0686 0x1fb43f887f51816 0xc16380330eaa)) (q (w 0xa6c01d803f00da 0xe040805b09fe 0x209c15285291311 0xec2019c1a111ce) (w 0x11c0d1403b9892 0xe5c2a989b90912 0x18e53f80f100b7 0x37ca040c5b30005))) (q (q (w 0xc7c119824b05ca 0x1e5c01087110222 0x1e6c3c984f50f4a 0x2042ba84ff0f3a) (w 0x1c32040c29b0006 0x802049c00300fe 0x20604080930aea 0xe5c2558dcf0359)) (q (w 0x4443cb833f0362 0x23443ce84ff0f36 0x226c01087110c3a 0xa6c3c984f50f4a) (w 0x2062ba80030102 0x15d404080210665 0x1bcc2258bbe8103 0x2c406485891b72))))) (q (q (q (q (w 0x1fc235829b042a 0x24e00180810916 0xc064c48b03d5 0x29cc6c3410f8102) (w 0x24c30c81ad1092 0x13d43d2879b1136 0x122c087829b0f26 0x23fa049c0030102)) (q (w 0x2942168aef04b2 0x24451385590c0e 0x1a94659885f0ce2 0x122c3dc821b0f56) (w 0x5540d687af08c2 0xa6c0018081021e 0x20410d810e82df 0x35641b441718006))) (q (q (w 0x66c062814502ea 0x4bc48180a515de 0x32cc3388091144e 0x5bc73281710f56) (w 0x122c3dc87af08c2 0x11ac0878155035a 0x20414d800300fe 0xb741718bec828b)) (q (w 0xf7a0b7c23f0616 0x1ae42b783a10836 0x185435584ab19ea 0x5c630288e711a2) (w 0x96416e8c110859 0x1fd470381711166 0x2bbc0cd816f1002 0x24451380a506be)))) (q (q (q (w 0x43c0aa81ad0916 0x24c14d80030102 0x1e5a049c145058e 0x2a3a0a2c7a50942) (w 0x6620b7c48b03c2 0xa544a8817183a6 0x11ac062819d81da 0x5bc049814900fe)) (q (w 0x1fe14d80030102 0x6341678679044d 0x122c03f8cbf031e 0xa6c0018081021e) (w 0x2441aa80a480ff 0x32745df8265072a 0x1b403f8275080e 0xfc09e810f0916))) (q (q (w 0x20414d80030126 0x1fe1fd84868007 0x1152040c19b1ddd 0x6040b540918676) (w 0x203c11f88588127 0x494213840c821f 0x344a092c49b1c5e 0x181c10c41a38006)) (q (w 0x361c03086b50c3e 0x168c07d81ad0da2 0x68c6e284b709da 0x26c12c87a50f26) (w 0x1cbc14d84f50006 0x27a422740618092 0x23440d68799030a 0x9f447388f91092)))))) (q (q (q (q (q (w 0x2c430a86190c3a 0x1e6c3c980990636 0x124397829b09ea 0x73e069827c830b) (w 0x91440b41d38346 0x181c06e831f034a 0x217c33882870c3e 0x16cc3cb80e31966)) (q (w 0x133c0c281d30f32 0x12427a872f00c2 0xa6c3cd809b04b2 0x1e4c001879d0e96) (w 0x303a030c1a30f4a 0x28bc0a2818587a2 0x74c46881ad0f32 0x1cbc44d87a10c3a))) (q (q (w 0xa6c02484f50486 0x1e6c3c987a500c2 0x35ec13840618346 0xa6c04d849b0202) (w 0x99c19981490006 0x96a020c0610082 0x2ac418083d50202 0x42407d82ad0dc6)) (q (w 0xb1c20b80e90b46 0x36fc2bb8dc51b46 0xa6c25b8db51c16 0x1240d180410006) (w 0x9c40c9876880c3 0x4045ff825b0532 0x27a41bb40fb8936 0x349c46880b11bfa)))) (q (q (q (w 0x1ae4180861d0132 0x15dc6df80fb0e46 0x6b404d82590082 0xc6da82c703a6) (w 0x28ba07dc29b0346 0x18746ce88d1030a 0xab407d810f0942 0xb1c07481d3035a)) (q (w 0x382c6df85771b46 0xa6c02480611b6a 0x462001c0410006 0x943964041804a) (w 0xc02080490006 0x1860018f0e8083 0x1fd43f88c9d1151 0x1a406983f481d3))) (q (q (w 0x62405a81ac81f7 0x11ac1ed873f0322 0x1ca439a87430e72 0xc024872d0e5e) (w 0xf02080c3290082 0x1cc2040c2230102 0x62470f41098092 0x10439a83db09da)) (q (w 0x11ac11f873f0e86 0x42402487430e72 0x368a080c1010652 0x16da080c1010092) (w 0x404030803901a2 0x226c2b48cb28213 0x2cc08886710d3a 0x1c3ce80e30e22))))) (q (q (q (q (w 0x15d401085731c56 0x1040848d95047e 0x86030810101aa 0x38aa071c0b30629) (w 0xf464741098082 0x8408481ad0bd6 0x8603081010ac2 0x2ec44238b070e0d)) (q (w 0x3752030c7b90bee 0x462010c7090042 0x49a084c1010006 0x19c14882bb04d6) (w 0x424080803901a2 0xc0b241098042 0xa0c15e89ce821f 0x1eac3a681890816))) (q (q (w 0x10435287b50082 0x12842ce412781aa 0x273c0728459057a 0x35420587dd083a) (w 0x404010810f024e 0x2d2072c0410212 0x1e04656878b121e 0x104001877b0e92)) (q (w 0x2d607281ad0042 0x1eac35280f30f69 0x3ce02087930e9a 0x13b45d88ac3004d) (w 0x49e2ce87d708c2 0x1e840a2c4ed004d 0x11840a241858f32 0x7d4094418987b6)))) (q (q (q (w 0x187c4a2868b126a 0x15dc338866b0942 0x6140c487e508c2 0x344079812707b6) (w 0x6b402081090042 0x2d608080b501ca 0x40408780d504f9 0x2d5206ac0b50042)) (q (w 0x2d46da80e58916 0x404001877d0042 0x66c16f8f1081e7 0x215c30f876d0d16) (w 0x22b433884eb1b4e 0x32b44878cb3004e 0x84001877b0f02 0x8fc06a80b50082))) (q (q (w 0x3672087c10901e6 0x40401080e50082 0x49e245884a81cb 0xab425082bd1bd1) (w 0x3940808021024e 0x2d406a80f3021e 0xb7c53d41298212 0x1a2c049827f05fe)) (q (w 0x19c4260861f1206 0x1284659802706f6 0xf6c09480c7116a 0x404001810f01ca) (w 0x3540d680b5099e 0x24e08480f3047e 0x1844b1810b0165 0x1043d287b90c3e))))))) (q (q (q (q (q (q (w 0x186001878f01a2 0x10441e18251081d 0x10f41c48b29012e 0x11fc04284db19ea) (w 0x294402681ad1c0e 0x184324865f0ce2 0x20043ae81011016 0x84001878f0fb6)) (q (w 0x18604980410212 0x36fc00181270f1d 0x344049802100c2 0x40400180930f1e) (w 0x382a042ccdf00c3 0x49c3c2409380c2 0x21404980d10006 0x8403080030f0a))) (q (q (w 0x11ac6d140218202 0x7dc05440618e1a 0xd1401c832301ee 0x32c00f895500a6) (w 0x2160a48003048e 0x8fc29980a70001 0x36444558e7b010a 0x84036873911ca)) (q (w 0x10439a87310e52 0x6024873f09da 0x6000804900c1 0x4020c1491bd5) (w 0x1860018021048e 0x91c346843702d1 0x18400080030042 0x12402087428003)))) (q (q (q (w 0x1060018021048e 0x31c0b181f50e49 0x1ee40208e530dca 0x8412380490e86) (w 0x28d2000c0010006 0xb6c000400387c6 0x173c00385808043 0x11b434e8c490a42)) (q (w 0x20f45248a710cda 0x36dc3d587b10e9a 0x1cc43d78d910e26 0x2b441c483970f72) (w 0x12e418185190a36 0x377a020c00117a2 0x13544c888270d4a 0x12cc0cd80170466))) (q (q (w 0x18fc2768e711d36 0x1ee43d787b5025e 0x45e884ff0bb2 0x15fa020c0410042) (w 0x1c14296855d0ab6 0x186c424894519b2 0x1f4440284ed0c32 0x362c3ed87510fa6)) (q (w 0x425c83030a36 0x6b40038c268093 0x29c43498343124a 0x210a030c4ed1492) (w 0x31640d68233000e 0x13e43c880fd01e2 0x45e8878f0e86 0x33642ad83d8810b))))) (q (q (q (q (w 0x24944248581077e 0x185430c80070b8a 0x173407e8805035a 0x1ce43f687550e36) (w 0x46c880610f0a 0xe241cb80850092 0x3644181851b0a32 0x1045e884b915a2)) (q (w 0x44440240498002 0x24e39082c700c3 0x1e2c3fc87d70fe2 0xe5c6c880850092) (w 0x13fc25c851915a2 0x126000804117a2 0x2f441cb806b0315 0xa5c3e740858002))) (q (q (w 0x3b9c3c0873501fa 0x6b2042c001010a 0xcec1a184590aae 0x25e276867d107a) (w 0x1d0c27c80fd0fd1 0x29e000878f0226 0x59416380610015 0x3872030c00109fe)) (q (w 0xe2403081ad08c2 0xf6c28d84c30492 0x2f445688001012e 0x24a030c001014e) (w 0x337c030878b0ff2 0x18fc2598085014e 0x13fc56885d91b22 0x4024804117a2)))) (q (q (q (w 0xaf427240498042 0x1a7430f880503aa 0x146c17482ab1916 0x18600084b90606) (w 0x1fc43eb83db1115 0x11c1198d9100c2 0x8ac5688389072e 0xe428c851b1db6)) (q (w 0x1045e884b90606 0xe600080490556 0x194c0d4826f0419 0x45e880490072) (w 0x38bc5988b9c8073 0xc3c79784af0936 0x2020c0010206 0x9b4000404984d2))) (q (q (w 0x216184800080c3 0x2049c1ef0001 0x40c000409797a2 0x2a60828000814f) (w 0x205ac2f10001 0xbdc00040d585e6 0x3ce17a800081cb 0x207bc30f0001)) (q (w 0x840f440fd85f2 0x40e13780008203 0x2050c0a10001 0x1534000410585de) (w 0x43e01085d88213 0x2093c0210c51 0x2df40004129849e 0x5a6300800082c7)))))) (q (q (q (q (q (w 0x20c2cedb0001 0x32540004189994a 0x64656880008317 0x20c9c4c90001) (w 0x8469841a38996 0x6a62728000834b 0x20e9c6410001 0x8429741d5853a)) (q (w 0x7a6010854683c3 0x20f6c3af0001 0x217400041ef8ec6 0x7d61d2800083e7) (w 0x20fbc9830001 0x34cc000420195da 0x82e1768000840b 0x2106c2ab0001))) (q (q (w 0xabc00042158606 0x46e08d80008433 0x210dc4af0001 0x844000421d9052) (w 0x89e14980008423 0x2114c7910001 0x842fe422d8626 0x9163b780008487)) (q (w 0x2124c7bb0001 0x18dc000424b9212 0x45608a8000849f 0x208bc1170001) (w 0x12040004251947a 0x97e4da800084b7 0x100a0e6c1cd0001 0xe3c00042658042)))) (q (q (q (w 0x9a61a6800084cf 0x203cc0790001 0x2464000426b878a 0x9be797800084db) (w 0x2011c0230001 0x44c0004271861a 0x86010802e8003 0xa2017c2d50331)) (q (w 0x13f42c541138072 0x126c4718e2f18a2 0x86e05380f70436 0x9fe317857d0705) (w 0x6419b8acf01b1 0x11240bd832f069e 0x9fc0a581d703b2 0x1ac18e81ab11c6))) (q (q (w 0x92c04d8199016a 0x44c01c84b70436 0x2d423d40d98142 0x8bc33241ab847a) (w 0xcaa0ebca2f08c2 0x2b0c0eb41d98296 0x254c1fd8cdf03b2 0x92c04d8199016a)) (q (w 0x3640d581ad0142 0x36601c84b70226 0x2762a7809d0c2d 0x32744f58a470abd) (w 0x3c40bd819d19be 0x6240f683d11e26 0x4c01783ab079a 0xb640358009002e))))) (q (q (q (q (w 0x12dc0c8809d0496 0x2606c81130072 0x102c20e89d11ce1 0x652009c0d90226) (w 0x171477386590cca 0x30c53f8a3f0b92 0x13b41a1821e802f 0x1e2c3c0878d121e)) (q (w 0xa0a035c1ad0f1e 0x1cfc73d87e708c2 0x2763a187290e6a 0x1eac3528c49146d) (w 0xbec54585df0712 0x30c07880e508c2 0x964035809d002e 0x39200bc1ad0136))) (q (q (w 0x177c2d882fb01e2 0x1ce43d785cd0186 0x26c12c80170f0a 0x44c01c8013035a) (w 0x642004c00901b2 0xe46c880138436 0x364200bc0090226 0x5e00b80090082)) (q (w 0x2400b81911b21 0xa4081809a8013 0x2601c8009002f 0xe60d684610a91) (w 0x26a04ec0970051 0x13341ef40d9816a 0x2ac65941138832 0x8542c181f28157)))) (q (q (q (w 0x2425c80290152 0x8e0338022832b 0x94c18b814b0cfd 0x6c1de80610332) (w 0x1a417e828b0312 0x6540548023096e 0xc5c64e41958012 0x28e20cec0a904ce)) (q (w 0x9b473281e70162 0x254c1fd8067062e 0x2a40118267035a 0x26c0ca806b04b2) (w 0x99c0548023033a 0x82c0b940238012 0xd0c3fa8835027e 0x1fc43d785cd0fa2))) (q (q (w 0x6b40ca80230f0a 0x50a011c00904ce 0x2a4011814900ce 0x90c1f940238012) (w 0x8c108800880d7 0x9440c4802e8013 0xbe408878e8047 0x64a09fc1f50135)) (q (w 0x1ee20a1c14b1752 0x254a0a5c78f15c6 0x2742d981eb09de 0x27609f8009012e) (w 0x27413841738452 0x9e400880fe8313 0x4fc03081890332 0x2404e81730046)))))))) (q (q (q (q (q (q (q (w 0x186476831a8047 0x8c204ec0b11425 0x364011413f858e 0x3fc12b4173812e) (w 0x4408a8c590492 0x240b981b91ce2 0x5cc18841158052 0x2ed42b841898012)) (q (w 0x3bc73289eb193a 0x2b0c24d812102f6 0x399c06a84c50b16 0x13ac3778213042e) (w 0x3fc2738cd505ae 0x14c008800508ee 0x7ac62c8e71008e 0x5cc01181890372))) (q (q (w 0x3b2011c009022a 0x3fc27382d70dde 0x44002815308ee 0x6e47388053001a) (w 0x24011814918b2 0x754678400d82e6 0x25c11580e50426 0x6dc16484bb030a)) (q (w 0x139a011c009001a 0xaf44558ac30562 0x8c10c82b90022 0x45c119814305b2) (w 0x12ec04b81850456 0xb2410681b7037e 0x5a008c009001a 0x3416480110916)))) (q (q (q (w 0x5407f400d8012 0x19c0f581470252 0x3400480a10332 0x460068009051e) (w 0x4413480c90495 0xa3a008c00d0012 0x4413480c901b2 0x30ba004c00d0012)) (q (w 0x365d5859502c2 0x1cc2008c1230661 0x187c2e7868b001a 0x360d680390cbe) (w 0x1e2c48787410f01 0x65a006c1ad001a 0x34003801117f2 0x144c243839707f6))) (q (q (w 0x12e42c1858519be 0x36440f282fb13de 0x892006c00901ee 0x18442b81ad000e) (w 0x52c3dc84f90c2a 0x343a1878f1d22 0x2417d80f71b22 0x9cc079400d83ca)) (q (w 0x22e43be400d801a 0x6b46178c490e62 0x3600680288023 0x3c4411088950771) (w 0x24449c4015847e 0x6b44e580238396 0x2dc06185ef0dea 0x68444e8d610162))))) (q (q (q (q (w 0x1cc43da877d185e 0xf6c32540398012 0x72c22a87af0676 0x23cc37a81ad0162) (w 0x1df40d08e991012 0x1912029c4ed0012 0x3f201bc037006a 0x1fc2006c00d04e6)) (q (w 0xd40f087f90222 0x210c68581a1017a 0xb1c44d8e271276 0x19e004823f0302) (w 0x2467738d770fa1 0x25e2998cad0f09 0x2860fe8be50349 0xf02064c2fb01c9))) (q (q (w 0x115431e833b085e 0x185405880350af2 0x8fc44d893b1086 0x1504413898881ab) (w 0x68444d830b0c2a 0x7fc5f2826481b3 0x97415f82a081cb 0x3f607b812481df)) (q (w 0x3fe3c387490239 0x19a05ec0bd04c5 0x215c11081e517c2 0x1ed4163889b0c2a) (w 0x1f5a088c80b0012 0x2402380570aa6 0x1ed2088c73f0222 0x24088880b047e)))) (q (q (q (w 0x1ee401186f48223 0x272c30a81ad132e 0x215c05880b70186 0x27bc111893f0bde) (w 0x8e01480090342 0x154c0d680910f55 0x8c023800700ae 0x8e00481a10052)) (q (w 0x68439887e71c4d 0x4563a180918012 0x33f439887e701b1 0x11c0038553035a) (w 0x240118743022a 0x12e401485730222 0x27cc1a581ac8047 0x12543d7805b07da))) (q (q (w 0x1eba02dc3970912 0xe408080370d4a 0x174c2f3805b0f56 0x1d343d8823b046e) (w 0x258c4f782770f72 0x1ec1c340378012 0xb414a83530032 0x23cc38380b108e6)) (q (w 0x29413d87db019e 0x13e409f81ad09ba 0x6f401b823f09f6 0x27bc08881a1031e) (w 0x30aa016c00912c6 0xb402380570aa6 0x12e400680290ae6 0x8c4cf80230012)))))) (q (q (q (q (q (w 0xc140cf40238012 0x290c387809501ea 0x79413788bb12ea 0xb63c38be1072e) (w 0xde3c784ed012d 0xb449180ff1c4d 0x9dc041869d006e 0x32c2016c78f0f0e)) (q (w 0xde00480470aa6 0xa4004802d0ef9 0x1e3c01b815b0ae6 0xa4011878b0e5a) (w 0x8e004800d0972 0x2141cd81cd1b21 0x360118149001a 0x256a011c0e10885))) (q (q (w 0x6843f24037872e 0x199402f8225006e 0x172c2e289630be2 0x79407881371176) (w 0x245f08ba507a2 0x6b419d835c806f 0x11c00389910086 0x3c425c8397006e)) (q (w 0x1ed40338014806f 0x17c427f80091016 0x8fc23f40158b96 0x88c2a180110886) (w 0x2400a81a10276 0x172432c80c3006e 0x6b453f85cb0be2 0x134a01cc00d01e2)))) (q (q (q (w 0x8fc06e80ef017a 0x342c3e987510d16 0xe402b85ab185e 0x171446d85f10c2a) (w 0x6b453f85c90b96 0x3401b80f10012 0x2c40e584528073 0x13e40678e790e0e)) (q (w 0x34ba021c0090f72 0x10c11f805304c2 0x120c6158d1f0676 0x8940f285190712) (w 0x235c00a81a10446 0x1c09b85cb0be2 0x3c40048a270072 0x3625c800d006e))) (q (q (w 0x37478880a10d15 0x225c2984015847e 0x7941e8851b112a 0xe5c5f08ba50a26) (w 0x5407286bc806f 0x2aa00ac23f1e22 0x215c32388d10d26 0x1ce473d80150be6)) (q (w 0x33f406c82c3057e 0x2440038055035a 0x1d0c11f80370e6a 0x1cec39f81a10e62) (w 0x12e4004800d0e52 0x9cc116400d89fe 0x1e2c27f84b9005a 0x56004878f047e))))) (q (q (q (q (w 0x32c40d680650f09 0x1df400a8047000e 0x36004800d0e5a 0x560c0816b0e99) (w 0xa32006c00d0051 0x112c534402d88b2 0x2c457984eb09ce 0x234430c802d020e)) (q (w 0x24398889b0c3a 0x1ce473d8a2e805b 0xc9c0168737006f 0x215c468822103ca) (w 0x389c30a861d0336 0x1d0c11f87e71136 0x1cd4004800d0e62 0x215c4928080805b))) (q (q (w 0x226c772861509d6 0x300c4634039847e 0x186c42b89450442 0x2532021c23f0c2a) (w 0x17c36580430fce 0xd6c5d2899107a2 0x1cc4004802d072e 0xb63a1800d0052)) (q (w 0x226c30e88d1006d 0x1c39b87310fce 0x398401680090e86 0x34014802d008e) (w 0xde4f78130805b 0x11642e4855910d5 0x41474081370b16 0x125c4f7832701e2)))) (q (q (q (w 0x14e38381310a46 0x79437e83270261 0x14c01c853d07b6 0xe600480b1016e) (w 0x2bcc2b7836f0d99 0x8fc29d825d1092 0x60c49d8a130b92 0x2426780390272)) (q (w 0xc9c05a82448073 0x72c740405393de 0xe6163803880ab 0x1be407880b1006d) (w 0x3b9c05688431d46 0xb400480391856 0x1b3201cc00d0052 0x9742b7856d08ca))) (q (q (w 0x309449d889b0a76 0x18542e488490186 0x16e1638bab0b8a 0xe40d680c30306) (w 0x24016800d099e 0x1ebc33285e28073 0x3c409b85c51d02 0x2c405b86f5006e)) (q (w 0x14ac45240378f72 0x23cc579819b09d6 0x11a41ce841880cb 0x219c46181e314a2) (w 0x8dc03282c10f5e 0x1ee43d8874d0012 0x19942e588d70b92 0x1eba032c1390b8a))))))) (q (q (q (q (q (q (w 0x2bcc275808107b6 0x172c46b85f10b92 0x3401680090272 0x19c02a8d2e80cf) (w 0x19452181e5064e 0x1eac004802d006e 0x3401480390f72 0x1563528a2e806f)) (q (w 0x2eac2e286650f5e 0xb401c8037035a 0x83c23087d0806f 0xc7c0d686190186) (w 0x30bc6158ee7000e 0x24016803700ae 0xe60238e60806f 0xb40cb804b0f5d))) (q (q (w 0x19601b800d0052 0x17345eb8043063d 0x27cc02583d10fea 0x1c1ab839700fa) (w 0x34014800900ca 0x1eba021c037005a 0xdc01480c300ba 0x12e0168043035a)) (q (w 0x5402584cf00b5 0xb45d585cb0be2 0x240068043035a 0xdc00680290072) (w 0x24ec7408d2c805b 0x8fc02981070162 0x17740d340378012 0x70c16681fd0b26)))) (q (q (q (w 0x20cc49d88c91486 0x69c0c381008087 0xd41cc85e10bd2 0x8fc29e8e271086) (w 0x6b40998784806b 0x8fc2b58671006e 0x1e1c3a4810d0f1e 0x32c400487810efa)) (q (w 0x34014872d0012 0x6c43c24037805a 0x2411f856b0ce2 0x1df43c387490e5a) (w 0xdc2d381ad0052 0x1e3c016810d001a 0xa401b8039005a 0xb2c154400d801a))) (q (q (w 0x3e2016c24108ce 0x6ec06b8b67056e 0x18ca01cc1ad006f 0x374c510838901e2) (w 0x2423083db00ae 0x34d437c404b886a 0x14e3d582bd05a2 0x14c4b581131085)) (q (w 0x33d451783e107ca 0x1f4c04186710d6a 0x2461587ab0ea2 0x1040c8405b88c2) (w 0xf7405f8a028083 0xf9420c83fd099a 0x33d45178491091e 0x14c44d406588c2))))) (q (q (q (q (w 0x14403286710c3e 0x1f4c3a887ab00b6 0x10400580090096 0xae415e80348097) (w 0x10c0dd80b1017e 0x16543d787ed047e 0x2402587d10eaa 0xe426784ff0536)) (q (w 0x35c44214035801a 0x15745228a350162 0x17244248b0f0a72 0xf8c2b184cd0d0e) (w 0x124424785210856 0x20042678cf514a2 0x10e3dc87db0eba 0x18cc627851104e1))) (q (q (w 0x3c4383884b0572 0x34e409b8d3d0162 0x6ec02186710b9e 0x16ac3ed87f51c0e) (w 0x2401c8435006a 0x2e00680410016 0x1f6201ac0370019 0x118425082bd1a6a)) (q (w 0x1cc43a187350e72 0x3400580350e6e 0x68c4ed400b8012 0x48c2aa86f5057a) (w 0x35c2c88405014a 0x1ba01ac7ab0f5e 0x13744288445011a 0x14f4078817f01aa)))) (q (q (q (w 0xaf40ee88431c4e 0xfac67d81790c92 0x35c0d78a5b0166 0x2411f8041008a) (w 0xdc52d859c806f 0x87401a822d0326 0x13fc0038cdf144e 0x34004800b0972)) (q (w 0xf201ac00d009a 0x1ebc3d6803788c2 0xe63da87b90f56 0x1514206849512c9) (w 0x15c64e80e90b22 0x914024819914b6 0xf600484b9043a 0x32c56682bd0351))) (q (q (w 0x1f443e7859d08c2 0x874004803d0fae 0x2c0201ec0390972 0x19c46908a1906fe) (w 0x35aa021c6490cbe 0x28d423c4049859a 0x2fc07a83990092 0x187c2e78d39026e)) (q (w 0x381c40587250086 0x1d742d587db0fd2 0x10401c803d1002 0xd4005800d0012) (w 0xcec5fe8cb2806b 0x35c05980e30ce2 0xe6398823f000e 0x3401c80370e6d)))))) (q (q (q (q (q (w 0x1cd4005873f0012 0x1ce401a8e7b0e86 0x20c338400b806a 0x2e0058028806b) (w 0x13042618dd71001 0x34012800a806f 0x364405380fc8017 0x2e005803f0292)) (q (w 0x3ca006c72b1295 0x1ee2012c25f17f6 0x6c1c0403980f2 0xdac005403d8f3e) (w 0x1e0442482068087 0x228425086150c32 0x12e11f88b51cca 0x3994517814f10bd))) (q (q (w 0x34c06281ad193a 0x1a9403c81470162 0x1363dc87af0efa 0x1c9c483816901d5) (w 0x94002817d0396 0x50402089ef09ba 0x34c1908007028e 0x16014800b0012)) (q (w 0x236442b83390dad 0x2b0c0a380470442 0x8fc0258bb1018a 0x22d41074007809a) (w 0x1b6c0a38bb10162 0x215c1108adb008e 0x1e1444d86150c32 0xe2400387d10b9a)))) (q (q (q (w 0x8fc00281ad0c66 0x8a40f2804d0012 0x258c00240078016 0x2c02680090642) (w 0x22840248002800b 0x59c29f8491091e 0x20041b8870719c6 0x42c46c40038eba)) (q (w 0xc5d889631586 0x381c1c480410e4a 0x13e400281ad0c66 0x79400387db0fea) (w 0x2c02680090452 0x2c054800b007a 0x33ec0208bce8007 0x1f3a002c00f1cce))) (q (q (w 0x19c41df84ab08c2 0x7940b140078c92 0x240c345822105f6 0x1c1bc400f8c3e) (w 0x18cc1c4800f0c92 0xacc0a0879f000a 0x258c0688147008e 0xe43cf82b31586)) (q (w 0x18ca003c0d1028e 0x11c0028e07065a 0x1c3fa87db1586 0x1e7c0a381410566) (w 0xc005800901a2 0x10a001c00b0152 0xe00580030152 0x16685850b0df1))))) (q (q (q (q (w 0x1bc2003c3430045 0x284c753878502ae 0x1cfc2bc87d68017 0x49c31f84b30066) (w 0x242058165021e 0x185442b80150006 0x5542aa823f1136 0x399427f80030002)) (q (w 0x8c2011c00911ca 0x1d0c2d5878f1d22 0x15541b3859d0942 0x1102012c8e51cca) (w 0x7e4275833b02b2 0x8740cc81b30eda 0x3274012848b03a6 0x2401181ad13d6))) (q (q (w 0x1402011ce650006 0x93a012c0030916 0xce2aa8029857a 0xf639c8ca10941) (w 0x210c0f280f103dd 0x46c01e80570a7a 0xa4004823f0006 0x166440540298006)) (q (w 0x16ac3fa87070fd2 0xcc01480010e86 0xc08d800911ca 0x1e02011c023004a) (w 0x1e3a012c6f9058a 0x24ec2e4823f03e2 0xc00480571a72 0xb1400387028053)))) (q (q (q (w 0x272c32c88db0012 0x1bc40ab878a800f 0x34e42e480070f0a 0x37c01d40078012) (w 0xa8a019c6f50f6a 0xee04d82591cca 0x172446d80b70046 0x1eac3be87311d12)) (q (w 0x10e47280090dea 0x9f412c809d02c9 0x2402b8e650136 0x21844d440498006) (w 0x2dc026c7db0097 0x2402486f90f02 0x14e73280288093 0x14c37c804d0f01))) (q (q (w 0x24011804913d6 0xea024c04311ca 0xee0048d3911fa 0xec058840b18cd) (w 0x8c02484b70a9e 0xc0b288e50006 0x39e4078847a8077 0x1e046858025016e)) (q (w 0x8c001803b0df2 0x12402188e50012 0xac12c800a8077 0x6b40048057000e) (w 0x1440e4400793d6 0x14118860511ce 0x1e046858025060e 0x1c3e987510df2))))))))) (q (q (q (q (q (q (q (w 0x12401d81ad13d6 0x10c47280230012 0x2401e8000800b 0xb1439a88e50006) (w 0x1437580430e5a 0x2e0258742800f 0x27ac00540258dd6 0x14375872d000e)) (q (w 0x2401188e50086 0x165a002c023002e 0x2a411e84e904b2 0x40e08554800f) (w 0x1ebc237803f0f56 0x1df40018e650dea 0x8e104815e8017 0x8c3d780b900a9))) (q (q (w 0x6b476b8e650066 0x2400280030016 0x2a4113400b8efa 0x2a406882268067) (w 0x2c01dc0050006 0xf624682008017 0x10e05480d309d1 0x9d2024c003000a)) (q (w 0x20dc582404d82da 0x14e11f83db0942 0x302c3f888350ebd 0x15600180090f0a) (w 0x9b2021c0030085 0xc2458bf70db2 0x1c1c23f806a80b7 0xc2ce80530f1e)))) (q (q (q (w 0xd9c026800906ce 0x2c002800900b6 0x12602481ad1cca 0x1e14026c0bb0095) (w 0xe2410040538dfa 0xdbc21586311636 0x2c1424683a7082a 0xf6c6b18a771966)) (q (w 0x1854492823f086a 0x251401b861d11a2 0xde01f889b0c36 0x1e14032c12b0095) (w 0x2401f80030dfa 0x1be4032878080cf 0x142678067006e 0x399402480090016))) (q (q (w 0x1960018001007e 0x46400381a1006d 0x19425b80550b3a 0x226c30a861911ce) (w 0x14001803f0002 0x399402480090016 0x1be40268780800f 0x1c9201bc0530942)) (q (w 0xdc44008041013e 0xdc3c787f50e0e 0x1c0d68023193a 0x1400480491cca) (w 0xc0e740058016 0x1601d8004800f 0x14005c0030899 0x4bc0518062806f))))) (q (q (q (q (w 0x1bd43be87af08c6 0x46c4f581ad0e62 0xee00180050776 0x129c1fd848d1105) (w 0x187447c88d1087e 0x1d0a024c1ad0c2a 0xd9c024889b00ba 0x12664e89eb035a)) (q (w 0x8740cc835b00e5 0x136001848b03a6 0x2401d8e650091 0x13400183bb0236) (w 0x1ed201bc037000a 0x1bd43be87b900ee 0x23c28481c48077 0x1c0c21f84131276))) (q (q (w 0x68470188790e7e 0x5401782a3054a 0x239c47c88490b72 0x185430c85c510ae) (w 0xec4f5823f1136 0x1eba00ac1ad1cca 0xf32017c731025a 0x234425583d1083a)) (q (w 0xbc44d80670c3a 0x11641ab80090002 0xeec08d8e650b4e 0xbe01b8003000a) (w 0x13b423786b50ae1 0x1ebc3da80b70042 0x2439886f50efa 0x141dd811b1cca)))) (q (q (q (w 0x2c415140498006 0x59420588e718ce 0x226c04d861504b2 0x46c73280090092) (w 0x153c00180050776 0xdc000802f096e 0x29c717402f8006 0x27c60e871307f6)) (q (w 0x1bd43be87af0486 0xeec08d87310f62 0x123444d83248093 0x121c4688615079a) (w 0x3c430288e7008e 0x29041518a1306b6 0xc015825909de 0xa243c2402b8012))) (q (q (w 0x243c386f10f1e 0x13dc39540538006 0x2fdc26f8335079a 0x94015c02b06b6) (w 0x6b464e804900a6 0x399401b800913d6 0x141dd811b005e 0xa1c59c40258006)) (q (w 0x8d411c8c1d0826 0x1842338243005a 0x20043ae8e9111de 0x543a1878f0e0e) (w 0x240128e650076 0xeec08d802f035a 0x564728003000a 0x52012c3d10719)))))) (q (q (q (q (q (w 0x1c4a016c00501f6 0x6b476b809f0026 0x46402687af005a 0x141dd811b002a) (w 0x4e37a87b10006 0xbec392821b02c5 0x1fd44008099013e 0x6b400480bb0096)) (q (w 0x39940268013000e 0xeec08d80150232 0x1e7a016c003000a 0x186405481f10162) (w 0x2401687071136 0xeec08d81191cca 0x4c00280150006 0xb6054879e8027))) (q (q (w 0x5401d80fb0359 0xc00283bb0236 0x154a017c0090026 0x5400280a900d2) (w 0x32745ca8366806f 0x6c15181f70c0a 0x26c12c802d0162 0x5400480fb035a)) (q (w 0xeec08d80131cca 0xde01b8003000a 0x1e3c07d86a91599 0xbc73280150012) (w 0x46c01b80130f16 0x1600180050776 0x1600280230029 0x302a009c0570b21)))) (q (q (q (w 0xc0aa401580ba 0x1fd411f893e8047 0x1ce43d78c0b0b2a 0x24ec02b8d0a805f) (w 0x21044c440379aee 0x16ac23f880b1756 0xfec2c8403b8e86 0x2461787ab0022)) (q (w 0x7ec15f86208023 0x227441988f30966 0xec0618bab038e 0x1d743ed8e911002) (w 0xc3a187b90b56 0xc30b403b8012 0x72c23981b48093 0x14001840b0092))) (q (q (w 0x8fc16380368093 0x24061802f0022 0x30c02e4011835a 0xa1c02881e8805f) (w 0x8c41858e7911d2 0x17343fa883500c2 0x30c00a802f0f5e 0x2c0d680030012)) (q (w 0x1d0c2308acc802b 0x1cc43f387390e7e 0x3b4044817a805f 0x2bbc43481db07e2) (w 0x1b645fb81b30eda 0x289c0e980450332 0x8c0b7813d043a 0x10400280030916))))) (q (q (q (q (w 0x6b4008803a8047 0x8fc65687fe8023 0x1e3c3c0878b1962 0xba01bc77d0f0a) (w 0x1240d680370022 0x4627f80090046 0x1e2c48783d10289 0x29b43be87850f1e)) (q (w 0x6b4026802f002a 0x2400883970016 0x296c16981988017 0x14001825b049e) (w 0x13b474b400b8016 0x6cc0a640118f72 0x22ac0a48005014e 0xc245800b1b22))) (q (q (w 0x8740e98c41009a 0x241200ac0030916 0xe246de86a51892 0x62c137855307f6) (w 0xfc09780a70936 0x364403687af08c2 0x5600a800b0006 0x1db45fb80e703bd)) (q (w 0x6cc001848b000a 0x5bc10e81d31a32 0x364445581490916 0xfa2011c0030016) (w 0x251464685330746 0x20241a0860308ba 0x20d412a82a512ee 0x1fb401183651816)))) (q (q (q (w 0x540ae82c7047e 0x91c45580710186 0x2400583ff00da 0x22540188058802b) (w 0x3041a189030446 0x361c4bb88710d6a 0x8fc23081a109da 0x11ac39c873f0fce)) (q (w 0xffc00a87290e62 0x22ac03880030012 0x56005806d048e 0x5c2011c0cb0009) (w 0x8c08482b500ea 0xc081826b0126 0x2c6c88015000a 0x4e00980088017))) (q (q (w 0x1400180cd04f9 0x28c1f3891a802b 0x8e0618a7f148e 0x18d433283470bb5) (w 0xd7c24684cd19ea 0x38bc26384870e26 0xbe07884610e9a 0x2fdc26f81b30019)) (q (w 0xbc22484ef15de 0xd6c01180f111c6 0x30c23088c30f56 0x133c04d8015035a) (w 0x1ebc3dc80090006 0x8fc16389f8801b 0x8e061809b04b2 0x8c3ed84f90051))))))) (q (q (q (q (q (q (w 0xaa011c0c30012 0x6b40618023058e 0x36005800d002a 0x1e1c65880350265) (w 0x9200ac78f047e 0x231a011ca2f13d2 0xf440a884f31c2e 0x27ec17d894b0aa2)) (q (w 0x20c4a2868b008e 0x8c338866b0c3e 0x543c7823f0f0e 0x240018165035a) (w 0x1df40018165121e 0x27e2006c00d0f0a 0x4c3dc4015847e 0x1eaa011c0030816))) (q (q (w 0x143d78023023e 0xc2a011c0030816 0x240098ee71a16 0x20d42e6884c8027) (w 0x156420580010026 0x8f401182590c5e 0x2c00484b70006 0xc205811f001a)) (q (w 0x133453f4001800a 0x18141ef84190b42 0xa9c20883410742 0x30742208cf5145e) (w 0x26c32f867104b2 0x1ed423081a10042 0x243a687b10f5e 0x1fa009c0c30006)))) (q (q (q (w 0x19744688c1d06fe 0x27e430280f1047e 0xb1c2308aad147e 0x26c12c80c30012) (w 0x96418587f48043 0x8460585cd0136 0x2400081ad0026 0xda000c00d0016)) (q (w 0x5940d68009001a 0x1122009c0030002 0x64078834f11c6 0xc1fd801b1406) (w 0x14fc064868a8037 0x159c62640218012 0x3c409a85c91092 0x2612010c0030042))) (q (q (w 0x634043808b02ee 0x240de89d703a2 0x82011c005003e 0x644057401b8036) (w 0xc204847514ea 0x13cc2234021800a 0x8425e8391014a 0x6c0588019069e)) (q (w 0x17c00f83490046 0x378415e83d10d9e 0x242768acd004e 0x1e2c3c284b7000a) (w 0x92c0b2890f035a 0x2c006878f0006 0x600980010efa 0x9f43a180b10029))))) (q (q (q (q (w 0x3639680030012 0x361c2b783610405 0x8d433486ab145e 0x7c451d88e7047e) (w 0x2415189f91356 0x4e23084cf0006 0x2439a84a10e85 0x3adc273401588c2)) (q (w 0xc2c30c819b1092 0x541ad87431136 0x1cb4004800d035a 0xc2c3a1400d84b2) (w 0x964006873f0342 0x2c39680090136 0x439c87e70e62 0x400580168003))) (q (q (w 0x134417381908003 0x2407b80a70936 0x4455800b1b22 0x12a41c4803c8003) (w 0x3c3248671049a 0x16c000400b847e 0xe4062826c801b 0x93200ac001000a)) (q (w 0x192434e87f315b2 0x2e11f800f0016 0x1b3c3f580b113f1 0x2c023804f04da) (w 0x2e11f809b04b2 0x1b5c3c08d51145d 0x5d4561800b0fa2 0x540028009040a)))) (q (q (q (w 0x400381ad001a 0x1b9400e831e8017 0x2c40a0817512c6 0x1c943ed875d0026) (w 0x1e3c27c87f51002 0x36c00480410016 0x5404d8259000a 0x1c0d680a9001a)) (q (w 0x31401640078002 0x400280070017 0x2e0058004800f 0x1a32006c1491ca9) (w 0x1c0a486751762 0x2003c001000a 0x2ec400240138086 0x68400840158002))) (q (q (w 0x463be87b50f56 0x11c0078671145d 0x1400480c504da 0x4456189630002) (w 0x2400981ad06c6 0x6b41c28007002a 0x544b18ac30026 0x400580070012)) (q (w 0x2b0c14f8c9a8017 0x107c4b1868d1cd6 0x1b4123800d002a 0x14004800b0292) (w 0xca003c0070002 0xc0008007018e 0xa 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h59 h60 h61 h67 h73 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u124 := (R u60 Z3071 60)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4145 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1087 18),Z2080,Z3575⟩,⟨Z399,(R u18 Z1302 18),(R u109 Z2311 109),Z3789⟩,⟨(R u109 Z648 109),Z1503,(R u61 Z2705 61),Z3933⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R u128 (R u126 Z3217 126) 128),Z4038⟩⟩,⟨⟨(R u67 Z173 67),(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3620⟩,⟨Z472,(R (R Z1363 u31 31) u59 59),Z2446,Z3842⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),Z3955⟩,⟨Z935,(R u34 Z1916 34),Z3337,Z4059⟩⟩,⟨⟨Z288,Z1192,(R (R Z2195 u47 47) u59 59),Z3680⟩,⟨Z528,(R u60 Z1398 60),(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨(R (R Z773 u95 95) u111 111),Z1754,(R u61 Z2930 61),Z3976⟩,⟨(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),Z3449,(R Z4085 u112 112)⟩⟩,⟨⟨Z334,Z1248,(R u60 Z2229 60),Z3745⟩,⟨Z590,(R u61 Z1457 61),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z790,(R u34 Z1800 34),(R u126 Z2997 126),Z4017⟩,⟨(R u82 Z1012 82),Z2025,Z3505,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4153,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1095 18),(R u109 Z2096 109),Z3589⟩,⟨Z403,(R u18 Z1308 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3799⟩,⟨Z671,(R u126 Z1533 126),(R u61 Z2718 61),Z3937⟩,⟨(R u18 Z891 18),Z1852,(R u126 Z3222 126),Z4043⟩⟩,⟨⟨(R u67 Z177 67),(R Z1176 u95 95),(R u98 Z2154 98),Z3637⟩,⟨Z498,Z1369,(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z722,(R u34 Z1723 34),Z2872,Z3961⟩,⟨Z948,Z1929,Z3357,(R Z4065 u96 96)⟩⟩,⟨⟨Z302,Z1200,Z2205,Z3688⟩,⟨Z545,(R u60 Z1403 60),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z777,(R Z1770 u3 3),Z2946,Z3983⟩,⟨(R u18 Z982 18),(R Z2006 u111 111),Z3463,Z4093⟩⟩,⟨⟨(R u67 Z344 67),Z1262,(R u60 Z2235 60),Z3760⟩,⟨Z613,(R Z1468 u31 31),(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨Z794,(R u34 Z1810 34),(R u60 Z3091 60),Z4022⟩,⟨Z1048,Z2033,Z3524,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4159,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3602⟩,⟨(R u1 Z414 1),(R u82 Z1323 82),Z2344,Z3823⟩,⟨Z681,(R u126 Z1545 126),Z2745,Z3945⟩,⟨(R u82 Z909 82),(R u109 Z1880 109),Z3319,Z4047⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3644⟩,⟨Z512,(R Z1388 u95 95),Z2511,Z3862⟩,⟨Z729,(R u98 Z1737 98),(R (R Z2883 u55 55) u64 64),(R Z3966 u96 96)⟩,⟨Z952,(R u98 Z1938 98),Z3397,(R Z4071 u96 96)⟩⟩,⟨⟨Z314,(R (R Z1230 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3703⟩,⟨(R u67 Z555 67),(R u60 Z1413 60),Z2604,Z3902⟩,⟨Z781,Z1780,(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨(R u82 Z997 82),Z2011,Z3488,(R Z4105 u112 112)⟩⟩,⟨⟨Z353,(R (R Z1282 u73 73) u81 81),Z2253,Z3764⟩,⟨Z618,Z1490,(R u60 Z2664 60),Z3923⟩,⟨Z804,(R u34 Z1814 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4027⟩,⟨Z1064,(R (R Z2058 u112 112) u120 120),Z3540,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1120 82),(R u34 Z2132 34),Z3616⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),(R u109 Z2364 109),Z3830⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1901 u69 69) u97 97),Z3327,Z4054⟩⟩,⟨⟨Z255,Z1187,Z2179,Z3665⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3866⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2918 61),(R Z3972 u112 112)⟩,⟨(R u67 Z962 67),Z1955,Z3434,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R Z322 u3 3),Z1235,Z2223,Z3719⟩,⟨(R Z561 u73 73),(R (R Z1446 u96 96) u124 124),(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨Z785,(R u67 Z1790 67),Z2965,Z4005⟩,⟨(R u82 Z1008 82),Z2017,Z3495,Z4109⟩⟩,⟨⟨Z381,(R u18 Z1290 18),(R (R Z2274 u112 112) u124 124),Z3773⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),(R (R Z2694 u120 120) u124 124),Z3928⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1828 98),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4031⟩,⟨Z1076,(R (R Z2063 u112 112) u120 120),Z3559,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4146 u120 120),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1088 18),(R Z2089 u45 45),Z3577⟩,⟨Z400,(R u18 Z1303 18),(R u109 Z2320 109),Z3791⟩,⟨(R u109 Z654 109),Z1512,(R u61 Z2708 61),Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R u128 (R u126 Z3218 126) 128),Z4039⟩⟩,⟨⟨(R u67 Z174 67),(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3632⟩,⟨(R Z483 u2 2),(R (R Z1364 u31 31) u59 59),Z2453,Z3847⟩,⟨Z705,(R u34 (R u1 Z1666 1) 34),(R u126 Z2787 126),Z3956⟩,⟨(R Z938 u3 3),(R u34 Z1917 34),Z3339,Z4060⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1196,(R (R Z2196 u47 47) u59 59),Z3683⟩,⟨Z531,Z1399,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R (R Z774 u95 95) u111 111),Z1763,(R u61 Z2931 61),(R Z3977 u120 120)⟩,⟨(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),Z3452,Z4087⟩⟩,⟨⟨Z335,Z1251,Z2230,Z3756⟩,⟨Z607,(R u61 Z1465 61),(R Z2643 u119 119),Z3913⟩,⟨Z791,(R u34 Z1801 34),(R u126 Z2998 126),Z4018⟩,⟨Z1021,Z2026,Z3506,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4154 u120 120),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1103 82),(R u109 Z2102 109),Z3593⟩,⟨Z404,(R u82 Z1316 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3813⟩,⟨Z677,Z1534,(R u61 Z2720 61),Z3940⟩,⟨(R u18 (R Z900 u2 2) 18),Z1856,(R u126 (R Z3228 u125 125) 126),Z4044⟩⟩,⟨⟨Z184,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3639⟩,⟨Z504,Z1370,(R (R Z2460 u47 47) u64 64),Z3858⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z2878,Z3963⟩,⟨(R u67 Z949 67),(R u98 Z1932 98),Z3359,(R Z4067 u96 96)⟩⟩,⟨⟨Z308,Z1202,Z2211,Z3690⟩,⟨(R u67 Z546 67),(R u60 Z1404 60),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z778,Z1777,Z2947,Z3985⟩,⟨(R u18 Z983 18),(R (R Z2008 u111 111) u119 119),Z3464,(R Z4095 u120 120)⟩⟩,⟨⟨(R u67 Z345 67),Z1265,(R u60 Z2239 60),Z3761⟩,⟨Z615,Z1478,Z2647,Z3919⟩,⟨Z795,(R u34 Z1811 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4023⟩,⟨Z1051,Z2034,Z3525,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4162 u120 120),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3613⟩,⟨(R u1 Z415 1),(R u82 Z1325 82),(R (R Z2354 u45 45) u62 62),Z3826⟩,⟨Z690,(R u126 Z1546 126),(R (R Z2747 u119 119) u125 125),(R Z3946 u96 96)⟩,⟨(R u82 Z910 82),Z1881,Z3321,(R Z4050 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1182,Z2166,Z3649⟩,⟨Z513,(R (R Z1389 u95 95) u123 123),Z2513,Z3863⟩,⟨Z735,(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z3967⟩,⟨(R u67 Z953 67),(R u98 Z1942 98),Z3399,(R Z4072 u96 96)⟩⟩,⟨⟨Z315,(R (R Z1232 u96 96) u120 120),(R Z2220 u123 123),Z3704⟩,⟨(R u67 Z556 67),Z1423,(R (R Z2615 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨Z782,(R u67 Z1781 67),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R u82 Z998 82),Z2013,Z3489,Z4106⟩⟩,⟨⟨Z362,(R (R Z1285 u73 73) u81 81),Z2258,Z3765⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),(R u60 Z2665 60),Z3924⟩,⟨Z805,(R u34 Z1815 34),(R u63 (R u61 Z3135 61) 63),Z4028⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2059 u112 112),Z3542,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1129,(R u34 Z2134 34),Z3617⟩,⟨(R u1 Z424 1),Z1341,(R u126 (R u109 Z2365 109) 126),Z3831⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2753,(R Z3952 u112 112)⟩,⟨Z917,Z1905,Z3328,(R Z4056 u112 112)⟩⟩,⟨⟨Z256,Z1189,Z2185,Z3668⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3868⟩,⟨(R (R Z750 u31 31) u47 47),Z1746,(R u61 Z2919 61),Z3973⟩,⟨(R u67 Z963 67),Z1958,Z3437,(R Z4076 u96 96)⟩⟩,⟨⟨(R u67 Z331 67),Z1236,Z2224,Z3721⟩,⟨Z565,Z1447,Z2623,(R Z3909 u112 112)⟩,⟨Z786,(R u67 Z1791 67),(R u60 Z2968 60),Z4007⟩,⟨(R u82 Z1009 82),Z2019,Z3496,(R Z4110 u120 120)⟩⟩,⟨⟨Z388,(R u18 Z1293 18),(R (R Z2275 u112 112) u124 124),Z3774⟩,⟨Z632,Z1500,(R (R Z2695 u120 120) u124 124),Z3929⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1829 98),(R u128 (R u126 Z3214 126) 128),Z4034⟩,⟨(R u18 Z1077 18),Z2064,Z3560,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4147,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1089 18),(R u109 Z2091 109),Z3578⟩,⟨Z401,(R u18 Z1305 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3792⟩,⟨(R u109 Z660 109),Z1514,(R u61 Z2709 61),Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R u128 (R u126 Z3219 126) 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R u67 Z175 67),(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3633⟩,⟨(R Z484 u2 2),(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3848⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R u126 Z2788 126),(R Z3957 u120 120)⟩,⟨(R Z940 u3 3),(R u34 Z1918 34),Z3341,(R Z4061 u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1197,Z2198,Z3684⟩,⟨(R u67 Z543 67),Z1400,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1768 u3 3),Z2932,Z3978⟩,⟨(R u18 Z973 18),Z1985,Z3460,Z4088⟩⟩,⟨⟨Z336,Z1259,(R u60 Z2231 60),Z3758⟩,⟨Z610,(R u61 Z1466 61),(R Z2644 u123 123),(R Z3914 u120 120)⟩,⟨Z792,(R u34 Z1802 34),(R u126 Z3010 126),(R Z4019 u96 96)⟩,⟨Z1023,Z2028,Z3517,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4155,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1107 82),(R (R Z2114 u73 73) u97 97),Z3594⟩,⟨Z405,(R u82 Z1319 82),Z2329,Z3816⟩,⟨Z679,(R u126 Z1535 126),Z2732,Z3943⟩,⟨(R u82 Z906 82),Z1868,Z3317,Z4045⟩⟩,⟨⟨Z185,(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3641⟩,⟨(R (R Z509 u66 66) u73 73),Z1375,Z2488,Z3860⟩,⟨Z724,(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z3964⟩,⟨Z950,(R u98 Z1936 98),Z3384,(R Z4068 u96 96)⟩⟩,⟨⟨Z309,Z1211,(R (R Z2217 u111 111) u123 123),Z3691⟩,⟨(R u67 Z547 67),(R u60 Z1407 60),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z779,Z1778,Z2948,(R Z3987 u96 96)⟩,⟨(R u18 Z985 18),(R (R Z2009 u111 111) u119 119),Z3465,Z4097⟩⟩,⟨⟨Z346,Z1268,(R u60 Z2240 60),Z3762⟩,⟨Z616,Z1479,(R u60 Z2652 60),Z3920⟩,⟨Z796,(R u34 Z1812 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z4025 u112 112)⟩,⟨Z1053,Z2041,Z3536,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1114 82),(R u34 Z2128 34),Z3614⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),(R u126 (R u109 Z2361 109) 126),Z3828⟩,⟨Z692,(R Z1547 u96 96),(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨(R u82 Z912 82),(R u109 Z1886 109),Z3324,Z4051⟩⟩,⟨⟨(R u1 Z211 1),Z1184,Z2170,Z3651⟩,⟨Z516,(R (R Z1390 u95 95) u123 123),Z2525,Z3864⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1740 98),Z2912,Z3969⟩,⟨(R u67 Z960 67),(R u98 Z1943 98),Z3417,(R Z4073 u96 96)⟩⟩,⟨⟨Z316,(R (R Z1233 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3706⟩,⟨Z557,Z1428,(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨Z783,(R u67 Z1782 67),(R (R Z2961 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u82 Z1000 82),Z2014,Z3491,Z4107⟩⟩,⟨⟨Z377,(R (R Z1286 u73 73) u81 81),(R (R Z2270 u112 112) u124 124),Z3769⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),Z2670,(R Z3925 u96 96)⟩,⟨Z808,(R u98 Z1826 98),(R u63 (R u61 Z3137 61) 63),Z4029⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2061 u112 112) u120 120),Z3543,(R (R Z4137 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1135,(R u34 Z2135 34),Z3618⟩,⟨(R u1 Z426 1),Z1349,(R u126 Z2374 126),Z3832⟩,⟨Z702,(R (R Z1630 u31 31) u64 64),Z2756,Z3953⟩,⟨Z922,(R u34 Z1910 34),Z3333,Z4057⟩⟩,⟨⟨Z262,Z1190,(R (R Z2191 u47 47) u59 59),Z3670⟩,⟨Z524,Z1394,Z2541,Z3869⟩,⟨Z751,Z1751,Z2920,Z3974⟩,⟨(R Z965 u81 81),(R (R Z1979 u47 47) u55 55),Z3439,Z4079⟩⟩,⟨⟨(R u67 Z332 67),Z1239,(R u60 Z2226 60),Z3722⟩,⟨Z572,(R u61 Z1454 61),Z2636,Z3910⟩,⟨Z787,(R u67 Z1792 67),(R u60 Z2969 60),(R Z4009 u120 120)⟩,⟨(R u82 Z1010 82),Z2020,Z3498,Z4111⟩⟩,⟨⟨Z393,(R u18 Z1297 18),(R u109 Z2307 109),Z3784⟩,⟨(R Z643 u45 45),Z1501,(R (R Z2699 u120 120) u124 124),(R Z3931 u112 112)⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1836 98),(R u128 (R u126 Z3215 126) 128),(R Z4035 u96 96)⟩,⟨(R u18 Z1081 18),Z2067,Z3561,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4148,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1094 18),Z2093,Z3579⟩,⟨Z402,(R u18 Z1306 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3794⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1525 u62 62),(R u61 Z2717 61),(R Z3936 u120 120)⟩,⟨(R u18 Z890 18),Z1850,(R u126 Z3221 126),Z4042⟩⟩,⟨⟨(R u67 Z176 67),Z1161,(R u98 Z2152 98),Z3635⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R Z2802 u120 120),Z3958⟩,⟨(R Z941 u3 3),(R u34 Z1922 34),Z3352,Z4062⟩⟩,⟨⟨Z300,Z1199,Z2200,Z3686⟩,⟨Z544,(R u60 Z1401 60),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1769 u3 3),(R Z2936 u59 59),Z3981⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z3462,Z4091⟩⟩,⟨⟨(R u67 Z343 67),Z1260,(R u60 Z2233 60),Z3759⟩,⟨Z612,(R u61 Z1467 61),(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨Z793,(R u34 Z1803 34),(R Z3015 u124 124),Z4020⟩,⟨Z1025,Z2031,Z3521,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4158 u120 120),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1108 82),Z2117,Z3596⟩,⟨(R u1 Z411 1),(R u82 Z1322 82),Z2342,Z3817⟩,⟨Z680,(R u126 Z1536 126),Z2736,Z3944⟩,⟨(R u82 Z907 82),(R Z1877 u45 45),Z3318,(R Z4046 u120 120)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3642⟩,⟨(R (R Z510 u66 66) u73 73),Z1381,Z2499,Z3861⟩,⟨Z725,(R u98 Z1736 98),(R (R Z2881 u55 55) u64 64),Z3965⟩,⟨(R u67 Z951 67),(R u98 Z1937 98),Z3395,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z310,Z1214,(R Z2218 u111 111),Z3697⟩,⟨Z548,(R u60 Z1412 60),Z2594,Z3901⟩,⟨Z780,(R u67 Z1779 67),Z2958,Z3989⟩,⟨(R u18 Z986 18),(R (R Z2010 u111 111) u119 119),Z3467,Z4103⟩⟩,⟨⟨(R Z350 u69 69),Z1274,(R u60 Z2242 60),Z3763⟩,⟨Z617,Z1481,Z2654,Z3922⟩,⟨Z797,(R u34 Z1813 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4026⟩,⟨Z1058,Z2044,Z3539,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1115 82),(R u34 Z2131 34),Z3615⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),(R u126 (R u109 Z2363 109) 126),Z3829⟩,⟨Z694,Z1617,(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u82 Z914 82),(R u109 Z1892 109),Z3325,Z4053⟩⟩,⟨⟨(R u1 Z213 1),Z1186,Z2174,Z3661⟩,⟨Z518,(R Z1391 u123 123),(R (R Z2537 u81 81) u97 97),Z3865⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1742 98),(R u61 Z2917 61),Z3970⟩,⟨Z961,(R u98 Z1944 98),Z3420,(R Z4074 u96 96)⟩⟩,⟨⟨Z320,(R (R Z1234 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨(R u67 Z558 67),(R (R Z1442 u96 96) u124 124),(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z784,Z1789,(R (R Z2964 u123 123) u125 125),Z4002⟩,⟨(R u82 Z1007 82),Z2016,Z3493,Z4108⟩⟩,⟨⟨Z378,Z1288,(R (R Z2272 u112 112) u124 124),Z3771⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2683,Z3926⟩,⟨Z814,(R u98 Z1827 98),(R u63 (R u61 Z3139 61) 63),(R Z4030 u120 120)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2062 u112 112) u120 120),Z3553,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3619⟩,⟨Z471,Z1355,(R u126 Z2375 126),Z3833⟩,⟨Z703,(R (R Z1631 u31 31) u64 64),Z2757,Z3954⟩,⟨Z924,(R u34 Z1911 34),Z3335,Z4058⟩⟩,⟨⟨Z287,Z1191,(R (R Z2193 u47 47) u59 59),Z3672⟩,⟨Z525,Z1395,(R u34 (R u18 Z2551 18) 34),Z3870⟩,⟨(R Z772 u111 111),Z1752,Z2922,Z3975⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),Z3445,Z4081⟩⟩,⟨⟨(R u67 Z333 67),Z1247,Z2228,Z3724⟩,⟨Z588,(R u61 Z1456 61),(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨Z789,Z1799,(R Z2990 u62 62),Z4011⟩,⟨(R u82 Z1011 82),Z2021,Z3500,(R Z4115 u112 112)⟩⟩,⟨⟨Z395,(R u18 Z1299 18),(R u109 Z2309 109),Z3787⟩,⟨Z647,Z1502,Z2700,Z3932⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R u128 (R u126 Z3216 126) 128),Z4036⟩,⟨(R u18 Z1083 18),Z2068,Z3572,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
