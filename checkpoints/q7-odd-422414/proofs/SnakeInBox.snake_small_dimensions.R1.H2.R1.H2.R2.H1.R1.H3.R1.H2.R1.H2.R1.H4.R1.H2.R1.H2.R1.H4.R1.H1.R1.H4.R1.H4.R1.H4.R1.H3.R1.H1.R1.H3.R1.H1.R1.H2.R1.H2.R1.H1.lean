import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2514586 : Store4 := (node (node (node (node (node (lf 90119) (lf 7084346957107568115856) (lf 136903761928345) (lf 100066161770526)) (node (lf 10403111059) (lf 136901614297269) (lf 7584194637) (lf 10403111059)) (node (lf 10478164998020038606860) (lf 127007486173319) (lf 3482023) (lf 10478164998020038606860)) (node (lf 3154468875) (lf 5436416017) (lf 3424615) (lf 3154468875))) (node (node (lf 84122371432583) (lf 4094074931) (lf 193520355475544) (lf 126456051843126)) (node (lf 17044108140563) (lf 9150449853405433495704) (lf 132506990739664) (lf 17044108140563)) (node (lf 12953297041) (lf 15638077641) (lf 3162407) (lf 12953297041)) (node (lf 15906218155) (lf 14363033811) (lf 3252619) (lf 15906218155))) (node (node (lf 112709673787531) (lf 31339772796967) (lf 66528037642343) (lf 131955757547606)) (node (lf 100615582834823) (lf 12685058205) (lf 16645005492) (lf 100615582834823)) (node (lf 56628540153895) (lf 14832738507) (lf 3350935) (lf 56628540153895)) (node (lf 96768768688294) (lf 14564368533) (lf 3539327) (lf 96768768688294))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 136905372803241) (lf 43432789794827)) (node (lf 10330573028832560988180) (lf 1745097) (lf 7852630077) (lf 10330573028832560988180)) (node (lf 1035927981531652230) (lf 12322848423038629232654) (lf 3457359) (lf 1035927981531652230)) (node (lf 106114751783085) (lf 118761685827734) (lf 105563317338136) (lf 106114751783085)))) (node (node (node (lf 1204363) (lf 8855301943827363070096) (lf 761941) (lf 1294366)) (node (lf 14161240211) (lf 136901614297257) (lf 16108069036) (lf 14161240211)) (node (lf 1288081172555055118) (lf 1035945575462789254) (lf 3424537) (lf 1288081172555055118)) (node (lf 11611234443) (lf 132505178595529) (lf 3309929) (lf 11611234443))) (node (node (lf 2885804043) (lf 12416622771) (lf 843875) (lf 117660629778496)) (node (lf 47832447000599) (lf 12013887643) (lf 7852417075) (lf 47832447000599)) (node (lf 105563720745104) (lf 5302214667) (lf 3522863) (lf 105563720745104)) (node (lf 15906349229) (lf 5973385299) (lf 3506553) (lf 15906349229))) (node (node (lf 112711552868493) (lf 1396146674501828646) (lf 66527500754985) (lf 2031736)) (node (lf 118208171532435) (lf 864795044384964764) (lf 66527500640313) (lf 118208171532435)) (node (lf 10847144912192706764806) (lf 15906513101) (lf 3506497) (lf 10847144912192706764806)) (node (lf 11745444006) (lf 1761367) (lf 95667175669776) (lf 11745444006))) (node (node (lf 14027202705) (lf 35737953558569) (lf 1117020816129196200) (lf 14027202705)) (node (lf 14563877013) (lf 47834058006599) (lf 208914994659388) (lf 14563877013)) (node (lf 7046832169) (lf 13960339658) (lf 3293523) (lf 7046832169)) (node (lf 97318524493969) (lf 5973401673) (lf 126454038577176) (lf 97318524493969)))) (node (node (node (lf 2617434119) (lf 1378131176279400466) (lf 14832795804) (lf 100067235512366)) (node (lf 99516071190675) (lf 136901614280857) (lf 62129454063665) (lf 99516071190675)) (node (lf 10671595673) (lf 5973352521) (lf 3359007) (lf 10671595673)) (node (lf 4094009387) (lf 132505178546321) (lf 3285391) (lf 4094009387))) (node (node (lf 11476770955) (lf 12685090997) (lf 1612345848116068390) (lf 136352327729216)) (node (lf 47830836371463) (lf 103366039781530) (lf 203416228479026) (lf 47830836371463)) (node (lf 160532187676712) (lf 13691871370) (lf 3326259) (lf 160532187676712)) (node (lf 26941189349391) (lf 5973385237) (lf 3391869) (lf 26941189349391))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 13282196222757367775272) (lf 918828892453707914)) (node (lf 118209782210711) (lf 175926223011888) (lf 1693419987324829752) (lf 118209782210711)) (node (lf 127005875314855) (lf 8707854109071898132620) (lf 3195205) (lf 127005875314855)) (node (lf 35737416622097) (lf 12617996333166656798742) (lf 117657408552976) (lf 35737416622097))) (node (node (lf 3422740499) (lf 66524279136281) (lf 199018853187658) (lf 3422740499)) (node (lf 1270030489893355530) (lf 12027664488512367419398) (lf 3187075) (lf 1270030489893355530)) (node (lf 15637749927) (lf 5436465229) (lf 3490135) (lf 15637749927)) (node (lf 132503030849681) (lf 5973385241) (lf 100066027552796) (lf 132503030849681)))) (node (node (node (lf 13355901063) (lf 12282388627) (lf 778271) (lf 105565330604086)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 1657386792259289136) (lf 99516339658901)) (node (lf 12953313433) (lf 14564270279) (lf 3178789) (lf 12953313433)) (node (lf 7315267629) (lf 5839167571) (lf 3482023) (lf 7315267629))) (node (node (lf 13624500363) (lf 16443220149) (lf 15571148966) (lf 131955220676686)) (node (lf 118207768879251) (lf 4362575901) (lf 958549) (lf 118207768879251)) (node (lf 12081004712) (lf 6241787981) (lf 3473719) (lf 12081004712)) (node (lf 1360113478899417102) (lf 16443416787) (lf 3408255) (lf 1360113478899417102))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 132506789404841) (lf 25840603766799)) (node (lf 7896026205551489900690) (lf 12953526449) (lf 136905574121656) (lf 7896026205551489900690)) (node (lf 127005875298439) (lf 43435743043599) (lf 3211591) (lf 127005875298439)) (node (lf 62126769446957) (lf 119311441649815) (lf 136349106503696) (lf 62126769446957))) (node (node (lf 5570453523) (lf 66524279021593) (lf 1941613) (lf 5570453523)) (node (lf 10671579283) (lf 113812943986823) (lf 3293443) (lf 10671579283)) (node (lf 15637881001) (lf 62127843434513) (lf 3473761) (lf 15637881001)) (node (lf 106114751733905) (lf 136903762043093) (lf 1277980) (lf 106114751733905))))) (node (node (node (node (lf 141838208024582) (lf 8855234388183685070992) (lf 977398781112287384) (lf 105563719991326)) (node (lf 12013723795) (lf 106115288719529) (lf 7584194605) (lf 12013723795)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 3514795) (lf 8117414155484147122316)) (node (lf 1342097980676988938) (lf 7583965201) (lf 3457383) (lf 1342097980676988938))) (node (node (lf 900812294652502150) (lf 4094107701) (lf 193520355475536) (lf 131953610063926)) (node (lf 17044108140551) (lf 12685041835) (lf 132506990739632) (lf 17044108140551)) (node (lf 12953264273) (lf 15638143177) (lf 3162411) (lf 12953264273)) (node (lf 12685025453) (lf 117661972979858) (lf 3375481) (lf 12685025453))) (node (node (lf 95118293049483) (lf 31339772796951) (lf 62129454243913) (lf 136353804124246)) (node (lf 118207768879239) (lf 12684992669) (lf 16443408564) (lf 118207768879239)) (node (lf 56628540203047) (lf 15906480331) (lf 3375425) (lf 56628540203047)) (node (lf 96768768688294) (lf 16443482325) (lf 83572547584016) (lf 96768768688294))) (node (node (lf 25840603750407) (lf 1515577) (lf 136904835670185) (lf 25840603750407)) (node (lf 10330573028832560988168) (lf 1745101) (lf 7315628093) (lf 10330573028832560988168)) (node (lf 3825541159) (lf 114912858300615) (lf 3490127) (lf 3825541159)) (node (lf 97318524526737) (lf 118211594469526) (lf 113259898847256) (lf 97318524526737)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 761933) (lf 126454441230366)) (node (lf 14161436819) (lf 136901614297241) (lf 15906472108) (lf 14161436819)) (node (lf 1288081172555022350) (lf 5436416071) (lf 3244315) (lf 1288081172555022350)) (node (lf 11745452171) (lf 114912858284177) (lf 3342697) (lf 11745452171))) (node (node (lf 5033287691) (lf 12685058227) (lf 1892455) (lf 1572928)) (node (lf 30238650327059) (lf 1466539) (lf 203417436569682) (lf 30238650327059)) (node (lf 105563720712336) (lf 1486230763086635018) (lf 3162419) (lf 105563720712336)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 3187075) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 1396146674501828630) (lf 66528037642313) (lf 131956831289446)) (node (lf 118209782145171) (lf 1581121) (lf 1693419988130267224) (lf 118209782145171)) (node (lf 100617059377319) (lf 14027432077) (lf 3522881) (lf 100617059377319)) (node (lf 1450033) (lf 48934106488855) (lf 100065222246416) (lf 1450033))) (node (node (lf 936845489248239752) (lf 35737953558553) (lf 1117024664621220008) (lf 936845489248239752)) (node (lf 1269787) (lf 56630687899719) (lf 208914457788476) (lf 1269787)) (node (lf 7046897705) (lf 13960339654) (lf 3342675) (lf 7046897705)) (node (lf 132503030849705) (lf 8120901719) (lf 131951596797976) (lf 132503030849705)))) (node (node (node (lf 4764917767) (lf 12282405043) (lf 14832730268) (lf 105564793733166)) (node (lf 117108257235091) (lf 136902151184553) (lf 1657386792527921232) (lf 117108257235091)) (node (lf 10671595665) (lf 7047094345) (lf 3440927) (lf 10671595665)) (node (lf 7315234859) (lf 941365585509941392) (lf 3375473) (lf 7315234859))) (node (node (lf 13624254603) (lf 12416622741) (lf 1612345298024710182) (lf 117661569302606)) (node (lf 47832447049751) (lf 1548349) (lf 2007157) (lf 47832447049751)) (node (lf 1417385) (lf 13826089098) (lf 3359031) (lf 1417385)) (node (lf 26941189316623) (lf 7852499029) (lf 3416479) (lf 26941189316623))) (node (node (lf 918828892453732493) (lf 101717107957911) (lf 13282196226605859799080) (lf 918828892453732493)) (node (lf 118209782145159) (lf 175926222979120) (lf 136905641238745) (lf 118209782145159)) (node (lf 100617059360903) (lf 1695823) (lf 3293509) (lf 100617059360903)) (node (lf 62126769446959) (lf 12617996332616565440534) (lf 1179664) (lf 62126769446959))) (node (node (lf 5570224147) (lf 66524816023605) (lf 199018853187626) (lf 5570224147)) (node (lf 10671595675) (lf 12027736546106405347334) (lf 3195139) (lf 10671595675)) (node (lf 12416589993) (lf 5436465225) (lf 3318163) (lf 12416589993)) (node (lf 106114751766673) (lf 8120901705) (lf 105563585773596) (lf 106114751766673)))) (node (node (node (lf 13356032135) (lf 100067639189650) (lf 6376054815) (lf 113261912113206)) (node (lf 117110136348821) (lf 9150449853405433594024) (lf 132507057856721) (lf 117110136348821)) (node (lf 12953313425) (lf 15638012103) (lf 3195173) (lf 12953313425)) (node (lf 7315365933) (lf 5839151123) (lf 3506545) (lf 7315365933))) (node (node (lf 909820593553113227) (lf 16443154581) (lf 127558852591782) (lf 136353267253326)) (node (lf 87421443301511) (lf 12953559221) (lf 958517) (lf 87421443301511)) (node (lf 1368103) (lf 5436448781) (lf 3506487) (lf 1368103)) (node (lf 1360113478899384334) (lf 14295916693) (lf 3441023) (lf 1360113478899384334))) (node (node (lf 43432789811215) (lf 101167352135846) (lf 136904835915977) (lf 43432789811215)) (node (lf 7896026202252887867526) (lf 106115490054320) (lf 136905573990584) (lf 7896026202252887867526)) (node (lf 819750800968704134) (lf 12322848423588720623686) (lf 3293511) (lf 819750800968704134)) (node (lf 35737416572945) (lf 118211661586583) (lf 85772107743256) (lf 35737416572945))) (node (node (lf 10134659219) (lf 94300641405253634983526424) (lf 925805) (lf 10134659219)) (node (lf 10671579275) (lf 127008023060679) (lf 3326211) (lf 10671579275)) (node (lf 15637749897) (lf 7583965261) (lf 3490145) (lf 15637749897)) (node (lf 132504104607913) (lf 136903762043081) (lf 126454307012636) (lf 132504104607913))))) (node (node (node (node (lf 1138823) (lf 8855301943827497320592) (lf 1117012018828214424) (lf 113260301500446)) (node (lf 14161207443) (lf 106115288719513) (lf 132507057627309) (lf 14161207443)) (node (lf 17044242358287) (lf 963883583378350214) (lf 3547567) (lf 17044242358287)) (node (lf 11745468587) (lf 132505178595533) (lf 3178857) (lf 11745468587))) (node (node (lf 1138699) (lf 3825639445) (lf 193520355442768) (lf 136351656640566)) (node (lf 30238650343447) (lf 1548467) (lf 132506990543024) (lf 30238650343447)) (node (lf 86871888822416) (lf 15638012041) (lf 3457327) (lf 86871888822416)) (node (lf 11879686285) (lf 14228807826) (lf 3424633) (lf 11879686285))) (node (node (lf 112710479093899) (lf 31339772698647) (lf 62129454243881) (lf 1884262)) (node (lf 118209782161559) (lf 106115557138589) (lf 2039929) (lf 118209782161559)) (node (lf 56628003266567) (lf 13758980237) (lf 3408193) (lf 56628003266567)) (node (lf 11812593834) (lf 16443416725) (lf 85771570872336) (lf 11812593834))) (node (node (lf 43432789794823) (lf 35737953558581) (lf 1117024664621465800) (lf 43432789794823)) (node (lf 12416393367) (lf 14228750536) (lf 208914994790492) (lf 12416393367)) (node (lf 7046766631) (lf 114363102478534) (lf 3162451) (lf 7046766631)) (node (lf 132503030849709) (lf 1777753) (lf 117657945423896) (lf 132503030849709)))) (node (node (node (lf 2617368583) (lf 3691421747) (lf 761885) (lf 131951999451166)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 1974385) (lf 7748434236364146507923)) (node (lf 10671579287) (lf 5973286983) (lf 3293467) (lf 10671579287)) (node (lf 95669055742090) (lf 132505178595473) (lf 3391851) (lf 95669055742090))) (node (node (lf 2885902347) (lf 12148170901) (lf 1612345848116297798) (lf 126456722931776)) (node (lf 47830836371475) (lf 1466523) (lf 203417436569650) (lf 47830836371475)) (node (lf 105563586494608) (lf 113813212455051) (lf 3277107) (lf 105563586494608)) (node (lf 1433647) (lf 7852433491) (lf 3219847) (lf 1433647))) (node (node (lf 918820095555379338) (lf 1396146674501730326) (lf 66528037642281) (lf 136354877866086)) (node (lf 100615985488007) (lf 35738222010417) (lf 1693419988130267192) (lf 100615985488007)) (node (lf 127005338443943) (lf 15906611405) (lf 3547567) (lf 127005338443943)) (node (lf 35737416622125) (lf 12617996333166656897094) (lf 105562780467216) (lf 35737416622125))) (node (node (lf 1204243) (lf 66524816023607) (lf 7315677227) (lf 1204243)) (node (lf 17044376608787) (lf 56630687948871) (lf 3129438) (lf 17044376608787)) (node (lf 11879653543) (lf 13893189830) (lf 3359063) (lf 11879653543)) (node (lf 106114751783057) (lf 5973401625) (lf 136349643374616) (lf 106114751783057)))) (node (node (node (lf 13355786375) (lf 100617462112403) (lf 778327) (lf 1425454)) (node (lf 99516339626131) (lf 136902151184537) (lf 1657386792527921200) (lf 99516339626131)) (node (lf 12953313437) (lf 7047159881) (lf 3490079) (lf 12953313437)) (node (lf 4094042157) (lf 1080978823225868432) (lf 3408241) (lf 4094042157))) (node (node (lf 11476885643) (lf 16443187381) (lf 128108608413863) (lf 1687630)) (node (lf 87421443301523) (lf 4362575925) (lf 991349) (lf 87421443301523)) (node (lf 1482921) (lf 5436448843) (lf 3408183) (lf 1482921)) (node (lf 25841409253391) (lf 14564368595) (lf 3359103) (lf 25841409253391))) (node (node (lf 17043571204107) (lf 101717107859607) (lf 136905372803303) (lf 17043571204107)) (node (lf 6715326495144419672198) (lf 12953559225) (lf 136904835801273) (lf 6715326495144419672198)) (node (lf 127005875364007) (lf 44535523139655) (lf 3342661) (lf 127005875364007)) (node (lf 62125695688721) (lf 119311441748167) (lf 126453501706256) (lf 62125695688721))) (node (node (lf 3422773267) (lf 66524816023593) (lf 199018852991018) (lf 3422773267)) (node (lf 10537361555) (lf 118211393167559) (lf 3227907) (lf 10537361555)) (node (lf 15637815465) (lf 7583965263) (lf 3375457) (lf 15637815465)) (node (lf 132504104607917) (lf 5973286937) (lf 113260167282716) (lf 132504104607917)))) (node (node (node (lf 891803995751907463) (lf 1482805) (lf 6375989279) (lf 117659958689846)) (node (lf 954862087250813074) (lf 9150449853405433594008) (lf 132507057856689) (lf 954862087250813074)) (node (lf 10537345169) (lf 13490512009) (lf 3309861) (lf 10537345169)) (node (lf 11879686315) (lf 1522263958689046546) (lf 3391859) (lf 11879686315))) (node (node (lf 86321394720907) (lf 9002857885867424759956) (lf 15503769766) (lf 1753174)) (node (lf 100615985504407) (lf 12953559213) (lf 136905641074869) (lf 100615985504407)) (node (lf 30239724216359) (lf 7315628109) (lf 3522871) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 14832836821) (lf 3473791) (lf 1360112928808026126))) (node (node (lf 43433863553039) (lf 101167352135830) (lf 136904835915945) (lf 43433863553039)) (node (lf 7896026205551489900678) (lf 178126521466952) (lf 1121530463204868280) (lf 7896026205551489900678)) (node (lf 1035923583082487942) (lf 12322848423588720623630) (lf 3342663) (lf 1035923583082487942)) (node (lf 62126769446953) (lf 118761685926086) (lf 86871619387416) (lf 62126769446953))) (node (node (lf 12013707411) (lf 106115288719541) (lf 893005) (lf 12013707411)) (node (lf 51131384569883) (lf 127008023109831) (lf 3350935) (lf 51131384569883)) (node (lf 1400875) (lf 5436448785) (lf 3514795) (lf 1400875)) (node (lf 132503030800529) (lf 136903762043033) (lf 131951865233436) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 8855301943827497287824) (lf 1810525) (lf 117658348077086)) (node (lf 12013756563) (lf 136902151184567) (lf 16108069068) (lf 12013756563)) (node (lf 1288081172555055126) (lf 1035941177416278150) (lf 3383707) (lf 1288081172555055126)) (node (lf 96218878664843) (lf 114912858316945) (lf 3211625) (lf 96218878664843))) (node (node (lf 1812062219) (lf 7852204085) (lf 193520221225040) (lf 113262583201856)) (node (lf 47830836387863) (lf 1548459) (lf 132506722107568) (lf 47830836387863)) (node (lf 105563720745112) (lf 1663051) (lf 3506479) (lf 105563720745112)) (node (lf 15906250925) (lf 14363025554) (lf 3449251) (lf 15906250925))) (node (node (lf 112711552835723) (lf 30239992635415) (lf 66527500755017) (lf 1966192)) (node (lf 100615985488019) (lf 106115557073053) (lf 66528305946681) (lf 100615985488019)) (node (lf 56628540137479) (lf 14832771277) (lf 3440961) (lf 56628540137479)) (node (lf 11812593830) (lf 9003002018649834406036) (lf 86871082516496) (lf 11812593830))) (node (node (lf 43433863667727) (lf 66524279136309) (lf 1080992019110232232) (lf 43433863667727)) (node (lf 14563877015) (lf 1630279) (lf 208914994790460) (lf 14563877015)) (node (lf 3825606697) (lf 114363102478534) (lf 3277139) (lf 3825606697)) (node (lf 106114751783081) (lf 5973401685) (lf 1245208) (lf 106114751783081)))) (node (node (node (lf 4764852231) (lf 3691405331) (lf 14832795852) (lf 136350046027806)) (node (lf 1220629) (lf 136902151184565) (lf 62129722695761) (lf 1220629)) (node (lf 10671571094) (lf 7047028807) (lf 3490077) (lf 10671571094)) (node (lf 3288703019) (lf 132505178579089) (lf 3457387) (lf 3288703019))) (node (node (lf 5033385995) (lf 16443154611) (lf 1612345848116297766) (lf 131954281152576)) (node (lf 30238650327047) (lf 1400987) (lf 203417436438578) (lf 30238650327047)) (node (lf 368681) (lf 13826097355) (lf 3309875) (lf 368681)) (node (lf 26941189349415) (lf 6241853525) (lf 3375485) (lf 26941189349415))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 13282160193960348811304) (lf 136355548954736)) (node (lf 118208171532423) (lf 175926223011896) (lf 1693419988130136120) (lf 118208171532423)) (node (lf 100616656707719) (lf 15906480269) (lf 3178821) (lf 100616656707719)) (node (lf 35737416622121) (lf 12617996333166656897046) (lf 113259361976336) (lf 35737416622121))) (node (node (lf 1812127763) (lf 66524279136297) (lf 6644391979) (lf 1812127763)) (node (lf 17044376608779) (lf 56630151012359) (lf 3162371) (lf 17044376608779)) (node (lf 12416524455) (lf 1712209) (lf 3424599) (lf 12416524455)) (node (lf 132504104607919) (lf 8120901717) (lf 86871887822876) (lf 132504104607919)))) (node (node (node (lf 11208417415) (lf 12148170899) (lf 778319) (lf 131953073193006)) (node (lf 117110136283283) (lf 136901614182553) (lf 1657386792527724592) (lf 117110136283283)) (node (lf 10671562897) (lf 14027399367) (lf 3522847) (lf 10671562897)) (node (lf 3288702989) (lf 1728595) (lf 3457393) (lf 3288702989))) (node (node (lf 13624369291) (lf 12685058197) (lf 15571148998) (lf 126457662455886)) (node (lf 100615582834835) (lf 4362575917) (lf 8121131061) (lf 100615582834835)) (node (lf 1482925) (lf 6241755211) (lf 3424567) (lf 1482925)) (node (lf 1360113478899417126) (lf 14832804051) (lf 3383707) (lf 1360113478899417126))) (node (node (lf 25839664226311) (lf 100617327796375) (lf 132506789404873) (lf 25839664226311)) (node (lf 7895918115861830975622) (lf 12953559217) (lf 136905574121688) (lf 7895918115861830975622)) (node (lf 127005338427527) (lf 44535523106831) (lf 3162439) (lf 127005338427527)) (node (lf 35737416605713) (lf 119311441748119) (lf 131951059927056) (lf 35737416605713))) (node (node (lf 5570256915) (lf 66524816023577) (lf 199018181902378) (lf 5570256915)) (node (lf 10537361547) (lf 127007486189767) (lf 3260675) (lf 10537361547)) (node (lf 12416524425) (lf 5436465169) (lf 3440993) (lf 12416524425)) (node (lf 132503030833297) (lf 8120901657) (lf 117658213859356) (lf 132503030833297)))) (node (node (node (lf 22541666230281) (lf 3825639475) (lf 6241853521) (lf 1490998)) (node (lf 1237015) (lf 9150418326558640242840) (lf 132506789224625) (lf 1237015)) (node (lf 12953297049) (lf 14564335817) (lf 3326245) (lf 12953297049)) (node (lf 12684992683) (lf 118211795902611) (lf 3424627) (lf 12684992683))) (node (node (lf 95117487743115) (lf 1499191) (lf 1908841) (lf 126458199326806)) (node (lf 118208171548823) (lf 12953559197) (lf 16645005524) (lf 118208171548823)) (node (lf 56628003282983) (lf 14027432139) (lf 3211577) (lf 56628003282983)) (node (lf 97318524510375) (lf 16443449557) (lf 3506559) (lf 97318524510375))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 136905372803273) (lf 25840603750411)) (node (lf 1253401) (lf 1679561) (lf 136904768684216) (lf 1253401)) (node (lf 1035927981128999046) (lf 12322848423588720590862) (lf 3195211) (lf 1035927981128999046)) (node (lf 62126769446929) (lf 118761685926038) (lf 100065759117336) (lf 62126769446929))) (node (node (lf 14161191059) (lf 101717107974297) (lf 892973) (lf 14161191059)) (node (lf 10478164998020038606868) (lf 118211393151111) (lf 3449251) (lf 10478164998020038606868)) (node (lf 3154485291) (lf 7583965257) (lf 3539297) (lf 3154485291)) (node (lf 132504104607889) (lf 136903762026649) (lf 136349911810076) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x184e0ea81df0c25 0x184c2e481d30b99 0x184e18f82e48b93 0x19461b6831706d1) (w 0x1442329c2e70859 0xfdc2f445118b6e 0x195e2db85428cab 0x196632783f70bd5)) (q (w 0x19322a5c5050a95 0x169c2d246558caa 0x16942d385768cb7 0x197620c84248b4b) (w 0x15d232fc4410995 0x198e08586618a22 0x16d427646658cba 0x198432e45078a0e))) (q (q (w 0x19862db85b48cbb 0x1094333c4ed0aea 0x192c1c185d48cd3 0x154c2b9851c8cd7) (w 0x19be16e866d8262 0x10cc2c1c5010b05 0x197632e81068ce3 0x13b4330c6610b45)) (q (w 0x168c26646738cbe 0x19de0b8846a8ceb 0xdac33cc33f0c25 0x16d42db85928cf7) (w 0xe1c1c582e48cfb 0x1a0628285168cff 0xb4a341c143036d 0x16fc276468583a6)))) (q (q (q (w 0x13b428285c08b7f 0xb9c1b545178a2e 0x1a261c184248d0f 0xdb2345c4150c79) (w 0x1064304467b8cf6 0x10941f5863c8d1b 0x1a4626484988d1f 0x1a4e31e82fd0c89)) (q (w 0x43a295c5ab0a55 0x9b4124469581a2 0xc6c21a84688d2f 0xe1419683648d33) (w 0xc1c1c282e48d37 0x294085469d862e 0x1a8622a84a28d3f 0x15ea351c3fd09bd))) (q (q (w 0x15262a486a58afa 0x158a2b0c5990ac1 0x13fc29b45638afa 0x16c42d9854489ff) (w 0x3d407b800a8a6f 0x151617e836481eb 0x14922ddc5bb09d9 0x16dc29946a78a02)) (q (w 0x1aa612685430a67 0x15b22b7c5a70add 0x16642de456d8b6e 0x6ec292c4ed0a4a) (w 0x141628285288d57 0x9820c3c1870389 0xfac312452982aa 0x15b42ba46ad8c3a))))) (q (q (q (q (w 0x1ac62d985b08d5f 0x136a281c5030a29 0x16b428d451587fa 0xb7229fc1310a7e) (w 0x13f428f46b38a9e 0x89433644fd8262 0x1524168422585ba 0x3ec07c800a8a3f)) (q (w 0x19b607d810e8a93 0x18fa35ac1ef05b5 0x72235bc64108aa 0x195c2da46b982aa) (w 0xae432bc4ed05a2 0x9ee29f827a8d77 0x128229fc18b0389 0x1af6172869d090a))) (q (q (w 0x11a235fc39f07bd 0x1b0625284a30642 0xe52361c5170215 0xdac1b6831f067e) (w 0x140628085968d8b 0x165e17082e30729 0xa72363c30106d5 0xa7a14ec2a1026a)) (q (w 0xb4a14fc133026e 0x169c2cf42a183a2 0x128c1a4848a8b3f 0x1b2e0bc86c9894e) (w 0x1912100c1730401 0x1342366c61f0286 0x16ac27746cf8b46 0x4c400185190da3)))) (q (q (q (w 0x1b560bf81810da7 0x167236bc4b50c1d 0x13bc001459d8b66 0xc5c18444ef89e2) (w 0x1b66358859489e3 0x12ba36dc01906d5 0x13c41b446dd896a 0x9b42f644f186da)) (q (w 0x105c31a46df84d6 0x1b8e1c482e48dc3 0x1342372c1430865 0x1262213c4270b4a) (w 0x180a2d2c38303aa 0x16642c746e784da 0x67c0d181c48b1f 0x16660b681c4833f))) (q (q (w 0xb6a2c6c5b30b19 0xe241b546e98506 0x15962d585648dd7 0x109e1c18441084d) (w 0x175a376c43f0859 0x74c377c61703a2 0x172437746f1835a 0x1bce23d84ea8ddf)) (q (w 0x43a37ac2710c61 0x11ec24b46f7802e 0x16062d385808df3 0x1bee0ae816f04b9) (w 0xf8a37ec2fd06d9 0xb9237fc0170036 0x4dc1044701877a 0x12940ba84688e07)))))) (q (q (q (q (q (w 0xbfc1f147058942 0x1c2610582608e0f 0x135c26f82350985 0x81c09982048e17) (w 0x81e214862c840b 0x98c386c43f09bd 0x136c0bc84668e1f 0x1a9c0dc471189ae)) (q (w 0x1bee37d82608e27 0xb7400186d10a9d 0x1b4618c83048a9f 0x104a28fc51f0841) (w 0x166a208c41105c6 0x5e426d44138afa 0x1642e5459b89ae 0x133a308c6110e2b))) (q (q (w 0x12d4330c4ed0cc2 0x1c6633384208e2f 0x7e00f827901c5 0x122a071c2b9059d) (w 0xf641e34279869a 0x11ec238471b87b6 0x5418e80228e3b 0x129a0bbc177002b)) (q (w 0x1abc212431d88aa 0x10fc25346af87a2 0x9dc16984d10396 0x1c8617e83e28e3f) (w 0xda22ccc5990391 0x104c2bd4723806e 0x110c1bf84928827 0x54422c84388887)))) (q (q (q (w 0x1c961b984248af7 0x13b2393c16d02b9 0x103438c47298b72 0x16c42d985b88e57) (w 0x16ce27285b189da 0x108a2aac55505b9 0x13b42da85b70aea 0x15c62be85708b6b)) (q (w 0x170429ec54d0a79 0xf7a2a6c4ed0496 0x93a2dbc3dd0032 0xc1c1ee45b98a7a) (w 0xdd421145b78b6e 0x97400b815c8e5b 0x2cc083472f84b6 0x19f633e84ec8e63))) (q (q (w 0x117421c816f09bd 0x11740a8843882df 0x124c36c84e48e67 0x10e400d83048db3) (w 0xc0421e4735886e 0x10dc33b843c8e6f 0x1ce622a84d68cef 0xb7239dc17108cd)) (q (w 0x59422945538aa6 0x92a0b2c42d0866 0xbf41ee473d8166 0x1d0622a84a08e7f) (w 0x136a3a1c26b05a5 0xb2c3774745850e 0x1a7e20c869e8ddf 0x1aba347c68b0d1d))))) (q (q (q (q (w 0x106432e46af882a 0x13e627c80028833 0xa27dc4fb0005 0x13d400144f389e6) (w 0xe27b800289eb 0x4c227bc5190261 0x147409845198a36 0xb762a882dc8263)) (q (w 0x13b228dc5c109d9 0x169c28444ed8b7a 0x143e2be850e8a13 0x148228ec5ab0aad) (w 0x16ac29145218b56 0x15462d6855e8a47 0x1462279c5ad09e5 0x16b416e45198b5a))) (q (q (w 0x13d62d084f485bb 0x1432001c5910005 0x15cc2ad450d8ae6 0x156e2b985688aaf) (w 0x154a27cc57309f1 0x150429845538ae6 0x13ee2a084fa8a63 0x1cc22a0c1710d31)) (q (w 0xb9c1b2455f8836 0x4cc23484a68ad3 0x1c142b9c48b034e 0x139c16684cc8afb) (w 0x140435885a3092a 0x164627687290a0e 0x19ba1a6c34d0949 0x112433745a18622)))) (q (q (q (w 0x141c2a145a7888e 0x16b633e84968b57 0x128425381a70915 0x2c405684fa8b7b) (w 0xadc27e45c18216 0x1a6633e84928cbb 0x41a398c5ab05a5 0x11ec2d645178a2e)) (q (w 0x1d1e0b6825a8b5b 0xdaa3a4c0c90015 0x1d36002874b8612 0x113a3a7c09f07c1) (w 0xf423a8c5190b0e 0x120433747538d0e 0x82c25644818906 0x1d5e23d84928eab))) (q (q (w 0x137a3acc4b309b5 0x5ac227475b850e 0x1d7e05f83de8ebb 0x113424c81670999) (w 0x1d8e23d84e48ec3 0xf841ee80850749 0x1d9e22b84368ecb 0x12823b4c2fb086d)) (q (w 0xd6a3b5c31b062e 0x133a1adc339066e 0x8423aec4cb0eba 0xdd433442438486) (w 0x1dbe1ba84248edb 0x11c23b8c2e707c1 0x162a238c33d066e 0x12d43b1477389fa))))))) (q (q (q (q (q (q (w 0x10f418d84388eeb 0x1de618183e08eef 0xb4a3bdc22b0435 0x2e4005477d8a86) (w 0x21c12e40b98186 0xb8418b87648187 0xb8417d87648eff 0xb7c22b85bc85f7)) (q (w 0x1e0e14382da8f03 0x10e421b801b02b5 0x1e1e1f284da8f0b 0xf4a33cc3b50cf1) (w 0xb923c4c39b015a 0xfe4172478b88be 0x116c21b478d87f6 0x1da622d87688f1f))) (q (q (w 0x1cd23bcc0d30ef1 0xb923c8c4370632 0x184a1ffc40107fe 0x1c2a200c3bd068e) (w 0x136a309c2e108be 0x148c0c147938986 0x12aa291c4f70307 0x10a43cac5bb0b3e)) (q (w 0x1e6610c82608f2f 0x145a218c43f0861 0x4d4261479b81d6 0xdbc253479d88ce) (w 0xc7e18f87808f3f 0x1d5a3c0c0a5020d 0xad4167475786ea 0x1e8e15e82da8f43)))) (q (q (q (w 0x10da3d2c3270ad1 0x12f426d47a785fa 0x1eae1dc82e48f53 0x1eb6230845502b9) (w 0x125a3d7c2fd06d5 0x83425647b18826 0xbd43b247b38976 0x12d426547b585c2)) (q (w 0x24e049808c8f6f 0x1562274c4b509d1 0x77427e42dd85ba 0x50421747b983b2) (w 0x2cc08541418892 0x1eee19383688893 0xb6c21f81cb0929 0xd0438047bd89b2))) (q (q (w 0xd9618d83648e03 0x1b8a3dfc3430941 0xd0c2b947c1870a 0x1efe3df85bc8ae7) (w 0xdb22b9c5730e09 0xc6c2de4705864e 0x14b410847c386d6 0x1f161f584248a5b)) (q (w 0xe923e3c1590e6d 0x20439047c9876a 0xc8c33b47cb8112 0xbdc3c747cd886e) (w 0x134424882d28f1f 0x1a9432d8543084a 0x1f3e2df85bb0a0e 0x1a243e8c4130931))))) (q (q (q (q (w 0x14c42aa47d38706 0x115421b45318422 0x1f5e14984de8fab 0x13643ecc3bf0985) (w 0xe0c3d886888fb7 0x1f7611c84d88f63 0x2a3efc2a504b5 0xf823f0c017010a)) (q (w 0xec411247e385fe 0x3fc0b381970676 0x103428f40ff8202 0x9dc31241018572) (w 0xf841da867a832f 0x1e82112c70705fe 0x73c27b433b84e6 0x73c09843b1839a))) (q (q (w 0x5ec26f4707839a 0x7120bbc01502ee 0x57c0e447a183ca 0x6c0e447e58b32) (w 0x1fa60f881c68fcf 0xcc23f5c14d0871 0x5c40af47ed867e 0x1fbe0a681c282bf)) (q (w 0x1c423f8c13b0375 0x1fc23cec70b0f3a 0x8bc10d47f18a0a 0xf743f083e08fe7) (w 0x1fd624f81c48fc3 0xb4a3fbc5050371 0x1f241f046a98d52 0x1fee041800a8ff3)))) (q (q (q (w 0xdb43f6c7ed06d5 0x19e633c83e08ffb 0xc6418347ff86d6 0x1b4a400c3e307be) (w 0xfdc21348038322 0x20160678224884f 0x1b8408788078a92 0x202620a863d0d1a)) (q (w 0xda417e80390fc9 0x62c3f2480b86d6 0x32400580d1101b 0x202434686e1100a) (w 0x1dfa407c4150c7a 0x1a40f783950d8a 0xdb419680d11016 0x324005880f05fa))) (q (q (w 0x105431e88051012 0x1aa23bfc6e10d1a 0x1dfc31586a984d6 0xdb401c81c90276) (w 0x27c0e5880f05fa 0x34430f80bf0bce 0x201440480c90016 0x1a3437084150c7a)) (q (w 0x2024064800b0a7e 0x1b8420a863d100a 0x33c3a4477f8d1a 0x10f40b8815a900b) (w 0xd0c1b44809886e 0x203e17e843c9017 0x2022408c46709b1 0x3ec005481385fa)))))) (q (q (q (q (q (w 0xf8a40bc68d102b 0x46c31548198ff2 0x206e0ea81d30ba6 0x4fe0a2813f0da5) (w 0x89434680f9102d 0x19ea40bc68d021a 0x207e1ec881d87f2 0x208640b810f0d19)) (q (w 0x12cc21f847b0db1 0xe0c40f84db09be 0x46c2fc85d3081a 0x140437c46d9822a) (w 0x1b64131824d0a72 0x18ac08d85d30706 0x206c05f85e70d52 0x9c421346d9813e))) (q (q (w 0x109c36c8648884f 0x46c2fc85d3081a 0x50c354862b022a 0x1dfc30a881b0bce) (w 0x205c08780bf013e 0xb7417844278d1a 0x1aa61a3839485bb 0x205c34a84270c3d)) (q (w 0x167425744278d1a 0x206e28281b68db3 0x20223a1c1d30e85 0x1a3440b8695019e) (w 0x109c322877f05fa 0x208e3bf8614903f 0xdac40f86790e41 0x109c32282fd0dfa)))) (q (q (q (w 0x1bf43ff8720884f 0x1a6c371467985fa 0xcb41b4469b86d6 0xbd434e82e50dc7) (w 0x1e8a34dc69b05fa 0x12f409c869d83ea 0x18ac324846109b6 0x934131826b04e2)) (q (w 0x10a421785830a72 0x10fc40986450286 0x205c34a861f0efe 0x2fc2f3809f1046) (w 0x33c064800b0d36 0x109c323868d1042 0x9c426f86488fff 0x10a4219481f84c6))) (q (q (w 0x50c12685390b06 0x1cfc1ee864505ce 0x1a6c04f88230772 0x109c32380c90016) (w 0x2fc2f387ff103e 0x1a5430f8821019e 0x10ea412c8170d1a 0x4ec0a1864505fa)) (q (w 0x12d425548279046 0x10cc17383dd072e 0x209426b86490852 0x14d42ce85390b06) (w 0x207c04f8827049a 0x187c05f85e70ffe 0x208406788130c8a 0x1dfc34688170d2a))))) (q (q (q (q (w 0x168c25a84ce8a6b 0x208c0a1824d0a66 0x192413883e5013e 0x2fc2f3869b07f2) (w 0x2c40b86950c3e 0x14d434680cf0192 0xfe621386471042 0x1dfc1fc88130c89)) (q (w 0x208406788170d2a 0xc6c1f043f98d1a 0xfe437044278646 0x14ce1f2877087f3) (w 0xf7a29ac4b50999 0x31c0054405880a 0x2406d4539819a 0x14e4087468d800a))) (q (q (w 0x96c06687fa8d37 0xfe434546e184be 0x1a2e17c86ea87f3 0x10e21c4c3890f85) (w 0x4ec38446eb88aa 0x1dc61a083308e13 0xc2218dc31b0611 0xabc0e4477f8632)) (q (w 0x1ffe21484ac8f87 0x171e02e80670b8d 0x171c30280590b9d 0xde61bc8498902f) (w 0xf3a40fc0670d85 0x4d440848218166 0x208e1ba835c9023 0x180a412c1d30c4d)))) (q (q (q (w 0x4e2413c62700ce 0xac2414c1e703c2 0x61409c482b8436 0x20be15381c2905b) (w 0x20c605a80f9021d 0xc1200ec3010039 0xbb431448338eee 0xb9c21e48358c5a)) (q (w 0xddc1c18638906f 0x17fc1fb85da9073 0x19241fb85e69077 0x109e2138468907b) (w 0x1fe637f801b0ff1 0x2a41fc15304c1 0x43a420c0fb0ff2 0xe942024843819e))) (q (q (w 0x17e2202c2df05c6 0x20c4154845881a 0x10a431048478562 0x212e10b82b09093) (w 0x1cea426c157038d 0x213e26c84db0646 0xefc170873b09bd 0x1682428c84f0986)) (q (w 0x6540b382230672 0x125427384e50926 0x124e0df825a82cf 0x90e10f80710485) (w 0xc1a1c8c39105c9 0x13961d28765000e 0x11aa2d0c47b0d31 0x135626a81790646)))))))) (q (q (q (q (q (q (q (w 0xe8a34cc45d0871 0x1e8a182c305000e 0xa1c12d4853850e 0x10a433884ec90ab) (w 0x215e190846a8ce3 0x21661f583ed0bd9 0x72242dc3f70bc9 0x1fd4233485d84ae)) (q (w 0x216c32147f58642 0xfb4319485b90b2 0x8bc12d485f8bc6 0x218e0a980d690c3) (w 0x21960ba8171038d 0xdaa433c5490d29 0xe223fac31b0fea 0xcc4328438985be))) (q (q (w 0x1184364486985be 0xf9426f885a90d7 0x146019805090db 0x100a437c0670c35) (w 0x2082438c2df05c6 0x34c41f48218836 0x1e2620d8788907f 0x21aa224c41b0891)) (q (w 0x106c2e0486b8266 0x170620b876e8837 0x36606c800701b9 0x208a06ec3fb0f69) (w 0x105c396476f882e 0x1ed62cc87f48e5b 0xbb41bb805d06bd 0xdc19847f5882a)))) (q (q (q (w 0x21ce214842e9047 0x57a43ac29f05b5 0x17d20afc01b086a 0xb6a43bc5c506ee) (w 0xb7c245487984fa 0x21f621f86c890f7 0x11a243fc30707c1 0x554427487b90f6)) (q (w 0x1ff443483089103 0x10e43bb846a9107 0x1dde3b9845088d7 0x2a442c45509b1) (w 0x972443c6e102a6 0x10f2444c4d9045e 0x31c06148339066 0x31e063810e8187))) (q (q (w 0x8a3d8c47b0f61 0x5c44174325864a 0x222e1c68124905f 0xaf4446c2bb0271) (w 0x22460fa8852911f 0x972374c1fb0dd1 0x1340d54893818a 0x554235404d890e)) (q (w 0x225e1098138912b 0x130a44cc1e10f45 0x644291489b8772 0x148e25a86248323) (w 0xd96233832106c9 0x227607780ed09f5 0x227e16082130561 0x22860f981f9112d))))) (q (q (q (q (w 0x972451c01904bd 0x229600b814f112e 0x1552209c4130df1 0xf6406b48a78f72) (w 0x22ae10984c29153 0x1e0a44fc0f7113d 0x20412e48ad8fbe 0x1b22457c2190562)) (q (w 0x32c12e487b90f6 0x22ce0aa825a9163 0x225a45ac03906d1 0x22de12e825f02a2) (w 0x10ba274c5b109d1 0x1d6a2d8c4290882 0x22ee23088b98fb6 0x181245ec1e70fdd))) (q (q (w 0x1f6426f48bf85da 0x1174460c4d90fb3 0x50c30d48c38526 0x11543c248c58c6e) (w 0x23262148644918f 0x232e05980a50bc9 0x1872466c3f90cd1 0x187646585df014e)) (q (w 0x232e0a180a50bd1 0x146a467c3f90b69 0xe34253481b9036 0x1cb4033866291a3) (w 0x234e059824c8cc7 0x6ec0db80291005 0x235e0e982d091ab 0x89e0b182270261)))) (q (q (q (w 0x35246cc45d0fad 0x2400282910502 0x1e1e259878691b7 0x172637885c90c5d) (w 0x154a378c26d0e61 0x9dc16747318812 0x197615a865c91bb 0x237e20584090aa9)) (q (w 0x1cc2392c3f30e49 0x55c39b47318816 0x10e4432846a8e6f 0x9bc13384fc91c3) (w 0x23962c7847291c7 0x1a62473c153038d 0x6843644699829a 0x79409c48e98d42))) (q (q (w 0xde60ef837891d7 0x702476c3770ba1 0x10342da48ef8276 0x1c62478c3f90706) (w 0x2bc27748f390b6 0x8ac11486b491eb 0x229e1bd88a68457 0x194632886a906d1)) (q (w 0x10bc219830f08a5 0x23460ff88d08d53 0x6ea47ac0ab11e9 0x17c27c48f78396) (w 0xc4c22848f980c6 0x6540cd8497092a 0x23f630e860691f7 0x129425384850f15)))))) (q (q (q (q (q (w 0x1e2c1c783908f17 0x23fe39885888723 0x2142480c155038d 0x19a2481c84f045e) (w 0x2dc005490586de 0x24262c586a8920f 0x1eec23a490b89fa 0xfac1bb863a8f77)) (q (w 0x3c2486c4210846 0xb4a27ac4f50a16 0xae42fa41db83b6 0x18403284f48a17) (w 0x6a40d186a0921f 0xfa41b986ae9223 0x209c36142e985d2 0x1762357c6030c2a))) (q (q (w 0x2436486842107d6 0x10342ff88770f89 0xe0c2d647c5921a 0x173c1ba85d6921b) (w 0xfac32748399072 0x244e21184210706 0x22aa21dc45d0875 0xddc31a49158786)) (q (w 0x100a48cc425122f 0x136c26c83bd0646 0x11840fe84a69237 0x78c0e2491d871a) (w 0x21bc30041e3830a 0x1b7c0cb85de90df 0x1b7c37a85e0832f 0x187405485dc8bbf)))) (q (q (q (w 0xefc45546df8792 0x1bd622a888509be 0x7a60f4814b038d 0x136a48fc1d30cad) (w 0x22742aa49218522 0x19f633e84989247 0x4e2355c1430d55 0x172a0fec1f703fa)) (q (w 0x1732492c5d904da 0x1cb2493c62700ba 0xe4a3e8c3750fa2 0xae42fe4929868e) (w 0x1fc63f8825e9257 0x1fc2496c2b909d1 0x1fc6361851b013e 0xb4c09d826304bd))) (q (q (w 0x115426f492f8376 0x18f4059861e9263 0xbce18682f29267 0x8406081590039) (w 0x30644b872e803b 0x24aa0acc5ab0d09 0x237a49ac2cf0d0a 0x74c37849378cba)) (q (w 0x24ee45584da9273 0x137a49ec4bd1241 0x11ec31c46ed8dda 0x186c136863a927f) (w 0x128c0d486c89283 0xe661cc854e8947 0x21ca4a1c19d0271 0x4dc10149458286))))) (q (q (q (q (w 0x7d416d4947826a 0x178c1fb863a9293 0x17641fb85c29297 0x1084211894b06ee) (w 0x222e44584a4929b 0xa0c09a81751171 0x252c1ba8658929f 0x1c624a8c4210846)) (q (w 0x12f42014953908a 0x16ec2b7875292ab 0x113a3a9c66906de 0x7c212831311fe) (w 0x196c28485750996 0x16408585130a22 0x205c41c8664803f 0x191c0ea87b08ccb))) (q (q (w 0x207c31a41d58ba6 0x29c1f68753014e 0xb6c0d281028ea7 0x23fe09287b1858e) (w 0x255e2e9883d1231 0x174a4acc2c50271 0x3ac081495b80b2 0x257e090895292bb)) (q (w 0x21e24b0c03f00d5 0x4dc1018125058a 0x1f541ec875a858b 0x164361496388aa) (w 0x11a435e813892cb 0x101c1b582f50e36 0x1094210808f06de 0x1444284857501c2)))) (q (q (q (w 0x1c62047c09f0a26 0x216c2e884b5003e 0x256200fc0df0c86 0x126c16d888b058e) (w 0xbf43d3836b093e 0x27c3a980df003e 0x7a070c48d0856 0x1aa00fc42b101e)) (q (w 0x222445c42c7802a 0xed43e0449b850e 0x1c8417e836b07c2 0x190c42d87168a13) (w 0x144e38b86488a23 0x1af625a865f0bf5 0xbf43e682fb0ced 0xdfc1f8855485f7))) (q (q (w 0x2414253471b86f6 0xc644b184028f9b 0x1f5412e875b077e 0xc6637a8455110a) (w 0x199c4ab46f5850e 0x199e06f86f512be 0x1d4c00f825501c1 0x27c06f86f5091a)) (q (w 0xa944a48138803f 0x241612e80e18426 0x241413185090a21 0x1d4c333895f003e) (w 0x30200fc0df0dea 0x18ea060c2871122 0x3843974509903e 0x1c5a333c1ad01c3))))))) (q (q (q (q (q (q (w 0x1424333890584c6 0x199e0d680c1013e 0x4e421381f50f99 0x384131827d0a22) (w 0x3043a980df0cce 0x42a333c1ad003e 0x257c069808f12b6 0x37c3a98511013e)) (q (w 0x7d4253408f8982 0x144409c808f084e 0x3841b7826304fa 0x7c06086670cd2) (w 0x7e3a980df035a 0x23e44b88a110a5 0x42c070c0670c69 0x2114210857f0d02))) (q (q (w 0x27c332812103eb 0x17443e986408983 0x23c42988190396 0x97c21f84350432) (w 0xa1c24d825d116e 0xd1c1a5895c8a23 0xe5415f8419013a 0xdac092836f0b2e)) (q (w 0xee426d42c5858a 0xe1c3c682e50e7e 0xbf406582c506d6 0x27c260878f0c7a) (w 0xb160d682870a22 0x106644b88a10f45 0xb6a260c01f0981 0x15fc15f850511ee)))) (q (q (q (w 0x205c41c8425024a 0x97412f813b0832 0x144e13185128a23 0x1d4c16284c10a22) (w 0x193a260c01f01be 0xbec31e45118e2e 0x1d4c06f82c50982 0xc8c3c942c5803e)) (q (w 0x84c45c846705c2 0x197a260c2870e5e 0x176433585d7096a 0x144c20c872e8cbf) (w 0xb140d681d50982 0x4d445d401f803e 0xafc4a941d58506 0xb1614181fb05b6))) (q (q (w 0x7e416d82bf03e9 0x203c31e41f58cca 0x54445b809f03ea 0x22b20fac2830266) (w 0x106609a894f10a2 0xb140fa85138506 0x5b415282da8ccb 0x2112333c25f04ba)) (q (w 0x197c0fc82db057e 0xa0c04f86c300b2 0x141c2d187190cd2 0x1d4c0fa86650cce) (w 0x7e00f82c50506 0x37c37a80df1079 0xbc2a741f5803e 0xb9c1b0835f066a))))) (q (q (q (q (w 0x284051810907c2 0x252c2848067013e 0x216c1fa83f107ca 0x20f2050c3f701be) (w 0x37c0d681f50182 0x10d43b241f5803e 0x225c09c8855097a 0xb1614384db0eb6)) (q (w 0xf1409280f70205 0x130c0f981a50786 0xb1409b82bd10a6 0x18f43bc80cb0016) (w 0xb1614383e509b6 0x245445583c511fd 0x97445b808f055a 0xf9414384db058a))) (q (q (w 0x1d4c00f80df107a 0xb1617e83e0811f 0x10cc24b837b05b9 0x11ec23981b50362) (w 0x27c36180630852 0x163428385930c9e 0xd4c2dd85810e52 0x82c21484b0866b)) (q (w 0xf841cb82ff0df6 0x1674050833507be 0x16fc39485030ac6 0x23c260885b0caa) (w 0xf9406f81ad03ea 0x7c1fb83f507e2 0x754324408f8ea6 0x7d6047801f07ee)))) (q (q (q (w 0xbfe1f288d91079 0x97c173813b0ce1 0x158c050833507c2 0x216c32a85bf0a06) (w 0xa0c0fa82ff0a26 0xfc41fa83f7011e 0x1d4c06f801f07ca 0x23e28386ce803f)) (q (w 0x7ec050c4590d91 0x7c30441f58266 0x3060ea80c0803f 0x7ee00c83d90da1) (w 0x11543ad80e70935 0xcd622a875a85ff 0x126e4a382390f05 0x19f2284c4410b49))) (q (q (w 0x12d43ff45138882 0x19961c186f88b4b 0x4840e5890d0b85 0x17ac14382bf05b6) (w 0x16ca333c01f0dea 0x176c20687190f0e 0x1bd42f5847b0cce 0x1bca333c287003e)) (q (w 0xacc15f85db081a 0x253c28387830b5e 0x199c06084c10bd6 0x199e00f81ad0bda) (w 0x22dc2ec809f12c9 0xa1434e82ff0246 0x1a7623d85b28cfb 0xf9426d84b30c8e)))))) (q (q (q (q (q (w 0xa1408f88450e32 0x19f6333867d0c92 0x6b406084190981 0x19f43338649050a) (w 0x199e02c87f08833 0x23da00fc01f0bcd 0xbf409d82db102e 0xf8412f82a50246)) (q (w 0xfac31e80c51126 0x146c38c850507ca 0xa1408f88450832 0x5d421c467d803e) (w 0x1c9c16d415182a2 0xf8412f82a50036 0xfac31e80c51126 0x6b4422871907ca))) (q (q (w 0x19f400f8285023e 0xe0c323401f8832 0x141c2d186690cbe 0x190447885f68833) (w 0x131420c83eb0ba2 0x7e00f86088cfb 0xefe1df83d90805 0x19a4367c40d10ed)) (q (w 0x103441d46d18e32 0x141c2ba86d1129a 0x17ac1f686408da3 0x17141c185fc8deb) (w 0x1d4e334872b0e4f 0x1de62ed83ed0bed 0x1e1e45c849b09b1 0x302339c4b50ce5)))) (q (q (q (w 0x23cc18cc2870632 0x45442281ad0232 0xbf43684793803e 0x34438c83e507c2) (w 0xc6408a88450f26 0x1b460d6801f0232 0x1722192c17b0649 0x8fc36f45c9835a)) (q (w 0x1f3614088888dbf 0x1c923e9c1351185 0x105c3314725882e 0x4be09788fa882f) (w 0x244a20ec41d103d 0x10543e24663882a 0xe460fb8390882b 0xbfe18c82ff0181))) (q (q (w 0xc6600f811b0da1 0x1b4612e82ad021d 0xb64213879f0b69 0x34436888450506) (w 0xbfc18c81150f26 0x192a17fc1ad003e 0x197a18cc64f0b4a 0x216c3a944278706)) (q (w 0x253c0b888ac8cbf 0x45432f87870982 0x7c17f81190236 0x46c32f44c1835a) (w 0x1252368c1150232 0x1e4e323875388f6 0x15e621085790a02 0x1d4c2ca86b10ec5))))) (q (q (q (q (w 0xf9437a87450966 0x211417f81190af2 0x1e0a2bcc01f022a 0x72c3d18595911a) (w 0x1e1c21f87330af2 0x46c17f84c10da2 0x197a260c1ad003e 0x46c08c84c1050e)) (q (w 0x130617f801f022a 0x1a542bcc0d11081 0x34412f825d0432 0xaa402681388cbf) (w 0x3e42bc840504c2 0x454068869501f6 0x9f414181190236 0x197c16a828705b2))) (q (q (w 0x13626082ff003e 0x18e2154c1a10271 0x191a17fc64b0fea 0x19142e986490a12) (w 0x130645f860a880b 0x14261e882ed0c89 0x1f7a2bcc1e70c29 0xb6c30a865f8296)) (q (w 0x15e6141804d0af2 0x46442d811b0831 0x1b4610c800a8833 0x104a3a2c1850389) (w 0x193c2ec86630706 0x72c422867d0c86 0x218c12e441383da 0x225c24988af04b6)))) (q (q (q (w 0x78416c8413023e 0x192442d89048827 0x106420982db050a 0x225402686150af2) (w 0xa1602686150af2 0x4e2209c0030a59 0x59c2664419857a 0x14b62bc888e8927)) (q (w 0x6840e24285850a 0x9f42bcc6c10272 0x185437486b503de 0x70a331c04d050a) (w 0x5540f7827d105a 0x13437486150d6a 0x223a142c2850cc6 0x14b4142465f8cbe))) (q (q (w 0x14b643d86c0850b 0x4e2331c04d0c29 0x97c109867d8296 0x4e2360c89904ba) (w 0x9f414182d90e8a 0xa1406886c104fb 0x16c430542838cc6 0x1e6c15842858c1a)) (q (w 0x4ec0df82850576 0x84c12e825b013e 0xa162dd85811052 0xb6c15d867d0fbd) (w 0x1e6a142c899050a 0x223c12e82b1013e 0xb6a33ec1e7112e 0x11cc0be867d0cbe))))))))) (q (q (q (q (q (q (q (q (w 0x1934307842908f6 0x198c44c82850c9e 0x9f4394858d0506 0xb9c3a7427d8cc6) (w 0xa1642286f28507 0x59a33ec3830ba5 0x54448044818902 0x9f613e8663112a)) (q (w 0x15e216ac2d50cbd 0x7bc16a86e910f2 0x7bc480827d0cc6 0x1cba13ec27d0cc6) (w 0x11c1a842d58e8e 0x193c1f586408af3 0x169e25b85a68cbf 0xb9c25887090865))) (q (q (w 0x198e1ef83e1072e 0x16ec32d84270cd1 0x1ba601c81c4884f 0x19642d184410a69) (w 0x1c2638b85070caa 0x1d1e035803d024d 0x1d3e31686730c5d 0x9dc2f586730bd1)) (q (w 0x15a2339c7170e9e 0x11ec0b3456986de 0x132426383ef0cb2 0x1c2433985930b5e) (w 0x1af20b3c27d0a0e 0x141c2d1872b023a 0x109e3238167084e 0x110425a847b0925)))) (q (q (q (w 0x11ec2c844938c5a 0x1dd2263c63f0882 0x98c16987b911be 0xe5c257820b1126) (w 0x12d426380c507be 0xfcc1f583e50676 0x167428385af0a86 0xfbc13e84930e52)) (q (w 0x141c2d785a30b26 0xf7c1cb87968927 0x192c25a865f018a 0x59c21383e50926) (w 0x109e08e85e882cf 0x1922249c0cb0f31 0x111413d416782ce 0xf4438f85e484f7))) (q (q (w 0x152c2b6865b05ce 0x15fc2ba857706d6 0x216c0968421071a 0x9f4087809f017a) (w 0x18cc08b88ec895f 0x16d438c83eb10b6 0x2f409644af895e 0x12be42284ae898f)) (q (w 0xa821e2c3c50205 0x227c47542a18b56 0x15de0c5853f0b32 0x9dc2bb82a10c29) (w 0x44c08885e70ba6 0x59c13e862b095e 0xed443f44af8c12 0x18222bbc3a505c2))))) (q (q (q (q (w 0x14c2257c4af0d2a 0x12b4255844700f2 0xcec20484b50996 0x168c2cf858d08e2) (w 0x16ec39487190a86 0x191411f85070852 0x9f4315863d07d6 0x14e1c280528aff)) (q (w 0xdac1b482f50ae5 0xa8413186668b23 0xe342c845ab83a2 0x31420e85c31296) (w 0x16042148663013e 0x16ac1f285bb0b3e 0x1f2440045ab87ee 0x18d420e809f0cc6))) (q (q (w 0xdbc2c845b58c8a 0x16ac21486690b6a 0x167c2c0800902ce 0x191413e862b0b76) (w 0x24b2257c4af0afe 0xe722c8c5f9108a 0x14bc274855b0812 0x1e415882110566)) (q (w 0x167c25687950416 0xcec21484b50b76 0x62c11f85070a86 0x15fc1e484af0c2a) (w 0x12be322827d0c56 0x14c22adc6710c59 0x102426584ad088e 0x1c6423884b50676)))) (q (q (q (w 0x196c214806d047e 0x141c2a185bb0b3e 0x11c632287290b1a 0x20f431e89070cc5) (w 0x167c23883e507d6 0x191421485bb0b02 0x9f431584af0016 0x12be2bb880088e3)) (q (w 0x70a0edc27503b5 0x189a298c1eb0296 0x3d42c84577906a 0x11c6238827d0c56) (w 0xdaa2bfc03709e1 0xe6c1cc4591871a 0x16ae17385908733 0x8222dac4710c91))) (q (q (w 0x5cc41645e582e6 0x4e20b9c1c70392 0x25820c3c829030e 0x1b7c47e466383ee) (w 0x192c0a186968ccf 0x1419846698c46 0x1a5e346810e8ce7 0x188a30bc6690c2d)) (q (w 0xde630d85cb06f2 0x21aa334c4550f21 0x1af622a843902da 0xcc41b646df918e) (w 0x177e2ef86188e13 0x103e16f82e1081d 0xfe40a185250379 0xd1e1a3834c8a4b)))))) (q (q (q (q (q (w 0x1c621a6c47b0c19 0xdd4323471987f2 0x65c169474f8c6a 0x10861fc84208f07) (w 0x17fa32bc3f90cad 0x14dc46b47878572 0x17540a185ca8a6f 0x18b429286188f2f)) (q (w 0x4cc050479b904e 0x10ee0a6843a8143 0x1e7e18181570879 0x2a29bc5370de5) (w 0x232c30546f38316 0xfe40ac47b98286 0x192c0a1862282b3 0xf0e1e187108f8b))) (q (q (w 0x2a3f8c4b50c75 0x1fd6130883f0196 0x42a083c3f9020d 0xfe41e6410b87f2) (w 0x10961fc8424879b 0x1a22084c3f90211 0xfe4211468987f2 0xf461fc83d08847)) (q (w 0xf3a1e9c3f907a5 0xfe41ae43cf87f2 0xd7e1fc835e86bb 0x1b0a1b0c3f906c1) (w 0xfe435d46c387f2 0x147e1fc851e8d77 0x153238bc3f90e2d 0xfe4283454d87f2)))) (q (q (q (w 0x19861fc86608a0f 0x16ea28dc3f90a35 0xfe439445bb87f2 0x16fe1fc85be8e53) (w 0x145a276c3f909d9 0xfe41ad451787f2 0x4061fc810086b7 0x19c22d0c3f90b41)) (q (w 0xfe43ca467187f2 0x1e061fc87808f2b 0x13a22d9c3f90b65 0xfe437844e987f2) (w 0x16b61fc85ac8de3 0x1aaa400c3f91035 0xfe448c46ab87f2 0x1abe1fc86ae9037))) (q (q (w 0x254240fc3f91299 0xfe449c482d87f2 0x21061fc891e906b 0x7a026c3f90099) (w 0xfe4288401f87f2 0x1a761fc869c8a23 0x255a284c3f90a11 0xfe4047486387f2)) (q (w 0x1cae1fc872a811f 0x11c213ec3f904f9 0xfe4150447187f2 0x156e1fc855a8543) (w 0x1db20b3c3f902cd 0xfe43e7476d87f2 0x144e1fc85128f9f 0x1f621fcc3f90b69))))) (q (q (q (q (w 0x1f5a2dac88508aa 0xa3c3d447d788c2 0xa4c3ed87d68fb3 0xf423ebc13508c2) (w 0x199c30047db8ae2 0x6c451461d8c3a 0xa4c14781388ccf 0x21fe09d86a890f7)) (q (w 0x42a444c05b0215 0xa0c1af488d80b2 0xfc41fa85548507 0x228e11a82989143) (w 0x136a456c9010c29 0x22c2430c28110c2 0x32c35f4215842a 0x108c19e84968197))) (q (q (w 0xdee1bd85750b26 0x1eaa35fc0d30fc5 0x1eae26f84db08be 0x15e23f1c06706bd) (w 0xf6426f4579890a 0x22e62ba84249163 0xeae1d580770a9d 0xb400881631005)) (q (w 0x4240dd81b900de 0x88c34085050216 0x1d040d3831c8373 0x153e0b58776834f) (w 0x152c16981b905a1 0x152c282892e8373 0x1dde17383d08e83 0x1ca23adc75b04f9)))) (q (q (q (w 0x14f446946b18d62 0x22ee2a5851a9007 0x13f245fc2b911ad 0x14c01d48c3832a) (w 0x55421e405386d2 0x232e3e1810e918f 0xe5246cc01b0ff9 0xcb401d439580d2)) (q (w 0xa5c148813891db 0x1dfc3398368852f 0x177a339c36b0f1a 0x13941d045df832e) (w 0x23c622a873489cb 0x98c3bec5070ef9 0x23de02c810891e7 0x1c2245dc8bb059d))) (q (q (w 0x1c263d6801b000a 0xc5e39a8317086d 0x189a47dc50109d9 0x140434848fd9282) (w 0xf4a348c4ed0efa 0x1ac427348ff8ae2 0x241628181088d63 0x1ca2483c0670b7e)) (q (w 0x8c43ee46d98db2 0x135c45184de8fbb 0x24362c784ec9147 0x15d2358c47b0d61) (w 0x22c10d49138a0e 0x247e1c184229233 0x19c2496c1b90a35 0x55c0e4492f85ce))))))) (q (q (q (q (q (q (w 0x77e0ef86649273 0x1d42332c14d038d 0x1efc1b4475182d2 0x1ff42a081c69283) (w 0x19d628386748a83 0xb6a4a4c5630b7d 0x190a4a5c87b111e 0x12d433a45358a6a)) (q (w 0x25362c085ba8ceb 0x4e24a7c28d0d69 0x18624a8c2c30582 0xfa42aa437986f2) (w 0x168c38f495387ce 0x1034467471f8a86 0x1f6e3ed85be92af 0x12d42d9495985da))) (q (q (w 0x22bc0df82da8b67 0x25760e5877c92b7 0x1bb24afc18b0391 0x16ec4ac858107ca) (w 0x11da376c2ed0852 0x24cc304490d921a 0x16e428d496187a2 0x6de0e981b68b73)) (q (w 0xdaa4b1c14b111d 0xc8c233415f82be 0x259e033836092cb 0x24ea026c04d0c29) (w 0x230423382e10646 0x23ac0e143238426 0x16b2298c2130a62 0xaac0e448eb86ea)))) (q (q (q (w 0x181c376860a9277 0x246a376c41d0c0f 0x181c302491b922a 0x25a61f685c28c0f) (w 0x18d237cc1d30df1 0x1bb621e86ed0ffa 0x20a40e082a305b5 0x18341a684948383)) (q (w 0x1461a280508547 0x27c49d86ed0c29 0x94c00c80d304ae 0x14c21a6c6d1019a) (w 0xffc06b45318316 0x1ffc32246ed8f1a 0x12cc3ffc7290b3a 0x82c4b6c4db12d7))) (q (q (w 0x25be12982130b6a 0x15e4361832d102d 0x10441c881ab093e 0x1bb41718047090a) (w 0x1404f821912de 0x118409c81890c12 0xd3429886151182 0x84c12b82530fbe)) (q (w 0x1b0c4768816808f 0x136c37682e30722 0x22aa2bcc005013e 0x15e41e2c915078a) (w 0xab43ef80470086 0x118409c81890c2a 0x84c10c86091182 0x95c1a682530a62))))) (q (q (q (q (w 0x246c1e08102808f 0x34416180430806 0xd3402380fb017a 0x2304230813908be) (w 0xcba2bcc21304a6 0x7f4035832f871a 0x2f4109812d0076 0x2f419282e301f6)) (q (w 0x1412b85310182 0x4e41a68189008e 0x84c2da88c108c2 0x1912476c57904a6) (w 0xfc096491b92b2 0x2f42bc840311da 0x95c29880c108be 0x4e41a6804701a2))) (q (q (w 0x84c2da88c108c2 0x131c023440384a6 0xd3412b85310182 0x30612982130b6a) (w 0x117e16180430789 0xfc035832f0075 0x2f419280fb03fa 0x84c09c8189000a)) (q (w 0x22ac171845f0182 0x118409c840309b6 0x3ec12982131182 0x1c62023c34d008e) (w 0xf943628113108a 0xd34002877f008e 0xc6c26f40c181a2 0xcbe1b788cc8637)))) (q (q (q (w 0x14129831b06d6 0x3061a680d10182 0xc6e2d0841f0d39 0xf9426f86f5087e) (w 0x2f412983e50eb2 0x30606080d1008e 0x18a42fb82b90a6d 0x131e3ed84038d6e)) (q (w 0x12cc18d45318c2a 0x14c41f286f509b6 0x10fc1028113108a 0x121c0d5804d040b) (w 0xc6e0c48033065a 0x10c01f88530259 0x8140354531834a 0x8160028325025a))) (q (q (w 0x14c401d82c30635 0xc6a192c18901f6 0xd8c1928205057a 0x4e40c485310076) (w 0x10f421c873305ce 0x84c4af80c10856 0x11c12b8253013e 0xd3407d80bd01a2)) (q (w 0x246c3b686408183 0x1d5c37a42058c6a 0x164c31a886d087e 0x27c41982050a0e) (w 0x30405e80d1000a 0x94c12b834d008e 0xd340c5885c8183 0xc6e1dc83a4840b)))))) (q (q (q (q (q (w 0x1c62192c2050c29 0x14de26d853187ca 0x14da0d5c1890355 0x15e61298407122a) (w 0x136c07483c10139 0x84c10c83c50206 0xf743618606813b 0xb9440b84db0772)) (q (w 0x274022803d0dda 0x30404f821901ee 0x11741838579064a 0x23041a6800508c6) (w 0x14da01ec2530426 0x117401e884512d6 0x84c12988c10416 0x18d420b8646807b))) (q (q (w 0x3a604f88450c12 0x3a407b80430139 0x84c2bc803d0272 0x94c0608047069a) (w 0x24ac168403d864a 0x209431c40438c5e 0x1f2418d84da813b 0xf6152803c81d3)) (q (w 0x160434984290859 0x185207bc2e70b76 0x95c06081c1003e 0xa8a00fc21304a6) (w 0x70628386c30b26 0x1437683870e8d 0xc1c07b83dc860f 0x230421f83c9018a)))) (q (q (q (w 0x39c4b640f781d2 0x35e00280f701ae 0xa8c02c87530bad 0x35c2e481c101ef) (w 0x5d40bd85070b26 0x27c10c820b0646 0x94c460843f069a 0x30400f86150426)) (q (w 0x35e0238205007a 0x141c0e0859301ed 0x13ec4a940f78b92 0x18c1e9837b00ee) (w 0x145c32b892b0ae2 0x18ac2df85070382 0x211430484c70806 0x6ac26d81cb08be))) (q (q (w 0xec19684870dda 0x1f7c17380f7007e 0x10f409c82ab055a 0x35c215845d101e) (w 0x1412b809f0432 0xf4023834d004a 0x84c12988c1087e 0x30400f82050c2a)) (q (w 0xa2423088c0803f 0x97c45b8902807b 0x84c09c8289007a 0x48c2f4403d803e) (w 0x1bd41ba885e807f 0x306189854e808f 0x223c0c2887b05b5 0x643fe40d7838a))))) (q (q (q (q (w 0x5ee15381c481ef 0x6ae01a86b90afd 0x70607388a90d89 0x1d6c3ce80dd0f69) (w 0x5c0aa81ed0382 0xf643bf41c184fa 0xdb419f836a84a7 0xc1e21a86c48547)) (q (w 0xcc2191c56f0b75 0xc9639d836505be 0xac408681c10c69 0x21e425e81bf115e) (w 0x52c44081390576 0x2264360803d04b6 0x70613e8287009a 0x215419fc01f04bd))) (q (q (w 0x39c1df434d850e 0xcd444287d5063e 0xaec43c86b505aa 0xf412e81d50272) (w 0x9f40e082871122 0x7061f58420807b 0x96a0eac3eb0849 0x53c144825d867e)) (q (w 0xb561e48960829f 0x94a18fc1eb0cc9 0x131423842538032 0xcfe09b85b4866b) (w 0x11220d5c0050355 0x43a1b2c4f5004e 0x1b9c30043878176 0xf060e68750877f)))) (q (q (q (w 0x16521e2c05d0bad 0xd321e4c27d10a6 0x13621e9c27d02aa 0xd3413e43d992ca) (w 0x8e44ad800a869b 0xf4c143884f10a2 0x1341a6815304fa 0x23344ab8778869b)) (q (w 0x137c21f87d087a7 0x72c092884501ce 0x52c09c83c9113e 0x62c32386c11132) (w 0x97401e834d009a 0xf22201c27d050e 0x8140a582b105ae 0xa1c12e866d0316))) (q (q (w 0x8161a680fb04fa 0x100c102849b10a1 0x9f4143825d109e 0x52c0f683c8840b) (w 0x9f4143825d009a 0x7ec21e4205840a 0x134480882910c2 0xa1c01e835304be)) (q (w 0x13201ec20504fa 0xf6102803d02aa 0x97401e89630d69 0xf6026827d050e) (w 0x13646686cf0e31 0x1094102c3ed0bcd 0x56c0b680a084fb 0x1fac0ba87ee8143)))))))) (q (q (q (q (q (q (q (w 0x316062812a82db 0x193a095c3bf0c1d 0xa1e311862f04da 0x18e21a6c76d0c9d) (w 0xf321e4c60d00ce 0xdd449f43cd85da 0x1612201c499092a 0x47400a44178a3a)) (q (w 0x39c087445f80d6 0xef61de83c288c7 0x237a1e1c6ef0cad 0x11c6210842506e6) (w 0xd8207fc31101fd 0x18aa188c4ed0ac2 0x125a1b0c5e704d6 0xf42f9448783a6))) (q (q (w 0x126e13882770be2 0x2321a6c34d0c75 0x126c2ed44c781b2 0x14760c287a08937) (w 0x58e0b58163085d 0x14de35083490639 0x43a2bcc3eb1199 0x162c229457f8e46)) (q (w 0x110622089448b2b 0x194a2dac03d0c55 0x33408745f7887e 0x194e47d84988c0f) (w 0x19960e880590371 0x17ea32fc65f1199 0xc841b546938572 0x1a8623382f985f2)))) (q (q (q (w 0xda425284850661 0x9f42e846b7800a 0xdbc2df82a10d4a 0x174447386148ba3) (w 0xa0409c895d0d6e 0x16d434584690516 0x1a843e3817904c6 0x972345c7c702f2)) (q (w 0xc96002814f064a 0xbe619282f908c9 0x54c00d82a30e11 0x22342e9432584ba) (w 0x97c370809f0c12 0x18542df8503000a 0x21a4234817110ca 0x143e382f9064a))) (q (q (w 0x1aec2fc41718d16 0xf42e4877c85f3 0x1792192c2630b6a 0x54c0e481c7030a) (w 0xc9601e83250c2a 0x82c3ff84b50c91 0x9743fe801904b2 0xc943e3800502a6)) (q (w 0x182433285d2864b 0x181c07982f888cb 0x16d4377861508ca 0x1832192c3250a36) (w 0x3da232c5d700b2 0x7543264469800a 0xfac32441d58c7e 0x190a2f2c32f0baf))))) (q (q (q (q (w 0x16fc35285e50d1e 0xa2c2e845e586de 0x17943e688c104c6 0x11a623481710b6a) (w 0xda425083430661 0x5c4002861508d2 0x24ec1304171864a 0x5c40a987fd0032)) (q (w 0x5e444b4171800a 0x1df20bcc25f04c2 0x216c46643258dde 0xecc2d3434386de) (w 0x23743be84cf032a 0x146c2a5827709a2 0x1c6419c85070b46 0x179c2da8649119a))) (q (q (w 0x9dc3e7446990b6 0x11a4326864b0bd2 0x1c7a13bc5b510b6 0x12dc33744698a0e) (w 0xc4c19c8195039e 0x1df4330808f0766 0x23e38c88cd1176 0x16d42f3885b08d1)) (q (w 0x9de1a182770c92 0xfac04782630ccd 0x5c41c6836b0c92 0x23e30a863d0b6a) (w 0x1419886670545 0x72c169826306d2 0xece28d854b0b6a 0xda2028c05106d1)))) (q (q (q (w 0x1ac02880490662 0x84002811d0766 0x9ea010c27702e2 0x1a1428986530446) (w 0x75432f81d31082 0x152c2df86a5047e 0x66c24340518a36 0xdbc32f80511082)) (q (w 0x23c28385930042 0x18542da827701be 0x8400e83428043 0x7601086c702e2) (w 0x1df4131889704b5 0x71c0e581e30b6a 0x5c400e815303d2 0x225c13f8258803b))) (q (q (w 0x7f435b40219286 0x84c4818051871a 0x5c412e872f114a 0x191a047c01d029e) (w 0x185428d854b0d0a 0x98c0b885b500a2 0x53c04782810272 0x23ca028c7c7003a)) (q (w 0x54c0e3825d0396 0x762da801d00a2 0x892028c6650a35 0x34e00e808f81a6) (w 0x70a06fc0051019 0x5c60a9818503ca 0xcb402088b50075 0x4d4381403b8e46)))))) (q (q (q (q (q (w 0x74c34888cc8083 0x9d426484808387 0x48c2f941d584e6 0x1c9c24784e70cba) (w 0x230a0f4c16b091a 0x7f627384970446 0x112c46f81e908f6 0x126c25a84cb02d6)) (q (w 0x141c2d785a30b26 0xf447185f083d3 0x1d840fe85f30906 0xfcc20f88df03aa) (w 0x164c2d185af03d2 0x75620484b50a0e 0xe720f4c7170bfd 0x17c436e824b00e6))) (q (q (w 0x17cc27e803d0442 0x1ac42d6865d032a 0x146c2dd853d0b3e 0x141c2d184cd089a) (w 0x107c46f86b30aca 0x7540f483eb07e6 0x17fc25a84090816 0x17fc25a869c832b)) (q (w 0x127c1b54195832a 0x8920eac2fd0f4e 0x7a64078813002e 0x21120fec2a305c9) (w 0xbf40fe4213822a 0x20cc00c88ca83fb 0x20ca112c155118e 0x72400c818b0e92)))) (q (q (q (w 0x7ec4514259887a 0x223c4a7813884e7 0x9ee42288ce84ef 0xd0e0d484a506de) (w 0xece276858f0f75 0x107e498815d04b9 0x255c45d850f01fd 0x3fe20685bf0e56)) (q (w 0x1b22225c2e70ff9 0xdd44ab444d837e 0x120625e83c688d3 0x1db41ba83cb06bd) (w 0x69c22a831686bf 0xdb401c87fc834f 0x120e22a88e88797 0x1c62247c1550f31))) (q (q (w 0x4c4398855307de 0x76c0eb838106fa 0x126e28385430676 0x12860a981550669) (w 0x57e253815f038d 0x1ac2083c365020d 0x21d43644365896a 0x12de01e81ef0946)) (q (w 0xa0e02d82831111 0x174a1e8c85907a1 0x2cc31e44fd8d12 0x1f6430982e48a1f) (w 0x2c01b836c8b4f 0x7222e8c7cb05fa 0xf8a249c4930de6 0xdb2044c089125e))))) (q (q (q (q (w 0x2240058037125e 0x174432684930276 0x1f943fe88690612 0x10ac0408009000e) (w 0x124e05985168113 0x14a42f2c6430c4a 0x183c044864d0f96 0x3ac040808701f2)) (q (w 0x183c0d585e48103 0x24e42a4800b0ba2 0x4ec497408781d6 0x2c46c81c88113) (w 0x7140e586568357 0x1746159888f0c62 0x58c0c8870508ed 0x94338842905ce))) (q (q (w 0x160c2c788af0016 0x195c27682630446 0x4ec0a9864d0efa 0x7140e486b90396) (w 0x174401e8631035a 0x72409d85b88323 0xac410581910c4a 0x143fe45d18ba2)) (q (w 0x64404387e50036 0x21e0e485d10102 0x10ac00388af0fc9 0x4e410a83088323) (w 0x67c3f287fd10d2 0x1c2cc842b0322 0x2cc04341918012 0x1ff417e85d18c86)))) (q (q (q (w 0xa9445986250b32 0xa960c8864d0012 0x1fec04587210ba1 0xa9445782b10c4a) (w 0x1c2cc81910c9a 0x7120c8c0810012 0x85c09c829b03c2 0x67c09c42198432)) (q (w 0x64410c82b10462 0x21a0c8c0810b32 0x644307810f013e 0x37a040c0810b32) (w 0x215a0c8c00507f2 0x86621b836b093e 0x27c059866d0c1d 0x190c0aa8625010e))) (q (q (w 0x16640e2821905fa 0x2040d581c90322 0x21e1b2862e8103 0x6463cb805d1189) (w 0x17d20d5c3c50c71 0x11a42f7429b8242 0xa9609086050c1a 0xfc41fa837b1245)) (q (w 0x29439585070a2e 0x18c31c85f50bc6 0x48409182a500ce 0xf40ff811b10de) (w 0x10c426f42a58396 0xb740c88637078b 0xfb42c0837d1262 0x255c1f283f107ea))))))) (q (q (q (q (q (q (w 0x15c2f1872b0b76 0xa3c01e85f50b9e 0x15e40b8119022a 0x24c40c883c50ba9) (w 0x255c1f2858106ae 0x1742e2872b0b76 0x454147803d00ae 0xa940d68947102e)) (q (w 0x17649285cc80af 0x4c422881930d05 0xcf418a85530b12 0x140435384870932) (w 0x1fe4465419383a6 0x128a152c0cf000e 0xb760f7888f105e 0x12da099c1330d95))) (q (q (w 0x1ad4099811901ae 0x21ea06bc1ef05ba 0x207a099c1ef0e8a 0x21142a085070aea) (w 0xb7435a80d70266 0x14fc08a811b0232 0x37c3a440d783de 0xf4099c2a5021e)) (q (w 0xbec41c827a85bb 0x35c08a811b05ba 0x20e408a827a85bb 0xfc606b837d8236) (w 0x7f436287d9030d 0x1da43e982fd0016 0x43c09980c90236 0xa9406b82dd07e2)))) (q (q (q (w 0xa9440a40d7807a 0x35e06b813381f2 0x206a0c3c26b1175 0xa9400541fd87ca) (w 0xb76064810e854b 0x1332152c133054a 0x9b433a43f190fa 0x114632b862a87eb)) (q (w 0xa9429f81cb01ae 0x4cc34a861e81af 0xacc158820b0b72 0x27c0e4813b01ae) (w 0x4cc152818b0cda 0x4ce1b7842281af 0xa9637e86e90015 0x23920cbc1970ef9))) (q (q (w 0x11ca243c4ed0852 0x11ce276858f1192 0x16da25bc17d08f2 0x25408144e589ca) (w 0x1bac0df84828a03 0x113622684388a83 0x218a04dc09b0205 0x117e081809908be)) (q (w 0x1abc2d9878709d5 0x16e642285070b5e 0x16e43af82c70259 0x211429883df013e) (w 0x16fc352845f074a 0xe960358862858f 0xb1c16d828d002a 0x127415485bf0d4a))))) (q (q (q (q (w 0x202421c883308b2 0x12dc23c86df0142 0xc401a8009000a 0xb8c13c818b054e) (w 0x684244848b0692 0x2f447885b8802b 0x9fc45b8893013e 0xb7c0c582ab08f2)) (q (w 0x15ec154803d0916 0x68424484b7002a 0x1274035804c8143 0x15ec011873510b6) (w 0x1ac433812680d7 0x7ec3e6406b807a 0x11543ea8281083e 0x28403541278af6))) (q (q (w 0xaa409383490062 0x122c16f80150af6 0x140c581a10912 0x1a94431406b896e) (w 0x20040e583a48143 0x185409d85bf0d4a 0x264119802304b6 0xaa4093806b0206)) (q (w 0xb7c1a480150af6 0x62c13c848b0912 0xd401882a70556 0x12dc0d0817d000a) (w 0x21142d98648802b 0x2c280854108f2 0x1164154849d109a 0x122425b818d089a)))) (q (q (q (w 0xa9c13c848b069e 0x560d08015055e 0x8e04f85291265 0x68424583851015) (w 0x560d08489002a 0xc624b80c10929 0x186201ac37f114d 0x17c2035c62d128a)) (q (w 0xde204cc623117e 0x1252060c43f08aa 0x49e23d85070b26 0x1c620c6c26d059d) (w 0x1dac3b341a1880e 0x9fe2bc864884f3 0x1d72146c1cf1215 0x189439885230b12))) (q (q (w 0xd264328138858f 0x1c621a7c3b50741 0x1c5a023c8cf008e 0xe82138c64904e2) (w 0x27c3a04379876e 0x1ce411a8138874b 0x8d60f581e51262 0x24aa023c845008d)) (q (w 0x44c3158657024e 0x1922093c1cb0412 0x10fc0ba812708aa 0xf42093c1c70872) (w 0x177c126853b0ae2 0x1bcc0878831013e 0xed631280810a92 0x53445183e50fb5)))))) (q (q (q (q (q (w 0x107e47f85be880f 0x20c4087809f080d 0x101e21a82e701f2 0x1a3423180e509bd) (w 0x101c005866d01f6 0x1cdc1738435076a 0x102093c1270276 0xdac29f849f00d2)) (q (w 0x49c21b83490ffa 0x14e424786f2824f 0x55400e86b912be 0xb9c19183d08693) (w 0x131441883238ffa 0x3e40878009013e 0xed61a4863d024e 0xcb41b184350b79))) (q (q (w 0x44410480530432 0x3ec2cc868d022e 0x1bcc4af853f0cda 0x13141da87370016) (w 0x14e1a4863d024e 0x49e33681190d19 0x18f416d887b0645 0x1a7437a4219824e)) (q (w 0x4e411e84b30fb6 0x8640f381ef05b2 0x18f415383cb05ce 0x1ec3fd809f1062) (w 0x45442280f9021e 0xd2409387370016 0xb5c158421980a6 0x43c3fd8219038a)))) (q (q (q (w 0x49c39b800b01f2 0x232a029c34900a6 0x43a093c15704b2 0x212c06d42198a92) (w 0x4e40df8219021a 0x4640f3803d1066 0x43602982d7024e 0x46c41c811507a5)) (q (w 0x79e02981278232 0x98c2d484d10c91 0x223c21f86b50142 0x9dc08d885b0d92) (w 0x7140a681e70906 0x436029810d038e 0x2a0f3c22905b5 0x114212cc5df1062))) (q (q (w 0x5ee159817b0396 0x1892043c0870c61 0x196c27f84cd049a 0xb8439a843f0b76) (w 0xa7411e84b3097e 0x2c418821700f6 0x4ec10c8259013e 0x15d420a425982ae)) (q (w 0x1a3408881170a0e 0x96631e82590cda 0x9de41880bb0015 0x9dc42d88370fb5) (w 0x9de0e4818b0c7a 0x43c07982f90c55 0xa7404f8276853b 0x96612c81c70396))))) (q (q (q (q (w 0x96409c88650fd5 0x5ee086805302f6 0x82408b8113008d 0x1a6402981c70dd6) (w 0x8660ab8218808f 0x187c12cc3610499 0x39c498820884ef 0x14fc3468291022e)) (q (w 0x23c433486128523 0x2c4188276853b 0xa4409d85bb09fe 0x11c0ab8219013e) (w 0x4340bd86990272 0x11e30a8053044a 0x233a029c47b090d 0x72c3554035806a))) (q (q (w 0x31601e80c4821b 0x203a0bdc085074d 0x86638884db04aa 0x203c1dc871107f1) (w 0xdac33f838d0716 0x31412a83d70d7e 0x96c00f8166844b 0x13741fc425b901e)) (q (w 0x86417d42918e76 0xf5c35f825b0522 0x19fc1c6838b0772 0xe9c062822506d6) (w 0xf6c0bd40c5810a 0x1752062c0c50433 0x1ff2112c5cb128a 0xf2c0e2425b87b6)))) (q (q (q (w 0x1f920eac81303aa 0x7560ea81610796 0x14520b0c81302c1 0x78c17d813911b6) (w 0x5c0b080df029a 0x3541b581d50b2e 0xc6c06287e1002e 0xf5c1ed8765010a)) (q (w 0x96c0bd401782f6 0x233c1b7836a82c3 0x172148c84503ab 0x47c126843f09ba) (w 0x18443cb822501ca 0x1b0c02c8291023a 0x146c2dd853d0b02 0x1406f80d50c2a))) (q (q (w 0xc6c00b880f02c2 0xf5c0628085013e 0x5e304817b07b6 0x1834301812b02b1) (w 0x5c068817a818b 0xdbc2b688b881cb 0x36c42d86db079e 0x2141cb809f0c7a)) (q (w 0x20f4212412b81ca 0xdac1b785070aea 0x9ea095c12b07b6 0xdc01982310206) (w 0x1eac2cd83310532 0xe141dd83b9076e 0xf6c1b5836f0f82 0xde09580e507ae)))))))))) (q (q (q (q (w 0x36c34680190fd9 0xde0728085006e 0x18b2095c09f04ed 0x50c3e285e90e86) (w 0x16ec27f861f0256 0x1852095c5070a86 0x39409581618fca 0xa92095c017019e)) (q (w 0x1e9c4098321072a 0x394042812b0f5e 0xcb401c8017019e 0xcc201bc03704b6) (w 0x4ae07280370d1a 0x4ac0bdc2e30745 0xcc201bc085006e 0x394042868d02f6))) (q (q (w 0x21141ed81d4810b 0x5c01b8085022a 0x107c1738290806f 0x18f404f8111072e) (w 0x5e00b8037017e 0x5e00b821906d9 0x1fda01bc4610d45 0x216400851b0322)) (q (w 0x3962f382710c3d 0x972095c4b30f79 0x5ee09b8281114a 0xb120c8c2450ef9) (w 0x1e340eac73f002e 0x75420085448433 0x5ec0a78138844b 0x5ee1ea8304829f)))) (q (w 0x24a12dc1230bc5 0xfdc38c4093873e 0x9de1d583ce84e3 0x150c46b82871175) (w 0x23f40ac42918a0e 0x19c0dc42998c72 0xdd428942a58a36 0xb160e986250c42))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,1941675),(11,14161666199),(14,117661637206151),(15,136901480046743),(16,453139555692417297216544383126),(17,8523359630242349309975),(24,7464223873909382567510261274902572),(26,4169378538007927619633),(27,9187564034427402395801),(29,936862535705043083),(30,1581239),(31,1035934026898915352),(32,1080969475833340048),(33,11806997176648268120112),(35,1040449173210783790),(38,113260167823448),(40,35737282273297),(41,7584145450),(43,75263233198863280224198671),(46,9150449851753615007760),(53,108207347222574408523055151),(64,1117006518786801784),(66,69520835506133846121111594),(67,1117024661868642364),(68,13356032103),(71,118211393020039),(73,64987621918987124745617555),(76,96722920826066613012185135),(77,66498779238556251163148428),(78,8855365002462174257199),(80,1932180593409458320),(92,118207768879242),(96,7464543298711831151550780046180406),(97,828762947421692051),(98,74962256118053584033407006),(99,100615985512595),(101,972895731307700371),(105,13893034119),(107,14429839519),(108,963870386419859607),(110,136903627759817),(111,126456052441227),(112,113252852031503),(113,175926222979101),(114,136351656902744),(116,136903359135890),(122,10537361542),(123,113809588043911),(127,292766964416487450),(128,48382874091549),(131,708127998637095610517987409926),(132,157232243359758),(133,157232243326990),(134,797193762584780814),(147,1080981572139098271),(149,911199131667600883336635883628),(151,111234457600773039487164461),(152,222104838832168),(153,23624032348),(159,31131758528153741401669642),(160,13208413748962376736809),(167,136901479989383),(168,127005875380393),(172,62126769504303),(175,8892267506062165672111),(176,1035927981262946350),(177,1612345298024603689),(178,891425031574052344718489616454),(179,136355549855927),(182,127005338452137),(183,136904701575337),(184,1085468127255699591),(185,101716906598566),(187,1121515067826962569),(188,1049439330035351702),(189,8006841807123250741447),(193,1751925546767704074),(195,35738154885145),(198,1441218405574606903),(200,292764215570391063),(201,4739071709001111392972596249646458043671896104),(202,136349911752732),(203,1116992773347090480),(207,12685009069),(208,1810520),(211,9187564043225508987053),(213,8855364976076176875535),(219,11142342363015744405542),(220,15975173128199684218894),(224,193522167414871),(225,544997682688041007),(234,127008090284239),(237,1441218405574451217),(239,202317723344913),(241,11745468561),(243,869298094323687600),(244,1040449725315596462),(250,132506654875817),(253,119310837670039),(254,193528610799633),(256,7084382987553988771984),(258,10201276503),(259,126456722907200),(265,12953313373),(266,968375087236817043),(268,1121523315238363340),(274,1040453024387555530),(275,1819518574713471015),(277,1085473625216540847),(282,9187564043225642967215),(289,168229104672791),(297,126458401448087),(300,11437846100394952146966),(301,927847635841826840),(302,136901547188390),(312,8120926233),(313,5050894457754516731096352951566487),(315,56826383301802037027020098710056026118),(316,132506990731465),(317,1278032),(318,193524247748688),(319,16643711056),(321,827030392408698227366784393233),(322,208917679185980),(323,9150666030035837517881),(326,487304290122605574295806762269036482232358),(328,74962256118053577792389167),(331,136901614207129),(332,614090802635648843658031538223),(333,927847635841826844),(334,1121528813870301390),(335,1116994424628682904),(336,35737886384145),(337,13893214406),(338,355820107911782431),(340,130304208887976),(354,614087779435300250550752690223),(355,7626800084242770950576950026502198),(362,12618392688416839622726),(366,118208171557011),(372,47834058006550),(377,12027736552154121953286),(381,1117024664487125199),(383,827016490278240978391219429393),(387,72544146400066923960524944),(392,43435675926542),(395,1044962121505972430),(396,13651707639209487368242),(398,1121528813870252208),(399,132506654728361),(402,1080959577744744504),(407,1712216),(410,126456119214201),(413,175929981149237),(415,1121528813870055597),(417,1085471425857691804),(419,132505983885488),(422,1117024662808625240),(423,14564376787),(429,1504253408134668358),(430,1504246261309063182),(431,12322933995829930942478),(432,105563317280823),(434,8121098300),(444,14832812243),(445,226506979254320),(446,131955221340319),(451,87421510426759),(452,16174932169),(456,1121528812594897041),(460,3210107309380807507974),(466,130872971774374953070288910),(469,28110587807869520008265734),(472,1747432393037717551),(473,114363101708330),(478,9187559539076595622088),(479,7084369466306188484638),(480,277330306866150151540777033775),(481,1080959577744744508),(482,108208048306936699987476518),(484,8855364983772758269967),(485,13893157035),(486,12618036865563303231567),(487,1540279456911474710),(488,12618689922693643943958),(489,117658214400080),(492,75264635363109005356892328),(504,113647919167146770964578360),(506,66527433334839),(508,136354878382214),(511,136903761952921),(513,13577884615418080722992),(514,13577920662914649423919),(519,1810633),(520,1810588),(521,1992482575180009390086),(522,12987624833859280044119),(523,2957639),(524,106115557130408),(525,15090724729618677481482),(526,43433863667734),(528,23623073880),(529,23623073872),(530,23623041104),(531,1035914235689615384),(536,1612416766616059942),(541,1121523314097250473),(544,13208413754460270420015),(545,1657386792527913033),(548,1288077325875011598),(549,13892665415),(562,8855148803294063091727),(564,7583948829),(565,1117024664486740134),(568,224323995107407),(569,15435923498),(576,75263749811297729922900116),(579,7248601130),(585,47832447049754),(589,544980089495232529),(592,100617059360889),(593,132506721951920),(599,8486470661086043586694),(608,8486430102296889712670),(611,4340955645010649875449451178524819),(618,131957033476281),(626,8486475169637634523336),(628,8120926268),(630,424),(631,213856219643910),(632,1035945575932575878),(633,216055242899462),(634,126115634181390342),(635,213308745809960),(636,222652312666118),(637,224851335921670),(638,193523711090776),(639,3449143),(640,66497856869814173953056908),(641,3514655),(642,3547439),(643,413),(644,12618608822715979259926),(645,927827290380312637),(646,3318043),(647,117651435413527),(648,1117024656500129848),(650,1121530462063755417),(651,2080587798),(652,216057524879400),(653,432),(654,16174669997),(655,414379548592275504),(656,3186983),(657,136351656615990),(658,463901001343385614),(661,3186995),(662,9150670554525783654568),(664,1777756),(665,118207567044679),(666,13873068553791894896696),(667,1121528813870227632),(668,100615985488010),(670,3547447),(671,11812593803),(672,1121528813869981867),(676,10671579270),(677,3547457),(678,30790016974870),(679,36271648864101102483046444),(680,3219787),(681,222656742391880),(682,224306009833544),(683,3318087),(685,1035933472109625382),(687,1288077325875011610),(688,3481935),(689,3514703),(690,3187027),(692,113813010128967),(694,3383639),(695,3449175),(696,3514711),(697,9150670554527931392200),(699,8486466157489234174016),(700,8120885328),(701,132506654793897),(702,9150670554527931400392),(703,936862532618076299),(704,3449191),(705,3481959),(710,3416427),(711,3481963),(712,132505044304017),(714,15053083657681976754216),(718,3416435),(719,3449203),(720,7584153680),(722,203417772154930),(723,9187564034978500583605),(725,132505043869767),(726,7583957040),(728,1612355194636263462),(729,8121057372),(730,1499200),(731,8486475169637500305608),(733,420),(735,428),(736,193521630511183),(739,711647911263723535),(740,1080969473349263407),(747,16643727447),(751,1116998272919207993),(763,1612416773058781282),(771,100615985512583),(777,136905372664009),(779,6288141257870824840332470433357874),(782,963870386419859479),(808,1080985420496978064),(809,62129386946608),(810,1117019161626460249),(811,4362567728),(812,1117024659184681049),(813,3449209),(814,224854490456104),(817,8892267487367984668808),(820,9187564043225710379214),(821,1080990364070625361),(822,10671538315),(824,6912786470),(825,9187514495932623872204),(827,1117024664487002310),(828,127008023109782),(829,119311240388806),(830,9664602193),(831,116562259992721),(832,3547423),(833,11142297321521979711530),(834,1441214007528063023),(835,13960339527),(838,963870386017198219),(841,1035913683047817277),(842,118209782210714),(843,7896026206101379940491),(844,136904701239465),(845,100615985512586),(846,7785554012),(847,1288059732078305294),(849,1121523864993988761),(850,3514721),(851,3481903),(852,891425031574052344718489354278),(853,463901001410535438),(854,1117010367546597430),(856,7785553980),(857,213310893555784),(858,1085473625686343855),(860,127005875364010),(861,4362469405),(862,136905372786857),(865,2080555022),(868,132506721845420),(870,126456051392551),(872,100617327558790),(873,1918659564040838266886),(874,1918673076490464280582),(875,136350046003230),(876,7785300018),(878,203417771982898),(879,1121528813870039214),(881,114363102503051),(882,13208332681418425950255),(885,136905372786854),(888,66524816007216),(889,96218744242310),(891,91819892490375),(892,1657386790648553519),(893,8486326530506415587462),(895,118211594215559),(896,121510599155912),(899,1819489987075645487),(901,136904768684244),(902,136903694680169),(903,136903694032953),(904,9187577558973267247304),(905,1914056233065988110),(906,6715263390866586460175),(907,8120893496),(908,753752),(909,1837530776347484185),(910,199019188731978),(912,1040449725517127830),(914,193522167308361),(916,416),(917,720925),(918,193521630543951),(919,8486331036855090659496),(920,27179851848),(921,136904701305001),(922,1044962121505947848),(923,127007485976711),(924,1121530463808970968),(926,11437373169657520209951),(928,130872972157190267312922638),(933,8486466158589753491590),(934,8486466158589753491595),(935,16107814993),(938,203421664575586),(945,208914994831452),(946,118761685942470),(948,136904701567177),(950,7584022607),(951,1504264403250921486),(952,14832722058),(953,198465338834984),(954,208915330375772),(955,1540340479873966102),(957,103916064104594),(958,4362534960),(960,1288059732078313497),(961,11807033199947460124720),(962,1044962119358202024),(964,1540278906014392339),(965,9187564032779745624237),(966,136903762043084),(967,136904701501641),(968,1044962121707339982),(969,202326246490160),(970,7785431122),(971,8486322008206566809616),(973,569514684835354546158457708586),(974,9187559539076260069576),(975,127008022847623),(976,132502896615594),(977,106115221553325),(978,114363101438023),(979,127558852731087),(980,1121515068766748853),(982,9187564044322335940742),(984,66498041350774506225090708),(985,203416228257845),(986,70428415458710187276583046),(987,206716307046488),(988,69519064483545852848431127),(991,132506722107595),(992,132505379938511),(993,11745411227),(994,8855473083357954695207),(996,14564352146),(997,1040449725315375251),(998,1121523862846480534),(999,544997683224911928),(1001,136904701386921),(1002,136905372786886),(1003,136905372475561),(1004,1121515068766822581),(1005,48384350666774),(1006,136904768463029),(1008,972895730300936330),(1009,12322785372643577421855),(1010,1035927981598785670),(1011,109413152407687),(1012,132502896558225),(1016,136353267228750),(1017,134702389682322),(1018,7932924208295196278922),(1021,98416425255046),(1022,13893157002),(1024,26391433527334),(1025,15975272211790069809183),(1026,118208171532426),(1027,118211392823451),(1028,1040440377788973190),(1032,75264635363109004216041653),(1033,8523364149785366216838),(1035,927828394320977935),(1036,118210788769938),(1038,1121515618656968902),(1040,12617969311018801094687),(1041,13691871387),(1043,7600923336362504347663),(1045,6936795525814429106322),(1046,12987624852554333225052),(1048,10671562899),(1049,1040449175492542598),(1050,544997681681326127),(1052,131955220938833),(1053,1116978479696125980),(1055,968374537145409671),(1056,62126769537071),(1057,118208171556999),(1058,1278045),(1059,6936795525814429106327),(1060,126456051818550),(1062,127005405601927),(1064,9187559539074112323751),(1069,136353804386393),(1071,963883580156223566),(1073,1585403422101930128),(1074,15637799081),(1077,136905372336297),(1079,7600878300365559554063),(1080,119311374590104),(1081,196819561537574),(1083,927827294809628700),(1085,136902151184556),(1087,891425033308082321392344514600),(1089,1035945575932051590),(1090,1121530463808970936),(1091,6789226074074862731402),(1093,72846488427326089177825432),(1095,12953559208),(1098,9150666051476381884584),(1099,100617327837352),(1100,106115221545133),(1101,16443400372),(1102,1841989291971141638),(1104,224306345377817),(1105,75264192533143952200892568),(1110,127005875372078),(1112,9187523502031762817175),(1113,1040432681274720431),(1114,114363102224523),(1117,4362567736),(1118,1040437628540108969),(1119,1441214007527989277),(1120,136904768422068),(1123,127006882062511),(1126,720976),(1127,753744),(1128,1085495067438227601),(1129,11437373169657520111647),(1130,6125438744705404038538038238920710),(1135,27381178440),(1136,1117024664486797478),(1141,7583948848),(1143,96768768688167),(1146,1751930493697449994),(1147,1288055334031802385),(1148,1823983689688825871),(1150,9150512907648506642489),(1154,235847324745742),(1155,43433863667738),(1156,1010267275345448851108805279782),(1157,7261399777570449922909246547361830),(1158,6577274922),(1159,2914725190629532516367),(1160,1121528813870096557),(1161,353),(1163,13825089553),(1164,116010692018355),(1166,1121528812259319953),(1167,193521630543889),(1168,1121530462130839705),(1171,7600923328665922953231),(1172,995410430440046736),(1173,1080949679992610877),(1174,292760367212519438),(1176,1121528813870317752),(1177,117659958239255),(1178,11806997156850951454767),(1179,418874352126631976),(1180,127005338452103),(1182,1121515068766724249),(1183,131955220652110),(1184,132506722107599),(1186,1612345848115945519),(1187,1080963428250927248),(1188,335),(1189,1121502421899903144),(1190,359),(1191,8892199941622327533721),(1192,12684951709),(1193,224306345467980),(1194,75264672153005564112576664),(1195,655389),(1196,463919145969901590),(1199,11745411211),(1203,12322780866295170981919),(1204,684626314170916880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514586,get4 s2514586 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514586 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd439683af0325 0xb1441a8269069a 0x1a9427681590446 0xb2c14c82910b7e) (w 0x44c49541938c8e 0xb2c1488287064a 0xb408442c5835a 0x31447a88f9037a)) (q (w 0x8841d88707058a 0x140c30b824d00e2 0xa4437884ff0d4e 0x1f142dd84ed0b7e) (w 0xa1c3278623035a 0x19e431e42c58596 0x1b0c22482d7813e 0xb662df85030c46))) (q (q (w 0x92447a822109ed 0xb640d9805f049a 0x1bc427f81cd039e 0x193c31185bb0522) (w 0xb1616282cb050e 0x111c216830d0995 0x35e06b861485b3 0x10ba17cc1110829)) (q (w 0xddc4b44305929a 0x1092186c3d3009a 0x48c41c431b87da 0x7541fe82fa8643) (w 0xd264a487e28647 0x14421a6c58b089d 0x51c27c4363850e 0x2cc39e824f044e)))) (q (q (q (w 0x89e03184fa828f 0xe2e0ea87c90e41 0xe563e682811161 0xe5e311891f0b95) (w 0x17521d1c9570bdd 0x93a1d7c7970ce2 0x27c08543b5841e 0xee64a68872876f)) (q (w 0x92a1ddc5530b11 0x92e13684cf0952 0x1df415b827509ed 0x141c2a1833b0cae) (w 0xbb43c4890e87a7 0xfde1a7808c87af 0x3fe15c80ff0cad 0x1772188c2ed0621))) (q (q (w 0xc542a744018d46 0xb4416985c10446 0x1ce2168c5430aea 0x1b22203c5370f1a) (w 0x17d219fc455067e 0xcdc4674415823e 0x16fc2b1837106ba 0x125c0cd82d0866f)) (q (w 0x23e4098419b8932 0xd76279855885a3 0x17220cac1950bf9 0x185220fc1cb094a) (w 0x74c49641f183e2 0xbf41518218885b 0x98c17383c48433 0x27c00b824d07ba))))) (q (q (q (q (w 0x340078670878b 0xb4017890c801b 0x1136059824e888f 0x4062fc81010c55) (w 0x18520f2c1e50c29 0x5c430a4185830a 0x10ee21d861482e3 0x13fc2b7824b079d)) (q (w 0x111c084424b8cb6 0x9c19c8276879f 0x1c642b8830b001e 0x16fc3ed85170d86) (w 0x25544984277919a 0x142431a430b910a 0x187c2dd80a90ade 0xce61ac871c8153))) (q (q (w 0xc42228c7a10c29 0xe640308109005e 0x15841ad8373079a 0x233405886810ade) (w 0x146c2dd84ed0e32 0x1922188c2ed12b2 0x2332125c62b0496 0x157c30f435b86fe)) (q (w 0xf3608e804086e7 0xa0a0e2c1c50c29 0x23d427b428387ca 0xdc4205842288b3) (w 0x1a042b1828286e3 0xa0e28d85bf119a 0xb60a4802d0379 0x1852205c0670859)))) (q (q (q (w 0xddc141445f918e 0x15541f784708507 0x132a231c3710e4a 0x42a163c2c70626) (w 0x23bc30a410b815e 0x7260e486148627 0x17fa238c7c106d5 0x109c2fd4483823a)) (q (w 0x13bc38383d2884f 0x150c19d805f11f2 0x8d410043d38a0e 0x69c334831d1262) (w 0xb4a0d3c455062e 0x42a0eec26903ba 0xa0410a410b80ca 0x1e3444d83de8403))) (q (q (w 0x184a10ac537080e 0x254c188431787f6 0x158c1af86c2863b 0x21fc12f435f8b7e) (w 0x1b0c20d809f0b16 0x16ec2c085bf0a06 0x164c0cd865684bf 0x1d3c212419b8a0e)) (q (w 0x101e1a2810287f7 0x106e1b687e70fc9 0x12c425683ad0739 0xf7c44d8710875b) (w 0xd6a212c2e10fb2 0xe340af435b87e6 0x2ac1ae82f082bf 0x1b521aec0b3015e)))))) (q (q (q (q (q (w 0x93c031820f041a 0xfce2dd84ff0d86 0x184084802f0edd 0x1861e28424805f) (w 0xfea1e2c6b50c29 0x18ea1f5c64907d6 0x191a1fdc6370b4a 0x75432a442589fa)) (q (w 0xc3442f448987ca 0x7b430a404d809a 0x52e0a5861483db 0x18520adc1ad02b5) (w 0x55c30a415382a6 0x71e0e3861482af 0x18520f5c1eb0c29 0x62c30a41ef83de))) (q (q (w 0x5560aa86148317 0x18520a6c14d0c29 0x78430a41bf837e 0x80e0d6820283c3) (w 0x572186c53f0c29 0x67c30a415d835a 0x122e0d68784833f 0x2022247c1ad0df5)) (q (w 0x6b44094499835a 0x12a63e18614893b 0x185225bc83f0c29 0x221c30a44cb9132) (w 0x13760d687ac89a3 0x1852277c6b90c29 0x1ed430a44f390ca 0x13f60d6872e89ef)))) (q (q (q (w 0x1852115c22b0c29 0x6b44a341e383c6 0x144644a86148a13 0x1852289c1ad0dbd) (w 0x1e7c30a45298d32 0x14ee3fa86148a6f 0x185229fc94f0c29 0x257c30a45459272)) (q (w 0x154e45986148a9f 0x18521e1c1ad0785 0x6b40f4416d82da 0xc7e18f861483d3) (w 0x18520d6c1ad0649 0x1fa430a4325909a 0x37e06f86148ab3 0x1852040c0810c29))) (q (q (w 0x1bcc30a44a18942 0x8e01186148ac3 0x18522b7c8e10c29 0x1cdc30a4235846a) (w 0x147628e86148b2f 0x18522a0c5410c29 0x22f430a417382e6 0x57e0af86148b33)) (q (w 0xc1220dc41b0c29 0x7c40af43058286 0x11743c8816e82bf 0x11760e9849482df) (w 0x179c09c83ff1279 0xffe1ff89208b37 0xc22d2c4290c95 0xc22d4c47b056e))))) (q (q (q (q (w 0x141c13282b70b26 0x20d40e981591082 0xbde17b82e48063 0x1a0a229c77308a5) (w 0xf3a2dcc17f039a 0x15628d868100aa 0x41c0a381d70d75 0x2cc224839b001a)) (q (w 0x12c425985150c7a 0x146c29e8681095a 0x15602a85bb0b3e 0x11e427181330949) (w 0x72c0e2817d090e 0x15d42a182cf0efa 0xad414641078a0e 0x141c2a182cf0efa))) (q (q (w 0x242a0a3c5bb0b02 0x7943c541d784d2 0xb9c21887be83cb 0xa363e0847106d2) (w 0x10a167c65d0699 0xd3628d854b0d62 0xc5c3c687a905c9 0x1e3406582e4879f)) (q (w 0xdbc3d240cb862e 0xdac04f87768863 0x88c2d444718afe 0xdac01d82f689c7) (w 0x30c06342f78cfe 0x15fe0ac82630187 0x74c0ac870f0ca5 0x74c0e1819a8b53)))) (q (q (q (w 0x12842ac45bd86ea 0x170639887068943 0x17d22e2c3770af1 0x14c32645cf8e56) (w 0x212425845d18c9e 0x1776055807100e6 0x179631780ff0bf9 0x14f40598313049d)) (q (w 0xa240a5825c8627 0x212429184aa8297 0x14b60f7852c8957 0x1bfa2f7c4290c99) (w 0x71c00d87e10f92 0x14c31045f1800e 0x47c09088628be7 0x11cc23d86468bfb))) (q (q (w 0x1bc4301447382fa 0xc9c20d45ff8c02 0x10a4029871d02fa 0x13b42c786470c8a) (w 0xd742c281648837 0x60c359461191ea 0x23ac2048443031e 0x1cb4017805308f6)) (q (w 0x18d4323864506e2 0x164c2ba851b0d02 0x18242df85630a0e 0x1b220c7c41b0307) (w 0x10260f7852d09e6 0x197416c88df119d 0x10a425a81db0936 0x18ac2e986f1031a))))))) (q (q (q (q (q (q (w 0x146c2a586490c8a 0x13b42c185070b46 0x63c28e815f0812 0x223c1e2441b8c3e) (w 0xf160f7886b10f6 0x154120844b0ce1 0x10a4083826306c2 0x18ac30486450ba6)) (q (w 0x37c28e815f078a 0x15630f818f0836 0x10a423181410cb9 0x18d43248645031a) (w 0x15d428d854b0c3e 0x18ac27685830a0e 0x63c28e84090483 0x22742c5440980aa))) (q (q (w 0x10a417483d702ca 0x24cc224810b05da 0x15c430f86350c8a 0x18f41b984ed0b06) (w 0x42e2df851b0d02 0x145427284bd0271 0xd8418b83fd006e 0x18ac085810704c6)) (q (w 0x1314246861f0c8a 0x1024304851d078a 0xfe201bc055031e 0x41e01b805581a6) (w 0x18d42e985c50c79 0x17c40f588968217 0x63e0b88005096e 0x192419a84a10216)))) (q (q (q (w 0x41e083803702ce 0x5f41b680890391 0x10a438e8053064e 0x191c276858f0c8a) (w 0xb8c1c281e48113 0xf3c1c286e28217 0x52c22881390502 0x17dc1b541e58ac2)) (q (w 0x79400542e99282 0x42c09c41e581a6 0x52c0f282010196 0x79621482e88217) (w 0x166a085c10b0111 0xe143e0831b0a3a 0x18f40f2814b06de 0x13b42c185070aea))) (q (q (w 0xcd61b781e48637 0x1914085831b0111 0x1582044c037020e 0x60a085c185029e) (w 0xd1c1a8414f8112 0x4e41c784850092 0xccc00582010196 0xa0c2e981f1061a)) (q (w 0x1260c7814b0c6a 0xf9c1f483bb02c9 0x10a41b882ed0622 0x15d431a86450c7a) (w 0x12427685830a0e 0x53c24684c50c12 0xde0448037020e 0x6c00c84a9021d))))) (q (q (q (q (w 0x35c06f87fd1106 0x46c431401b806e 0x15d412081190093 0x22601b801b0a0e) (w 0x211408b885b0e31 0x41e30383f88197 0x71c09681eb0041 0x191c0b885590392)) (q (w 0x18f413f863506ea 0x3e400580cd02a6 0x35c08380f301f6 0x22401b8055007a) (w 0x1ff400c88828043 0x15606b80df021e 0xda044c3ed0151 0x15840b040a9821e))) (q (q (w 0x22405485e7016a 0xdc02a80d70c7a 0x33604485e68153 0x15405480df870e) (w 0x15601b80d70c7a 0xddc2f381170ba5 0x22442288cf0153 0x154079863d0c6a)) (q (w 0x6e01b80d70036 0xac412a87dd1181 0x42c00f854f09ee 0x34c063810f0a72) (w 0xdc06b801b0042 0x31e0c5869a80ab 0x18aa061c0c309a1 0xacc06182631176)))) (q (q (q (w 0x31c01e86d10562 0x195c2bb855a820f 0x72c158813b0566 0x19b4186801f0392) (w 0x41a0a5c0d7007a 0x154063814b0c0e 0x15601b80210036 0x1df4063c1cb0389)) (q (w 0x98c01e862b020f 0x3ec07c80c30216 0xdc010801b00aa 0x86029860a8037) (w 0x85c11e8093097d 0x2e404882630566 0x1e0c16986570272 0x62c0c281cb03d6))) (q (q (w 0x86a01bc5070a86 0x183a02ac77b03ce 0x17cc31140938bfe 0x86010860c8173) (w 0x178a061c7630c8d 0xb52085c50b030e 0x16fc2b8863d0bae 0x52c17383ca8297)) (q (w 0x108a0a7c01b05f6 0x17f4422882d0642 0x53e0a785bf0d4a 0x146c2a5818d0c91) (w 0x15bc00d41538c3e 0x87449b803482c3 0xfbc0b0814d0272 0x6c0ee835b0f9e)))))) (q (q (q (q (q (w 0x1bc4136851b0a96 0x54c3248647006b 0x53c0c2862b0c3e 0x21c0638656829b) (w 0xac4159816d111e 0xaac043c01b029a 0x15e433e8646829b 0x21c02a81ed029f)) (q (w 0x6c17d863d0102 0x78c0a74153829a 0x54c0a7c2170272 0x166404082fb0c7a) (w 0x54e043814d0036 0x20e421185fd1089 0x1540b2c1ed02c3 0x5820b8c5bf0d4a))) (q (q (w 0x4e4265829f0246 0x16fc3528171042e 0x6c2cc808702a6 0xb9c0a54153829a) (w 0x10417b82e10cee 0xbec005821b061a 0x18f40b6814f0036 0x6c2a2808105f6)) (q (w 0x2060a9814d010e 0xa1c30f80350c91 0x146c2a5865705a6 0x86c09b80c70c56) (w 0x9243b688fc806b 0xf7c1f2861f06c6 0x82c01a808b0106 0x11ac09d851b0a7a)))) (q (q (q (w 0xfac31e40358036 0x5340a98087006a 0x5b404085bf0d4a 0x131a01ac14d0036) (w 0x13c04d822506f2 0x222c1c287c10662 0x62c0c2801b02be 0x48413d404f802a)) (q (w 0xd2c081408186de 0x20409283931252 0x12941928561009e 0x8ac22b8233002a) (w 0x223c36482db0a7e 0x6c0fa81ef0272 0xf2a027c185006a 0x10d41e5408185fa))) (q (q (w 0x6143648083838e 0xd042808128810f 0x127c1b48331068a 0xa9c04381bf0872) (w 0x4e40af804f0316 0x165c2b08185063e 0xfc2045c01b006a 0x61428380370b46)) (q (w 0x12d400d85370ac2 0x13c01a862b04da 0x18aa01bc61f0c92 0x10fc324861f07ea) (w 0x5413c80370e6a 0x22c02780350036 0xd40f781c4802b 0x114409c4035802a))))) (q (q (q (q (w 0x187c1368106806f 0x5401a86490c56 0x145a01ac2af002b 0x175c12540238046) (w 0x22e2a2800a809f 0x18f430484930c3d 0x54075801b05f6 0x16fc3528164818f)) (q (w 0x65435d862a820f 0x7140e5810701ea 0x6c1b9863d0a6e 0x140c01a801501d6) (w 0x5630480c70b7e 0x192201ac0350389 0x7bc30f862b0de2 0x5600a80350396))) (q (q (w 0x5428881511159 0xf4429a40358036 0x150c2a3856d0cb6 0x98c04381cb05a6) (w 0x14ec04f8833016e 0xb9c00c800b0aa6 0x117c44b843f02f2 0x6140c5857b0872)) (q (w 0x5401a81550b6a 0x6c00a84ef0036 0x6614782da802b 0xd3c04680e701b1) (w 0x85c26c84df0476 0x3641fb88a2806b 0x20c01a82970466 0x4e41538019042e)))) (q (q (q (w 0x5404081850a52 0x12f41d040358036 0x20610b823d011a 0xf8c269807f0479) (w 0x136a03fc21707c2 0x24411d82e510e2 0x116c03f8081012e 0x6142948139086e)) (q (w 0x1fe00d8015054e 0x8ec3c883d50119 0x1fc21a84d909be 0x542948139042e) (w 0x18d203fc1850036 0x16e08e85d300b6 0x4c409781d90699 0x19427d84f90b16))) (q (q (w 0x9a402d86470c6a 0x14f42c98027049a 0x141c30f85170d86 0x36431586090a36) (w 0x10ac21b84d30eca 0x64036821d098a 0x12cc04f8035054e 0x6c2948139097a)) (q (w 0x137a02dc015030a 0x8f402d843503f6 0xa9c10b807f00f6 0x61400d85290272) (w 0x16e09d8035002a 0x182428d88030c3d 0x10dc26a83e080cb 0x10d40bd870a80f7)))))))) (q (q (q (q (q (q (q (w 0x1da4046839f00f6 0x10dc26a87e080f7 0x1fc21a827280ff 0x8cc032863d00f6) (w 0x4ec02d8263052e 0xa9c00c82170316 0x61400d85290272 0x15840e38035002a)) (q (w 0x36408f83cc806b 0xcc202dc0950102 0x2341b48379080e 0xa5c02080d900d2) (w 0x85c04a805b051e 0x12cc0614041854e 0x16bc16a83e509b6 0x18f42df85070ae2))) (q (q (w 0x1df4315405b908a 0x4e402d8263051e 0x62c02081850a52 0x61429481390ac2) (w 0x6fc21e82e70396 0x6c01a80150432 0x164c20186468083 0x10fc02081cb0a0e)) (q (w 0x6c01a81bf0872 0x141c2c98792806b 0xc9421c81cb087e 0xd601a801b02ae) (w 0xd2011c0230c11 0xc8c06a4035855e 0x67c09c40418716 0x6c01a816d1056)))) (q (q (q (w 0xcc380809a80b7 0x136c21a836d0cf6 0xac43f9822909b2 0x7243c7816d12a2) (w 0x136418384da8067 0xa3c0f682b10fe6 0x147a032c1c90576 0xacc11b83c707ca)) (q (w 0xf1c1f2827680f7 0x18ac03d82b1045a 0x18f420888450c12 0x12f41ff861d097a) (w 0x19410482f705c6 0x2c18681cb0066 0x1041d3805b026e 0xd400d801502da))) (q (q (w 0x211c48c87208067 0x10ec09c82c30562 0x7840e2405b85fa 0x18640ef85ca80cb) (w 0x141c18985930c46 0x1dc4328407b8a36 0x182403d81a50206 0xac410581e300ca)) (q (w 0x1f431e816d12a2 0x5b409c89510562 0xd400d801500b6 0x14c202dc0330012) (w 0x7840944065908a 0x5b409c81e3038a 0x16e02d801b006a 0x8e4032c06509b5))))) (q (q (q (q (w 0xac4160807b8462 0x54019805b042e 0x25444154033806a 0x1fe0d0810280b7) (w 0xf7c3c683e50096 0x187a025c2c3002a 0x14f4040c609089a 0x18f4419813b0a36)) (q (w 0x82c48c807d0096 0x4e416182b1108e 0xd400d816d00b6 0x67c164404b8066) (w 0xf94210405b8832 0xac4423891907be 0x5b4025884500b6 0x16fc35280350036))) (q (q (w 0x12c02d82b08107 0x12e01a801b02da 0x4ec025820b0101 0x20c29e863d1066) (w 0x12e019801b0a36 0x2c3c6804500fd 0x11600a84db07ca 0x18f4419813b0101)) (q (w 0x8a428d853d008a 0x82c10b822d045e 0x12c00d82c10562 0x192019c033006a) (w 0x1ec158822f0452 0xd400a804b0066 0x1063e580408067 0x6c02082ad0045)))) (q (q (q (w 0x233a011c03301d6 0x8c07a88450e9e 0x6c01a85450066 0x150435e80368047) (w 0x8a444240338036 0x3d40804035845e 0x8d41f280350562 0x1f7436483c50396)) (q (w 0x15040ab8033026e 0x5401184550872 0xa040b940238036 0x54011815504ba) (w 0x67c42340158036 0x6140454023821e 0x5407c80fb0036 0x11c09b81850046))) (q (q (w 0x8e00d801501ae 0x35c023818509dd 0x5600d8023002a 0xacc32483650c8d) (w 0x192442287748037 0xac410583190242 0x167c28385af0036 0x164c202401b8b76)) (q (w 0x11cc00d80150a0e 0x8e15982848037 0xb6a019c647057e 0x153201ac29303f2) (w 0x16ec27f82490f72 0x1e8c01bc2630c3e 0x82c01a813903e6 0x16bc01982b10246)))))) (q (q (q (q (q (w 0x16bc14240338a0e 0x191c15f82b30a0e 0xb6c0ba88c0806b 0x130c26c40418526) (w 0x1ec420783bd08ce 0x1d8a01bc11f006e 0xa54422847b0256 0x188c086864a808b)) (q (w 0xa5402287a308ca 0x10409c8037024a 0xac4415820b00fa 0x164c2d78033006a) (w 0x54239801b0a0e 0x18bc16281928037 0xd60c9879a8067 0x18b201bc2c50c5d))) (q (q (w 0xd401b883500a6 0xd62e880210172 0xde0be801b002a 0x18b431884410c31) (w 0x11e0b5845c8083 0x5427685830081 0x11ec02386d48083 0x20ac031806d006a)) (q (w 0x74c15982230372 0x164c020829102b2 0x54283851b018a 0x31401980370036) (w 0xeb2019c0150036 0x1b5427d820d0ad6 0xfcc2ee80af0166 0x50c02984450302)))) (q (q (q (w 0x160c316806b040e 0x1b4415403789da 0x50c34188d502fa 0xacc132806309c6) (w 0x21040ac81dd0372 0x150c28d803703a6 0x13b435385070b26 0x19c4218886e8083)) (q (w 0x10b437c871d036a 0x188430c88490172 0x1ca42ce858d0082 0x1812020c5070b26) (w 0xd54193804786ce 0x1be438e82e706de 0x180c0a184290ce2 0x164c020860b0c02))) (q (q (w 0x131439485070b1a 0x83413282488083 0x16e40eb81468097 0x13fc025805b8b4a) (w 0x13b42dd86a70b06 0x188c32587c50c5e 0x131400d80150082 0x23d4126401b8066)) (q (w 0x23f402586f10762 0x19c2dd84ff104e 0xc54167403380be 0x168c0c684cd099e) (w 0x922020c26d0a86 0x4c2025c20d04ce 0x5fc21484f90282 0x14942ee80af0302))))) (q (q (q (q (w 0x167c27685830d86 0x16ec27f81430096 0x1b61c685d280cb 0xa341c482e30afa) (w 0xb4203dc4ed0b06 0x1b5424388010332 0xfec214820f0282 0x18c033805900f6)) (q (w 0x13b42c1804b00ca 0x50c2dd859f09fe 0x13ec484407b802a 0x177405781690302) (w 0x167c36186ab0a4a 0x160c0a1842f0b76 0x23442ec407d89da 0x1f403380590c76))) (q (q (w 0x1ec2f7842f087e 0x13b42c1848d0286 0x15941ce407b802a 0xea418a844f0b0a) (w 0x91c38b84cd0db2 0x141c2d1813d048a 0x5a4266407f896a 0x6ec0de86d504de)) (q (w 0x2bc040c07f0096 0x140c36184490bba 0x1a9c28385a30b7e 0x16ec2cf84ff09da) (w 0x15cc1b44083896a 0x18dc2ea8389071a 0x1934041806700b2 0x1ee246801500f6)))) (q (q (q (w 0x81c2ad82d906b9 0x141c2d185dd07a6 0x16ec2cf84ed0b06 0x19c03184b50286) (w 0x156a041c06500be 0x21e136805d0b56 0xcc04380830499 0x16ec27f806500b2)) (q (w 0x164431d40838286 0x1f42ec82e700ce 0x18c42f780510dca 0x13b42c1848d0106) (w 0x1bc40e780408107 0x20c326862d096a 0x54283848d00f6 0x21e25182b080f7))) (q (q (w 0x3423f802b0da5 0xae2928487121a 0x72c264832f094d 0x3c00986ab049a) (w 0x10fc107802b0daa 0x50437284ad0096 0x183c2148143128a 0x160c03d860b0dae)) (q (w 0x16ec2cf84ff09da 0xcf41d5400f802a 0x104c11084e909ce 0x4c338407b80f2) (w 0x424223807b028a 0x16bc2df85030d86 0xb642dd859f095a 0x141c2d184ed0b06))))))) (q (q (q (q (q (q (w 0x88446f84e880f7 0x18c02f841309f6 0x12b416c807900f6 0x12ac42486250a46) (w 0x167c00786210c02 0x13b42dd85a30b06 0x1e600d80150a0e 0xc3c178816b11a5)) (q (w 0x50c372842f0d52 0x18dc48e85d48117 0x1f2046c06700b2 0x10a4045407d8852) (w 0xae36a802a8117 0x93c03a821f02c6 0xc3c3088517049a 0x17c21489450ce2))) (q (q (w 0x50c03e806300ce 0x13b42c184c5091a 0x24600a85bb09fe 0x22ec2ea811d0d25) (w 0x98c14a806b00a2 0x226c26b84db087e 0x18f42f483fd07be 0x1b0c224809f014a)) (q (w 0x13b42c185bf0a06 0xcc2035c091002a 0x6a4154882b0012 0xe441b484a505c6) (w 0x175409c838d03ee 0x19c02c808d0c6e 0x1ae00a809100d6 0x14940b4817f08a5)))) (q (q (q (w 0x1ac304408d8d56 0x165200dc01b00f2 0x4c187816909f6 0x1ae33883b90376) (w 0x1c5403cc38d03c9 0x6c30f409590de 0x48c2d885ec8037 0x93c02a80a50a12)) (q (w 0x5f4158820b042e 0x13fc276858300a6 0x14e0a182bb0b76 0x50410780630055) (w 0x193c2d2831900ca 0x13b42c1821d00a6 0xae32285bb0b3e 0x1aac338868700ad))) (q (q (w 0xaec00c81cb0286 0x3b411388a080a7 0x1cac1bd869f004e 0x192c2f485fb0f02) (w 0x1a4091812100a6 0xac00c81cb0a12 0x16fc28185070576 0xae187835c804f)) (q (w 0x1114205835d07e5 0x6042dd859f006e 0x13b42c18945061e 0xca02ac1430ce2) (w 0x193c3178065058a 0xd60a1803500aa 0x1a9c01b8055036d 0x50c2dd859f09da))))) (q (q (q (q (w 0xdc02d862e806f 0x8740a18035098a 0xd627685830d4e 0x2104342826d09c5) (w 0xd4325862d03a6 0x141c2c98543004e 0x14240348052804f 0x12c201ac2bb0032)) (q (w 0x1b54107824f00e6 0x74c0db86ab001a 0x111430780350c06 0x10a40a189450b62) (w 0x874013860b0c1a 0x13fc27685830d4e 0x5430f85bb0b3e 0x50c400400d8036))) (q (q (w 0xd638984ec804f 0x62029c0ab0769 0x4f422c40198576 0x6ec361817f0302) (w 0x15627686a7006a 0x109a02bc1ff0031 0x18b43be86bb04d6 0x15402c85d500ae)) (q (w 0x17ea02ac21d002a 0x23d42f480ef023a 0x140c3618109014a 0x14c47c40578b7e) (w 0xec42ea80570366 0x6431680510e0e 0x87400780550396 0x16ec27f800d0036)))) (q (q (q (w 0x22a028c60b002a 0x19c27d855d0b16 0x50c246805300c6 0x1002014c029098a) (w 0x1563be826304d6 0x9c35580290c11 0x16ec27f84ed0b06 0x34007801500a2)) (q (w 0x209c03c85cc804f 0x73c0e686d28053 0x18c02f80590052 0x123410e805300fa) (w 0x16ec27f84ed0b06 0x73448540298286 0xa42148603039e 0x131401381cb0032))) (q (q (w 0x123400d821d001e 0x50c2768583001a 0x4fa007c01500a2 0x1b0c0c0817f0bba) (w 0x13b435380350376 0x252013c5bb0b3e 0xa630084ed0b06 0x1ac30c81cd027d)) (q (w 0x123410e84c50032 0x148c03d40518396 0x111c02886250956 0x1b0c08480270bba) (w 0x16fc281821d0052 0x16ec2cf84ed0d4e 0x3c42486010c42 0x3600d8015001a)))))) (q (q (q (q (q (w 0x23dc052803f0ba9 0x6e25a8040801f 0x16fc281800f0a2d 0x10ba007c0eb002a) (w 0x160c2d286e50056 0x19c2013c14309da 0x3c0a189450056 0x145c48384ed0b06)) (q (w 0x16fc281810900be 0x3e00a800d01d6 0x3c32280910105 0xdc0134029802a) (w 0x17c00786450052 0x3ac48385170212 0x542df8503001a 0x12b410786d4801f))) (q (q (w 0x149404684b50282 0xc3c2dd859f0f66 0x160c4a281430ce2 0xa8c411402789da) (w 0x19c4173802986da 0x1cc4211402b8286 0x16fc35286ab0922 0x4c40a18671061e)) (q (w 0x10a43d9802102fe 0x183422285bb0b3e 0x182c2768583128a 0x32010c015001e) (w 0x54007860b0056 0xd5c09083a28057 0xbbc24680270b8e 0xde00a81430ce2)))) (q (q (q (w 0xdc30683390041 0x13b42c7802b0c0a 0x182c0a186710852 0x932010c015001e) (w 0x23401383bf0026 0x16ec2cf87b309fe 0x25140a18671061e 0x24a013c4ed0b06)) (q (w 0x18f423b81b100aa 0xa430284c106b2 0x10a42c7848d004e 0x13b42c18945087e) (w 0x182c0a1867105ce 0xdbc02340278c06 0x1be4355832706b2 0x9c30681d30e3a))) (q (q (w 0x19c417380210c06 0x3c30584290286 0x163c2838593001a 0x10ca007c01509da) (w 0x6c424b83270ad2 0x2e423d871d036a 0x160428385930c46 0x2124394858d0b76)) (q (w 0xe3417440218c42 0x4242e5861b0042 0x180431088f7120e 0x1a042c0800f1092) (w 0x34075851b0b76 0x86417d400d802a 0x16240978130801f 0x145c2af82d68043))))) (q (q (q (q (w 0x1bc2013c51b0d02 0x189c31d80330366 0x6440dd402980ce 0x1e2417988208057) (w 0x842ab88f90736 0x9a413285710b26 0x56442085bf0a0e 0x193a010c83500c6)) (q (w 0xa940e981cf0036 0xce16582990a0e 0xf8417383750691 0x5431785e107fa) (w 0xec413280e2806f 0x259c19488f509ea 0x17ac1fe83e105ce 0x2ac04f802b03a6))) (q (q (w 0x11201fc0af014a 0x164c2f3811f0046 0xdc32385070b5e 0x4242a58563007e) (w 0x16fc28184490c7a 0x1414361809f014a 0x8e31a80150a36 0x1e0444e871b12ad)) (q (w 0x4842f185f50b9e 0x24fc01888270246 0x205c03180670792 0x140c006842b0046) (w 0x13d2011c0150b7e 0x158c2818469005e 0x1b0c05780ab0b7e 0xbe2df85030212)))) (q (q (q (w 0x193c018c4b50101 0x141c2d1853d005e 0x2ac28d85050856 0x140c22486c3015e) (w 0x1052017c0150b7e 0x178c2d984e701fa 0x24fc3f8863b0c4e 0x1b0c08480a5005e)) (q (w 0x141c2d785bf0a06 0xbe00a842b0066 0x5440b80fd0535 0x145c052825a8067) (w 0x139c01488170066 0x16cc28385af0fe2 0xbc033863b127e 0x8e00a800d0046))) (q (q (w 0x168c29e80310c61 0x2ac28d85050a0e 0x38c2414029815e 0x6f2017c51b0a96) (w 0x99412280318daa 0x2ac2f685d9005e 0x73c0e880af014a 0x146c28286c30056)) (q (w 0xac0e7801b002a 0x5436185070856 0x1b5200dc51b0a0a 0x13340de804b04de) (w 0x10fc32484b500fe 0x6c01481f50916 0x141c2d1853d0856 0x141400a8513091a))))))))) (q (q (q (q (q (q (q (w 0x1b0c05780ab0a36 0x3842df85030892 0x182400a800d0046 0x3c28786c28037) (w 0xd4c010862a8047 0x3c31e8647002a 0x3400d842b0046 0x18f42eb82768043)) (q (w 0xdbc0d883b28053 0x164c23d85a1092a 0x122c21f86470a0e 0x9c08280290fa6) (w 0x6c0108023001e 0xa2007c015001a 0x3c289863d0166 0x54006801b03d2))) (q (q (w 0x702006c61f0c12 0x18f43568579058e 0x14ca007c5230c4a 0x10743b68349013e) (w 0xe9420e401b86ea 0x74c010c0670a36 0x18bc00d86268047 0x209c1af8628804f)) (q (w 0x6c014c62f0c4e 0x8c2da401b8c4e 0x21042c984e28057 0x189c04e850702b2) (w 0x3401e842b0056 0xa2015c4c5002a 0x12e42aa4027804e 0x58c49b865d0d3a)))) (q (q (q (w 0x10a41bd858106fe 0x16ec0ac88410b5a 0x74c01186370a0e 0x3401e802b004e) (w 0x9d449b4027802a 0x564420835b0d3a 0x6c011863b0fe2 0x540068027007a)) (q (w 0xedc3a0401b8c8e 0x1ec3ca40238d02 0x180c0e988ea804f 0x18143068015007a) (w 0x149a00dc00d0036 0xac40dd80eb120a 0x72c0fb819d102e 0x244412a8251042a))) (q (q (w 0x4ec1ca81391182 0x1bac39987d5053a 0x5400d800d08aa 0x159c18e83ac8053) (w 0x98400184fb0416 0x111c035813b028a 0x14142cf809f00de 0x16ec20e8907066e)) (q (w 0x209c31682070a36 0xe262803d0c4e 0xad40a38447027d 0x22ec0e6806f0852) (w 0x97409d806a8057 0xac2148263088e 0x241c20e806f098a 0x19c28d85050042))))) (q (q (q (q (w 0xc2015c48d0c8a 0x73c1d885210292 0xc3c20b82f0805f 0x6cc33888730d52) (w 0x1d52018c42900c6 0x4ec09f82610976 0x27c037844700d6 0x73c01886c30212)) (q (w 0x16fc2818429039a 0x167c2c0851b0a0a 0x161c43f40318b76 0x98c0b1851904ba) (w 0x195c3be82b7056a 0xce2dd8581098a 0x111c2f1828b04bd 0x13143618109014e))) (q (q (w 0x161a01bc5bf0a06 0x1aa423e832b0aa2 0x6c40d98487121a 0x73c018803700be) (w 0x16ec21485810066 0x1234001802b0c6e 0x3400a8029098a 0x148401640038036)) (q (w 0x73c38383b109f2 0xb342e084e88053 0x1a9439283c1099a 0xcec28385a30b7e) (w 0xae25a851b0a96 0x259c0de846f0959 0x14ac00980110422 0x1922009c3b1005e)))) (q (q (q (w 0x12342da80210056 0x3400d842b0006 0x10340784021802a 0x16fc2b180128057) (w 0x146c28285bb0b3e 0x1d436e401380ce 0x1b0c03183d300ee 0xb62dd859f0a2e)) (q (w 0xac0de846d0b65 0x8440008011095a 0x167c082806f005e 0x14ac383850d0b76) (w 0x1cc36c40018762 0x23e4084401180e2 0xb400887070002 0xae03183d28003))) (q (q (w 0xb40088001125a 0x152c28286810676 0x10ac11f80150a36 0x18ec25a803d0c4e) (w 0x8600680210006 0x18c425a8207004d 0xf411f88270c5a 0xc0108015001a)) (q (w 0x12b412188ba805f 0x13e425d82b50a5e 0x7340358145027e 0x19342f781b9088e) (w 0x141403385bb0b3e 0x1074483806f0a36 0x19c00981b8806f 0x1074483806f0a36)))))) (q (q (q (q (q (w 0x12d421480268027 0x12d419d8013004f 0x146c2a58067006e 0xb4008802a8027) (w 0x18dc31d87f1004e 0xc010802f0026 0x1234006823f002a 0x22ea001c6090036)) (q (w 0x974243826309c2 0x161c354813b035e 0x160426284bb0a32 0xcc0e781cd0b76) (w 0x6e2da800c8027 0x56442081d309c5 0x542838593098a 0x9e21580218c8e))) (q (q (w 0x5f419f8251010d 0x8c0de80eb0396 0x4ec22a85050212 0x1b44a0402b8dd6) (w 0x9c22a802b00b2 0x16fc281851b002a 0x9e00d800d0006 0x169424780130ea9)) (q (w 0x1b0c216809f0c96 0x2142015c5bb0b3e 0x98c12e815d026a 0xe62017c01502b2) (w 0x19c424382eb08fa 0x6cc0d880310f2a 0x192c2d280330026 0xac02f8063005e)))) (q (q (q (w 0x34c2628353002a 0x28c01885e88027 0xad438384f90162 0x974131828b1176) (w 0x21ac368815d004a 0x27c03781cb091e 0x5436181090046 0x146c2df8503098a)) (q (w 0x11e423a4023891a 0x1df40e581b1094a 0x1374193825d04c6 0x164036894106d2) (w 0x6c01380130046 0xd4c00a87290b1a 0x4e006800301a6 0x230200dc38d0cc5))) (q (q (w 0x97426e815d026a 0xb400883d28047 0x460318643096a 0xf4c08480291259) (w 0x140c01680ad0162 0x152c19d85050b7e 0x168c3db40258a36 0x19240ea83e50a0e)) (q (w 0x24b2013c7a7087e 0x140c01280110002 0x152c19d85050b7e 0x16d432484b50a36) (w 0x10ac11f8015004e 0x60018013001a 0x4c000808f07f1 0xfe2008c00d0006))))) (q (q (q (q (w 0x340008011003a 0x630480130006 0x16a2001c3031031 0x1904314876d07ca) (w 0x45c34b400d8c66 0x4e3fd810e8023 0x17aa00ec72d0a15 0x233c085826b06ea)) (q (w 0x18ac42289350c3e 0x5428d854b022e 0x56a012c0010226 0x43a013c83302de) (w 0x24fa014c001100a 0x6ac49384970336 0x172428380350b26 0x1fcc158402b9072))) (q (q (w 0x7ec01584db02fa 0x7f41ef402b898a 0xacc13180e90056 0x1a941e1877d0ba6) (w 0x12642e485bf0c56 0x5421580290012 0x33c40c402b804a 0x401580070606)) (q (w 0x9e00a80270057 0x9ac05d84030bd5 0x1df4087843f0182 0x9c315816f0916) (w 0x172401585070b26 0x960008015004a 0x191c00ec01d1081 0x44c42285bf0d4a)))) (q (q (q (w 0x9e00a80010c56 0x1fcc09a83d909b5 0x4c004802b9056 0x5f415982630562) (w 0x18ac04283c3035a 0x9c2e480250002 0xac1584009802a 0x6b40be82b304c6)) (q (w 0x1c31580850786 0x9401385c90012 0x1a9400e4007802a 0x211431585bf0bca) (w 0x1c004c0eb01e6 0x18aa003c001002a 0x13f2009c42b0042 0x7c12e8851026a))) (q (q (w 0x44c49a810f04c6 0x3401782fe803b 0x18ac00e88390ba6 0x152c2df85630d2a) (w 0x400380130a36 0x1c0008607002a 0x1e00080150012 0x2114021891f0ba5)) (q (w 0x172408886a50a96 0x4434685bf0a36 0x5410c800b021e 0x187a004c001000e) (w 0x74c3be883106c2 0x24323800d8c56 0x10f2004c001002a 0x400483010dee))))))) (q (q (q (q (q (q (w 0x22fc2ed4009800e 0x4e49a826b0bd6 0x26200ec6cd1001 0x4e08981170026) (w 0xac441587f31021 0x840be801c8043 0xf0c0d682b304c6 0x18ac06e80130b92)) (q (w 0x400a851b0a96 0x2a009c009000e 0x1c34182401d8022 0x1a4c4228429072e) (w 0x43c34680e70222 0xf0c0d682630016 0x18ac2df86a5003a 0x2400080150026))) (q (q (w 0x191c00680148013 0x43a004c0010012 0x24002c00501ee 0x17e2004c0070002) (w 0x179431588410572 0x400480f301d6 0x5f41584009802a 0x43c09d8257036e)) (q (w 0x564159826304ba 0x146c28280151082 0x24000862b0c8e 0x1c00480d30a92) (w 0x70c32440078002 0xe0c02e40098c8e 0x74c0ac8197022e 0x5431580090c8e)))) (q (q (q (w 0x18d2004c0070002 0x540b3842b0b7a 0x191c3158009000e 0x542bf800a801b) (w 0xdbc238863c8027 0x43c05e885b119a 0x16fc2b886950026 0x24315800d000e)) (q (w 0x430386470002 0x34c00640078012 0x1c07d80f90016 0x52003c0010012) (w 0x50c12c40098a26 0x146c29e861f0c8a 0x24257809f017e 0x360038001002a))) (q (q (w 0x1aec2758479083d 0x233c1b788770572 0x4e28385af108a 0x178c2e1837704f9) (w 0x2240098111003b 0x18f431585bf0d4a 0x340058011034e 0x360038001002a)) (q (w 0xb7431e80090199 0x1c000800d1062 0x18c413885e0801b 0x211438c883b01c6) (w 0x1a942ef88630226 0x4628d854b0b7e 0x44408b80130c55 0x3400080150022))))) (q (q (q (q (w 0x4642d80e4801b 0x18f4008811705f1 0x1c00480de8043 0x400688430c7a) (w 0x944898020804b 0x3600680011086 0x218a010c1130195 0x1a54000402585f2)) (q (w 0x68c1a14027801a 0x4e40c482b10586 0xa24087801f0a72 0x5414e80230502) (w 0x9c003800d0002 0x44400986288057 0x16fc3528863004a 0x54013802b0042))) (q (q (w 0x400686070002 0xf3c1198480801b 0x24740bb801b0272 0xec20882e50afa) (w 0x94c1ed80c90016 0xe342c8810f05ea 0x12740008113022e 0xe141e74013802a)) (q (w 0xac40c488b50272 0x136c26f87f308c2 0xa8432b82630566 0x94c00583af03a2) (w 0x32400a849d05ce 0x20741ee401b8002 0x1c009862b0036 0x174a00bc00d002e)))) (q (q (q (w 0x5c2ef862b0542 0x540008013017e 0x4087800d000e 0x2114099836a8027) (w 0x1a941c481110612 0x184a00bc0db0b7e 0xdbc3a582df0ce6 0x2400b80b504fa)) (q (w 0x4c31e85bf0d4a 0x6e000800d000e 0x1a94246804f001d 0x16ec00385070b46) (w 0x27c31e85bf0036 0x10ac00b400f8026 0x340038013001e 0x1c5c324400f8002))) (q (q (w 0x3c05a885b0bbe 0x43c00980010036 0x3400080050002 0x3e29c8000800b) (w 0x115412a830b1181 0x195a009c6eb0f1e 0xe040e881db126e 0x8438c88cd0ba6)) (q (w 0x146c2a5862b0c92 0xb0c096401790b6 0xa241c682b10272 0x8c3a680390502) (w 0x7c009838909e2 0x34405e800f002e 0x340038001002a 0x181c000810f000a)))))) (q (q (q (q (q (w 0xa002c001000a 0x3fc2fc400381f2 0xe0678002800f 0x3ac07980070c55) (w 0x2a2002c001000a 0x108431e863507da 0x21142df86a50846 0x36101894a800f)) (q (w 0x20aa007c1890fa6 0x4e01e8137057a 0x363e9800f001a 0xa400680a10b7d) (w 0x408c80150236 0x1a94024400d800a 0xf400680090b7e 0x2600280010232))) (q (q (w 0x2006c11b0001 0x62007c00506fa 0x62409c80850396 0x16da00bc03d02fa) (w 0x4e414780e90a62 0x45442280170026 0x46c18b87d70016 0x40028009001e)) (q (w 0x1a9408d8863002a 0x1400081190b7e 0x42004c00105ba 0xf4000829d0232) (w 0x46400e400f800a 0x49c006800f0112 0x18f428385750002 0x26002803d0012)))) (q (q (q (w 0x2600488430001 0x46c08c81150099 0x1400080090c7a 0x3600085490013) (w 0x20641738917075d 0x33c08d8845119e 0x1401e80150006 0x400480f901e6)) (q (w 0x240798007001a 0x1843ce40038002 0x109446783e50cd6 0x146c29e85bf0d4a) (w 0x211406e85bb0b02 0x1e01e861f0d9a 0x196448f85b10bb1 0x1b3400384250912))) (q (q (w 0x16042df86a5108a 0x5424e803d0b76 0x45408d8119007a 0x400280031086) (w 0xda419685a6800f 0x2c45a80130272 0x1c6446783e506de 0x21143eb80011086)) (q (w 0x1c0008003022a 0xcd42444009800a 0x16ec2c08719119e 0x45442280070012) (w 0x400280030232 0x4403800105ba 0x81438c40038006 0xc08c82130c7a))))) (w 0x1000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h45 h48 h55 h59 h62 h71 h80 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u93 := (R (R (R Z4055 u29 29) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u53 := (R (R (R Z4128 u45 45) u109 109) u117 117)
  have u57 := (R (R (R Z4130 u45 45) u109 109) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2514586 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1229,Z2269,Z3964⟩,⟨(R u65 Z443 65),Z1424,(R u62 Z2767 62),(R u65 Z443 65)⟩,⟨(R Z695 u16 16),Z1791,Z3335,(R Z695 u16 16)⟩,⟨(R u53 Z1039 53),(R u48 Z2029 48),Z3787,(R u53 Z1039 53)⟩⟩,⟨⟨Z172,(R u18 Z1293 18),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z4044⟩,⟨Z513,Z1445,(R (R Z2906 u119 119) u128 128),Z513⟩,⟨(R u80 Z817 80),(R u98 Z1837 98),Z3498,(R u80 Z817 80)⟩,⟨(R u82 Z1109 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3854,(R u82 Z1109 82)⟩⟩,⟨⟨Z277,Z1343,Z2652,Z4120⟩,⟨Z546,(R u93 Z1532 93),(R (R (R Z3013 u114 114) u121 121) u126 126),Z546⟩,⟨Z926,(R u98 Z1936 98),Z3613,Z926⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z2158 98),Z3886,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),Z2691,Z315⟩,⟨(R Z588 u16 16),(R u98 Z1736 98),(R u62 Z3195 62),(R Z588 u16 16)⟩,⟨(R Z969 u81 81),(R Z1984 u55 55),Z3684,(R Z969 u81 81)⟩,⟨Z1210,(R (R Z2221 u111 111) u123 123),Z3925,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1234,(R u62 (R u48 Z2341 48) 62),(R (R Z3971 u45 45) u109 109)⟩,⟨(R u65 Z450 65),Z1429,(R (R (R Z2801 u114 114) u117 117) u126 126),(R u65 Z450 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1796 u97 97),Z3434,(R (R Z748 u16 16) u31 31)⟩,⟨(R u93 Z1057 93),Z2043,Z3799,(R u93 Z1057 93)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),(R u57 (R u53 Z2499 53) 57),Z4068⟩,⟨Z522,(R u93 Z1490 93),(R u57 Z2922 57),Z522⟩,⟨(R (R u80 Z827 80) u112 112),(R u53 Z1868 53),Z3543,(R (R u80 Z827 80) u112 112)⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3863,(R u82 Z1120 82)⟩⟩,⟨⟨Z289,(R (R Z1363 u31 31) u59 59),Z2656,(R (R Z4131 u45 45) u109 109)⟩,⟨Z551,(R Z1552 u126 126),Z3091,Z551⟩,⟨(R Z941 u17 17),(R u98 Z1943 98),Z3618,(R Z941 u17 17)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2170,Z3900,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z399 80),Z1399,(R Z2697 u114 114),(R u80 Z399 80)⟩,⟨(R u80 Z604 80),Z1751,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u80 Z604 80)⟩,⟨(R u18 Z983 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3704,(R u18 Z983 18)⟩,⟨Z1214,(R u48 Z2228 48),Z3934,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1256 u17 17) u29 29),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4017⟩,⟨Z488,Z1436,Z2878,Z488⟩,⟨(R u80 Z804 80),(R u34 Z1810 34),Z3460,(R u80 Z804 80)⟩,⟨(R u18 Z1081 18),Z2056,Z3823,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1325 82),(R (R Z2619 u55 55) u59 59),Z4077⟩,⟨Z530,(R (R u93 Z1494 93) u95 95),(R (R (R u57 Z2938 57) u59 59) u61 61),Z530⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3561,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1132,(R u34 Z2132 34),Z3874,Z1132⟩⟩,⟨⟨(R Z298 u66 66),Z1369,(R Z2671 u50 50),(R Z298 u66 66)⟩,⟨Z557,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3096 u59 59) u64 64),Z557⟩,⟨Z952,Z1955,Z3633,Z952⟩,⟨Z1190,(R Z2195 u59 59),Z3907,Z1190⟩⟩,⟨⟨(R u1 Z420 1),Z1404,(R (R (R u53 Z2721 53) u55 55) u61 61),(R u1 Z420 1)⟩,⟨(R (R Z643 u29 29) u45 45),(R Z1768 u33 33),Z3318,(R (R Z643 u29 29) u45 45)⟩,⟨(R u82 Z1000 82),(R u48 Z2013 48),Z3722,(R u82 Z1000 82)⟩,⟨Z1218,(R u48 Z2236 48),Z3944,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u93 Z1273 93),(R u63 (R u48 Z2392 48) 63),Z4035⟩,⟨Z497,Z1441,(R (R Z2884 u55 55) u64 64),Z497⟩,⟨(R u80 Z809 80),(R u98 Z1827 98),Z3488,(R u80 Z809 80)⟩,⟨(R u18 Z1089 18),(R u57 Z2067 57),Z3830,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4110⟩,⟨Z542,(R u62 Z1516 62),(R u62 (R u57 Z2971 57) 62),Z542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1916 34),Z3577,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3882,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R Z1388 u95 95),Z2680,Z308⟩,⟨Z561,(R u80 Z1649 80),(R (R Z3119 u123 123) u128 128),Z561⟩,⟨Z963,Z1971,Z3644,Z963⟩,⟨Z1197,Z2205,Z3916,Z1197⟩⟩,⟨⟨(R u1 Z426 1),Z1414,Z2753,(R u1 Z426 1)⟩,⟨(R u93 Z656 93),Z1779,Z3325,(R u93 Z656 93)⟩,⟨(R u82 Z1011 82),Z2021,Z3761,(R u82 Z1011 82)⟩,⟨Z1225,Z2252,(R (R Z3951 u45 45) u109 109),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1231,(R Z2271 u112 112),Z3966⟩,⟨(R u65 Z446 65),Z1425,(R u62 Z2768 62),(R u65 Z446 65)⟩,⟨Z722,Z1792,Z3337,Z722⟩,⟨(R (R Z1044 u17 17) u29 29),(R u48 Z2031 48),Z3789,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1299 18),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z4046⟩,⟨Z517,(R u93 Z1478 93),(R (R Z2907 u119 119) u128 128),Z517⟩,⟨(R u80 Z820 80),(R u98 Z1839 98),Z3517,(R u80 Z820 80)⟩,⟨(R u82 Z1113 82),(R (R Z2112 u97 97) u109 109),Z3858,(R u82 Z1113 82)⟩⟩,⟨⟨Z281,Z1344,Z2653,Z4122⟩,⟨Z547,(R u93 Z1534 93),(R (R (R Z3016 u114 114) u121 121) u126 126),Z547⟩,⟨Z935,(R u98 Z1937 98),Z3614,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3895,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1394,Z2693,Z317⟩,⟨(R Z590 u16 16),(R u98 Z1739 98),(R u62 Z3197 62),(R Z590 u16 16)⟩,⟨(R u18 Z972 18),Z1985,Z3686,(R u18 Z972 18)⟩,⟨Z1211,(R (R Z2222 u111 111) u123 123),Z3928,Z1211⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R u62 (R u48 Z2343 48) 62),Z3975⟩,⟨(R u65 Z452 65),Z1430,(R (R (R Z2804 u114 114) u117 117) u126 126),(R u65 Z452 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1800 34),Z3445,(R (R Z749 u16 16) u31 31)⟩,⟨(R u93 Z1063 93),Z2044,Z3800,(R u93 Z1063 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2594,(R (R Z4069 u45 45) u109 109)⟩,⟨Z524,(R u125 (R u93 Z1491 93) 125),(R (R (R u57 Z2933 57) u59 59) u61 61),Z524⟩,⟨(R (R u80 Z828 80) u112 112),(R (R Z1874 u33 33) u45 45),Z3553,(R (R u80 Z828 80) u112 112)⟩,⟨Z1126,(R u34 Z2122 34),Z3866,Z1126⟩⟩,⟨⟨Z293,(R (R Z1364 u31 31) u59 59),Z2664,Z4154⟩,⟨Z554,Z1606,(R (R Z3092 u59 59) u64 64),Z554⟩,⟨Z948,(R u98 Z1944 98),Z3619,Z948⟩,⟨Z1182,Z2179,Z3901,Z1182⟩⟩,⟨⟨(R Z402 u71 71),Z1400,(R Z2699 u114 114),(R Z402 u71 71)⟩,⟨Z618,Z1754,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z618⟩,⟨(R u18 Z985 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3706,(R u18 Z985 18)⟩,⟨Z1215,(R u48 Z2229 48),Z3936,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u93 Z1262 93),(R (R (R Z2379 u109 109) u112 112) u126 126),Z4019⟩,⟨Z489,Z1438,(R (R Z2880 u55 55) u64 64),Z489⟩,⟨(R u80 Z805 80),(R u34 Z1811 34),Z3463,(R u80 Z805 80)⟩,⟨(R u18 Z1083 18),(R Z2059 u112 112),Z3826,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),(R (R Z2620 u55 55) u59 59),Z4103⟩,⟨Z531,Z1500,Z2965,Z531⟩,⟨(R u82 Z906 82),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3572,(R u82 Z906 82)⟩,⟨Z1135,(R u34 Z2134 34),Z3875,Z1135⟩⟩,⟨⟨(R Z299 u66 66),Z1370,(R Z2673 u50 50),(R Z299 u66 66)⟩,⟨Z558,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3111,Z558⟩,⟨Z960,Z1958,Z3639,Z960⟩,⟨Z1191,(R Z2196 u59 59),(R (R Z3908 u45 45) u109 109),Z1191⟩⟩,⟨⟨(R u1 Z421 1),Z1407,(R (R (R u53 Z2722 53) u55 55) u61 61),(R u1 Z421 1)⟩,⟨(R u93 Z647 93),(R Z1769 u33 33),Z3319,(R u93 Z647 93)⟩,⟨(R u82 Z1007 82),(R u48 Z2016 48),Z3756,(R u82 Z1007 82)⟩,⟨Z1222,(R u48 Z2240 48),Z3946,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1285 u81 81) u121 121),(R u63 Z2401 63),Z4038⟩,⟨Z504,Z1442,Z2897,Z504⟩,⟨(R u80 Z811 80),(R u98 Z1828 98),Z3489,(R u80 Z811 80)⟩,⟨(R u18 Z1094 18),(R u57 Z2080 57),Z3831,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1334 82),(R (R Z2645 u119 119) u123 123),Z4112⟩,⟨Z543,(R u93 Z1527 93),(R u62 (R u57 Z2972 57) 62),Z543⟩,⟨Z917,(R u34 Z1918 34),Z3578,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3883,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z309,(R (R Z1389 u95 95) u123 123),Z2681,Z309⟩,⟨Z562,(R (R Z1654 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),Z562⟩,⟨(R Z964 u81 81),(R Z1979 u55 55),Z3649,(R Z964 u81 81)⟩,⟨Z1199,Z2211,Z3918,Z1199⟩⟩,⟨⟨(R u65 Z434 65),Z1418,(R u62 (R u53 Z2755 53) 62),(R u65 Z434 65)⟩,⟨(R u93 Z658 93),Z1780,Z3327,(R u93 Z658 93)⟩,⟨(R u82 Z1012 82),(R u48 Z2025 48),Z3762,(R u82 Z1012 82)⟩,⟨Z1226,Z2257,Z3955,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1232,(R Z2275 u112 112),Z3969⟩,⟨(R u65 Z447 65),Z1426,Z2795,(R u65 Z447 65)⟩,⟨Z735,(R Z1794 u97 97),Z3339,Z735⟩,⟨(R u93 Z1051 93),Z2040,Z3793,(R u93 Z1051 93)⟩⟩,⟨⟨Z194,(R u18 Z1302 18),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z4048⟩,⟨Z518,(R u125 (R u93 Z1480 93) 125),(R (R Z2909 u119 119) u128 128),Z518⟩,⟨(R (R u80 Z825 80) u112 112),(R u98 Z1841 98),Z3540,(R (R u80 Z825 80) u112 112)⟩,⟨(R u82 Z1114 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3860,(R u82 Z1114 82)⟩⟩,⟨⟨Z282,Z1349,Z2654,(R (R Z4127 u45 45) u109 109)⟩,⟨Z548,Z1538,Z3071,Z548⟩,⟨Z936,(R u98 Z1938 98),Z3615,Z936⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2163 98),Z3896,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z318,Z1395,(R Z2694 u114 114),Z318⟩,⟨(R u80 Z597 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u80 Z597 80)⟩,⟨(R u18 Z974 18),(R (R Z2005 u111 111) u119 119),Z3697,(R u18 Z974 18)⟩,⟨Z1212,Z2223,Z3929,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u57 Z1239 57),(R u62 (R u48 Z2345 48) 62),Z3977⟩,⟨Z455,Z1432,Z2859,Z455⟩,⟨(R u80 Z751 80),(R u34 Z1801 34),Z3447,(R u80 Z751 80)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2047,Z3803,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),Z4073⟩,⟨Z525,(R u125 (R u93 Z1492 93) 125),(R (R (R u57 Z2934 57) u59 59) u61 61),Z525⟩,⟨(R (R u80 Z829 80) u112 112),Z1882,Z3559,(R (R u80 Z829 80) u112 112)⟩,⟨Z1129,(R u34 Z2125 34),Z3868,Z1129⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1366 u31 31) u59 59),Z2665,Z4156⟩,⟨Z555,Z1617,(R (R Z3093 u59 59) u64 64),Z555⟩,⟨Z950,(R u98 Z1948 98),Z3620,Z950⟩,⟨Z1184,(R Z2191 u59 59),Z3903,Z1184⟩⟩,⟨⟨Z406,Z1401,(R u53 Z2707 53),Z406⟩,⟨Z619,Z1763,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z619⟩,⟨(R u82 Z997 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3716,(R u82 Z997 82)⟩,⟨Z1216,(R u48 Z2230 48),Z3938,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1264,(R u63 (R u48 Z2388 48) 63),(R (R Z4024 u45 45) u109 109)⟩,⟨Z491,Z1439,(R (R Z2881 u55 55) u64 64),Z491⟩,⟨(R u80 Z806 80),(R u34 Z1813 34),Z3465,(R u80 Z806 80)⟩,⟨(R u18 Z1087 18),(R Z2063 u112 112),Z3827,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2630,(R (R Z4104 u45 45) u109 109)⟩,⟨Z539,(R u62 Z1513 62),(R u62 (R u57 Z2966 57) 62),Z539⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z3574,(R u82 Z907 82)⟩,⟨Z1141,(R u98 Z2145 98),Z3880,Z1141⟩⟩,⟨⟨Z302,Z1375,Z2678,Z302⟩,⟨Z559,(R u80 Z1644 80),Z3117,Z559⟩,⟨Z961,Z1959,Z3641,Z961⟩,⟨Z1192,Z2198,Z3912,Z1192⟩⟩,⟨⟨(R u1 Z423 1),Z1412,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u1 Z423 1)⟩,⟨(R u93 Z650 93),Z1777,Z3321,(R u93 Z650 93)⟩,⟨(R u82 Z1009 82),(R u48 Z2019 48),Z3758,(R u82 Z1009 82)⟩,⟨Z1223,(R u48 Z2241 48),Z3949,Z1223⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1288,(R u63 Z2402 63),Z4039⟩,⟨(R Z509 u66 66),Z1443,Z2898,(R Z509 u66 66)⟩,⟨(R u80 Z814 80),(R u98 Z1829 98),Z3495,(R u80 Z814 80)⟩,⟨(R u82 Z1103 82),(R (R Z2086 u33 33) u45 45),Z3835,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,Z1337,(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z4114 u45 45) u109 109)⟩,⟨Z544,(R u93 Z1528 93),Z3007,Z544⟩,⟨Z922,(R u34 Z1922 34),Z3579,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3884,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R (R Z1390 u95 95) u123 123),Z2682,Z310⟩,⟨Z563,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3121 u123 123),Z563⟩,⟨(R Z966 u81 81),(R Z1982 u55 55),Z3651,(R Z966 u81 81)⟩,⟨Z1200,(R (R Z2217 u111 111) u123 123),Z3919,Z1200⟩⟩,⟨⟨(R u65 Z440 65),Z1421,(R u62 (R u53 Z2761 53) 62),(R u65 Z440 65)⟩,⟨Z681,Z1789,Z3328,Z681⟩,⟨Z1023,(R u48 Z2026 48),Z3763,Z1023⟩,⟨Z1227,Z2259,Z3957,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1233,Z2329,Z3970⟩,⟨(R u65 Z449 65),Z1427,(R (R (R Z2800 u114 114) u117 117) u126 126),(R u65 Z449 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1795 u97 97),Z3341,(R (R Z747 u16 16) u31 31)⟩,⟨Z1052,Z2041,Z3794,Z1052⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z4067⟩,⟨Z519,(R u125 (R u93 Z1482 93) 125),(R (R Z2910 u119 119) u128 128),Z519⟩,⟨(R (R u80 Z826 80) u112 112),Z1852,Z3542,(R (R u80 Z826 80) u112 112)⟩,⟨(R u82 Z1115 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3861,(R u82 Z1115 82)⟩⟩,⟨⟨Z283,Z1355,Z2655,(R (R Z4129 u45 45) u109 109)⟩,⟨Z550,Z1540,Z3087,Z550⟩,⟨Z937,(R u98 Z1942 98),Z3616,Z937⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2166,Z3897,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z320,Z1398,(R Z2696 u114 114),Z320⟩,⟨(R u80 Z598 80),Z1746,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u80 Z598 80)⟩,⟨(R u18 Z981 18),(R (R Z2006 u71 71) u111 111),Z3703,(R u18 Z981 18)⟩,⟨Z1213,(R u48 Z2224 48),(R (R Z3930 u45 45) u109 109),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1251 57),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3979⟩,⟨Z459,Z1433,Z2871,Z459⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1802 34),Z3456,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),Z2053,Z3806,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z4075⟩,⟨Z529,(R u125 (R u93 Z1493 93) 125),(R (R (R u57 Z2935 57) u59 59) u61 61),Z529⟩,⟨(R u18 Z890 18),(R (R (R Z1899 u97 97) u109 109) u117 117),Z3560,(R u18 Z890 18)⟩,⟨Z1130,(R u34 Z2128 34),Z3873,Z1130⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R Z2670 u50 50),Z4163⟩,⟨Z556,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z556⟩,⟨Z951,(R u98 Z1950 98),Z3632,Z951⟩,⟨Z1187,(R Z2193 u59 59),Z3906,Z1187⟩⟩,⟨⟨(R u1 Z417 1),Z1403,(R u53 Z2719 53),(R u1 Z417 1)⟩,⟨Z620,Z1765,Z3317,Z620⟩,⟨(R u82 Z998 82),Z2011,Z3719,(R u82 Z998 82)⟩,⟨Z1217,(R u48 Z2235 48),Z3940,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u93 Z1267 93),(R u63 (R u48 Z2390 48) 63),Z4030⟩,⟨Z495,Z1440,(R (R Z2883 u55 55) u64 64),Z495⟩,⟨(R u80 Z808 80),(R u98 Z1826 98),Z3467,(R u80 Z808 80)⟩,⟨(R u18 Z1088 18),Z2064,Z3829,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R (R (R Z2641 u113 113) u119 119) u123 123),Z4108⟩,⟨Z541,(R u62 Z1515 62),(R u57 Z2969 57),Z541⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3575,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3881,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z306,Z1381,Z2679,Z306⟩,⟨Z560,(R u80 Z1646 80),(R (R Z3118 u123 123) u128 128),Z560⟩,⟨Z962,Z1965,Z3642,Z962⟩,⟨Z1196,Z2200,Z3914,Z1196⟩⟩,⟨⟨(R u1 Z424 1),Z1413,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u1 Z424 1)⟩,⟨(R u93 Z652 93),Z1778,Z3323,(R u93 Z652 93)⟩,⟨(R u82 Z1010 82),(R u48 Z2020 48),Z3760,(R u82 Z1010 82)⟩,⟨Z1224,(R u48 Z2242 48),Z3950,Z1224⟩⟩⟩,⟨⟨⟨Z158,(R u18 Z1290 18),(R u48 Z2446 48),(R (R Z4040 u45 45) u109 109)⟩,⟨Z512,Z1444,Z2904,Z512⟩,⟨(R u80 Z815 80),(R u98 Z1836 98),Z3496,(R u80 Z815 80)⟩,⟨(R u82 Z1107 82),Z2094,Z3837,(R u82 Z1107 82)⟩⟩,⟨⟨Z276,Z1341,Z2647,Z4118⟩,⟨Z545,(R u93 Z1529 93),(R (R (R Z3012 u114 114) u121 121) u126 126),Z545⟩,⟨Z924,(R u98 Z1932 98),Z3582,Z924⟩,⟨Z1156,(R u98 Z2157 98),Z3885,Z1156⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),Z2690,Z314⟩,⟨Z565,(R u98 Z1735 98),(R (R Z3122 u123 123) u128 128),Z565⟩,⟨(R Z967 u81 81),(R Z1983 u55 55),Z3663,(R Z967 u81 81)⟩,⟨Z1202,(R (R Z2219 u111 111) u123 123),Z3923,Z1202⟩⟩,⟨⟨(R u65 Z441 65),Z1423,(R u62 (R u53 Z2762 53) 62),(R u65 Z441 65)⟩,⟨(R Z694 u16 16),Z1790,Z3333,(R Z694 u16 16)⟩,⟨(R u53 Z1027 53),(R u48 Z2028 48),Z3764,(R u53 Z1027 53)⟩,⟨Z1228,Z2265,Z3959,Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
