import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953878499386) (lf 155655) (lf 155655)) (lf 1400875) (lf 1712273) (lf 3522841)) (node (lf 113810124972175) (lf 133603213615283) (lf 16980353181) (lf 3424599)) (node (lf 118208171532423) (lf 33539064487963) (lf 130307900137643) (lf 3408255)) (node (lf 720663361889681550) (lf 127008023109831) (lf 112434676543674628493180980) (lf 119857371365406))) (node (node (node (lf 2617434119) (lf 13825253454) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 119861130453138) (lf 3162407)) (node (lf 44533509398537) (lf 7852171285) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 32437539397643) (lf 4094124077) (lf 139104396091627) (lf 9664503824)) (node (lf 88521223381137) (lf 58829979607051) (lf 16712114409) (lf 14362001443))) (node (node (node (lf 92369178460297) (lf 126458467762266) (lf 92369178460297) (lf 92369178460297)) (lf 97318524477583) (lf 2040023) (lf 3522871)) (node (lf 10403094675) (lf 1396146674501730326) (lf 1612345298024710182) (lf 3342701)) (node (lf 120407194820747) (lf 851282596235411612) (lf 13577380161132188794928) (lf 119856968712216)) (node (lf 1417379) (lf 1810641) (lf 1139544861982818492) (lf 12215238710))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 132503030849681) (lf 120960977617050) (lf 3547567)) (node (lf 17044108140551) (lf 8120639541) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 1302559) (lf 1441222253529661472) (lf 134706483716275) (lf 119857237147676)) (node (lf 6715398561535624495238) (lf 12322848423038629232654) (lf 3326211) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 13825065027) (lf 1204359) (lf 1204359)) (lf 10994520700901422022666) (lf 50033618231379) (lf 3359007)) (node (lf 113810124955783) (lf 133603213598867) (lf 6376087583) (lf 3359067)) (node (lf 7896026205551489900678) (lf 1414163272303001626) (lf 1062978719843958954) (lf 3539327)) (node (lf 2214846493) (lf 126458200178887) (lf 139104664576181) (lf 131951999451166))) (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 7852433491) (lf 3162411)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 133056612294818) (lf 3506535)) (node (lf 32437673615371) (lf 68723570860085) (lf 139104127639725) (lf 133050571571216)) (node (lf 725166411895472272) (lf 13893197963) (lf 68727329366077) (lf 15435874339))) (node (node (node (lf 2885804043) (lf 136354072559706) (lf 2885804043) (lf 2885804043)) (lf 11745452175) (lf 16644751512) (lf 3440955)) (node (lf 12013723795) (lf 12282388631) (lf 127558852821158) (lf 3457393)) (node (lf 6862900449933387776138) (lf 1532063) (lf 132506990739632) (lf 131951596797976)) (node (lf 1482925) (lf 1810573) (lf 8658067569) (lf 14362722390))) (node (node (node (lf 11611119757) (lf 138554169589866) (lf 11611119757) (lf 11611119757)) (lf 1466419) (lf 68725718605909) (lf 3293509)) (node (lf 47832447000599) (lf 66524279021593) (lf 136905372803241) (lf 3449251)) (node (lf 52229017165847) (lf 614467) (lf 134156727894194) (lf 131951865233436)) (node (lf 3288670247) (lf 114363102445710) (lf 3514795) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 50033618214931) (lf 3490079)) (node (lf 7600842271574581174410) (lf 8929061901273685835922) (lf 1810641) (lf 3244381)) (node (lf 10330428900450345598984) (lf 103916399648939) (lf 1941613) (lf 9663963152)) (node (lf 18143888220177) (lf 5436416071) (lf 138555110105268) (lf 1425443))) (node (node (node (lf 13356032135) (lf 14362124374) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 1540282755446358086) (lf 3211569)) (node (lf 1204243) (lf 16443154581) (lf 958565) (lf 3342697)) (node (lf 85232590957988797898440714) (lf 8389107765) (lf 16175177901) (lf 86871619387416)) (node (lf 811043) (lf 129207314800843) (lf 14020102025498824769596) (lf 16107044899))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 7583703085) (lf 12765570287955625001034) (lf 3277117)) (node (lf 15944596496403) (lf 3825655861) (lf 66528037642343) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 102266796621982) (lf 1990771) (lf 86871887822876)) (node (lf 56628540137479) (lf 44535523139655) (lf 1056881) (lf 15704899690))) (node (node (node (lf 43431850270731) (lf 136355683172466) (lf 43431850270731) (lf 43431850270731)) (lf 32439284424723) (lf 1810651) (lf 3359055)) (node (lf 30238650327047) (lf 101717107875993) (lf 1925227) (lf 3219847)) (node (lf 10551960966121102983190) (lf 1630279) (lf 68727597867123) (lf 10603487262)) (node (lf 7046832169) (lf 62127843434513) (lf 3211535) (lf 138550679928886)))) (node (node (node (node (lf 1543577607) (lf 16643981379) (lf 1543577607) (lf 1543577607)) (lf 8633913991695816810658) (lf 133605361377491) (lf 3227941)) (node (lf 26939175854089) (lf 4094107701) (lf 1859683) (lf 3162467)) (node (lf 17044376608787) (lf 12550758555) (lf 68727060930605) (lf 9664225296)) (node (lf 88521357631633) (lf 1663051) (lf 13872528070710125199416) (lf 12482723875))) (node (node (node (lf 40133852274697) (lf 133055269191766) (lf 40133852274697) (lf 40133852274697)) (lf 97318524510375) (lf 12617996332616565440534) (lf 3359031)) (node (lf 5570224147) (lf 31339772698647) (lf 56631493189671) (lf 3457387)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 62129722695729) (lf 102264782405656)) (node (lf 1859747) (lf 1712331) (lf 139104597410012) (lf 16643981347))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 11216124826914660876304) (lf 121510733439179) (lf 3440961)) (node (lf 86321931657363) (lf 8120639543) (lf 66527500754985) (lf 3178869)) (node (lf 8117414157133615939732) (lf 3825606689) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 3227907) (lf 16912859260))) (node (node (lf 43432789794823) (lf 92484965266054652776169490) (lf 14832853149) (lf 3277139)) (node (lf 84023517546404981246148614) (lf 833265998702641304) (lf 1630362445917470762) (lf 3441021)) (node (lf 88521357615247) (lf 56630687948871) (lf 68727329415221) (lf 102265185058846)) (node (lf 15637749927) (lf 16174948559) (lf 3211543) (lf 119859250413626))))) (node (node (node (node (node (lf 548875) (lf 133053390143546) (lf 548875) (lf 548875)) (lf 32438613270539) (lf 16174948497) (lf 3244315)) (node (lf 113811198713999) (lf 133602810945683) (lf 16980353181) (lf 3473751)) (node (lf 118209782210711) (lf 32439015923739) (lf 129207851638955) (lf 3441023)) (node (lf 1318945) (lf 118211393151111) (lf 112434676557187076642734132) (lf 10604027934))) (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 133055269986450) (lf 3211559)) (node (lf 82209907429036952849072136) (lf 12416622771) (lf 133606435250403) (lf 3408231)) (node (lf 50031738724379) (lf 4094124061) (lf 16175177963) (lf 126453501706256)) (node (lf 10805813401) (lf 12175328513094792527882) (lf 136905574121656) (lf 14362632278))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 11879702671) (lf 1761433) (lf 3211577)) (node (lf 12013707411) (lf 1396146124410372118) (lf 128108608643271) (lf 3285391)) (node (lf 120409073901723) (lf 1135011022429913260) (lf 13577380161131920359472) (lf 10201374744)) (node (lf 1482915) (lf 1941713) (lf 1056863) (lf 12483674170))) (node (node (node (lf 1206988890464952330) (lf 131957099724906) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 132503030833297) (lf 120960977551514) (lf 3178821)) (node (lf 30238650343447) (lf 3825541145) (lf 136905372803303) (lf 3375481)) (node (lf 18144022454295) (lf 1441222253261226016) (lf 134706483585203) (lf 10469810204)) (node (lf 8486322024707362447522) (lf 114363102478534) (lf 3350935) (lf 119858981978166)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 10994736873683535806474) (lf 63227757764691) (lf 3408159)) (node (lf 113811198697607) (lf 6863008549520194945170) (lf 6376054863) (lf 3391835)) (node (lf 1253401) (lf 1414163272302936090) (lf 129758144315562) (lf 83572547584016)) (node (lf 18144022437905) (lf 117661570228358) (lf 139104933028021) (lf 133051511095326))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 7852499029) (lf 3244331)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 827491) (lf 3178857)) (node (lf 50029859659787) (lf 68723570860077) (lf 15906726061) (lf 136349106503696)) (node (lf 319523) (lf 15772377291) (lf 68726792364093) (lf 15436374118))) (node (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 1794139) (lf 3473723)) (node (lf 12013756563) (lf 12282290327) (lf 127558852591782) (lf 3482023)) (node (lf 8043618172539877081226) (lf 1499311) (lf 132506990543024) (lf 133051108442136)) (node (lf 98967590600866) (lf 1941645) (lf 1056893) (lf 14631157850))) (node (node (node (lf 774704907479523466) (lf 133057014022256) (lf 774704907479523466) (lf 774704907479523466)) (lf 32439284441139) (lf 68725718605853) (lf 3342661)) (node (lf 30238650327059) (lf 94300641405253634983526424) (lf 131957033582760) (lf 3473785)) (node (lf 17044242358287) (lf 680003) (lf 134156727763122) (lf 133051376877596)) (node (lf 3825541159) (lf 113813011087502) (lf 3547567) (lf 131953610063926)))) (node (node (node (node (lf 89070240874630) (lf 15704342595) (lf 89070240874630) (lf 89070240874630)) (lf 129204361715851) (lf 63227757748243) (lf 3522847)) (node (lf 7600842271574581174406) (lf 3825639475) (lf 1810593) (lf 3342685)) (node (lf 10268876937) (lf 103916399648923) (lf 68727060930667) (lf 11678122000)) (node (lf 2214830105) (lf 7047028807) (lf 2039929) (lf 1425571))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 12617996332616565440534) (lf 3162419)) (node (lf 1812111379) (lf 1499191) (lf 1892455) (lf 3359083)) (node (lf 120407194837147) (lf 4094009373) (lf 16980484269) (lf 10200834072)) (node (lf 1368227) (lf 120410416439435) (lf 14020102025498287898684) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 16241279077) (lf 9597722763) (lf 9597722763)) (lf 3288670225) (lf 12765570287955625000986) (lf 3350935)) (node (lf 29139004497941) (lf 31339772813337) (lf 62129454243913) (lf 3424627)) (node (lf 88521223397517) (lf 4094107697) (lf 64329148555315) (lf 10469269532)) (node (lf 10846928731713944436742) (lf 44535523106831) (lf 3162371) (lf 16107552880))) (node (node (node (lf 17043571204103) (lf 138554706460786) (lf 17043571204103) (lf 17043571204103)) (lf 63225878470707) (lf 16980353243) (lf 3440975)) (node (lf 47830836371463) (lf 136901614297257) (lf 59930565173291) (lf 3375485)) (node (lf 10551960966121102983182) (lf 47834058006599) (lf 66528306159701) (lf 10940039198)) (node (lf 7046897705) (lf 1712335) (lf 3244303) (lf 12482797626)))) (node (node (node (node (lf 1543626759) (lf 16912449603) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 120410953375891) (lf 3260709)) (node (lf 26940249612303) (lf 7852204085) (lf 63229100089443) (lf 3260771)) (node (lf 32437673631771) (lf 102816351084699) (lf 13429734148749317144620) (lf 113259361976336)) (node (lf 10805829789) (lf 58829979639883) (lf 1693423836756607032) (lf 12483584058))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 14430134471) (lf 3408183)) (node (lf 3422773267) (lf 30239992635415) (lf 1612345848116297798) (lf 3539307)) (node (lf 120407060603019) (lf 139100906021021) (lf 62129722499121) (lf 10201096216)) (node (lf 368681) (lf 1810635) (lf 139104597409980) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 131956831289446) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 120410684874907) (lf 3473729)) (node (lf 98966248267922) (lf 66524279136297) (lf 66528037642313) (lf 3277173)) (node (lf 8117414157133615939724) (lf 1441184869865881632) (lf 1666395641519685682) (lf 10469531676)) (node (lf 127005875364007) (lf 100948774286038799349235726) (lf 3260675) (lf 102266795671606))) (node (node (lf 9961593089371192508422) (lf 92487031301390908245950482) (lf 139103053766813) (lf 3342675)) (node (lf 100615582834835) (lf 1116994424494424216) (lf 1630362445917274154) (lf 3539325)) (node (lf 10805829787) (lf 47834057990151) (lf 68727597867093) (lf 10603749406)) (node (lf 12416589993) (lf 14027448465) (lf 3375385) (lf 12483076154))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351925076026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 16174948497) (lf 3277083)) (node (lf 113810124955787) (lf 133603213631667) (lf 6376087639) (lf 3490135)) (node (lf 118209782145159) (lf 11584825526706189451290) (lf 129758144512202) (lf 3473791)) (node (lf 18144022470681) (lf 127007486173319) (lf 139104933028083) (lf 126454441230366))) (node (node (node (lf 13355786375) (lf 128656685744206) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 133055538421906) (lf 3309863)) (node (lf 97317584773263) (lf 12685058227) (lf 128658297348258) (lf 3424615)) (node (lf 32437673615379) (lf 8389107771) (lf 132507057873069) (lf 128652524994576)) (node (lf 10805813393) (lf 14698537163) (lf 2072701) (lf 14630469667))) (node (node (node (lf 1006739467) (lf 131956025983066) (lf 1006739467) (lf 1006739467)) (lf 11745452199) (lf 16711868569) (lf 3359035)) (node (lf 14161191059) (lf 12416639155) (lf 128108608413863) (lf 3375473)) (node (lf 120409073868947) (lf 1532087) (lf 132506789224625) (lf 126454038577176)) (node (lf 1417385) (lf 1712269) (lf 25636634718) (lf 1425475))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 120410617757850) (lf 3195205)) (node (lf 47830836387863) (lf 8120639529) (lf 132506789404841) (lf 3408249)) (node (lf 18144022454287) (lf 11806492700915523780640) (lf 133605898215603) (lf 126454307012636)) (node (lf 8486322021408760414342) (lf 936862535504150670) (lf 3449251) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 14630469699) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 63228026200147) (lf 3440927)) (node (lf 113811198828687) (lf 8929061901273753084066) (lf 6376054815) (lf 3440987)) (node (lf 84626873552489231146975240) (lf 1414162721943142426) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 2214846489) (lf 126457663250566) (lf 136355885498548) (lf 136350046027806))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 1761367) (lf 3309867)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 860261) (lf 3211625)) (node (lf 50031738740763) (lf 68723570860061) (lf 16980517101) (lf 138548129792016)) (node (lf 352291) (lf 14698504331) (lf 14020102025498824900700) (lf 15704342563))) (node (node (node (lf 2885902347) (lf 15435874405) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 51133398278219) (lf 3506491)) (node (lf 14161240211) (lf 828762948696850582) (lf 127008761233574) (lf 3539313)) (node (lf 1286173) (lf 1499295) (lf 132506722107568) (lf 136349643374616)) (node (lf 1368103) (lf 1062970472298791052) (lf 8658034801) (lf 1425509))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 68725718556701) (lf 3211591)) (node (lf 47830836371475) (lf 101717107974297) (lf 136355080093864) (lf 3539321)) (node (lf 52228882915351) (lf 811075) (lf 133605831098546) (lf 136349911810076)) (node (lf 3825606697) (lf 1712209) (lf 3383707) (lf 133053121708086)))) (node (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 63228026183699) (lf 3178789)) (node (lf 1187857) (lf 4094074931) (lf 1712289) (lf 3318163)) (node (lf 6789122479188201341064) (lf 12550824107) (lf 62129722712109) (lf 100065222246416)) (node (lf 2214830097) (lf 7047094345) (lf 66528306077753) (lf 12214255651))) (node (node (node (lf 13745036271623) (lf 128657222615126) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 1540282755446358038) (lf 3277107)) (node (lf 1812127763) (lf 31339772796967) (lf 57731273482311) (lf 3391851)) (node (lf 102814874558611) (lf 8389107757) (lf 1974385) (lf 11678187544)) (node (lf 1400995) (lf 129206509461643) (lf 14020088509751603462204) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 16643981413) (lf 10403029131) (lf 10403029131)) (lf 7583703081) (lf 12765570287955624935450) (lf 3375425)) (node (lf 46731190542357) (lf 3825655849) (lf 62129454243881) (lf 3506547)) (node (lf 103914654638235) (lf 4094107681) (lf 64329148424243) (lf 11678220316)) (node (lf 10847144904496058220550) (lf 52232104534087) (lf 3187075) (lf 16241770610))) (node (node (node (lf 43432789811215) (lf 138555109113976) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 14832853149) (lf 3457359)) (node (lf 47832447049751) (lf 136901614297241) (lf 59930564976683) (lf 3391869)) (node (lf 10551960966121102950414) (lf 56630151028807) (lf 66528306159669) (lf 11678236702)) (node (lf 11879653543) (lf 16174948559) (lf 3375377) (lf 113262180548666)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 133605092909203) (lf 3309861)) (node (lf 44532435656719) (lf 4094074901) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 50029859676187) (lf 1548349) (lf 13429788191944845590572) (lf 117657408552976)) (node (lf 10805829785) (lf 50033081278475) (lf 1693423836756508728) (lf 13825064995))) (node (node (node (lf 92368641532038) (lf 138552827412566) (lf 92368641532038) (lf 92368641532038)) (lf 97318524510351) (lf 14430134423) (lf 3424567)) (node (lf 5570256915) (lf 1396146674501828646) (lf 1612345848116297766) (lf 3178861)) (node (lf 120409073885339) (lf 139100905971869) (lf 13577380161132188991568) (lf 113259898847256)) (node (lf 10773348927599370633250) (lf 1941707) (lf 139104597278908) (lf 16912449571))) (node (node (node (lf 11476885643) (lf 133056342933606) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 120960977617098) (lf 3506497)) (node (lf 1237015) (lf 66524279136281) (lf 66528037642281) (lf 3309941)) (node (lf 8117414155484147122316) (lf 1441222253529727024) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 127005338427527) (lf 12322848423588720623630) (lf 3285391) (lf 12214362166))) (node (node (lf 113809185431691) (lf 92487031319405306755432466) (lf 2072797) (lf 3359063)) (node (lf 118208171532435) (lf 1531963) (lf 1630361895557480490) (lf 3359103)) (node (lf 88521357582479) (lf 56630151012359) (lf 68727597867061) (lf 113260301500446)) (node (lf 11879653513) (lf 132505178595473) (lf 3424537) (lf 126456320278586))))) (node (node (node (node (node (lf 1138823) (lf 138550948364346) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 1728595) (lf 3375389)) (node (lf 113811198697611) (lf 133602945163411) (lf 6376087631) (lf 3539287)) (node (lf 7896026205551489900690) (lf 1414163272303001642) (lf 129758144512170) (lf 3506559)) (node (lf 18144022470673) (lf 127008023044231) (lf 136905641320629) (lf 128653464518686))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 6241820755) (lf 3326247)) (node (lf 97317584773261) (lf 12148170901) (lf 133056343859362) (lf 3457383)) (node (lf 50029859659795) (lf 33539064504349) (lf 16980484331) (lf 131951059927056)) (node (lf 10805780625) (lf 15772278987) (lf 68727329366109) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 2039961) (lf 3391803)) (node (lf 10403111059) (lf 12282388647) (lf 127558852821190) (lf 3441009)) (node (lf 120409073868939) (lf 1532079) (lf 132506990739664) (lf 128653061865496)) (node (lf 1482921) (lf 1941725) (lf 8658067577) (lf 13825851470))) (node (node (node (lf 10537279629) (lf 136355146301546) (lf 10537279629) (lf 10537279629)) (lf 797232803100295312) (lf 1810525) (lf 3227973)) (node (lf 47830433718279) (lf 8120639513) (lf 136904835915945) (lf 3424633)) (node (lf 18144022421519) (lf 581699) (lf 134156727894226) (lf 128653330300956)) (node (lf 1384489) (lf 114363102478478) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 1335435) (lf 827459) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 63228026216531) (lf 3473695)) (node (lf 6420178585566483398790) (lf 8929061900174174208146) (lf 6375989279) (lf 3490139)) (node (lf 10330428900450345598996) (lf 12685107371) (lf 129207784521898) (lf 86871082516496)) (node (lf 2214846481) (lf 126458200121478) (lf 138554908754100) (lf 138549069316126))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 47834326425623) (lf 3326251)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 893029) (lf 3260777)) (node (lf 85232590831888008332066826) (lf 4094074909) (lf 139104396091565) (lf 85772107743256)) (node (lf 417827) (lf 15772246155) (lf 14020102025498824900668) (lf 15704809578))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 3288702993) (lf 50033349713947) (lf 3522875)) (node (lf 14161436819) (lf 1515577) (lf 1908841) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 1433759) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 56628540153895) (lf 1695823) (lf 1056889) (lf 15436464230))) (node (node (node (lf 17043571204107) (lf 138554572243056) (lf 17043571204107) (lf 17043571204107)) (lf 63225878454323) (lf 1567303803656110108) (lf 3342667)) (node (lf 47832446984211) (lf 136901614297269) (lf 136355549880488) (lf 3187075)) (node (lf 10551681742394114621454) (lf 1459221260487163970) (lf 2007157) (lf 138548935098396)) (node (lf 3288670217) (lf 62127843434569) (lf 3244301) (lf 136351656640566)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 6862972516324592599178) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 26939175854093) (lf 7852171315) (lf 14765654176) (lf 3514795)) (node (lf 1269787) (lf 12550824091) (lf 68726792478765) (lf 102264245534736)) (node (lf 2214797329) (lf 7047028745) (lf 1693423836756607080) (lf 12215148598))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 1540282755446259734) (lf 3309875)) (node (lf 3422740499) (lf 31339772796951) (lf 57731273252903) (lf 3441003)) (node (lf 120407060603027) (lf 8389107741) (lf 62129722695761) (lf 100065759117336)) (node (lf 1466531) (lf 129207314768011) (lf 139104664527037) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 7583703057) (lf 12765570287405265141786) (lf 3408193)) (node (lf 10182981059645284720658) (lf 3825655833) (lf 66527500755017) (lf 3539315)) (node (lf 8117288054694580748428) (lf 4094042145) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 127005338443943) (lf 43435743043599) (lf 3195139) (lf 16644423800))) (node (node (lf 43432789794827) (lf 63225878437907) (lf 16980353243) (lf 3490127)) (node (lf 47832446984199) (lf 136901614182553) (lf 1630362445917470794) (lf 3416479)) (node (lf 10551960965571011592206) (lf 56630687899719) (lf 68727329415253) (lf 100066161770526)) (node (lf 11342766217) (lf 14027448465) (lf 3227925) (lf 117660227125306)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 133605361344659) (lf 3326245)) (node (lf 44533509398543) (lf 7852236853) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 32437539397651) (lf 4094124085) (lf 13429788193594314358828) (lf 119856431841296)) (node (lf 10805829777) (lf 58829174300683) (lf 13872528070710125199416) (lf 13825761358))) (node (node (node (lf 92369178402950) (lf 14630559834) (lf 92369178402950) (lf 92369178402950)) (lf 11879702695) (lf 118211594469526) (lf 3506487)) (node (lf 5570453523) (lf 1396146674501828630) (lf 1612345848116068390) (lf 3244397)) (node (lf 120407194820755) (lf 139100905906333) (lf 13577380161132188991536) (lf 117657945423896)) (node (lf 1384611) (lf 1663117) (lf 139104060407996) (lf 16912769148))) (node (node (node (lf 13624369291) (lf 136354877866086) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 990912328639266970) (lf 3522881)) (node (lf 17044108140563) (lf 3825639449) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 8117414157133615890572) (lf 1441222253529727008) (lf 134706483716307) (lf 117658213859356)) (node (lf 127005875298439) (lf 12322848423588720590862) (lf 3293443) (lf 113261912113206))) (node (node (lf 113809185431687) (lf 133602945179827) (lf 1810589) (lf 3408215)) (node (lf 118209782145171) (lf 33539064487979) (lf 130307900334283) (lf 3383707)) (node (lf 10805829775) (lf 98530627489893313900199942) (lf 112434528969722038816768052) (lf 117658348077086)) (node (lf 15637815465) (lf 1974481) (lf 3490073) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f243bc2570e25 0x12ea43cc1ab0362 0x1bfc350487b86e2 0x21fe37f860890fb) (w 0x220e0b888818caa 0xd82442c6ff0ca9 0x4b40b848879102 0x222e1fb83e69113)) (q (w 0x17ac32f488d8106 0xd8c2f4865c8cbf 0x1ba4373465d8c22 0x1664448c659111f) (w 0xd8a44ac3631127 0x128c263489784ae 0x226e26885969133 0x2276420812d0ff9))) (q (q (w 0x17a444fc7070b89 0x228e0ba88a18c22 0x22962f686fd0b89 0x1bfc37148a78dc6) (w 0x1794373859a9153 0x22ae43e86e28dcf 0x22b6268889b0976 0x1872322c6ff0c89)) (q (w 0xdbc0de86690d2a 0x22c6453859a915f 0x1304459c5e70d4d 0x22de453889a916b) (w 0x1172454c8a90c71 0x7e427748b98762 0x22f61dc83e89177 0x5cc45fc5eb0c25)))) (q (q (q (w 0x1714384812d1183 0x186437086be9187 0x1c2228ec1bd0a3a 0x1da2462c5c50bd6) (w 0xc8c3b048c78646 0x8443bc48c986be 0x229c2cb48cb8eea 0x233e0968172919b)) (q (w 0x4a468c8bd07d5 0x18ca469c1b70512 0x9ec30a86338dde 0xb6415e48d5837a) (w 0x2366192835c91af 0x16ba156c2ad0b21 0x236e2e3857d0652 0x195246ec2a30515))) (q (q (w 0x1b842fb48df8c8a 0xee424b45ef8bde 0x1b8433345f788c6 0x1a46237836f0d22) (w 0x5d2470c5850ad5 0x4a471c3611102 0x17b437948e58f46 0x23a6365867491cf)) (q (w 0x19da475c5cb0f1d 0x179431e46778d2e 0x182647386088bcb 0x18f637a86f70cad) (w 0x1a22473c4850f01 0x17a432648ed8dfe 0x23c637b864691df 0x23bc34748f38c16))))) (q (q (q (q (w 0x1e9e3d3801291df 0x4a47ac8ed0de5 0x1e6c00948f78f7e 0x23e62f1866a8f37) (w 0x171247dc38107c5 0xfcc24b48fd8e06 0x1902480c47d11ff 0xe9423148c5918a)) (q (w 0x207a482c4771207 0x122c41749079202 0x123440e4909890e 0x122c3bf490b8efa) (w 0x18e2485c90b091e 0x22442cd46398dfe 0x243e31c8654921b 0x9a418449118582))) (q (q (w 0x24562f4863e9227 0x125c48bc3b908b9 0x1ba4340491988e6 0x10dc48ec60d1237) (w 0x248637f867c923f 0x179430649238dc6 0x1e5e3cb8012924b 0x249e3f082d91075)) (q (w 0x1bd2494c4c10f09 0x17a4308492b8dee 0x1846442867c8bd3 0x6f432186f10c2d) (w 0x1f7c48087f08c87 0x9f42ee8634925b 0x1e8c0e545dd8c36 0x24be331836e8f47)))) (q (q (q (w 0x187a3dfc7bf0395 0x1f6a2f1c1bd0bc6 0x844285461f8692 0x24ce2c285689263) (w 0x19c249ac4a30a0d 0x1bdc34546718dfe 0x1e3a49cc67f126f 0x138c437493b8b8e)) (q (w 0x23a4307493d90c2 0x20ca4a0c3df127f 0x152a4a1c83709c6 0x139426549458a5a) (w 0x22cc341494783ae 0x1dd424687c89293 0xf8c02d808e9297 0xeec1f1408f87d2))) (q (q (w 0x247c0ba494d892e 0x25463ba87c9129f 0x19ca4a9c3f31299 0x123c3ba46738dd2) (w 0x239c3bf49558f8e 0x1234244882e91cf 0xecc22e48e791ce 0xc94191876e92af)) (q (w 0xd8444286fc92b3 0x256e19b88858b8a 0x25763fe83230ec9 0x257e3b583231005) (w 0x25863aa83370fb1 0x258e3c684891091 0x20aa4b2c4d1097d 0x5d24b3c78d091e)))))) (q (q (q (q (q (w 0x190c175465d8cba 0x1e4c00942eb90aa 0x1e7e3cf80128c87 0x1e2c4b4c49b0f0d) (w 0x7d40fc854c92d7 0x25be276854892db 0x1ff43c2811b0ec9 0x25ce34b870692e3)) (q (w 0x142a4bac5e70d91 0x1aca4bbc22b046e 0x25e637186b38dfe 0x1b4a4bdc38507d1) (w 0x1bfc36746d38dd2 0x11924bfc65512fb 0x99a4c0c4610776 0x18f41af498383f6))) (q (q (w 0x1acc379463d8b62 0x1b4437b863a930b 0x2626371859c930f 0x16642d6892b0dc9) (w 0xd7c46f83089317 0x263e37785d2931b 0x26460de80050c2a 0x1e324c9c5730b35)) (q (w 0x1bdc36849958ae2 0x265e4be86e28da3 0x1b3c2f686e30b35 0x266616c88668d9f) (w 0x124cac9950f1d 0x156a2e9c5d50ba6 0xe3c1f545d58ae2 0xb5c16c874c9337)))) (q (q (q (w 0x267e46f830a933b 0x26862e1832506be 0x1f020f1c1b303c5 0x50c23049a385b2) (w 0x17ae2f5864e934b 0x129a4d3c5710b61 0x17c28744a78372 0x14442d749a980ba)) (q (w 0x26b616c83629357 0x16724d7c4d11311 0x148428349b189a2 0x179e2f3865a9367) (w 0x26362e183231319 0xd8c2f3c5e70d91 0xc742de49b58a82 0x16e24dcc56f136f))) (q (q (w 0x9cc4c649bb8a42 0x26fe139855c937b 0xafa4e0c47708b9 0x27161af89c3921e) (w 0x1ae24e3c14508c1 0xabc2dc46b98d96 0x9cc18449c98b7e 0x1ad637b86b49397)) (q (w 0xc1a4e6c1330681 0x14442a349cf8bd6 0x274e2b7859a93a3 0x20b24eac4cf0975) (w 0x23432149d78ae2 0xec423249d98112 0x225e2e1889693b7 0x51421149dd8e1e))))) (q (q (q (q (w 0x1f4a4efc46308ba 0x170c4d849e190ee 0x278e28985b29363 0x10fa4f2c9210d89) (w 0x106423249e7871a 0x27a6289854088cb 0xfaa4f5c6e90d49 0x11c423149ed8702)) (q (w 0x27c602b83e693df 0xf9a4f9c47108b9 0x7fc27649f5811a 0xd02276c5470a96) (w 0xe0c21f49f78462 0x27ee0cd849693f3 0x156a4fec17f092d 0x27fe2b8859b132e))) (q (q (w 0xd02500c08110ed 0x5fc1f34a03854a 0x281e1e08462940b 0x13ea151c2a305f1) (w 0x2041f242f98d72 0xfe41f14a0987f6 0x17b437985b29417 0x144c786628bdb)) (q (w 0xe401a898f86de 0x43c08880d501a2 0x9c44c840358322 0x121c42440d184d6) (w 0x6fc00941919056 0x1f8c24387de837f 0x1cf42438740941b 0x207c242881c941f)))) (q (q (q (w 0x9342a749099212 0x1c74245871a9423 0x1f1c24587c89427 0x20dc2458826942b) (w 0x28662f58308942f 0x286e3e484850f95 0x28763e082d70e69 0x1f1c1f983b107c5)) (q (w 0xdc425187cf06f2 0x288623985bc943f 0x288e15f890f06c5 0x5c22eec5dd0379) (w 0x182a512c48d01ca 0x23cc0b94a278dee 0x28a6192818f0612 0x1c02515c5711161))) (q (q (w 0x17142288a2d926e 0x28c61ce898e945f 0x28ce15f892502e9 0x28d62e5833706bd) (w 0x24362e7890d06bd 0x157251bc5d10b89 0x1a22181c4fd0606 0x28ee2288a398bda)) (q (w 0xfa51ec51309ed 0x138c2a6403f804a 0x1a2e513868a947f 0x289e2088409131d) (w 0x130425d84d503a5 0x290638285c489ab 0x29163538a438d96 0x177c34a862509aa))))))) (q (q (q (q (q (q (w 0xde424780f3000a 0x289c21c80ed073a 0x12ec1ef801d09a6 0x1a0435286750982) (w 0x1c0c38286e90d96 0x13561ce8379091e 0x291e12684cf0a99 0x292617383630b3a)) (q (w 0x292e1cd811d08a9 0x1422526c3c70a8d 0x5c2284c3b90786 0xe0421f4a4f8236) (w 0xfa4014808e94a3 0x27c602f89f094a7 0x167252ac7010b89 0x296639a8a5785ce))) (q (q (w 0xe9c52dc5270a09 0x297e142856894bb 0x1a12462c8c5057d 0x5c248ac2bf122a) (w 0x249415f4a619142 0x1f62532c17114c7 0x1d44514a678a42 0x1f4a535c71314d3)) (q (w 0x299e2e685c714ce 0x29b621a891d02e9 0x3d448fc91f02e1 0x76427284c894df) (w 0xc740ae875494e3 0x29ce2d685af08d6 0x25ce2e289730d09 0x22844444a75886e)))) (q (q (q (w 0x29e619d875494ef 0x1bd453dc6f714a9 0x1c0253fc5ad14fb 0xdba380c6f50dee) (w 0xc4264466b8cd6 0x291652284ba9503 0x1672541c7d309a2 0x1f4c26884bb1156)) (q (w 0xc943e14a858f9e 0x2a263ba8349150f 0x14f4364ca430d91 0x2a2e34b86849487) (w 0x17b2546c0f514e9 0x17143e186fd064a 0x16ca2f6c7750692 0x234a380c5c50e02))) (q (q (w 0x2a0c3e748d3842a 0x4b41928a189507 0xd342e287750e12 0xa2c00682169433) (w 0xc342f58708951f 0x22dc3e94a918b8a 0x2a561a487749527 0x190254bc65f1469)) (q (w 0xcb43aa46418cc2 0xa1450c87c29533 0xf9c01583e29537 0x2a7e1968308953b) (w 0x85a550c3f91539 0x2043ba431b8636 0xf8c54e838e9547 0x1a5c3838a36871f))))) (q (q (q (q (w 0x16446982168e0f 0x12245008774954b 0x1b14382853f0b8a 0x1a8435386ff0d96) (w 0x11043eb84d10976 0x1e4c552850f0932 0x1f5a350c7cf0fa6 0x15bc24c8441115a)) (q (w 0xdc4350856b0ada 0xf8c1f38a9d071e 0x1f643e787d30b92 0x10dc38386848d43) (w 0x2a6c383c7c101d2 0x111c3e4873506f2 0x1f3c3e985c90882 0x2622500c269090e))) (q (q (w 0x28dc4c4c6fd0dfe 0x2a6e26889a3146f 0x1d543ba819902b5 0x21dc2358117025a) (w 0x193c29f85b30612 0x1bfc33086c50de6 0xc942e286fd0e12 0x9fc14287c30686)) (q (w 0x28043eb84d11536 0x1f4c2e483cb04d2 0x1f1c24387d90f9e 0xf1c1e1852b0d42) (w 0x14441de85270a46 0x184c07288888333 0xd3433087c30eea 0x17143838709068a)))) (q (q (q (w 0x111c0c183790e6a 0x121c22084970f92 0xd0c45b87d68687 0x121c0cc856b0ade) (w 0xef428886a10f8e 0x172429583c3078e 0x1f6429187cf0fa6 0x39453a41998a4e)) (q (w 0xc6a309c4470e6a 0x11743e5431b80ba 0x6661e383bd0332 0x2a3a350c19d0ee9) (w 0x132401881d911a6 0x72c2c884e7098e 0x159c2b6850f0552 0x149c29581990946))) (q (q (w 0x10c20ccc793077a 0x5c2383c53d13ca 0x25cc21849e581ea 0x285453ac3791403) (w 0x1f642e4838f0f8e 0x1f4c1de85270786 0x66422087c9080e 0x28da547c5230f9e)) (q (w 0x295a51bc7c105ba 0x171437e86ff0dc6 0x14fc24486c894af 0x1f404288770eea) (w 0x1e4c1f38a9d0026 0x110c52b873480fb 0xb9c0d3873494af 0x1b8c29f859d10ee)))))) (q (q (q (q (q (w 0x121c52b4a9b8d8a 0x10643e5807d0f8e 0x1f3c3e984d1083a 0x1a64377866280fb) (w 0xfbc2bd84a106de 0x1aa429e889b0976 0x1bfc34b86c50dc6 0x1344218867d0d0a)) (q (w 0xe3c3e38a1506f2 0xf0c3ec807d0f92 0x1e443e283bd0a4e 0x144427885510f9a) (w 0x1f4c5338199080e 0x148c3e78a8f0fae 0x198e26884ba80fb 0x19f62c3852b0395))) (q (q (w 0x14ac00682170a1d 0x1322342c421077a 0x15a2533c4e703b2 0x118a547c58704fe) (w 0xf1c295850f0636 0x254218dc4a3077a 0x60c1f380f500da 0x125c1c5877506e2)) (q (w 0x241a484c70f82 0x299c1de83c70786 0x19f4210868509ce 0x112c03e84a30f26) (w 0x66422087c9090a 0x15a406784208cfb 0x128c225867d0d0b 0x19f60cc844100fa)))) (q (q (q (w 0x118c02e8319042d 0xef41e3852b0a1e 0x128c3c9867d0f96 0x199c1b7467d80fa) (w 0x1324018838a8ccf 0x133c554c4c7154f 0x131c45d84cc9557 0x15a42b78a729177)) (q (w 0x33406780c50fb2 0x108429383c70796 0x1f425181990a22 0x29ec3234a738896) (w 0x66253dc30b0c8f 0x19fc2184aad8876 0x29cc37ac6f50dee 0x1f241b88199080e))) (q (q (w 0x22ec556844b1436 0x1bde33e807d0946 0x71c00984ef1501 0x143c231859100ba) (w 0xef429383c70ad2 0x1bdc3e5841f0636 0x6643c9867d1176 0x1f6291807d0946)) (q (w 0x1f642e485230fa5 0xc1a03ec07d0a4e 0x16142dc4199864a 0x19f63ec847d0637) (w 0xe9c1c746f78b92 0x16c2540c3f314e7 0x184c2f64aad92c2 0x141424c84bb0a6e))))) (q (q (q (q (w 0xfb41a184670776 0x1c0c37486a506f2 0x1f4c37b87cf0b8a 0xd243e1434380fa) (w 0x3d415d87750332 0x134c0e88a270872 0x126410084bb0982 0xe641ce85050a16)) (q (w 0x1a9433a834307b2 0x1ba4365864f0d02 0x1c2438187050cc2 0x1f343c887c50b8a) (w 0x1f1c1bc8a150f82 0x1bdc22087c91502 0x1a063e7807d0fa6 0x1f2c557c3ab13e5))) (q (q (w 0x1f433e86811563 0x125c0d287128d03 0x1352559c3ed07e2 0x19d42b683d90932) (w 0x1c1450c86cb04d2 0xd0c2e287750f86 0x1e443e2834d068a 0x285434082b30f9a)) (q (w 0x1f2454087c706f2 0x1f43e986f70882 0x1f433e8ab10f9e 0x1356334836e8687) (w 0x110c54282e70e69 0x1712334c7d30b9a 0xdc433446758912 0xfcc28283e30932)))) (q (q (q (w 0x262433a4669874e 0x12642b3467d85ba 0x15b415485908d03 0xb9c54249898ace) (w 0x12643e987d70b9a 0x189a50cc5a51312 0xba40e9836f11f2 0x226c2ce84bd0af6)) (q (w 0x1bfc37486e30d4a 0x19f433a86fd0e06 0x1f343c887c50eea 0x12643eb84d10b9a) (w 0x28da174c5a51312 0xdf421f82e90206 0x121c50c837106ea 0x1f4c3eb84d10b9a))) (q (q (w 0x110c39a8ab10f9e 0x1f5c03e86690f8e 0xde452241038686 0x17342428a810f8e) (w 0x1f3c3e987d709a2 0xd0c2d289890932 0x40e55881030f92 0xf9c1878053042d)) (q (w 0xfcc2858977079a 0x121c4664053874e 0x16fc2b780530f8e 0x1f43c9847d0b72) (w 0xd0c3eb84d10b9a 0x40c3ec87cf0fa6 0xba61d589c080a7 0x1f6417480530f95)))))))) (q (q (q (q (q (q (q (w 0x161c2b540538206 0x13a411481cb154a 0xf9c54e85470a96 0x40e1d383f50a16) (w 0xc541d78229042d 0xd0e2b685050a0e 0x1b2c38285cb0b89 0xd0c24c84bb0d4e)) (q (w 0x133c22087c906f2 0x121c1ff85470a96 0x1f43c981030f8e 0x13b2081c0530f9e) (w 0x1f4081834387fe 0x13a40e5410380a6 0xf0415289770a8e 0xc6c2b585bb0776))) (q (q (w 0x40c3ec83430b0a 0x40e029807d0f26 0x4b408e8a790f85 0x85c114854a8c4f) (w 0x117418c805d0782 0xeac28587931302 0x1f402981030f96 0xc540cc87c280a7)) (q (w 0x1a3a081c2690402 0x2a543e141998d2e 0x19d607a82be8cd3 0x19a233eca930f9d) (w 0xc22334c11d0246 0x19cc352468f8c8e 0x171451684528ce7 0x1a9e23e85b88d4b)))) (q (q (q (w 0x85a365c37907b1 0x28a237ec3110456 0x1684554470380ea 0x16fc4c487058882) (w 0x1bf42b383bb074e 0x128c2b6850500c2 0x1e4c03e8053126a 0x1e4e271854680a7)) (q (w 0x243247cc9230861 0x1bcc5564a1985ce 0x47422986890dfe 0x1a263ec8755090e) (w 0x5ca37fc07502e5 0x1f5a4a0c0751282 0x40a37bc6f70b9a 0x171438486610c9e))) (q (q (w 0x6e425241038fb2 0xa3e0db828e894b 0x12a20f0c1b303c1 0x6d410b44a98372) (w 0x8660da8218842f 0x79210dc1b50435 0x6dc14841e58366 0xa360db828c8523)) (q (w 0x2372145c1b70515 0x2144ec464f836e 0x1bf60db86fc91bb 0x226a105c1ad0415) (w 0x12b426f489b8b9a 0x1606258858089bf 0x13821d1c3690745 0x12c42c144e1895a))))) (q (q (q (q (w 0x15fe258857e8b07 0x9ea13ec1af04f9 0x6bc13c427b835e 0x74e0d581d284f3) (w 0x146a28fc4af0a3d 0xdac20b451b895e 0x8260d68208882f 0xdfa0eac1ab03a9)) (q (w 0x6c424f437f86ce 0x12760d8849c893f 0x2222250c1b10941 0x173445648898912) (w 0x23560d788d4915b 0x28c2175c7b905d5 0xdac51349d986d2 0x25062478940944f))) (q (q (w 0x25424adc5cb12b5 0x177c00249519296 0x17862f080048bbf 0x122ebc5d70009) (w 0x176c00245d98bb2 0x176e30a81bc800b 0x6f230ac6170379 0x186c0de46178c32)) (q (w 0x6f630e81bc8c33 0x17121b7c66506dd 0x1ba42fe45c58e12 0x17fe34b85fe8bfb) (w 0x1a62300c6610c01 0x1bbc310461b8dde 0x188637786288c3b 0x18522ebc6f10bad)))) (q (q (q (w 0x1bc41b746158de2 0x176637085d886df 0x199a30bc6e10c2d 0x1b0c34d46298dc2) (w 0x199636186ae8cc3 0x1862002c6c30009 0x1a542ef46198d86 0x135634a84d48bbf)) (q (w 0x1782317c6530c5d 0x6cc00945e18ca6 0x70e0e180128367 0x4a0dcc1b90025) (w 0x6dc00941b5836a 0x7060e08012836f 0x4a329c7730025 0x1edc00946678f56))) (q (q (w 0x1a5e3d980128d2b 0x4a34cc7bb0025 0x2c0e540138f5e 0x3e00781ca8017) (w 0x127a008c0110395 0xdb424e41cb86da 0x127e1b684a0893b 0x12720e5c4ab0395)) (q (w 0x12ac24f449d8956 0x12862e588d8893f 0x2a3234dc48d13c9 0x252425d46af891a) (w 0x14c2038a008d87 0x1ba62e587d88dc3 0x13b42a385a10d4e 0x1b8437b87d307fe)))))) (q (q (q (q (q (w 0x1f2454087c706f2 0x1b863e7807d1436 0x159435381030a0d 0x40e029807d0ac6) (w 0x11fc3aa86690d49 0xb343e0456588ce 0x16740e682cf05ba 0xd0c3e946ef897a)) (q (w 0x27ac44786ef09a2 0x10f43eb873511fa 0x12643e784410886 0x40c029807d0ad2) (w 0x13b433e87d68207 0x157c28283b90882 0x40c029807d0ade 0xe9c46e83e68207))) (q (q (w 0x12243e3877507e6 0x110c52c4343890e 0x1bc61b883e28ddf 0x14c20e83430205) (w 0xffc22084ec8207 0x1b8408186f70fa6 0xf82081c7cb00fa 0x23a422b843902d6)) (q (w 0x23f452089371236 0x23e444d434394aa 0x1c4c03a8a888dc3 0xfb4200830b07be) (w 0x29041e688f111d2 0x1f0c10b822d14aa 0x80402e81170632 0xeac285847108c6)))) (q (q (q (w 0x157c35387d90b96 0x141450f8a150f8e 0x10641d587c91502 0x40e029807d0206) (w 0x13340e481df0515 0xc542108387042e 0x2302116c0cf036e 0x1d5437680750cd2)) (q (w 0x68c2cb87130eea 0x112426781a7033a 0x60c3e384871552 0x93444a47098fae) (w 0x133c0ef854b1346 0x6d426384cd1176 0x1f5c384841d0876 0x8b42b4856f0e0a))) (q (q (w 0xee403084970306 0xeac3e583bb074e 0x128c2828053126a 0x10820efc10300fa) (w 0x1c2606781b7070e 0x1c143b9c5cf0fad 0xe9c0ef822d0ad2 0x24d403080530756)) (q (w 0x40c03e84a30a0a 0x1f61cd86ca80a7 0x1a9c3ec41038f8e 0x134429e85110a26) (w 0xc220efc0530fa2 0x48c54f422d91e2 0x14c25285668d97 0x1eae1a985988e0b))))) (q (q (q (q (w 0x24ac371853f0b5e 0x290452a88a512ea 0x3c00581b68f5f 0x1dd40968a248f67) (w 0x60c0d1819b0e6a 0xffc0ef87d28f6f 0x11fc24b81df87da 0x25d447886cb0eaa)) (q (w 0x2a523ddca4114aa 0x225616e88c501c6 0x1f2c24389530f8d 0xa1444a87c09183) (w 0xf0c24b489584d2 0x11f447cc6a711b3 0x22543e187bb0fb2 0x10ec22187351182))) (q (q (w 0x33c21082690f96 0xd7c4db87d88f77 0x1dd40cd8755146a 0x1f044d188c501c6) (w 0x22562e2865f0306 0xe641cd83e50f8d 0x4b40b9845700da 0x26de191835e9293)) (q (w 0x1dd40cd875505ce 0x225414287c31292 0x17142f481990cbe 0x22560c18269113e) (w 0x27963ba88dd07d1 0x225424384890f8e 0x110c24a84930e6a 0x33c21087bb0876)))) (q (q (q (w 0x14c3e884a50ad2 0x1c1420387cf0f96 0xdc44a487748f77 0x1f242248431033a) (w 0x1eec3eb48958306 0xfb41f981028f77 0x1d5423f87b7092e 0x23a42f488f10d96)) (q (w 0x40e520889f14aa 0x1c1450fc4410d09 0x1c1602984a50f76 0x1a9a3ddc3c70a95) (w 0x1f643e98a2d8a5a 0x28de2e385cd1463 0x159c51b8a1f0fad 0x1c1602984a50e0a))) (q (q (w 0xfcc33e84870f8d 0xb9c1b14a1f87fe 0x1cd40cf8877146f 0x1bb422187750cbe) (w 0x19f444d8a1b0912 0x60c3e587cf0fa6 0x296629684ec948b 0x11f450f8497148a)) (q (w 0x15bc02984a51312 0x29163e587050fae 0x29e626b84d9115d 0x6f41d0851709ed) (w 0x12e41bb84d5144e 0x10240f582d303a2 0x10d446282c3086e 0x190414287c101d2))))))) (q (q (q (q (q (q (w 0x17143e186b51516 0x1cd40818a55113e 0x110422387c91436 0x1f143e6856d04d2) (w 0x1f2c3e784a50f22 0x16143ec80530fa2 0x16c2081c705148a 0x119c23f82d39532)) (q (w 0x291645286548973 0x229a364c6c90a81 0x268c3ba859b0912 0x15bc3eb83450692) (w 0x2302542c7cb0e0a 0x1bcc4528a1b0876 0x124c23e87d90972 0x23061a687748973))) (q (q (w 0x22544d1843b1292 0x24dc2f48a8b0b36 0x229452a889f0dc6 0x22560c187d7080e) (w 0x1f1c20e843b13c9 0x22542438a1b0912 0x2a143e184b9092e 0x1f443e587d7143e)) (q (w 0x1c14081856f00a6 0x1dd41a687c08973 0x10d407280e9112b 0x252639a889f1516) (w 0x110422387c91436 0x40e08184070972 0xc2c22a84f50b69 0x12e647889371256)))) (q (q (q (w 0x1dcc2dac5850dd1 0x2a162ef863693cb 0x40e38289e50205 0x5240ce8a190e69) (w 0x16fc18e831302aa 0x15b406587d71312 0x1c160c185670ade 0x1f0c4f2c3250611)) (q (w 0x17a451287750286 0x1cd452a889f11e2 0x111c3ec87c9142a 0x60c38285850882) (w 0xe941de83b9092e 0x117408b8269075a 0x12944c085670ada 0xeb4231470588e2))) (q (q (w 0xee418b84629433 0x245421a4a8d88e2 0x11240ce877501ea 0x1f0454684971346) (w 0x101c2388269050a 0x1f5c08184190f92 0x1f1c1bc86e0922b 0x1f3c1ff83f30fa6)) (q (w 0x166c49184348dc3 0x1f044d180f51247 0x11240ce8775068a 0x15a42b786e1092e) (w 0x101c23884a5122a 0x14c38284190f92 0x240a370c7d70206 0x1b844a58a150286))))) (q (q (q (q (w 0x14c382841908e2 0x46c18446e18206 0x1d54546c323122b 0x11240ce81a30eea) (w 0x15a40ef8269092e 0x1b143eb8471094a 0x1f0c52a88f1114a 0x14c38284190dc2)) (q (w 0xe3a0efc7cf0206 0xffc3e386e1874a 0x15bc218867d06f2 0x101c44f8a8b03be) (w 0x1c143e784190f92 0x77e02987d70206 0x2a4e24b819d0891 0x77c4a58a1507e6))) (q (q (w 0x14c382841908e2 0x29d43e341df8206 0x23741f24a7587e6 0x3943e38775074a) (w 0x10c421a837106f2 0x1b8253aca7512e6 0x29d450a8a9587e6 0x1f240ef84470e6a)) (q (w 0x1c142038419083e 0x40e08180530f9e 0x1bdc3e941df8ee6 0x28c237bc3c307fe) (w 0x77c2da85d10b96 0x8b430541038206 0x8b608e869a83bf 0x115a2dac93f02e5)))) (q (q (q (w 0x95c2a047059272 0x28c60b98774927f 0x1f4c51e86b91481 0x21dc2a04a758fa2) (w 0x2a7e19a85e29533 0x48c2d988f508a9 0x263a552c32d08d6 0xd82556c37b06e6)) (q (w 0x22ba558c3250bce 0x292a55ac4dd09b6 0x101c3404ab788d6 0x1502340c45709ee) (w 0x126445d4ab992ea 0xf6427b83711577 0x150436286710d66 0x2af61f6840110ee))) (q (q (w 0x1bcc55fc3370b65 0x28e45254ac191da 0x16943aa896108d6 0xb9c1f889b49473) (w 0x69439a871310ee 0x1c024dac1830346 0x16943aa896108d6 0x2b0e52283628e03)) (q (w 0x69439a887705ce 0x60c3eb87010346 0x2aae24c8aaa8e03 0x125a562c4990ad9) (w 0x11fc2008ac7834a 0xd2451c87749593 0xe6c0a68aa50f86 0x19c43628a989473)))))) (q (q (q (q (q (w 0x2a6602987d10a26 0x111c32f8a1d06b9 0x125c2a08abd0d9a 0x2a241a6819b10ee) (w 0x2a641ee80750eea 0x11fc5598ac90e26 0x40c1cd8a390eaa 0x14c3e887d30a26)) (q (w 0x16cc30481729473 0xd143e1832d0312 0x19a42f686af0f82 0xd1454345ed88d6) (w 0x1abc07287c111c6 0x68c12b87750e6a 0x125c38981830336 0x17b43aa847f1592))) (q (q (w 0xf8c3e4806d06e2 0x17b61f988fb07ce 0x11ac3348ac108a9 0x19a650e8ac28c13) (w 0x1f0c3db8325110d 0x11043e48669068a 0x2b240d188770e02 0x125c0c186090eaa)) (q (w 0xfcc2f683990776 0x144c0818a390f8e 0x17b602987d10fa6 0xe641cd88fb0f8d) (w 0x12e414b827a8e03 0x177c19283090c6e 0x3cc227844d0f86 0x10dc218834501da)))) (q (q (q (w 0x1abc4788a8b0f82 0x1e443e28a55113e 0x1d5213dc3a10aa2 0x60c0c4849708fe) (w 0xdc413d429787fe 0xe641cd87c707c6 0x167213dc7750f92 0x133c1b184b99122)) (q (w 0x18de2a58547049a 0x182424b81a30ea9 0x23523dbc511078e 0xc2c18480ed040a) (w 0x195443f864502e2 0x1f0c096832506c2 0x268c16c82e1068a 0x152c31b824d05ca))) (q (q (w 0x1dd414b827b0f6e 0x1f241ff85510f9a 0x167444884a084f7 0x29342a584cf049a) (w 0x1f0c4d18497078e 0x9ec1a4834d033a 0x14c3e887d70892 0x221c444427b87fe)) (q (w 0x19a41a287c3064a 0x19a214bc73501ca 0xa5c3ba87b7869a 0x293412684970306) (w 0x9ec27184470a9a 0x9ee1ff81030f92 0x1d543e38ac914d5 0x14441de860911f6))))) (q (q (q (q (w 0xffc38080e30c6e 0x19ea14bc18d05ce 0x81c23484170bc2 0x115422b801b01be) (w 0x23b40b881730616 0xd7c32a887f0c8a 0xd143e1812d064a 0x1f140c682970f82)) (q (w 0x1c0421685510f22 0x1bba14bc2e707fe 0x195437184a1148e 0x1cd422087d705ce) (w 0xd243e188a50886 0x1f5c39a82970eea 0x1f4413d84410886 0x17b41ff810300a6))) (q (q (w 0xa5e203856a84f7 0x3740c045ed84d2 0x289c22b8435022e 0x7c03883730eea) (w 0xf741ec806d00ea 0xe6c49b86771516 0x1c4c3e38a55113e 0xfb420083f3092a)) (q (w 0x1c63e887910f9a 0xcbc19982e51321 0xd8c00d806f01da 0x19540b9817106c2) (w 0x278444f88a50bd2 0x8c41a283408303 0x16fc2a589a30b12 0x60429686370d4e)))) (q (q (q (w 0x1dd43aa8713023a 0x60c0ce81a3034e 0x1f5c2248071092e 0x14c3c887c50f9a) (w 0x9ec3ec87c908fa 0x3943138a6080e3 0x21dc3db46098306 0x1cd43048775033e)) (q (w 0x1f4c24b84470306 0xc6c2de852d0786 0x11f43e480710b0a 0xf72038c27b0fb2) (w 0x16d631380750b6a 0x2302304c2dd1161 0x18243e081970b6a 0x15bc1cd84430e6a))) (q (q (w 0x1c4c35385bf0f8e 0xfb420083c307e6 0x1f5c23e80530fa2 0x16d613d87d900e2) (w 0x37c21384db131d 0x115c2cf80770036 0x223c0b9817108aa 0x195432c887f11da)) (q (w 0x15bc18e862706be 0x1f143e686a70b7e 0x9ec3ec847d0f22 0x1acc340459f85ce) (w 0x16dc1af865511da 0x2b122dbc511063a 0x115c27b8269080e 0x191447686b30612))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c191835f0caa 0x21fc03681728d03 0xd7c1c0865507d2 0x167c18e86270f8e) (w 0x125c0c187010b7e 0x14c3e8810305ce 0x16d422187350fae 0x1c413d87d908fa)) (q (w 0x1f041a286808b3f 0x16dc2de856f0c12 0x1f1c4da8755023a 0x167c28883bd11f6) (w 0xb9c24b81830e02 0x1cd43eb87d10206 0x1f6423e85b50886 0x14c3e9807104f6))) (q (q (w 0x67c43b8ac28b3f 0x60c3e9859f0eea 0x1cd43eb82e7092e 0x1f6423e85b50886) (w 0xd7a2cfc07104f6 0x15bc18e84cf1126 0x14b435385bf0a8e 0x60c39a82e70b3e)) (q (w 0x1f5c2da84970886 0x1c413d87d908fa 0x22ba038c0710882 0x474512427b840a) (w 0xf60fb803c8b3f 0x23520fbc4e31499 0xadc05b829309ba 0x1b8c21a88b10b2e)))) (q (q (q (w 0x16d644f8a8b114a 0x62403a80f50cb9 0x1dd43aa87c11346 0x16de0a1813d068a) (w 0x15bc18e85b50611 0x14543ec86a70b7e 0x23c436285410a26 0x16dc3e18a55114a)) (q (w 0x1f442a887cd10ee 0x1c43e5847100a6 0x1b222dac1170e26 0x16d43e445b78a26) (w 0x1f4c3e384070832 0xffc1f9845d08c6 0xfb420083b90786 0x1f5c03887cb08e2))) (q (q (w 0x18264f088848b6b 0x248422e84070869 0x28d431b8655077a 0x189e3e089a301ea) (w 0x94c17080ed11a9 0xd8451a8a4f040a 0x195445f830b0612 0x295445285c511e2)) (q (w 0xacc1a287c30236 0x1f644b086090c4e 0x1dd43e885510f9a 0x16fa313c7130eaa) (w 0x45c18e8463077a 0x60623881810c12 0x16fc272823104cd 0x1a0629685470a96))))) (q (q (q (q (w 0x1d5438986270302 0x6740d181a70eea 0x1f143e687c90892 0x1f5c08180530f22) (w 0x16d423884970306 0x29d20c0c0710f96 0x41432146278c6e 0x126431346c981fe)) (q (w 0x60c3eb87d91312 0x15bc18e890c8c4f 0x1ede35385bf0e03 0xb9c1cc83bd0c4e) (w 0x110c20c873508ba 0x14c24b81830302 0x1f5c03887cb08e2 0x4f43e141818b6a))) (q (q (w 0x28d41af8755064a 0x258409987748b6b 0x45c0cb8361144a 0x189c22387348c4f) (w 0x1504366865f117e 0x118c3e989e10a26 0x10041dc83ff0e26 0x1f6423887d107da)) (q (w 0x66c4b086088c4f 0x1182443c183033e 0x289421a8117080e 0x2a2c443877501ca) (w 0x22460c1889f0bd2 0x16bc102842b115d 0xdcc192830b0b66 0xd141f187c70f86)))) (q (q (q (w 0x16d41b882df05c6 0x24ac48d86550866 0x182c306887f11e2 0x1f143e680e5144a) (w 0x118c20381170f22 0x224424b42e388ba 0xb8c334443388e2 0xef4231817b0eea)) (q (w 0x15342a3824d0a22 0x111c39a843309c6 0x11c431384970306 0x2892171c7d10fb2) (w 0x67c30444339142 0x60c08b84330eea 0x125c18e84470e6a 0xef41e185bd08c6))) (q (q (w 0xb8c18d85850a5a 0x11c40c084410f92 0x40c02980710f96 0x1c620e843e80a7) (w 0xe041f488dd01fa 0x12243e3877507e6 0x6063e58a1b090e 0xfcc22e84191429)) (q (w 0x2372171c4710772 0xe941f3845d083e 0x10fa2dac94b142a 0x190c0808627870e) (w 0xeb41d28955027e 0x16d420c898108ba 0x14c0c0847105c6 0x6062e880538206)))))) (q (q (q (q (q (w 0x138c2a3852d0dd1 0x173c3eb81810fa6 0x14e02986f70206 0x248a081c8f508a5) (w 0xe6c51d418181d2 0x29141af42e38a26 0x19a6288854a8b6b 0xcb409181030b61)) (q (w 0x1bec32f83648207 0x1b2c2aa845286cb 0x22041af46f78b62 0x10d430883629123) (w 0x1cd43ba82e701ca 0x6940d1819b10ee 0xf5c21846118306 0x227c54585e902e6))) (q (q (w 0x224e52a893708ae 0x2212460c27314c9 0xb9c51548e3863a 0x60616e818091eb) (w 0x248e072818b14d9 0x268e2ab8aab0b2d 0x1dd43aa811d1125 0x224e0c1819d0346)) (q (w 0x10c427b86b90d05 0x103c1cd83790936 0x226c4bc8a3c936b 0x248a4bcc5710936) (w 0x228437f492380ea 0x28e60c58a24943b 0x11bc3ba811b0dfd 0x18c4349819d04b2)))) (q (q (q (w 0x144c30a85e30e6a 0x7b411282e705c2 0xd841af85b10b5e 0x195437988bf064a) (w 0x1e443e688a50b8a 0x40a51dc5710306 0x1464457410388d6 0x50409f8642948f)) (q (w 0xb9c192890c8c87 0x29ae20787c894cb 0x2aa253ac11708c1 0xc944424a8789c6) (w 0x11ac09186f69513 0x2a662f385428def 0x2a641b04aab86c6 0x47423584529533))) (q (q (w 0x21dc51b87349567 0x16fa43bc1830346 0x248c39a4a37855e 0x1c4e0d281a30e26) (w 0x16942b8846b0d11 0xabc2c646898eaa 0x21de0d288769247 0x1cd255ec02b087d)) (q (w 0x1f2447ac44311ea 0x268a2b2c565081e 0x1b4c50f87c9081e 0x14c3ea88fd111e) (w 0x15942b8849711ea 0x23322b2c0530faa 0x15c42918547099e 0x15962b287d6919b))))) (q (q (q (q (w 0x16fa4d1c39b145d 0x2362491c5b91246 0x14c50fc92308fa 0x1f2c2b287d908fa) (w 0x2b061dd85048acb 0x1322517c399145d 0x167446b84cf039a 0x7cc26f4acb84e6)) (q (w 0x2b36296892289bf 0x146a567c5130b59 0x133c4e8451b8d7e 0x274625189888d7f) (w 0xdec21b801b07c1 0x2b4e251850495a3 0x165c2ce829b0b01 0x2b562c485688b03))) (q (q (w 0x166a56bc371098d 0x131a26fc59709be 0x141256cc5570932 0x2a256dc5230756) (w 0xc942d74add877e 0x2b3e2b88ace95bf 0x2b86231805d0a1d 0xeec5694ae3876e)) (q (w 0x2b9e32a836295cb 0x2ba623180cd0845 0x2bae23883ab155e 0x23363eb83ff1199) (w 0x23343e986110ac9 0x1f2c20787d7079e 0x1c4c3ba46118f92 0xffc24b47138336)))) (q (q (q (w 0x1d5430887d895db 0x103c3ec85710206 0x2bac3eb87c90f96 0x2b643e741038faa) (w 0x165c1b88379099e 0x2bb451d840b0862 0x246c3eb85710f92 0x112c47e888f0da6)) (q (w 0x2b7a308c7d10faa 0x15c430887d30a26 0x295449587d70faa 0x11d416946118fa2) (w 0x1f542b8861108ce 0xb4e52a892b0fae 0x115c139812d1129 0x1f2c207839b0ab6))) (q (q (w 0x2954369893705a6 0x1f2408187d111fa 0x1f5c3ec87d50ae2 0x45c48941038f86) (w 0x1282169c4610ad6 0x40a308c25505ca 0x23343ea410380a6 0x16bc288854e912b)) (q (w 0x1d544ad8353049a 0x165c45881a3099e 0x15c457681830892 0x23f444783ff0fae) (w 0x268a466ca551256 0x119c23887cb081e 0x1f2444a87d1119a 0x1a2244ac7d90faa))))))) (q (q (q (q (q (q (w 0x1f2420787d70e26 0x1c4e1bc84308d13 0x258244ac0531129 0x233624b84490346) (w 0x16bc46683b913bd 0x11c457587d10a26 0x1f5c3ec87d50ae2 0x1a243508448919b)) (q (w 0xf3c46687cb0aca 0x295449581030fb2 0x14c3ea88950fa6 0x159612881bc8207) (w 0x291c172825506b9 0x16cc2d8857d0af6 0x1f5447a81028d13 0x40e02987d70fb2))) (q (q (w 0x1184350c4070ab5 0x23361cc8462912b 0x248a489c49d0aad 0x11f450f49df8786) (w 0x15d42b24a3b8206 0x264c458836309aa 0x2a6c17384dd09b6 0x60c3c887c50f9a)) (q (w 0x197c47e888f114a 0x110c39a85658b8a 0x118c3e980cd0846 0x14441de852d08ba) (w 0x1f5c3ea81031246 0x103c44947919476 0x295a3e6c7c90892 0x40c2968547099e)))) (q (q (q (w 0xd8a081c4950fae 0x159417386ef0a72 0x223c22187350306 0x15962e2865f11fa) (w 0x1f2c3e681030fa6 0x28ec3eb87d50f22 0xfc412b85428207 0x28ec24981028ddf)) (q (w 0x26e41af410380a6 0x148c2a547919162 0x224e1e385048f9b 0x26e630b862b0415) (w 0x78423183b912d9 0x13241a680310c86 0x782321c4e3098e 0x14b42dc496d8062))) (q (q (w 0x13244b684c69477 0x104c076843892db 0x2a6e291850494af 0xc2a56cc5230a8d) (w 0x2ba422e4adf8236 0x14a44bb85be95d3 0x2bbe192835e92ef 0xd82578c13708c1)) (q (w 0xeac52d4af3864a 0x176c310820894b7 0x23f436985568c43 0x2bde03a865c95eb) (w 0x153c1bc849b13a9 0x256c321824d0f9e 0x27ac0cd8755110e 0x60c3ec87d111fa))))) (q (q (q (q (w 0x2602321c103092e 0x5c421a8117080e 0x190c443c77501ca 0xee41de84970306) (w 0x111c39a847115d2 0x227c54585e90952 0x11043e487cb15d6 0x131a321c7d50206)) (q (w 0x28441b049d5899e 0x221c0c1819f0c12 0x16fc0c185a1063a 0xee41de84970b72) (w 0x17a4545864315d2 0x1cd4452889f0caa 0x110422384710f92 0x16e2304c1030f96))) (q (q (w 0xcfc2df46438a4e 0x28465588542910f 0x2522389c40f0e25 0x11043e4840f088e) (w 0x18243ea81031293 0x18261ff8ad88207 0x152a558c9730e25 0x107c2b64ad987da)) (q (w 0x2bee23b831a95f3 0x5c257ec2370b79 0xef422e4aff81c6 0x22cc25d4b01878e) (w 0x2c16296831a9607 0x1a142b34b0788ee 0x40e02981028d0b 0x1bda584c3990de1)))) (q (q (q (w 0x2c2422846f7865a 0x2c2e49088ed0862 0x85a586c381098d 0x23745184b0f861e) (w 0xe9457448dd80da 0x85a588c4771463 0x18543184b13845e 0x9542f1425984b2)) (q (w 0x2c5623c84628c63 0x248a58bc3a711f5 0x1641f34b198a4e 0x2c6e1da850f00b3) (w 0x2c761d883f511f5 0x23ea54dc3a71535 0xdbc3364b1f874a 0x18c6128863086df))) (q (q (w 0x19b626c81cf0979 0x5d2590c2b50b31 0xa4c46a4b2381ea 0x135436e857e964b) (w 0x28061b88a008dbb 0x1412593c4a31175 0xe9c4454b29874e 0x2cb61de85469657)) (q (w 0x2cbe1fa84e311f6 0xf8a598c43b07c5 0x12943424b33874e 0x2cde07a8888966b) (w 0x167259cc3bd09d9 0xe5425d48a7914e 0x2cf62168a309677 0x2bc259fc20709f9)))))) (q (q (q (q (q (w 0x14b42a34af1883e 0x2d0e54586d49683 0x1dd25a2c3a508b9 0x45c46e8173027e) (w 0x7d40f048dd80da 0x2d1e2a387d283eb 0x23725a4c3bd07c5 0x103c21a48a19142)) (q (w 0xe04535845691bb 0x29ae1f383e90732 0x28061f4840f1401 0x19f25a5c40f0861) (w 0x15c44864b4d8ae2 0xe0431b867c969f 0x1f5c22482e70ae2 0xef402987d50e6a))) (q (q (w 0x1f1c1f983e707d2 0x184c3e44b518206 0xfa41b88b510882 0x184e08187c707e6) (w 0x29b6072840f14d9 0x1f2422088f50fad 0x14c3ea48f594da 0x184c03688f516a3)) (q (w 0x254247ac7350f96 0x1f241f180e506e2 0x25463ba8441074a 0xc943e1813d1205) (w 0x25443eb82e7169e 0x68c39a819b0306 0x1b45a883f3092e 0x68c3ba88f50c26)))) (q (q (q (w 0xfcc24b81830336 0x184e3ec81030f8e 0x184a3e1c8a5135d 0x24e421c461388fe) (w 0x25cc5a5495188a2 0xf8c1d384a892e7 0x13b45a649af9176 0xfcc22083810fae)) (q (w 0x1f225a6c1030f8e 0xf1c1b88b4d12e6 0x1f1c1f9849712a6 0x25ce3ec87cb0206) (w 0xfcc33e8381135d 0x19f63eb81030f8e 0x294529817d14a1 0x28bc2a584cd080e))) (q (q (w 0xe9c1de8b390952 0x29fa0bec3e907c6 0x19f40be8b4d0a22 0xfcc22087d70ae2) (w 0x11ac2a881030f8e 0x184c3aa87d90f96 0x23d4551417d92e6 0x152c22389e11402)) (q (w 0x15c412685110fae 0x25842d883610b66 0x103c58586550de6 0x1f1c1f9817d0f92) (w 0x1f643e5846b0206 0x25cc0c186130eaa 0x10ec450845e82fb 0x125c1f183e70306))))) (q (q (q (q (w 0x1f1c1f98471074a 0x11c451846138206 0x40c3e386130cfb 0x5f65a8817d0aa2) (w 0x184e220847115d1 0x5f447ac47d1631 0x2a0a4b9c7d51292 0x29ac1b887cf0936)) (q (w 0x40c3e383f307d2 0x6742b28448935f 0x5f423e84970fae 0x159608187c707e6) (w 0x4740b9806d135d 0x21dc3aa85650eea 0xfcc23e84970306 0x1f4c0be81030f8e))) (q (q (w 0x6642e288bf0cbe 0x1f444a487d7113e 0x15963ea87cb12e6 0x9342d088e30b81) (w 0x125c2a585470306 0x5f41f9847d0a5a 0x18da3aac1030f8e 0xfcc221873505ce)) (q (w 0x16342e048778306 0x69c13381c90462 0x151c0ff88770892 0x11f429684970a96) (w 0x40c3e3817d07e6 0x14c2b287550fae 0x10ec45083e48acb 0xe944828ae908ba)))) (q (q (q (w 0x159423984970306 0x40c3e383f302fa 0x5f6374810380a6 0x190a2b2c47d092d) (w 0x1f4a321c5a10926 0x1b0a374c1030ba2 0x1f441bc87130936 0x133c27186430f9e)) (q (w 0x14b43e487d50a8e 0x1f2c2b2844100a6 0x16242de46438f8e 0x40c32187728eab) (w 0x1ba41ff86e902fa 0x151c2d085b88c87 0x17443e986e98a5a 0x190c081847d07e6))) (q (q (w 0x5f6081877302fa 0x16e42d085d1168d 0x11040298ae9077a 0x5f42e587d908e6) (w 0x14c56646438206 0x190c3b947d188e6 0xee457446438206 0x1f4a43bc4410ee7)) (q (w 0x21dc3eb87d10b9a 0x1f64239864300a6 0x40e0be81030b96 0x1fba0bec12308a5) (w 0x95c3f5464385ce 0x21de19b87f08fa3 0x2342450c32d0b65 0x137452348e38706)))))))) (q (q (q (q (q (q (q (w 0x179c4f4494989b6 0x49409485e08bcf 0xb84198835e92e7 0xd7c14d85b0935f) (w 0x267c5794a018662 0x4ac2ef499f864a 0xb7c1af4a2f824e 0x100c4a24a6b863e)) (q (w 0x4400787968807 0x11f443b8756928b 0x9040fa487788fe 0x2c4a241f58052) (w 0x2a0e15285bc928b 0x2a8e23180cd08b9 0x13224a7c0e5129d 0xc945a74b0b83ae))) (q (q (w 0x2b662888ad89633 0x1c4a046c08d07d1 0x10c2382c40f0e0a 0x125a389c4571272) (w 0x7f401f493987f6 0x57a054c0a9015a 0x16fa060c15b0182 0x7920afc231046a)) (q (w 0x161c2b441e583f2 0x8c42a54b478502 0x4742448172969b 0xe0c03f83e896a3) (w 0x2d5623b846096a7 0x1aa5abc1cd0999 0x90c2a54b598466 0x2d76139855896b7)))) (q (q (q (w 0x2d7e0e2825b12dd 0x27162e182d71389 0xb5c5114b618646 0x2d8e48883629447) (w 0xa2a5b2c0c9036d 0x2d9e2b685670552 0xd7a5b4c5170b5d 0x170c19182d71222)) (q (w 0x2dae20c856c9223 0x10642b382a90ad9 0x2db4145856c96db 0x170c5114b6d8832) (w 0x95c2f38af29447 0x13340fc81e08bcf 0x64c4884b6f898e 0xc8c0ca83609223))) (q (q (w 0x2dce0cb889696e3 0x14125bac08912f5 0x1332589c50f1626 0x281c1f34b778702) (w 0x16f41e385ba940f 0x2dee24d855696f3 0xdfa5bec5110a15 0x26c21b7c36706de)) (q (w 0x9cc15e437f9156 0xe0445e89ec9157 0x27b621d88d0917b 0x2dfe1b684ab1321) (w 0x13325c0c3250f35 0x2df2015c0290056 0xfb42a04b7d8402 0x9ac19483069707))))) (q (q (q (q (w 0x2e1623f84968653 0xeec24b4b8787e6 0x211c2b8884a9713 0x2e361398b609717) (w 0x286e473834f1435 0xa2a5c7c49b0ab1 0xeec152850d0622 0x33c29385b90b76)) (q (w 0x14362c285690ace 0x2e4628383bd0a1d 0x20043c4870310dd 0x1e3a381c8270e4e) (w 0xfc412b89411422 0x10cc3854a118ba2 0x1744508870f0e3a 0x20b412b899e8867))) (q (q (w 0x174448584330e36 0x25061f889408867 0x10cc3fa87170ef2 0x125c08b81830e06) (w 0xfc48584630156 0x13341b883870e12 0x2a7401581dd069e 0x80413481b5042e)) (q (w 0xc5414581c9038e 0x10ec1c5403f819e 0x1c1098b1b16de 0xfc0d181148867) (w 0x9401782a70c9e 0x1c2423181490476 0xd3c0da81dd099a 0xc5414581c9042e)))) (q (q (q (w 0x148c2758433019e 0xf1c1e183bd0796 0x2e4418a828b038e 0x13aa017c4cf019e) (w 0x8ec122854b099a 0xee434282170876 0xbc28283ab075e 0x193c0e381c90b46)) (q (w 0x14345c883150516 0xbe2b48567019e 0x10d201fc37907bd 0xeac4f7431581ea) (w 0x1df408d875c87bf 0x46c3b444338fea 0x21ba275c8010f12 0xf82381c5cb0ba2))) (q (q (w 0x267e413885b06f2 0x17444984630d09 0x273c2e249ef80c2 0x177c31649cf864a) (w 0x1e6a5c9c2091423 0x1e6e008800f0016 0x44005800f0ca5 0x11ac1b289e2972b)) (q (w 0x15a21b2c337032a 0xf0c2a642ad855a 0x128c2664b978a92 0x2e6e25184c89733) (w 0x16e24e9c88f13a5 0x14bc5af4afd95fa 0x834294850696bf 0x2e7e2908548973b)))))) (q (q (q (q (q (w 0x279a5d0c39b07b1 0x25f42ad4ba3883a 0x2e9e4eb8828974b 0x1ca25d4c57110c9) (w 0x16ea5d5c72d0ae2 0x126c3f34bad8b0a 0x289e1ce8a26975f 0x16f214bc56f052d)) (q (w 0x8bc5ca4bb1878e 0x97c12d8b949767 0xedc09d8462976b 0x2ee6268853e976f) (w 0x26ea5ddc43f1215 0x16fa51bc521146e 0x138c2a44bbd8782 0x28b62d08a2c977f))) (q (q (w 0x2d0651683c11681 0xffc2a68bb50ee9 0xaac2d14bb5945a 0x2d045da858b0b7a) (w 0xe6c22a42ab945a 0x4f609e8460945b 0x290a339c6730975 0x16f2521c5c90a26)) (q (w 0x110c3984b41867a 0xa1c3bb88b105ba 0x1e041d784870ca6 0x17342938a5b15a6) (w 0x159c2b7878d1312 0x2c4a5dac4a30ada 0x7640eb828b001a 0x15b42c388d3172a)))) (q (q (q (w 0x194a0ecc4a30ace 0x27be067856313de 0x161c5ca81d70ee9 0x2e440ec89ef0ad2) (w 0xe9c569852b0946 0x159c4f7856883b3 0x16840ec84c88a57 0xe141c084a30a56)) (q (w 0x13220ecc4a31722 0x1bd42d6452b89ce 0x239c0ae875108d6 0x1dfc20f80cd0f02) (w 0x2c6c32945ad880e 0x164415785ac8deb 0x107c06286850ade 0x149c3c789890dea))) (q (q (w 0x14441e383cb0786 0xe9c3c48ad30b9a 0x7643c684a31536 0x3161b88381070a) (w 0x1e240628bb50ef9 0x75c26484e50716 0x3142518b95042e 0x16fc4c441d980c2)) (q (w 0x7641158ae50b5b 0x128c00480cf0506 0x8c45ca41d98a02 0x1bd627285bf0a96) (w 0x13bc0e2834b042d 0x1a142c4828b0dea 0x2b941dc87091312 0x194c1c38aa90a02))))) (q (q (q (q (w 0x128c062806103b2 0x1c242d641d98756 0x76418883ab15ca 0x76603085010946) (w 0xc461c580090841 0x16b61c3841d0ca5 0x16b437ac3ab0621 0x128c03081d90ada)) (q (w 0xedc32941d9818a 0x7645c84709883e 0x10ec4c441d98946 0x314003838b0a4e) (w 0x27be25181d915a6 0x16b458dc5271311 0x2ed60ec8ad30946 0x2ed425183111635))) (q (q (w 0x76456980c513de 0x1c3c1f8870693df 0x17340ff84070156 0x149c3c484ef1312) (w 0x9456d83cb0786 0x2aa41c584cf0056 0x1df41b8877f1216 0x2b4c288878d018a)) (q (w 0x964f784a303b2 0x94232805d1769 0x128c0ec850f13de 0x2b4c2738bb2804b) (w 0x16b437a8aa91722 0x942c380c50946 0x75c46982168057 0x2e5427384c90062)))) (q (q (q (w 0x194a055c0250946 0x13244b68031050e 0x2ac0e2820d0b42 0x15b401285871722) (w 0xba015c02b0946 0x128c055c56904fe 0xd2c37a8b1283b3 0x159c2b480cf0516)) (q (w 0xa1401744658946 0x15a42d681d908ca 0x314251802b0ace 0x84c3ba4025804a) (w 0xbe2518b908057 0x13ba012c0250056 0x15a42c3802b8a46 0x2b4c5b78b9504fe))) (q (q (w 0x1c0308213041e 0x226425184cd03f2 0x77432940c5804a 0x159c2b48217019e) (w 0x85a0ecc587168e 0x33c140865303ba 0xaa142c5670ad2 0x7e41178b9503b2)) (q (w 0x9444c84a3099a 0xd1410b4465818a 0x68c0ac45ad83b6 0x114409184670ea2) (w 0xb642cc46f588ae 0x1cc437a868d111e 0x1e043bf88e70302 0x194c384841d019a))))))) (q (q (q (q (q (q (w 0x1ddc3ba81dd1196 0x1e3c20385c70b5a 0xabc15885891312 0x764142878d0ade) (w 0x133c25184cd0392 0xe6406280251132 0x1dd2062c46515a6 0x7e40628b95041a)) (q (w 0x9444c84a3099a 0x22ba012c4a31722 0xf9a01bc039006e 0x22d452040398762) (w 0x33c14740c58936 0xf9a0c0c2a90ac6 0x943c541d987e6 0x23745a1855c841b))) (q (q (w 0x61457f4285881e 0xac6317866e851f 0x11961a2834d0ef1 0x17da266c5270b7d) (w 0xf0c285456388ea 0x2ef2317c4970772 0x11c4506466f8786 0x1bd62168a1a8d1b)) (q (w 0x27a2383c5cb15e5 0x443d947098b92 0x22d62e389a68f67 0xc52465c5c913c5) (w 0x121446e4315891a 0x23762438a4a91a7 0x2aca03ec48700f9 0x123c37f496d8912)))) (q (q (q (w 0x269e2438ab68dff 0x295a467c489119d 0x6142cf49e3891a 0x26be2e389ae8b3f) (w 0x2dfa4f4c48d1645 0x12c436e49ef8362 0x286e2438ab08dbb 0x2e4a2f3c5d10bcd)) (q (w 0x64c5c64a4b835a 0x2ac60c98b6094af 0x28aa45bc5cd116d 0x122c5684a2b8b8e) (w 0x18f62e5863c9567 0x1c12523c4af148d 0x12143894705890e 0x254624289508e27))) (q (q (w 0x28024a4c4ad1291 0x12245364a018b96 0x29e62568a7894db 0xb324a7c48d129d) (w 0x17441b245ad8b5a 0xd0e247834286cb 0x18da3d7c5c70f5d 0x173c52446378b9e)) (q (w 0x24400380929493 0x41c00481088123 0x41e2428b4a8127 0x268a084c5cd159d) (w 0x172c54449a3890e 0x273e2e589ce9513 0x26d21b2c25706c9 0x17cc03d49b58916))))) (q (q (q (q (w 0x16442b445f38bb2 0x9e0138abc956f 0x18f255ec3b11119 0x128c5534acf866e) (w 0x126c25e4aa79132 0x2bce1d88a0695a3 0x79257fc515115d 0x127a018c031098a)) (q (w 0xde443044c58d3e 0x1844cd4b1b905a 0xdc41cc87129647 0x13bc2644b4387ce) (w 0x21842688874968f 0x141403082169697 0x188c0e94b618a0e 0x2174268887096ff))) (q (q (w 0x2e4e1a085bc971b 0x2c00780110d31 0x20e42b8883c9767 0x2f061cd84fc976b) (w 0x2c00780110371 0x1ca41f888289787 0x21bc2b8886a978b 0x1db42358848978f)) (q (w 0x2f2e10f86209793 0x1fba328c6190ca1 0x12541c74bcd8ae2 0x2f462688598979f) (w 0x232a5e9c4190acd 0x25d43844bd5866e 0x2f6630a8b7e97af 0x29f62e38a7d1169)))) (q (q (q (w 0x1bcc22982970b61 0xa5e44f88a50332 0x1df2334c6690b5d 0x943c34bdb86f2) (w 0x165a5eec78b004b 0xafa5efc5c71292 0xbcc5e14be184e6 0x11c43a042ef85de)) (q (w 0xd3c39a42f38912 0x2d8a179c2f30e62 0x95c54c4b638b86 0x2a662e18195066e) (w 0x6d2461c0751185 0x1d825f1c0110016 0x5cc4678be58236 0x2fa62c285a297cf))) (q (q (w 0x1cfa5f2c12d17c9 0x1d425f5c0f501c6 0x1df25f6c123025a 0x1d625f7c4870912) (w 0x3943f04bf1823a 0x15325f9cbeb0e6e 0x10644c04bf587fa 0x2fe61f989f097ef)) (q (w 0xb025fdc5c91481 0x46c1474bfd81ea 0xb5c0c6835e97ff 0xc24026820a9803) (w 0xa6c0de4c03860e 0x21b2602c4b103d6 0xa2a603c5d10b9e 0xb645614c09801a)))))) (q (q (q (w 0x1f845f988c09587 0x302e2e585b29183 0x1b7a54fc331153d 0x303614d857f0c62) (w 0x8460181bb03a9 0x18e45f082731156 0x840ea4c0f8c8a 0x8142bd8ab49823)) (q (w 0x13e42d788db0a7e 0x196c359892b12ea 0xc9425086550cae 0x16542d748db8a26) (w 0x16a429f45958a7e 0x107c4e34ab58b32 0x1fe03f897a9827 0x2a8a60ac6b909f1))) (q (q (w 0xec454e4c178762 0x306e09485d29833 0x2a22323c5cb0c8d 0x14040c1896f049a) (w 0x11d408b84630bee 0x191c185812d105e 0x1f0a60ec201064a 0x138c2d14c1f8b96)) (q (w 0x308e540890a9843 0x20ec4938bb50b35 0x2ed622385cb0b4a 0x300439f8649111e) (w 0x9cc18386450caa 0x1f8419285cb1072 0x14ae0eb852a984b 0xc278946))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(18,1094501713648107550),(19,118211594018951),(21,1117023015488266408),(23,133606435250346),(24,128106460790951),(26,46525008256857432120329658076886081546),(27,2028448954240961669483032337326089),(28,1058466322915647630),(30,91818885718150),(31,100949106390486919353589774),(41,1990830),(44,936862535503929483),(56,1094492920239800467),(62,100949254004974105169363023),(63,1040445877024596103),(70,936862535235526815),(71,62871780463815627174445190),(72,927837191354318991),(73,963870386419859607),(84,62871485144761566481203340),(85,9187577560622870315189),(96,8117414157133615882380),(98,38689869460746878073749542),(104,16616688732438838669006218255830958086),(129,1425502),(131,1540294300586926150),(132,114852565094406983399596124),(158,990912328639144093),(175,139102986313901),(190,104575551798932480008347677),(192,134704335896755),(200,1117012568180719711),(204,3514715),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(229,194621209362531),(233,1324087979945549830),(234,1324114368224616454),(236,13893189774),(239,1292566082363998234),(240,819750800968704134),(241,1035927981531660455),(242,1049465169229701254),(250,100067437764751),(251,1121528813870358736),(260,1342104577746755594),(261,1342130966025822218),(262,1058472916629209118),(267,837765199746654346),(268,1053944579064430763),(269,1053944578930204810),(278,86441553801710807428620317),(300,277328793864097631546246447120),(316,11289668611578937106450),(317,17780452892579304667063722362439794722),(318,11289920815357093109778),(322,34760233299147434435690518),(325,837769598330101906),(326,1089973376620331187),(327,86441664338046867269173273),(328,1089973376620322962),(331,4929066279031579845472555744329754),(337,833265998635532440),(341,1139547611096924190),(342,9298276039463032791218),(344,2711851),(361,777500098112323837167787278395),(369,21270183513565901537836806884918157372),(372,139103993290962),(373,614054529363309102598229131288),(375,1121521114201645228),(377,121506236194840),(380,1914089222441615402),(385,7505387856700126030729720984199195),(392,981902380672598215),(394,1540278906819895327),(397,1139547611231781084),(404,11585118260682304167978),(417,316940156329556390618482655263),(434,37783101309053011734274065),(439,30226318708691661895557126),(447,13245307242607689850936),(455,1035945575999725770),(465,1486246156383641610),(495,15772377242),(513,139104395591825),(523,12470512451469814947858),(537,7600896314770914394139),(562,12281397278),(590,194620672491619),(591,194621209395299),(592,1441220604195176496),(594,15705358563),(595,16242229475),(596,16242262243),(604,1445725857251131448),(610,224308023345251),(614,139103993299132),(618,1824012830304174146),(623,931039717589282765553613455432),(624,13282196226605859799080),(629,8855274911783164182555),(630,1117025214578606288),(644,129207784579242),(646,9335174031210683580598),(653,1783487032405606444),(654,307042076882518938999410982946),(655,1639378441600868396),(661,1121523315976298665),(689,120407261946010),(690,16980246688),(703,13724918087124272185396),(704,931043344366755122988932989012),(705,13724936103172250435636),(714,63145794043468081231188187460934246448),(719,10551947485558790660121),(726,571983915489858026226276548746),(730,576512433376919584),(731,38690238422652149052342320),(738,28992077918),(745,14351864145614343323654),(746,13651153631026661179442),(747,14499438098204019736582),(748,14647012050793696149510),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3449143),(755,37783101309046964621672465),(756,3514655),(757,3547451),(758,134156726722611),(759,2269453),(761,193138594659002634868287946758),(763,120960977207450),(766,3449113),(767,3514649),(768,3547417),(772,16175161576),(776,11806479223655571611689),(777,136905439797450),(778,14499591230488700059682),(779,14647165183078376472610),(780,14794739135668052885538),(781,3187043),(782,3186983),(783,100066228912182),(784,247605539200120032794440384522),(787,1040449725516660871),(788,1787984033285210178),(791,129207381606560),(792,15089945614031377539106),(793,3186995),(795,8892393607397393236000),(796,3383607),(798,4612208486565724749856),(800,3547447),(801,1116992766971658265),(802,3383611),(803,21140316254),(807,837771247731761298),(808,11695686131284848214050),(809,711649014735487006),(814,316941061880069820791631560718),(815,3547457),(816,3285347),(817,13208413754460270772294),(818,3285353),(819,1035908187906162790),(820,940907275312159028905834872892),(821,1837523629186285634),(822,13208413748962376736809),(823,16980254908),(824,3383631),(825,1508763056686776390),(826,11437373169657520209951),(827,3514703),(830,133055605555407),(832,76473450461721297465753744),(834,1099011914909565142),(836,4237577170420660731499775367793933014593404962),(837,2842911),(838,995408779561132086),(839,4722789854223926706202),(840,30226576990133590128345116),(842,1089951383434608754),(843,1080944184179867760),(844,1116972981198831736),(845,10551929453568162258970),(848,1666447868389384242),(850,4722789871818260496410),(851,16980541676),(855,576508585757302815),(857,3383659),(858,3416427),(860,3481963),(863,132505110683753),(865,1544791853705740358),(868,968374536876777610),(869,11585118278274758623261),(871,1670905838619754552),(872,3416435),(873,3449203),(878,36272091640008665117245492),(880,1035948325181456591),(883,1896085819988279352),(884,1139547611097432272),(887,13577380161131920351249),(888,114363102478407),(890,14630510679),(891,63145348290971402350547985950191345693),(894,851278747542053002),(895,10551893412126692425745),(896,1103485820675227680),(897,16913399937),(898,34760417753075173089165338),(899,1441220604195110944),(900,13577366650333239574576),(905,3357699279667662995482),(938,1139544311153000629),(953,1089992070801309905),(968,792358097817877920942007975968),(969,1121528814205984976),(971,819735405792378934),(973,837768498281513018),(975,927821796849270862),(977,963869287847886934),(979,981864992377716826),(981,113643749955257345633656881),(983,37783396497502685851615326),(985,98968060395688),(987,9335115471763492241440),(989,132505983910064),(991,1135006073687965820),(993,4722911480553876996152),(998,132506923434160),(1000,1080963969751326737),(1083,121508249182262),(1084,196819561537571),(1085,1612398074985767010),(1086,3383655),(1087,3383583),(1088,2629919),(1089,11843233051280771596310),(1090,576512433376854048),(1091,1139540462862180509),(1092,10551947470165694996502),(1093,113813010653326),(1094,113813010899089),(1095,3449209),(1096,1292603465826500640),(1097,129207784677578),(1098,111833755868118619438080050),(1099,11806425166162566578193),(1100,1094503917638443206),(1101,1693419988130340967),(1102,8486484160886587252763),(1103,28723642462),(1104,114852675792881974466011165),(1105,4722789838828884639758),(1106,27717009502),(1107,576527279736995896),(1108,3088695),(1109,11437499272096421175334),(1110,4464634545523806453830),(1111,247613397955916374972330999842),(1112,576527280542302264),(1113,3481959),(1114,14020088512500852293692),(1115,544999334170386526),(1116,1058466873409683663),(1117,1117024664487215302),(1118,127008023109774),(1119,3547423),(1120,291311949104438445937776634143054097539098),(1121,316941063171481532383222816785),(1122,4722789852024635015190),(1123,1080949679992578107),(1124,792347517355773034457127649312),(1125,14020088508102268911676),(1126,120960977158219),(1127,10551947470165694996494),(1128,13893157006),(1129,1540294300586926102),(1130,282280554095039643588122443794),(1131,1396182408629731366),(1132,15906603168),(1133,1427417853996285963771478041602051866234322978),(1134,104576031414278396255133725),(1135,2629947),(1136,1139547611231568050),(1137,118211392684167),(1138,963850593868234838),(1139,119861130018911),(1140,3481935),(1141,138549069357086),(1142,3383643),(1143,2842939),(1144,3416379),(1145,2580767),(1146,139104865894635),(1147,1134987379708313724),(1148,139104597278880),(1149,1040449725382910154),(1150,28186771550),(1151,14765645984),(1152,16980238496),(1153,120960977592474),(1154,139102919450778),(1155,1139530563230318670),(1156,119861130412127),(1157,117661569892447),(1158,544999330613231648),(1159,2629943),(1160,28714165179367012799029270),(1161,111838699131638170830815314),(1162,11584825526706189361181),(1163,120960977617105),(1164,139102919475360),(1165,3449175),(1166,2810143),(1167,28412966809682179250143254),(1168,3383639),(1169,1139547061408858332),(1170,2547999),(1171,1117010367546572857),(1172,108207347069405839422177310),(1173,3416445),(1174,819743101433790518),(1175,1747451636638875714),(1176,1062978718233223343),(1177,1139547611231699122),(1178,1094504467595583658),(1179,3416411),(1180,120960171901073),(1181,1134993976173994014),(1182,9298280537558256320614),(1183,13577380161132188794897),(1184,34155069304946488477171729),(1185,9187528005075795230806),(1186,819754099772031030),(1187,1085494517078286505),(1188,2535600816102142132265419658395682),(1189,117659422408799),(1190,114363102445728),(1191,3210048738393644539918),(1192,27808651550416138681237526),(1193,13893157024),(1194,113261375897695),(1195,990912328639307915),(1196,138548934582331),(1197,563001633689305117),(1198,1035930179346415677),(1199,1089973374874959933),(1200,138550143320125),(1201,1117012564959494239),(1202,13208413754460270542886),(1203,1117005967889727583),(1204,8633787858466026315806),(1205,8929278060856559296542),(1206,12765709898993713274909),(1207,9150670557827942449320),(1208,8486340030308973068315),(1209,123615100291544634567647238),(1210,3481969),(1211,1139539913106604205),(1212,37783396492999086157127754),(1213,1040445877024571527),(1214,3383667),(1215,3039553),(1216,14698561690),(1217,833263249520951440),(1218,3121515),(1219,3039543),(1220,1135043461848514770),(1221,316950433453554850310979813432),(1222,28714165183877209697525786),(1223,247613397955916365074981273606),(1224,2028404384168011861222355525255174),(1225,13872528070710057934904),(1226,9298275992726473170974),(1227,3088755),(1228,1117021357562339383),(1229,8486466158039661658246),(1230,136349642858551),(1231,6774919088359350094984720541106190),(1232,37782437010074333683646490),(1233,4722848418613416312911),(1234,990912328639144095),(1235,104576695564619044209549341),(1236,129207784136843),(1237,14020592919508079771708),(1238,11806492734450561318944),(1239,1441220608355901472),(1240,13872496541113814605880),(1241,1139543212648317098),(1242,34760602292582301121044559),(1243,11806492700365767835677),(1244,262473513392650549699564290058),(1245,1139544862318485724),(1246,284754923200821343185275166746),(1247,13651108582383788974135),(1248,139102919475402),(1249,1445686270402904086),(1250,28714202072861757489225750),(1251,990912328639144083),(1252,139104060407989),(1253,11585073225236054728730),(1254,66195662330929307807113371),(1255,563001634427650090),(1256,9298276039463637147858),(1257,1896150141888307256),(1258,127008761233513),(1259,9298086821201158496334),(1260,2028466290842674116885172300431366),(1261,1058466323049865370),(1262,792329383025689406004644806686),(1263,1139547061408727249),(1264,131953073455153),(1265,12618090908207934595091),(1266,1414199006430904346),(1267,8486470663288824971398),(1268,10551929453568162258958),(1269,3449191),(1270,118211661652110),(1271,29922832695026112912244742),(1272,114363102093451),(1273,14698561738),(1274,936862535503962271),(1275,851282596235452572),(1276,968389382498336903),(1277,120960239001757),(1278,120960239001743),(1279,38690238458685343312314418),(1280,14020966716625668972576),(1281,851282596168302748),(1282,936862535503847583),(1283,986402131404865678),(1284,932356186828955793),(1285,132505044336838),(1286,981897980679020598),(1287,981897978665754648),(1288,11031450212346624032774),(1289,963883579619401744),(1290,117661570023519),(1291,1080981572138434655),(1292,120960977158283),(1293,4722884453457749270607),(1294,38689094571355955815202833),(1295,1139547061408727200),(1296,139104597270716),(1297,28714017582901922745229334),(1298,10551929440923711389721),(1299,2028466291749516073564784185065478),(1300,309513421755047010233657466894),(1301,563016481593081912),(1302,104576031423286146071388186),(1303,122407096840658888262115334),(1304,1089992070801309903),(1305,232749654376493142173167042574),(1306,1441220603993653277),(1307,1139543212648267957),(1308,10551929440373620023313),(1309,139104597450972),(1310,13356005721448725102666),(1311,1121528813870252208),(1312,28455207006),(1313,4612194984016132948048),(1314,21542994014),(1315,2535581007851665260734022372622370),(1316,113650834045464184061427737),(1317,19949416044135956002979846),(1318,132506722214096),(1319,86441664356061815668711446),(1320,1040449725517127830),(1321,62871780463815627778539664),(1322,27918336094),(1323,34760122461037210118594582),(1324,1139547061341700304),(1325,139103993348315),(1326,139103993348303),(1327,1099011914909311159),(1328,4722789838828884672534),(1329,1292563883072307222),(1330,4612231017757933830169),(1331,1121523315976364201),(1332,38689094571355955815170065),(1333,11806492700365566509081),(1334,34759975013172765759053838),(1335,28412966809694823701012506),(1336,1085494518957400233),(1337,1058472370632261839),(1338,120960977616923),(1339,38689094625413994817773590),(1340,299613227610234528381664591906),(1341,4722789854223926640666),(1342,4612231017210527318076),(1343,4722929496601989464156),(1344,129208053055695),(1345,1139544860908757171),(1346,11326598117525976858630),(1347,9187564043226314358990),(1348,563001634427633696),(1349,3514711),(1350,1414162721943052317),(1351,1121529913046130869),(1352,4722789853673566847002),(1353,1117013668229939359),(1354,126458535788751),(1355,1950127361886519325),(1356,37783101295544413486030865),(1357,132506923581647),(1358,114363102478471),(1359,15089999657227509891106),(1360,132505044336775),(1361,120960977551507),(1362,316950432973840415854866948125),(1363,8966176093294126874830),(1364,1044962122311319758),(1365,38689795660247137419395104),(1366,2028456387322359815825276063072266),(1367,15772377298),(1368,28714165179373609868795926),(1369,12619077196526933065735),(1370,62481180045575623294736281731837919280),(1371,9298276039463032750258),(1372,15680308985535077679152),(1373,1117024664486985827),(1374,1058466322848276625),(1375,14020102025498287898653),(1376,129758144512221),(1377,4722911470105294929952),(1378,133604757094499),(1379,120960238985361),(1380,1286289),(1381,62480003920864785225875750683276673079),(1382,1139547061408899292),(1383,4612208486565456117789),(1384,13208386729564038815782),(1385,1094504467595583690),(1386,1139544311555596466),(1387,127558852821063),(1388,132502963200081),(1389,132506923581659),(1390,7674759853358191853704),(1391,11584825526705652490269),(1392,8670987649120252543115),(1393,1058470172011749515),(1394,1094504467595583709),(1395,1855553418979311648),(1396,1089992070801309898),(1397,133056679338198),(1398,16175038624),(1399,11806492736649853075488),(1400,1094495670428213395),(1401,1058466322848104590),(1402,4722888963654916227154),(1403,2596381185873150654672487250575377),(1404,1094498968963268755),(1405,1139547611231781083),(1406,139104597278893),(1407,18777556488058129388781529378379333666),(1408,15906595026),(1409,1914087023150121030),(1410,1139547611231822044),(1411,1139547611231822043),(1412,114363101438023),(1413,1044962122311000233),(1414,1044962122311327951),(1415,851275998628765834),(1416,1139543761330290895),(1417,8670987639222433071242),(1418,120410080518298),(1419,1058472920455184591),(1420,4612231017208178212896),(1421,9298194954321929101383),(1422,8892389116448727556303),(1423,1040451924875935951),(1424,930969599633468175430514532391),(1425,69521130766643865874161798),(1426,282280554205729115229634494482),(1427,9150679567226556440774),(1428,129758144512207),(1429,129206508986510),(1430,132506722107595),(1431,1121528813870309583),(1432,968389932321726666),(1433,129206576603334),(1434,9003105611338009493718),(1435,86441553801713007995387935),(1436,1117025214175772875),(1437,13208332681419164295238),(1438,1089992070801252439),(1439,13355924648406880313355),(1440,1139544860908757149),(1441,515045625596326953934933082138),(1442,120960977617103),(1443,9150666051479267508390),(1444,130306088231110),(1445,9298276032309361516649),(1446,1085497266528559277),(1447,4612231017208245321760),(1448,10551947455322220896270),(1449,968388282986668167),(1450,139102919475354),(1451,127008761233447),(1452,797222905616375946),(1453,1085497266528444559),(1454,13651113095330338922551),(1455,9335169526511208620205),(1456,8707921672960638042284),(1457,28714054498908068703895574),(1458,98416425255046),(1459,8966135548799832473746),(1460,114852675792886373519163437),(1461,1094498968963571890),(1462,73450582456316567458594962),(1463,8523413684433464967302),(1464,11806492700365230940177),(1465,11806425166162566520849),(1466,1040445877024710791),(1467,1040455773166624934),(1468,16980541628),(1469,13651113095330943262802),(1470,129206173147179),(1471,1765440743427858438),(1472,6862846396840845221949),(1473,13577744960948678787120),(1474,13959954589),(1475,13892845725),(1476,13960306848),(1477,9298249004114326233178),(1478,9150675058121249792105),(1479,13651113095330943262770),(1480,15772434602),(1481,76473561092627450245251228),(1482,810742502202261534),(1483,16175136944),(1484,1094503917571063974),(1485,1094503917638443174),(1486,1139539913509036205),(1487,1139543212648366256),(1488,100949253964441708053258310),(1489,73450730012249808406995078),(1490,1860050425496617010),(1491,9298248997517256466510),(1492,8929278042715825545322),(1493,9298248963432396005392),(1494,1139547611231781052),(1495,8486321992267675230262),(1496,139104597418172),(1497,1116991675178483832),(1498,113647956231777203929456726),(1499,1058466873409249419),(1500,111225898316026438285582384),(1501,7748560361343505580127),(1502,139104060317884),(1503,1121528814205984944),(1504,13355924648408021327914),(1505,124806650757288),(1506,8929151952371149840465),(1507,9298249016208954138736),(1508,9150566931049000927325),(1509,247606446115881701447854997514),(1510,9150404784419448447030),(1511,1035945575932575905),(1512,113643749955257346237980728),(1513,1099011914909573335),(1514,14020088508102268911645),(1515,15680295474736128458800),(1516,247604330274300416515931127814),(1517,7600770183740147687454),(1518,1040418382992457758),(1519,62476251402708055010567875212901515298),(1520,11437499272096421175318),(1521,810742502403670154),(1522,981870484633411611),(1523,708167594684214036332414230542),(1524,1139547611231748280),(1525,963853886832238615),(1526,711654509138894875),(1527,113260301639771),(1528,6862891406993494630427),(1529,963870386016215063),(1530,1085495067438088337),(1531,133605361377434),(1532,13892804747),(1533,233104854622302),(1534,11437373169657520111647),(1535,86441664356074460052430873),(1536,11806492700915456532505),(1537,94911671576630870917136428),(1538,14905496164052754554914),(1539,16644964481),(1540,837769598330101899),(1541,1711436585126035516),(1542,2434178864865948503441732438204450),(1543,68627440168401673764732041775039316023),(1544,1324114368224616471),(1545,1094495670428459155),(1546,1914089222441812010),(1547,1058466873409659027),(1548,1058466322915647623),(1549,963137300016918435382201303046),(1550,22655962938329062723665723403642691605007255953439),(1551,4612231016111619686456),(1552,1121530463808970936),(1553,1058472370631852127),(1554,599227663260651275778680766495),(1555,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a28dc6170a35 0x4b408d882f162a 0x17142f5830b022e 0x15a428184a31846) (w 0x8043bf83250b96 0x2b7c3af4503906a 0x307c41b8c1d0c8e 0x20d410083251066)) (q (w 0xffc3e646179076 0x128c122823b168e 0xe230bc8350c2e 0x242c47383f30492) (w 0x161c49386170c8f 0x185e41a877f038e 0x1cfa3e6c5a50b21 0x30766008adf888e))) (q (q (w 0x1f34614c8a50caa 0x185c19285cb0fc2 0x20d43bf85030c8e 0x140e100877f184a) (w 0x12cc41b8943172d 0x144c60a8bfa8c2f 0x1f3626183e88c8f 0x152a612c3f90a9a)) (q (w 0x144438e8c2b880a 0x1ae41af84f9031e 0x8ec4528a410caa 0x191c41b84990402) (w 0x126410083250b96 0x25ec03088e4985b 0x107c12483f307ce 0x249a4bdc90b11ce)))) (q (q (q (w 0x30b441b82cf1842 0x8043bf897b0c8e 0x30be27884a50932 0x15aa618c23b0c2d) (w 0x1fdc2818569185e 0x18f40c4875e985f 0x1084231846708ea 0x86c006806100ba)) (q (w 0x16942b68ab70392 0x16ba619c7f7064a 0x20dc28984f9130a 0x242c11d8249184a) (w 0x30cc24c84a5185a 0x80419285cb124e 0x140c617856f09e2 0x19a24c2c7f70efe))) (q (q (w 0x172c45286f30476 0x1b844734669864a 0x19a61ff86691216 0xfcc54e82491335) (w 0x229427d890b0732 0x144c2d786f30d66 0xc942e58669106e 0x25ec56246698402)) (q (w 0x1bcc35988a509f2 0x19a461885130b5e 0x80419285cb130a 0x30bc2b787f70a06) (w 0xd7c0b485c48cd3 0xc942e5892717c2 0x27ca0b4c7e11072 0x15744738399080e))))) (q (q (q (q (w 0x1ae424d89cf09fa 0xc1c32486d30c96 0x13224bdc201064a 0x20cc4a186170472) (w 0x68c02e81488473 0xe6447f84631546 0x13ec233890b11ce 0x1ae428988cb139e)) (q (w 0xc1c32286f30c96 0x1763fb8201064a 0x5a402e897b0471 0x179432a8c010e7e) (w 0xc1c32486450bd6 0x19a441c84a904e6 0x1f84100850309e2 0x1dfc3fb83250b96))) (q (q (w 0x5a6291893480bb 0x1d7a11cc3f914e5 0x60c0c4862f08fe 0x242c452865506be) (w 0x172c192877f0472 0x308c60f416982d2 0x20dc5c884a31066 0x5a641d892702d2)) (q (w 0x148c11cc3a70a15 0x1dfc6118c288a07 0x2b7a30bc5cb064a 0x185c41a462f85ae) (w 0x20d43f08169005e 0x18943168c0e805f 0x84075804d0bbe 0xaf45f083070612)))) (q (q (q (w 0x5a613986390c8a 0x185e29183ab0a15 0x5b65f0816d0611 0x192648583b111cd) (w 0x1cfa325c4a71721 0x19543718c01176a 0x1e8440581690cd3 0x20e43bf83250b96)) (q (w 0x18bc49341698fc2 0x192c25981690c5f 0xbe01787e1106a 0xfe42a38b5b0f99) (w 0x192e5c4888c82d3 0x60c0c7871d07f2 0x242c54a88e68f9b 0x1c74564875e9287))) (q (q (w 0xd7c4bdc18f0312 0x250c4c2c8a50caa 0x18bc3bf83250b96 0x172c4c249438fc2) (w 0x2fe44724985864a 0xe9455084631337 0x5a24f9c41f08e2 0x15ac2b6856f1356)) (q (w 0xd7c32b892b13e6 0x23920b4c5cb0f9a 0x1c74446807f0766 0x107c46d83f304ae) (w 0x202c2b4856b0932 0x1fe2e587a11062 0x15bc2d786e70df1 0x20dc28985cb00fe)))))) (q (q (q (q (q (w 0x266a03fc32502d2 0xe642338463153a 0x1acc4958a3d1196 0x30741f986550cae) (w 0x15a42b58499083e 0x197c60e46e78b96 0x1b9c2b785af0df6 0x20dc289807f1076)) (q (w 0x261448588e702d2 0x1f843bf83250b96 0xbc3f089430c5e 0x19540b1835e805f) (w 0x1fe452868f118a 0x9cc31c864502d9 0xc942e5807f0cd2 0x1f8441c82730efe))) (q (q (w 0x1f8402e802f0c5e 0x4b4347402f8fee 0x1763bf882f11ce 0x11520b4c4210ad9) (w 0xba0b6c5b309ea 0x270c600402f869e 0x1f8439f8bf305ae 0xb44127899089eb)) (q (w 0xd7c1b080eb05aa 0x1bc2f4865502e2 0x28a4326864500e6 0x18be19285cb0612) (w 0x45c0968563105d 0x202c564871d0c5e 0x174a317c7a11062 0x804125464d81e2)))) (q (q (q (w 0x13d2373c1cd0cd3 0x249a27ac3250b96 0x191432a835f088e 0x1d7c37dc11b0612) (w 0x60c27a81a30f9b 0xc942e5802f04d2 0x242a46dc7f70efe 0x11d4317849707e6)) (q (w 0x1f8402e87cd0efe 0xc942e5802f04d2 0x25ec46d87f70efe 0x9a43fb84f50efe) (w 0xbe1a7877f005e 0x13d619e833f0f45 0x2eb2317c4e5173d 0x23123e6c5851762))) (q (q (w 0x20d246dca610602 0x12641cc84ff09ee 0x118c41744ff8a22 0x23624a1c117025a) (w 0x240246cc5b90346 0x22944c2c90b0346 0x20ec2e7835f0caa 0x236618e88d90b0a)) (q (w 0x266e27385270949 0x249c4998be90636 0x120427a88d9059e 0x20ec2b7890c91b3) (w 0x22c24d5c585124e 0x173c0d189011216 0x15bc2c2883b124e 0x20f446c84830b7a))))) (q (q (q (q (w 0x1d543d148d9805e 0x13cc24f475589ea 0x1344331830b0a7e 0x176c34e88330642) (w 0x174c2ef8371070a 0x239403780730066 0x241408b813b02de 0x9c44528af11216)) (q (w 0x222415f882f04d6 0x18e4322887d12ea 0xd8c32a865b10fe 0x2fa438e85d11076) (w 0x7ec12e81fd106e 0x1d540f3825f03fe 0x8fc121848102be 0x1e84418880b049a))) (q (q (w 0xb5c2a8877f107a 0x13fc2dc413b8fc2 0x2404485415f8ad2 0x250c231817102aa) (w 0x79e3bf8889105e 0x15bc2c2859b1075 0x1acc44781e702be 0x300432a865910fe)) (q (w 0x1f8439f82d717e6 0x20da0f3c31d0efe 0x173c2e8883b160a 0x30020f3c1e703fb) (w 0xb5c5f988db148a 0x112212ec7e10e7e 0x20f40f385bd0b0a 0x236424087f7005e)))) (q (q (q (w 0x5220f3c02f107a 0x239c20f846317f2 0x1acc0af88a51216 0xc8c493835f0caa) (w 0x79c2b587f70ebe 0x20ec2e7802f107a 0xbc41e89ab088e 0x1fdc0f3875f0646)) (q (w 0x57e017883d08fa 0x2402279c66f092d 0x17c403d80950352 0xc2c13880490bae) (w 0x123c5588b63003a 0x1914147816f1216 0x202c1ad865510fe 0xb5c08d83230f42))) (q (q (w 0x1ee3bf875f0e7e 0x244403686e70615 0x21fc322828f02de 0x300204ac11b0646) (w 0x93404a865503fa 0x1d7c39f832300f6 0x57c5f9847d0efe 0x20f43f087f703ce)) (q (w 0x20ea03dc77f005e 0x57e2e78095888e 0x176a0fec4290b05 0x1242e944ff8c3a) (w 0x233c54880eb01e2 0x2522f8c12d1112 0x2404485815f1586 0x93441e87e10346))))))) (q (q (q (q (q (q (w 0x1a3c1de8942812b 0x57c3f0883904e6 0x45c44a46e78b72 0x17452a868f0da2) (w 0x1dfc373856f02be 0x1fdc3f0883904e6 0x176017883d130a 0xb5412581cd0579)) (q (w 0x2a442ed806d0402 0x17a409685f1119e 0x17c62e28641113e 0x27bc0e682d51155) (w 0x80403680490496 0x2a440b980eb01e2 0x20bc230811714c2 0x15642ad84070be2))) (q (q (w 0x171436885e90c82 0x20c44058a55113e 0x57c41c82730f42 0xc8418f85bd0ade) (w 0x261404a805d063a 0xbc41e87e10fee 0x1dfa04ac07b0efe 0x1f8441c82730df6)) (q (w 0x1d7c0af85f18646 0x2563fb807b012a 0x1f843fb892700fd 0x266c2b3407f84d2) (w 0xa2c17b80cf17d2 0xc6c2de833d09ea 0x261402e807f0b0a 0xbc04a877f107a)))) (q (q (q (w 0x249c4c6868e80bb 0x8dc501407f8236 0x1fc2c2831b0b7a 0x20f402e875f0be2) (w 0xbc04a82690efe 0x170202ec15f0fee 0x30c154815d0796 0x1fe148828d0196)) (q (w 0x32c06183cb02b9 0x16fc2b0818116ce 0x1d7c03f80c38b7a 0x25402e831d0646) (w 0x176017883d0fee 0x9a4139807b1071 0x97203dc7e10fee 0x1cfc3f08bf3138a))) (q (q (w 0x256582883a80ff 0x1cc4f782a10219 0x157438e82530132 0x17dc20381a50ab6) (w 0x20bc10e84611072 0x25408b81250252 0x5c4444830706b6 0x17a447886d10caa)) (q (w 0x18fc31d86390bfe 0x174415f8a33106e 0xb5c41e807f0b9e 0x1f843bf8bf3138a) (w 0x77c5ff407f8e7e 0x271403f875f0236 0x1f8439f877f17e6 0x11842b786a080ff))))) (q (q (q (q (w 0x4b4368882f1442 0x2f84460863b022e 0x93409d8a231072 0x1dfc5f98093107a) (w 0xc743f0873f05ae 0x24e03f83230ebe 0xc7441e80c303cd 0x17403f83230ebe)) (q (w 0x2563fb802f00f6 0x80441981dd0495 0xc34472849b00da 0x45c09b883502de) (w 0x118422e83b30762 0x1dfc444882f1216 0x26453a88c08133 0x15bc2ac855b080e))) (q (q (w 0x1b44444882f0b7a 0x18fc31d85e911e2 0x24c04a883917c2 0x1fc18e83230ebe) (w 0x17439f8bf305ae 0xbc41e87e10fee 0x20f423e807b0efe 0xbe3bf897b005e)) (q (w 0xd0202ec401092d 0x16142de407b946e 0x24e139868e80ff 0x272a017c34f005d) (w 0x138204ac6550c8a 0x26625e84c10726 0x1822061c4a315b5 0xbc3e4410d89c6)))) (q (q (q (w 0x4ee0928c1a805f 0x3ac326415f8bb6 0x15640fe855c82df 0x186c36f849d0303) (w 0x14320efc5db0bc6 0x15d42ac41e78946 0x7f634e81bd093a 0x152a12ec0cf0515)) (q (w 0x101424b428d8a42 0x2b1a150c19f0523 0x2fcc3bf42f7880a 0x13862398a1e8797) (w 0x142a27ac3f90a99 0x1f22286c229046a 0x15722adc02f0696 0x9fc56a45618936))) (q (q (w 0x2de22ffc4a30be3 0x1ac404c458b8b16 0x18fe23a8ac68c77 0x2e12326c34d11cd) (w 0x2ee2350c3fb034a 0x1b9e2e784d10f56 0x17237dc34d1215 0x4cc2fb471d834e)) (q (w 0xffc5c247558336 0x1e8e5eb865a8f43 0x1eae3b585710edd 0x17523fbc2d90ead) (w 0x2a1413e4831881e 0x176430181309067 0xd9c1b584388263 0x6bc05d88328bb3)))))) (q (q (q (q (q (w 0x20ce12983628c07 0x298c34d483585aa 0x194419c489581ea 0x194616885da8673) (w 0x230603b80790261 0x236611b8231177d 0x236e3f384e30fd5 0x132a488c40f12d9)) (q (w 0x190c39b492789ce 0x3a43984643933a 0x2f8a4a1c42d17e6 0x16143424985801e) (w 0x8e62938238931b 0x1eca4cdc91d11a5 0x1c52132c26304ca 0x16d24d5c72b05b2))) (q (q (w 0xedc28549c385b2 0x1da419b886e938b 0x1da408e884493df 0x1af62e986bc93e7) (w 0xdac40689a31025 0x1ddc4e1878c9407 0x287e134868e9387 0x288e25884ad0b2d)) (q (w 0x20be41780f50fc5 0x56a514c127131d 0xaa43d9406580ca 0x1db419b88749467) (w 0x29d609687da94c7 0x192542c06702ad 0xabc1a04065867e 0x17e407c42af8b72)))) (q (q (q (w 0x17e61ca86dc81f3 0x177a36ec3790981 0x1fdc3b64ab18092 0x1f7c16c882a8fef) (w 0x251416c8bb2958b 0xcfc19e879a928b 0x2b7e23d85be95ab 0x3c00580110d2d)) (q (w 0x9cc207855c96c7 0x214440a88ae9713 0x1b405648af8f62 0x2ec62968792975b) (w 0x103c469816308a5 0x4ac1d08456976b 0x2f5e11489848743 0x440b44be383fe))) (q (q (w 0x2f444024be98f66 0x5a25e8c7fd1002 0x233c3c741698f66 0x2f0c0b44bf9900e) (w 0x2c3d341698022 0x216a005c011001e 0x4b44024bff86f2 0x24744444c0f9092)) (q (w 0x2fe44254c1b91a6 0x201c096884a97f3 0x307e1de854a983b 0x308e07f81050371) (w 0x30964378a2b10d5 0x21b2614c3811175 0x13444114c25984a 0x30be60f88fa985b))))) (q (q (q (q (w 0x1fe2529ca5316ed 0x2ea2618c759023a 0x22243b04ba98a26 0x144c53f4c33949e) (w 0x30de0da850e986b 0x250a602c1ab1809 0xcec56a49438566 0xfe245803e95ab)) (q (w 0x1bba5d0c4871741 0x12241d046ef8ba2 0x2ee62e68bb88743 0x2f2a310c1ad0c41) (w 0x12bc28d4bcb835a 0x29be2468a6e8a37 0x2872068c1af01a1 0x12145da4a1d891e))) (q (q (w 0x1a262e88688976b 0xa12516c4871459 0x173c5614285890a 0x16de2e485b6890b) (w 0x9a461c4871185 0x8bc4c24027884a 0x2f6e5ed87849587 0x1dba61cc0e5149d)) (q (w 0x11ac3ac4c3b8246 0x28ac5a54c3d8ff2 0x6143b44c3f914e 0x1dcc24b41858f12) (w 0x234c1bc88408ee7 0x17644054c41886e 0x311623984969887 0x2e364538c3f1719)))) (q (q (q (w 0x1da261fc5710e9d 0x30e63a487891872 0x20b458d8075129d 0x20f43c7872d0e9e) (w 0x2e365c68c24988f 0x309641b8c391001 0x165a0c2c1850e91 0x15cc1b74c39911e)) (q (w 0x142c11e83e69893 0x312e61e88b4847b 0x23b418485ed02f9 0x106455745ed8c8a) (w 0x313e20c845c989b 0x250248ac32d1229 0xfe452949418236 0x2f943c04a538702))) (q (q (w 0x2a7c3354c5197da 0x31561a5810298a7 0x1940ac833d0021 0x4606c803b0906) (w 0x2ac201dc47b08c1 0x1db2032c1bd0036 0xa1c57c415988f6 0x16603080589563)) (q (w 0x20ca2b0c40f0ac1 0x2ce41f1483385ca 0x315e1fa8a5895f3 0x1e4262cc2070615) (w 0x1b3a3c8c8a50caa 0xaa454146cf85ce 0x2a0e10e88d48553 0x40a62dc3b1186d)))))))) (q (q (q (q (q (q (q (w 0x3342b64c5d869e 0xe9422f4c5f8196 0x318e252898898c3 0x2e4a632c49b1781) (w 0xd2c4a54afd95fa 0x207a5c9c34d1297 0x2fbe5f78781091e 0x2552633c3a51539)) (q (w 0xfcc6334c698696 0x1e14247882298d7 0x31be0c6873c98db 0x209a635cc6b18d1) (w 0x31aa638c789091e 0x123c39e4c6b869a 0xcdc5a74c738e62 0x1f644b08b4e98eb))) (q (q (w 0x12e444b49618faa 0x12e617385c309a2 0x1e12326cc6b0c99 0x1e3a63bc8410912) (w 0x14a63cc84b0912 0x244fc84250696 0x19340828c6b17de 0x21042438822820b)) (q (w 0x9e0048026884b 0x1a9a082c34d0209 0x121c413464d8a4e 0x121c38f49f9908a) (w 0x2e9c2438b8a98d7 0x25fe4bf85d49717 0x4140db847112ad 0x255e20c856d1562)))) (q (q (q (w 0x1e7e329848f0f3d 0x15b44ab82c913cd 0x20b24abc419020a 0x129263dc78f091e) (w 0x2e4c20c8957155e 0x194c24487a698fb 0x211424487888f4f 0x1f2c244877498ff)) (q (w 0x320622089888eeb 0x320e3a084890e61 0x1dd2642c4890ff1 0x31f663e8c878696) (w 0x3226143841d0ad9 0x1e2263ec34d18f9 0x322e3c2878b12f2 0x1236472848d0ca5))) (q (q (w 0xd02329c34b0d91 0xbec2de89010346 0x194c166858d068a 0x70c0d9894b18fa) (w 0x11cc0df81c1036e 0x252c22081050f3e 0x2a8c1d289e685f7 0x11cc17d80ff0836)) (q (w 0xbee643894b020a 0x13442e18c390df1 0x16bc1a28b808b1b 0x144c2e185710b1a) (w 0x414009869711ee 0x4c22086988027 0x31f408286950cce 0x2a8a009c2fb1296))))) (q (q (q (q (w 0x106c4f383a508e2 0x252c082801301fe 0x322c24488468027 0x3fe63f8c7712f2) (w 0xbee42184890f0d 0x1e7a009c013190d 0x106c557465398b6 0x31f425381050ca6)) (q (w 0x2c4a329c0131296 0x2fbc1d383450696 0x31f425380130ca6 0x118c02b81d88027) (w 0x194e23980578766 0x11cc21e8b011245 0x4c3298c688ccf 0x15e02b80128ca7))) (q (q (w 0x15a084c58d0211 0xeb422e405788e2 0x20a221ec43d0b1b 0x25ac24d86c9891e) (w 0x14f436286b3147a 0x209237cc5c30a26 0x1e2a472c787091e 0x101c5bd46c98d92)) (q (w 0xe64362845d12fa 0x13442b886f90a7a 0x1b2447285130b86 0x4c21e894a8df3) (w 0x2dec4cb889a887b 0x25ae22089670ae2 0x41421e89e7080e 0x194c63d8c711296)))) (q (q (q (w 0x31b44728c7d0d92 0x15c4084405780ae 0x15e23880568213 0x31f41db84a715c1) (w 0xedc449801300ae 0x4c63e84a700ae 0x12243c54013990e 0x2c244564057908e)) (q (w 0x10f61de8ae8876f 0x194e41d848b1055 0x2962009c34d0025 0x117241dc3f90882) (w 0x124c59c8a0b0876 0x22b600983f90882 0x22b44cbc471092d 0x22b6009894b07f2))) (q (q (w 0x279e4a5883b0025 0x2b861a28c8508c9 0x60c6408b4f00ad 0x129457c84970876) (w 0x13b41738523078e 0x110422189631906 0x13b2584cc7907f2 0xc945844b81878e)) (q (w 0x22b44f38c7915c2 0x6a2456c94b0026 0x844133494b82ba 0x22b61a688ac93cf) (w 0x24320a0c1411431 0x22b437d4a19866e 0xeb40a384628df7 0x101c3678b7a828f)))))) (q (q (q (q (q (w 0x1b242b885c31602 0x148c25288e512ae 0x31cc52c84ed18f6 0x4c22089670886) (w 0x22b437d8bef18da 0x1fd424387f88d9f 0x212c243882c8df7 0xffc1a686ce915b)) (q (w 0x27c423140138026 0x308c03846cf8766 0x294a038c4a90372 0x76c61780a5069a) (w 0x1c445d8aed16ee 0x16c22083bb1666 0x41447d838107d2 0x271a009cb930026))) (q (q (w 0x16e0a3879f0836 0x106421d84a91175 0x4e0098c6880e3 0x4163fa848f0ef1) (w 0x1f2a009c34d0025 0x1c6a0a3c7c7090e 0x121c3b041db98d6 0x11044ef47c78eba)) (q (w 0x31a24abcc7b0f97 0x4e1a6801307e6 0x4c3bb848f0fbd 0x15c45328c72891f) (w 0x125c4b384430306 0x271e63d890b0882 0x271c082834712a9 0x242c22086c9159a)))) (q (q (q (w 0xcb40718750938f 0x1e7c082813717c2 0xe1c4c0858d00b6 0x1bb432088bb00e2) (w 0x166c372892b0b5e 0x242c2218c7305ba 0x31c44728513091e 0x31ec4b385710b86)) (q (w 0x248c0388b0080b7 0x1b2425489c700b6 0x22ea02dc90b0882 0x25f42ab849915b6) (w 0x10ec2b8859b0dc6 0x23d45578c7b080e 0xb7436485c300b6 0x11044b3844318e6))) (q (q (w 0x117202dc48f1216 0x25f45bd84071672 0x31ec2b8859b0dc6 0x31cc16e85c3159a) (w 0x242c22089670886 0x31b436488e5091e 0x109c410836e80e3 0x25ac4bc839107a2)) (q (w 0x8c21686f90212 0x1b8c43e84bd0cc6 0x110c63982dd1362 0x126c268848f1216) (w 0x31221b7c6c911ca 0x2dec1ea83910962 0x144420384f70a7a 0x31ec33389231776))))) (q (q (q (q (w 0x12f41b8802306de 0x1acc4be89750cc6 0x26c437186eb10fa 0x126c0388c7109a2) (w 0x10b436485c311ca 0x259c2218c7305ba 0x31b4247890b0882 0xc645c8407180b6)) (q (w 0x25f42ea8273020a 0x101c63889b10dc6 0x2abc1ef8adb18f6 0x31b4253807111ea) (w 0x110c63982dd00b6 0x11044b3848f0d92 0x101c5d2405b9216 0x170c2cd8aaf0dc6))) (q (q (w 0x101c4ff8c7a80e3 0xf0c16e845d1246 0x110c4b38c730772 0x1b2448585c30882) (w 0x22ec6364319891e 0x242c220896b0876 0x23943648c71080e 0x16c48b83ff0952)) (q (w 0xdbe02d890b12ae 0x142c082821112a9 0xc641dc83c304e6 0xdbc02d848f0d92) (w 0x41616c848e80b7 0xb64139897f0941 0xe94598845c8423 0x95c108431980b6)))) (q (q (q (w 0x16c18c867c8423 0x152a02dc05b07e6 0x2ddc45e83bd03ea 0x12243f1431991f6) (w 0x2f2a1b7c0130eee 0x16bc27b8051095a 0x13e4139826d0976 0x2e3c1b885110cda)) (q (w 0x31dc57c84ed0936 0x1acc4be892b0632 0x166c37186e510fa 0x170c2218c8305ba) (w 0xdbc5f788e70026 0xbec02b89630ae2 0x3fa1e8c4a900b6 0x31fc2b88bef076e))) (q (q (w 0x30a402b8c770936 0x258c5f788e707a2 0x3fe254805b05f6 0x223c25e8b21171d) (w 0x1b14363887d12fa 0x31dc268849b0a7a 0xfe463f8c290a26 0xbec25480ff07da)) (q (w 0xdbc5f788e70b86 0x16c02b89630ae2 0xede29184ec81ff 0x143a1e8c3a711f6) (w 0x1dd41f383d58492 0x2c5c2538bef074e 0x31e407f8bef11ce 0xb641b740ff80b6))))))) (q (q (q (q (q (q (w 0x2fbc1f980fe8913 0x16c473844100b6 0x12a418c8c2881ff 0x12b61de89228633) (w 0x21f4331837107c6 0x20ec63f89b10dc6 0x122418c8c770936 0x2fbc02b88e70026)) (q (w 0x16c4b182fb01fe 0xfcc02d88e70882 0x23d2244c05b17de 0x239c07f84890882) (w 0x60c31b405b80b6 0x1e7c06e862681ff 0x15ac13480cb057e 0x1904447859b0ade))) (q (q (w 0xb742e186bb0d6e 0x1226247844318e6 0x28f463880ff15d9 0x110c63982dd0912) (w 0x118422e805f0732 0x1294247805b0832 0x31ec58089890932 0x16c20c88e512ce)) (q (w 0x16c20c845d074a 0x122602d8419122e 0x123e20f8c670919 0x1b3c2478b451215) (w 0x1224247c90b00b6 0x2a8c54e848c8b1b 0x1632246c90b0d9e 0x1226244890b07e6)))) (q (q (q (w 0x16fc0c181050e01 0x245c58084970b72 0x16c20c848912ce 0x16c20c845d074a) (w 0xf2a244c48f020b 0xfcc24443cb9286 0x123a082c1051216 0x242c1f981050882)) (q (w 0x16a082c1050882 0x1232244c105189a 0x1224485864907e6 0xef407f4105820a) (w 0x10ec64040ff91f6 0x129441d8af90913 0x3fe24b844101fe 0xb0420e80dd14a1))) (q (q (w 0x132c0e680290366 0x1904447859d099e 0xe042e186bb0d6e 0x28f43db8c788053) (w 0xef41d484990052 0xe0445e88bb0732 0xb7402d8bef11f6 0x11044b184431906)) (q (w 0x125c0c1836f11ce 0x2772014c10518fe 0x14c15f888d01c6 0xf8c21d856d04d2) (w 0x190432f805b17de 0x320c16e89b10dda 0x239c22089630886 0x1dd2246c10506de))))) (q (q (q (q (w 0x10744f687a70116 0x129424683a91312 0x31fc17d802918ee 0x110c64182dd01fe) (w 0x16c220896306de 0x2fbc47384970306 0x12341de87b7020a 0x31dc63f84970306)) (q (w 0xb7407f8029094a 0x258c1b784431906 0x16c4738bef0882 0x2fbc1f9810505f6) (w 0x12641ea4029820a 0x1b8c43e86630eea 0xb7463b83711362 0x320c47d83e707c6))) (q (q (w 0x258c1b78443074e 0x110401483d118fe 0xfcc08288e717de 0x11c4014c10517de) (w 0x2e041dd88fa80b7 0x239c01483f901ff 0x31da082c05b17de 0x41463f8c290212)) (q (w 0x258c23382fb0952 0x2fbc23e8c7900ae 0x15e02d802911ce 0xa4082c3c71651) (w 0x2c5c253805b17de 0x16c4738bef00ae 0x318a02bc0290922 0xeec4a988fb0876)))) (q (q (q (w 0x239c02b8bef0926 0x42602d802908fa 0x42217dc5c31315 0x224a084c0290922) (w 0x124c01443a98776 0xb741bf866287ab 0x110c4a982f306e2 0x258c1b788e70052)) (q (w 0x128c63b805b17de 0x3fc63f83a90932 0x15c473802907aa 0x124402d8bef0212) (w 0x16c47384410052 0x1f0202bc17b0053 0x31d4430405b8026 0x2582084c85d0eca))) (q (q (w 0x1f5c014819b0306 0x16e221805b133a 0x1c543ed83f10bcd 0x1fac3f887df0fd2) (w 0x2f1c4f7890c86df 0xdfe014819b0306 0x16e014834f00b5 0x5ec1d4c3bd08c5)) (q (w 0x125c014805b1246 0x106402b898080b7 0x286202bc49700b6 0x1aa02dc8ad1716) (w 0xd3c0a3405580aa 0x14a02bc02900ae 0x201a035c029069e 0x256419b83d58692)))))) (q (q (q (q (q (w 0x95c55c448d8052 0x2e9c5d5865b07e2 0x123e2e1890d06be 0x23d22c6c5230c6d) (w 0x10ec44c4627989a 0x283c16e805b13a2 0x6440098a0d0886 0x16744d884cf084a)) (q (w 0x64c51a8659111e 0x110c50782dd0b86 0x22b40c88013141a 0x1926009868c80b7) (w 0x199e2e18a031011 0x1a364a488cb0f59 0x199c346863713f1 0x24342be857b078e))) (q (q (w 0x119c32b892b0b66 0x1964447859d066e 0x11fc3e38193146a 0xb742e1847d115a) (w 0x110c17984710322 0x27e2333c0570c92 0x64c333805b0b1a 0x110c179819105ba)) (q (w 0x11c423f87c708fa 0x123a02bc0570c92 0x60c19b890d1752 0x2bfa247c029033e) (w 0x166c4c985410aea 0x223c4ba84dd09b6 0xfc432c865b1556 0x1cb4416825716e6)))) (q (q (q (w 0x21a43de881b10ae 0x170c1bf848f10e6 0x1636014819f0306 0x95c5b983f10f45) (w 0x1d74386872f0ece 0xa2324c7690ede 0x2424238865b9526 0x122c416405780ae)) (q (w 0x64c0cb870c8ccf 0x6743218a348d1b 0x1ade01480130306 0x211a363c34f0051) (w 0x2eac5e3886506ca 0xbea364c7ab0ae2 0x1d9c3b2851309a2 0x1b2431e833713de))) (q (q (w 0x15c59c8a0485f7 0x25e4394463d8052 0x225c1cc87250e5a 0x1bb44b0865f13ea) (w 0x42431e837f1362 0x6740cf86430632 0xa400981830336 0x2a2084c06b00ae)) (q (w 0x2060148a090102 0xf24040868d05f5 0x190c3ec82f308ce 0x11fc01489f50026) (w 0x110c18c80ff0776 0x15c0098109092e 0xc64276408180d6 0x21b449585b30a22))))) (q (q (q (q (w 0xcdc35b83650cae 0x1db45e4872b133a 0x170c0cd819d033e 0x212403580570052) (w 0x219c43a80130fde 0x27d43eb40ff8102 0x20407f84970776 0x1f4a040c0570052)) (q (w 0x3fe256802913ea 0x196444789b10f9d 0x1f5c2e189e106c6 0x20ec32180ff0d8e) (w 0x110c0c1819f0632 0xa4009847d092e 0x206040806b00ae 0x3fe39381970e91))) (q (q (w 0x1ac253810500ad 0xa41f388fb13fa 0x1ae0408057074e 0x118c21d817907c9) (w 0x11c424b802908ba 0x15e0358057074a 0x1bd4035c349005d 0x206014801300ae)) (q (w 0x196a082c3490051 0x15e040847100ae 0x2062528b750371 0x4264148487108d) (w 0x1d720bcc6671079 0x2852179c75f0916 0x20a217dc029069e 0x285218cc8390916)))) (q (q (q (w 0xa402b834f0882 0x444069803686cb 0x122c3ef4037821e 0x1cfa069c0130fc2) (w 0x1aa1bfc73d0916 0xa400986f50882 0x5ec481405780ae 0xa41b280570926)) (q (w 0x3a452b87f480d7 0x34c009802f0916 0x7fc11489e686cb 0x7fe2a585070a8e) (w 0x1ffc4008bd5100d 0x11c402b43e58eb2 0x124402bc06b092e 0x51e363814680d7))) (q (q (w 0xfb412b87a316e5 0x223c565448780ae 0x170c32a86590c72 0x219c25c8858895b) (w 0x95c5558b4b090e 0x190c02b83ed0b86 0x15a31ec0130216 0x65c31e465787e6)) (q (w 0x196e32b81468c7b 0xd8416b83370e5d 0x1c24366865f112e 0x95c02b83ed0b86) (w 0x1ade24a80568ccf 0x15c20c8471122d 0x11c457646c78cb6 0x1c9c0ca8ace8d93))))))))) (q (q (q (q (q (q (q (q (w 0x119c23a84010ed2 0x4cc0ad46cd80ae 0x3fc5a7831d13de 0x1b342218401078a) (w 0x21b443582d9178e 0xa400986c90fd6 0x1adc32d86c700ae 0x1b341ff886e8d9b)) (q (w 0x123c32446cd80ae 0xa40cf819d0336 0x199c395448f8a6a 0x60c1b7848f10ce) (w 0x6740cd80130c86 0xd2429a8029033e 0x1d2a1b7c6cd0052 0x121e3948865090e))) (q (q (w 0x1c2419282570e2d 0x1bac49589750b5e 0x170c2b8859b0dca 0x123e289805707da) (w 0x21c416c8443090d 0x1ffa243c0130fda 0x4c3f487250422 0x170e22186428423)) (q (w 0x123c10846498026 0x17dc32d42118c92 0x1db40ca85e6891f 0x844433872b100a) (w 0x121c24781430266 0x1ac48b84070802 0x196c02b83ed0052 0x84636686c706de)))) (q (q (q (w 0x6743b7858d0e9d 0xb6429a80290336 0x18f21b7c0130fe2 0x10043968b73095a) (w 0xb6402b84430e9e 0x201c00987f110ea 0x1b1c10884a910e6 0x50c24744878d9a)) (q (w 0xa4035836f090e 0x21d436386cd0cb6 0x10643e542118422 0x15c1088473122e) (w 0xbec22086570cb6 0x15a108c05707e6 0x12e4212436f87fe 0xd9418c4425832e))) (q (q (w 0x16c4fc431985e6 0x242410886b715da 0x2b4c212405b8f8e 0xee420083c303b6) (w 0x2bb44fc821100ae 0x644014805b0336 0x10040cb81da80b7 0x283416e8057169e)) (q (w 0x64445683250026 0x1ac507805b0212 0x16e48484410df6 0x42610883ab189d) (w 0xbea0c8c7550051 0x426035805b0212 0x1d64401848d169d 0x21ca0edc9a1100a))))) (q (q (q (q (w 0x1fc43b78807137a 0x142c346820103b6 0x4cc1dc84010786 0xa435b85f7022e) (w 0x1ac02d821100ae 0x76e00986430212 0x15c4108864300e1 0x4c39b82730e9a)) (q (w 0x76c3a787390e96 0xda038c05b0212 0x35450980350406 0x45c08784011342) (w 0x19642fe86b70bee 0x3a416b8193146a 0x202441080d300ae 0x644179848b0f3a))) (q (q (w 0x122c3fa837f0882 0x4c2208179005e 0xd24038805b00d6 0xd602b83f30052) (w 0xde01a84431211 0x2a6202dc4430069 0x194c1e18ad3185a 0x1c7422383b91426)) (q (w 0xfb409982f300d6 0x122c0bc821100ae 0x285c0148013005e 0xdc02d803506de) (w 0x2bac01b821107be 0x41401b805b0422 0x1412009c05707e6 0x1f2c02b40358786)))) (q (q (q (w 0x31340a340378026 0xa41a78a150422 0x4c239803680b7 0x4c2398190806f) (w 0xdc18c837e8027 0x51c00980290692 0x110c575401380b6 0x8440a3805b0026)) (q (w 0x1d62009c05707e6 0x2292014c7390326 0x171c43740378026 0x30ec42540578b9a) (w 0x1ae00989c280b7 0x1c62e385c910d9 0x34e0c781890e19 0x356009812d08a5))) (q (q (w 0x95c07182d715ed 0x68c0d287390e2e 0x232a082c0130306 0x4c5444109864a) (w 0x51e5228aee8267 0x5e63c081890ec1 0x1cba0c8c1890ecd 0xb7445341db831a)) (q (w 0x4c3b6872f0eae 0x4c50f82968407 0x84214bc1230423 0x220a108c32517da) (w 0xbce0098c0101c6 0x1c9217dc3c10f75 0x4c171431984ae 0xa5e196829685c7)))))) (q (q (q (q (q (w 0xb6e16d81cf0581 0x8441b2c01318b9 0x76e0c481da8423 0x51a108c5cb0421) (w 0x1d043b082e70326 0x110c23382111092 0x11fc00984410b96 0x8461cd8a3c828f)) (q (w 0x195432c89d30bd9 0x173c173819306be 0x1dbc425846712b2 0x21d43a7801300b6) (w 0x51c220844308fe 0x1df40c7871a828f 0xdfe17085da86df 0x51a212cbed0611))) (q (q (w 0x190c1b1414788fa 0x121e009888488a7 0x122e2e585cf10e9 0x1f6c47688dd08c9) (w 0x93451a84850caa 0xb9c009846705f6 0x21dc2428a6288cb 0xd1417d824d090e)) (q (w 0x1192246c0130916 0x1d6440287390052 0x11963fa87ff100e 0x76c10181930e61) (w 0x29341a2848d099e 0x110c232848b0692 0x842101c1470922 0x1acc4c484658932)))) (q (q (q (w 0xf9417186f3080e 0x201c3ac8801066e 0xb8e24587f50ffe 0x16d21f2c0130b69) (w 0x14a246c0130c86 0x119c0a382e3068e 0x64c3a842038406 0x2a5a171c1db0e62)) (q (w 0x1f6c247c5c505b2 0x2eb40b944ad8026 0x287445f824d0e2e 0x1de408e85c5110a) (w 0xcdc3fa84ad069a 0xa2256c0130eb2 0xf041e484ad0886 0x20142498147100e))) (q (q (w 0x14a1e4c48b028e 0xf1c1dd83c91262 0x6243b742038406 0xd1424787e28793) (w 0x51c3fc884b0916 0x4c10187611092 0x6241a48780891f 0x1d840a387f9091e)) (q (w 0xb5c3a041478406 0x123e2e5884a8407 0x51e23f8441028d 0x249a256c0130205) (w 0xeec49841d783ae 0x63c37f44b9878e 0x51e23e81468b1b 0x19722dac01311f9))))) (q (q (q (q (w 0x179e009807504ae 0x1f02242c0130909 0x65438745ed868e 0xd1c081463d8ea2) (w 0x4c35241038026 0x14845de84ec8c93 0x195e0098c548ca7 0x92a069c0d30c79)) (q (w 0xb04126806d039a 0x22fc320836302ea 0x5c231ec0130cbe 0x4c0ba41718026) (w 0x10c6009843082eb 0x5da0b9c01302e5 0x4c22a41778026 0x1146009845088ab))) (q (q (w 0x10e221bc013086d 0x4c21a44398026 0x115e0098456886b 0xf6a1eec01307b9) (w 0x4c1ec43db8026 0xf8600983e087b3 0x197232dc0131145 0x4c4ad465d8026)) (q (w 0x1a360098a2a8ccf 0x2312352c013149d 0x4c45846b78026 0x1b3600987ae8d8f) (w 0x29522e2c0130b89 0x4c44f46e58026 0x1bd60098a408dd7 0x298237cc0131521)))) (q (q (q (w 0x4c37b46fb8026 0x1c060098aa48def 0x273a384c013133d 0x4c0be473f8026) (w 0x1d560098a4282fb 0x2bd2062c0130189 0x4c45b475f8026 0xa3e009828e8eeb)) (q (w 0x2f9a3cfc01314fd 0x4c53e47a38026 0x1a3e009868e8f4f 0x191a3d5c01317f5) (w 0x4c0b646478026 0x16de00985b682db 0x17623d7c01314f5 0x4c53445d98026))) (q (q (w 0x24e00980928f6f 0x1f0a3e3c0131719 0x4c61a47c38026 0x1f4e0098c408f9f) (w 0x30923ecc0131865 0x4c45347e18026 0x21de0098c429043 0x29da43ec013123d)) (q (w 0x4c3c848838026 0x1e462e588728027 0x22161e38793071d 0x1ba243ec0e510f9) (w 0xffc3c8889788fa 0xbbc0fd82a28f23 0x12942718c210a9a 0x10da0fdc5310a46))))))) (q (q (q (q (q (q (w 0xd3c62342a39516 0x1d3c3968197113f 0x110425682610b96 0x12945408b05088e) (w 0xffc0fd854b0f26 0x111c220856b0ace 0x2fcc1e5877683f7 0x20f62e5883c8797)) (q (w 0x2c6c43086c30861 0x133c41e85cb0d87 0x110425286091502 0x28943c748a38932) (w 0x2bb408b818302f6 0x13dc1cd848f08c6 0x1a1c34188bf0d72 0x1fc441680e9086a))) (q (q (w 0x22962e588690e9e 0x2bb405282431305 0xbbc41e88a507ce 0x144429883bd0a9a) (w 0x1e4c2718c210946 0x110424c83ff1146 0x7ec2038b05088e 0x1b3c1c281b285df)) (q (w 0x2a1c26484c707f2 0x1b820d9c44109c6 0x228e22086e187f2 0x78e11f82c703c5) (w 0x99c140819f06a1 0xd240d4423f8f66 0xa2c06d815d0503 0x36e0e4823104c6)))) (q (q (q (w 0xa9c130834f1295 0x36c3d9823f054a 0x244020803281b7 0xd341a582c904ca) (w 0x6dc0f180db04fe 0x116c1d6854b09d2 0x111c1de83bf165a 0x11044518389019e)) (q (w 0x54c02a4033892e 0x152c1e680a70466 0x156162864e8083 0x1a1c45f817111d5) (w 0x9fc01783cb086a 0x1542d184e90f66 0xc5c0bd80410a62 0x60c0198463022e))) (q (q (w 0x101c5828447092e 0x7ec2b480cf0366 0xffc22082ef0d0a 0x1062e5874e8067) (w 0x172c3df825f00a5 0xffc5cb85470a62 0xcc2d08587160a 0x1a142c38be88067)) (q (w 0xde433983e080a7 0x2462e5882c80ab 0x33e292850d0a95 0x227a019c0330f21) (w 0x64c25685cb04c2 0x1eec1c785cb0ede 0x11fc02083c70f26 0x110401984470776))))) (q (q (q (q (w 0x10e206dc0330922 0x11f406d4153923a 0x23bc0be40338066 0x5c44448bf082bb) (w 0x5f603a817482f7 0x2bba0d9c3ff1761 0x5ca0dbc8cf1102 0x78e08d8b711102)) (q (w 0x1a520fdc7bb15d9 0x46c0b942318766 0x109c05e898e847f 0x98e2978b4c817b) (w 0x8d63c98235147d 0x37c08780b302e1 0x1e2c1a787d48167 0xa2e45f85c484cb))) (q (q (w 0x1a22153c48109e5 0x171401b865f0de6 0x992162c5cb064a 0xb26564876b0312) (w 0xd74177c0370ca9 0xe2649586e4862f 0x19c0ab8113015d 0x1ca40c78264815f)) (q (w 0x173c00941138592 0x50e0a184628027 0x2f0211ac3f90469 0x103c32442658396) (w 0xeb634584568593 0x634072899b1449 0x2aa2279c4470e9e 0x143627186090952)))) (q (q (q (w 0x14962238441188e 0xf9c1b8806d129d 0x22cc43d45319416 0x126c036868311a2) (w 0x133c49e8a6d11a6 0xe944348b2d091e 0x3942928531074e 0x2b240c1819b0f1e)) (q (w 0x36c2a88535170a 0x111c0208441107a 0x1496381848b07fe 0xe94247811d09e5) (w 0x110441e80db0a62 0x1dbc0c9870307fe 0x122c22380410a4a 0x149402d83d48083))) (q (q (w 0xf561d2804111d6 0x1c4c1b8808d0959 0xe94247840f07aa 0x110441e80db0732) (w 0x23ac381848b07fe 0x71c2c7408d8082 0x28fc4c182670b46 0xe3c4fa84e3046a)) (q (w 0x154424982a1011a 0x122c1ff844101b6 0x10602088eb0e06 0x10457683bb1109) (w 0x1c0c24583ff0882 0x126c28288688083 0x218425384cf0d86 0x123c3c98547081e)))))) (q (q (q (q (q (w 0x36c2a88471078e 0x122c1ff8441107a 0x6a2046c0410e06 0x8cc0538267069e) (w 0x151c2a583cd09d2 0x122c1ff8497088e 0x184c24740a78e06 0x14442918869136a)) (q (w 0x36c2a88861014e 0x2442928441107a 0x1c0c245808d0082 0x1c0c06d85510a1a) (w 0x236020848b0882 0x88402486bd0a3d 0x1ad455984f709fa 0x1aa435186771516))) (q (q (w 0x1b0c25d80550826 0x21a424d8547099e 0x206c3de853501b6 0x2c6c43083990122) (w 0xffc04683bd0f26 0x122c220883d0e06 0xa840ff40558082 0x47402d88eb100e)) (q (w 0x154575848f0e0a 0xeec3c98861094e 0x2440468399077a 0x1544292876f0082) (w 0xffc220883d01b6 0x1062e587030916 0x14b42a582430d01 0xfe452c847d117a)))) (q (q (q (w 0x1560208441180e 0x86c00380871645 0x174443540078432 0xfd43c98a72811b) (w 0x29e13988008123 0x12b206dc5cf1765 0xaa42b441ff8486 0x50c0a080810682)) (q (w 0x19340aa85330352 0x125c57d858500fe 0x118c55183f315d2 0x154603844708e6) (w 0x108a040c3a50082 0x11dc4e08aa3160e 0x2041d2804100aa 0x6fc0e180da8283))) (q (q (w 0x2a843678aa30382 0x2040a083f908e6 0x1a02040c041074a 0xfe4020847d010e) (w 0x68c5ac854a8283 0x11f4224852d079a 0xf9c02a838f0282 0xfe4020847d092e)) (q (w 0x5045d8838e8283 0x5061fa804100aa 0x1b44a7817f0f11 0x60c1f183e706e2) (w 0x15942e888370e92 0x504603844707e6 0xe9c0a0c0550082 0x10462b8c068287))))) (q (q (q (q (w 0x1041dd86e882ab 0x16ea0bfc14102aa 0x155c400856f0676 0x19fc45f86d11112) (w 0x6a407288d30d0e 0x126c256834f0f12 0x1d24431808d081e 0x5fc41b884510b6)) (q (w 0x15941de81830636 0x15402083bb0286 0x111c2e881410102 0x5020aac3f302aa) (w 0xcec140417f8772 0x301c3408040837f 0x96c4e480da8383 0x152c2a384e50382))) (q (q (w 0x301c1fc83bb077a 0x7060aa81410082 0x1da20e1c5d11001 0x48c38942198ba2) (w 0x17444224233881e 0x96e2e88788846b 0x1c4c10c812d13f6 0x156c0e1840f0466)) (q (w 0x16842638371037e 0x16e42df84a9011a 0x6cc1de82350636 0x5fc1dd84970286) (w 0xe640aa81c1088e 0x10402a80810282 0x2062e8874880ab 0x45c08e89050469)))) (q (q (q (w 0x174441b41418082 0xc6c536808c8287 0xe941de806d046a 0x21f41b883e311a2) (w 0x96c04081410286 0x10422081b30432 0x69c0d2819f0306 0x22f20aac055092e)) (q (w 0x14b42a58449014a 0x69c0208155180e 0x11220aac055092e 0x69c0208c071076) (w 0x5fe0aa8055092e 0x8d418d840f0119 0x1045e78a95077a 0x2894306891b086a))) (q (q (w 0x69410c81410306 0x96c0d3808101ca 0x11040a18055033e 0x125c0aa817f0dd2) (w 0xfec02a41418082 0x55613084ac80ab 0x11f40a0417f8f76 0xc2a02ac0550082)) (q (w 0x2b320a0c2270442 0x70602081bf88fa 0x7041ff88970081 0x1042598a588383) (w 0xffc0e085510066 0x99e2e7885e8467 0x99c272826301b5 0x154401983ff0466)))))))) (q (q (q (q (q (q (w 0x1040e085bf1392 0x10429683ff0a8e 0x96a06dc04108fa 0x8ce07281c1869e) (w 0xf2c1a388890385 0x1aec1a5825b117e 0x159427b834f0306 0x263428883c30932)) (q (w 0x11f422384410636 0x112c02080db180e 0x86456a85bc8387 0x11040a1859f1112) (w 0x301c23e84470102 0x60c0e0804101b6 0x2aa42d088f901b6 0x11f422080550a56))) (q (q (w 0x70602080db180e 0x292a10cc5d110b5 0xc0c110801d0176 0x1304023828509fa) (w 0x1c2424d8379136a 0x22cc474881510b6 0x115c36886830d72 0x103c21a867f126e)) (q (w 0x22fc0e085d10736 0x12a402a84350d0e 0x70c046840f09e2 0x301c22081430736) (w 0x11040a1823301b6 0x36c60384470102 0x70e0cf805c8383 0x12b2110c34d0fd5)))) (q (q (q (w 0x24740b841c18382 0x118c2038117086a 0x862119c3bd1602 0x155c24d8219898e) (w 0x2433f838b0da2 0x1542038423086a 0x13c418d84a9011a 0x8cc2dc85a10ade)) (q (w 0x111c04080e5031a 0x11040a1836504b6 0x10423e81c1046a 0x862133c0db180e) (w 0x45c43e837106f2 0x12a42d082671302 0x634119831b0b72 0x50c1b2825b01ca))) (q (q (w 0x11f422380810882 0x70411a84f1180e 0x209a0e0c04101b6 0x1f8202ac0550ba2) (w 0x1c9c45f83471592 0x234c03a8687095a 0x584072818d14da 0xd6c16b822081cb)) (q (w 0x8662e886870cbe 0x86446980e90441 0xd3c0e189e101fe 0xc7411a80e504b6) (w 0xc6c2df808d15d6 0x50c2e888630a4e 0x11f422380810882 0x1540e08041180e))))) (q (q (q (q (w 0xffc2a3404181b6 0x206297888680ab 0x196a046c03715cd 0x103c21c40db8082) (w 0x3fe02083e481cb 0x1fe20a1c041006d 0x2ef20e0c7d902f6 0xee428242198a42)) (q (w 0x8ce0c682f28443 0x8d62a180370d89 0xa5a12dc3770975 0xac4105426788d6) (w 0x115c10f80510746 0x17ac0cc830d0612 0x4b42ae86d70daa 0xa1602086f88503))) (q (q (w 0x1b4414bc0410dc9 0xac602086ea8543 0x9cc179c0410d6d 0xd6e0c68a24861b) (w 0x16ba1c5ca8b0871 0x1043af43a38712 0xf5654582b0879b 0x28a2211c1890eb9)) (q (w 0x24dc23484570742 0x1b944d1837b06e6 0x1d7a1d0c39b0686 0x13f2245c4b10956) (w 0xe82247c1ad0362 0x103c1a1848b06ce 0xe6c37286b5091e 0x5dc1eb84388687)))) (q (q (q (w 0x10424343a188ae 0x122e47486f487af 0x152a247c3490efd 0x123c2ad44c787fa) (w 0xbe437a448f92f6 0x13a623f8a8485f3 0x5c4279c5e90561 0x1496272854c8a1b)) (q (w 0xbe3e48347005d 0xe8a298c6b90de9 0x1c721d1c5130b92 0x2dc2ee453388fa) (w 0xd7c15e82c1052a 0x954128865f0c82 0x17722c7c08d0b8a 0x144437345a3852a))) (q (q (w 0x68c3d045bb8ade 0x19ce15a80988c9f 0xbe2345c1f507d1 0x1042e242f98736) (w 0x1a8e49d878c8d2b 0x16ca354c39b08ad 0x60c24346bb8712 0x1b0e02088c88d7b)) (q (w 0x12400d82051321 0x17a437d81730616 0x1b3e37288f10dd6 0x1f2374c47d1245) (w 0x1b8c524407d8916 0xfbc33547038caa 0x10412b84868e0b 0x1c4e19183d68e13)))))) (q (q (q (q (q (w 0xa8c3754791832a 0x1042da47b386f2 0x88c14e89908f77 0x2cc08781ef002e) (w 0x43e0ba811106c6 0x1e7a0f7c3250d75 0x94c1bf429d8ae2 0xdfe1b0835f049e)) (q (w 0x1a5a35dc189136d 0x2d8a09ac1350272 0xd7a09cc2ed05e2 0x624333410f821e) (w 0x192e1fd864a85e3 0x1e0227ec53109f9 0x14c60838437105e 0x2323cfc2d91009))) (q (q (w 0x5e436147bf8082 0x11c438e46c38ff2 0x192e32584ac8f93 0x20023ecc1890ed9) (w 0x13f23f0c845025a 0xc941d1483d8082 0x714297896e90f7 0x1be613986f890fb)) (q (w 0x1baa442c8f31229 0x243c57748878b92 0x13dc409489797c2 0x208244fc36906da) (w 0x1fb416c88a58082 0x229e43884d10696 0x21741c083fb07d1 0x211a42ec083114e)))) (q (q (q (w 0x1d2c1d280e31106 0x21741fb83e7088a 0x1fb402080830226 0x1e2c1a388030696) (w 0x140410d485d869e 0x229e1258059045e 0x15342a5838103ca 0x9845a983e707d2)) (q (w 0xd1c42e886b07fa 0x12b40f2c0830696 0x12141a587ec90bb 0x110443882570faa) (w 0x2176089885d0e52 0x118443984670211 0xe420388650076 0x46c42384390ed6))) (q (q (w 0x1a6c59b80f5022e 0xd2c1a787ed0f16 0x4261f483710226 0x195460084470e95) (w 0xd2c3f68325006e 0x1d2e1b2878b0faa 0x15fa048c5230121 0xc940f785af0856)) (q (w 0x141a2bfc0370de6 0x21ca115c5bf0456 0x200c4af83250902 0x141e0208113090e) (w 0x2b1c5e248ad967a 0x16fc288854107da 0x21cc362831d12be 0x44c0998037090e))))) (q (q (q (q (w 0x141e28380411006 0x21742834541915a 0x15062a088390a0f 0x20e434d86570fd9) (w 0x4b42e28507117e 0x1e2c0898541108e 0x141e020880306ca 0x20c41c83fb0211)) (q (w 0x2b243b5410983ca 0x7961b2878b0236 0xc242a0c31f0379 0x3c403b80d10bbe) (w 0x22fc37d817301d6 0x1dae02085c50bd6 0x2a2c084882903ca 0x171437586f3117e))) (q (q (w 0x1ed44298817006e 0x1041b2878b0226 0x1f54394834b0fda 0x141c12a825704a2) (w 0xc445341099006 0x2fd426383e707d2 0xff41a582610106 0x79614588ce8063)) (q (w 0x42443580310959 0xff60af81728517 0x3c416882d50642 0x196c0468487117e) (w 0x8c2263c0410b8a 0x26044718a070836 0x5cc41c8847022e 0x196c45f80f5119e)))) (q (q (q (w 0xd943c581130b8a 0xc7c2ed42318082 0x141e0b5816f0612 0x1bec35b813b0ca1) (w 0x17142f580d10a0e 0xc8424340d18082 0x195441a80d1049e 0x1bc0398041006e)) (q (w 0x1ed442988170462 0x8c61b2878b0226 0x22fc078813b02e5 0xc7c2ed85c50cb6) (w 0x205c1b1835f049e 0xd943c587b510a6 0x141e0208113106a 0x22fc078824f07f9))) (q (w 0xb442e2865b098e 0x44c3da8853102e 0x141c02083650f16 0x1fb40208113106a) (w 0x8c403682ef0696 0x200c256834b0fda 0x8c614587290082 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(3,70730646913613845308473515),(5,981883686357368922),(7,98967590600843),(8,626446022704158281875865084041),(9,1139531660124422176),(18,1094501713648107550),(19,1089990971020664967),(20,837755302798901281),(21,1117023015488266408),(23,14362787926),(24,1085481322133446801),(25,136905371951218),(26,129207784579274),(27,3383424),(28,1058466322915647630),(29,1139531116342124698),(30,91818885718150),(31,12322888959833724805134),(32,129),(41,75264598406563865883410600),(42,16175169768),(43,138554572284025),(44,114363102224523),(45,9298140883638609731611),(46,14765260945),(50,16616688715104353277841031299877453839),(53,74960116142588953004081182),(56,136355549028477),(61,626470506329994810984576155804),(62,38689574294820702671994959),(63,1139547611231649980),(64,1139543211641249949),(70,70372502667296),(71,62871780463815627174445190),(72,1121528814138736847),(73,4722884429816101527578),(74,11843327642267988451354),(76,891425031574052344718489354278),(83,8855274888140710928435),(84,62871485144761566481203340),(85,9187577560622870315189),(87,544756487922161857880839626897),(89,86448526531346436739768339),(94,2028471242300341508532294832439302),(96,8117414157133615882380),(97,1094507216374653147),(98,4722884455657577693222),(103,1085496716772851885),(104,1115127104275570395223909618900013957127421958),(105,86871888756769),(106,12765561280206010277919),(109,17594266599438),(114,12618090910408099020822),(124,118477903405421912725274630),(127,4026990624),(129,187),(130,3772926850426921886609963504558111),(131,1540294300586926150),(132,133053390143601),(134,136905372819687),(135,29233222134318968870970959371553380270423580786698),(137,16241279009),(152,1825580289944514897476308764278790),(153,68723436552224),(154,8855279414832968810608),(156,8855270421928506237040),(157,117570471193471488694116358),(158,990912328639144093),(160,1414190210337841178),(161,413),(163,1094496220117393614),(169,1292580927314640918),(170,16174686353),(172,9335169515515353694236),(174,11621863147636018077725),(175,16616688732437931716369072554770653190),(180,8966099522201434030248),(182,63145347830456800377835441619514777626),(183,117570471175457090184601610),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(188,981871590655082529),(189,86445058993852977741291542),(190,10551893412126692392977),(191,132505983910033),(192,921139219441970303187357696050),(194,8855148809893817745441),(200,1053928081825472543),(204,3514715),(217,139104932995303),(218,94018043199622),(219,316950432346493472117511938062),(220,124804368777350),(222,14905419600110310195234),(223,139104865894641),(224,86446239720617418101612566),(225,14765252753),(229,194621209362531),(233,1324087979945549830),(234,1324114368224616454),(235,1121523314097250473),(236,13893189774),(237,85772107784223),(239,4125806661722910743014263376384913609589063714),(240,819750800968704134),(241,316930483483928229463072055310),(242,4722776342873476685838),(243,9335174031210683621558),(247,576529479028670523),(250,100067437764751),(251,1121528813870358736),(253,132505111232672),(254,549957784193497929607120731413282958934050),(255,1450127),(257,981868287690743863),(260,1342104577746755594),(261,1342130966025822218),(262,1058472916629209118),(264,109412398870107956041179215),(267,837765199746654346),(268,1139543212648177852),(269,1053944578930204810),(272,129758144512209),(277,9335115480016877224109),(278,86441553801710807428620317),(280,133054800019570),(281,4722636729085937795097),(282,576522881690370096),(284,139103993192618),(286,71335294263840300300902575),(287,10551803340134145040398),(300,277328793864097631546246447120),(301,13208337187768711700553),(302,950361788171845811),(305,1139543210836074669),(306,896375582583990803756034416682),(307,8965694149300729634845),(316,11289668611578937106450),(317,17780452892579304667063722362439794722),(318,11289920815357093109778),(320,2332739577330310856690096788619295),(322,32438948806682),(326,1139543212648169648),(327,10551785325185745502233),(328,132505916407953),(331,416),(334,4722929499351238410332),(336,371),(337,235851083202582),(339,139100838690973),(340,139102986346675),(341,1139547611096924190),(342,9298276039463032791218),(343,76473265944723920562520220),(344,428),(354,2535600816101810032318700660940834),(356,4722884447410435317786),(361,777500098112323837167787278395),(365,11437526317883373985814),(369,86871888822305),(372,139103993290962),(373,614054529363309102598229131288),(376,68722698215453),(377,30790016974870),(379,132505916383377),(380,4722852930459380867114),(381,16175046832),(385,7505387856700126030729720984199195),(390,517946396499173398),(392,981902380672598215),(394,1540278906819895327),(395,70372771168304),(396,1053921485226065969),(397,1139547611231781084),(404,11585118260682304167978),(412,2515266397298923014271456770277404),(417,316950433232153379682829066271),(429,1288077324264357913),(434,159),(439,927828394321231905),(447,7870367246532081557994390608412689),(452,3121280),(453,1932092074401251350),(455,1035945575999725770),(464,57496048109911269118111202800784588822),(465,563013732679901244),(468,130306893635738),(470,1292583126337929242),(475,1117025214511497424),(484,1134992876326101023),(485,963870386419859479),(486,63779392733266),(488,9150670557277180264655),(490,343),(491,4026925088),(492,1504246261309063238),(493,12322785372643846045710),(494,1504246261309063182),(495,15772377242),(496,1504245711217672206),(498,70372771168288),(513,139104395591825),(523,12470512451469814947858),(529,927827290380050463),(530,94906506713487256108621874),(536,188022327492678),(537,7600896314770914394139),(538,188022327492630),(539,188022327394326),(540,1540278906820018198),(542,1090001416717295830),(552,1558296054712647754),(553,96723215973969597569564704),(554,1558296054712582170),(555,1558295504352788506),(562,109416162059945487457017935),(578,66524144861216),(579,70372771102752),(580,1135040711928504519),(581,2744448),(582,9150404799263593168928),(583,14362001441),(590,194620672491619),(591,194621209395299),(592,1441220604195176496),(594,15705358563),(595,16242229475),(596,16242262243),(598,174),(604,129207448854703),(610,224308023345251),(611,2028404386284037909946376149786638),(614,139103993299132),(618,1824012830304174146),(623,931039717589282765553613455432),(624,1139547061408719008),(628,720662262378037393),(629,8855274911783164182555),(630,1117025214578606288),(633,287),(634,132506722099376),(638,576519582752784426),(639,10884029392041627942946),(641,132506923425962),(644,129207784579242),(646,17594266632214),(653,33853944816827836330737698),(654,307042076882518938999410982946),(655,1639378441600868396),(658,1085494517749383337),(661,1121523315976298665),(664,846816881224395310870028804166),(665,16979796113),(672,122105197404644304371384354),(685,14362820694),(688,111829881547431942942285874),(689,120407261946010),(690,16980246688),(703,921066079466777105720622407732),(704,931043344366755122988932989012),(705,13724936103172250435636),(709,139104932561077),(710,1288072926217846801),(711,21269960407058144420950095176262762528),(714,63145794043468081231188187460934246448),(719,10551947485558790660121),(721,2312442301262406305528384630046738),(726,571983915489858026226276548746),(730,3440768),(731,563012083009585200),(733,931042139757982528365619109949),(737,136353871740985),(738,3539072),(745,14351864145614343323654),(746,13651153631026661179442),(747,14499438098204019736582),(748,188022327369750),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3449143),(755,316946805126299246467869753361),(756,3514655),(757,3547451),(758,12550848566),(759,2269453),(760,1139544311555612853),(761,193138594659002634868287946758),(763,120960977207450),(764,297140974715045566830726365236),(766,3449113),(767,9335147005214604058805),(768,3547417),(769,282270278373146871828672757766),(772,16175161576),(776,11806479223655571611689),(777,136905439797450),(778,14499591230488700059682),(779,132506923524266),(780,14794739135668052885538),(781,3187043),(782,3186983),(783,100066228912182),(784,30225285546889652440727562),(787,1139547060938957015),(788,1787984033285210178),(791,9335137998015349260457),(792,15089945614031377539106),(793,3186995),(795,8892393607397393236000),(796,3383607),(797,1010267275345448851108805279782),(798,8782716688778993129001801920798742),(799,120410483171473),(800,3547447),(801,136351656902713),(802,3383611),(803,563012083009732650),(804,576511335945879578),(805,13892845713),(806,16980541675),(807,16174522521),(809,9335169526511544615100),(811,183),(814,38687692479194765440761870),(815,3547457),(816,3285347),(817,13208413754460270772294),(818,3285353),(819,68722698223645),(820,792729752825872427),(821,1837523629186285634),(822,13208413748962376736809),(823,16980254908),(824,3383631),(825,59822521210098784730594229708680224808),(826,11437373169657520209951),(827,3514703),(830,133055605555407),(832,76473450461721297465753744),(834,1099011914909565142),(836,517282369375258677201055587897399556145186),(837,7674777888649905578151),(838,68727597850680),(839,576493741612089370),(840,30226576990133590128345116),(842,432),(843,1080944184179867760),(844,1116972981198831736),(845,10551929453568162258970),(848,13892821137),(849,1135043456143466526),(850,10551803340134145040406),(851,16980541676),(852,12765628834200420999194),(855,576508585757302815),(857,3383659),(858,3416427),(859,576491542320398358),(860,3481963),(861,11806492700365767827485),(862,88519276462128),(863,132505110683753),(865,96722109187342873920225336),(867,70376865300536),(868,16175030432),(869,11585118278274758623261),(870,4612231017761558331496),(871,11693206324639258850398830625206598190873434079250),(872,3416435),(873,3449203),(878,13208332681419566997542),(880,1085493968732078287),(882,3408000),(883,931042135182645058132356423741),(884,139104865894636),(885,3506304),(887,1657386792259280913),(888,114363102478407),(890,3473536),(891,7708172398800220013494626989596701),(892,4722884429266077171738),(893,576478346570055702),(894,851278747542053002),(895,10551893412126692425745),(896,38690238400125353480118301),(897,15201202598604196544537),(898,123314603015258981840576578),(899,1441220604195110944),(900,62126433763345),(905,32438814507037),(910,14765203601),(927,68723436568618),(933,9187568490194314084411),(938,563012083009781840),(943,576524531696156754),(949,136126074233618888819594204262700767502362),(953,1089992070801309856),(954,66528239034471),(968,32438814482449),(969,1121528814205984976),(971,819735405792378934),(973,837768498281513018),(975,1116994966062047287),(976,16174547101),(977,86446239585456102966550542),(979,563016481593065532),(981,28455182449),(983,576493741612023834),(985,576517382991372310),(987,4722722284834474082321),(989,420),(991,3758489632),(993,576527280341049400),(995,623996742129952887596410413112),(996,14698094737),(997,1139543761397407953),(998,139104933011644),(999,4722929496602325114972),(1000,1080963969751326737),(1001,103371644061172647355605014),(1004,1116978477548183583),(1008,8855419042361449373723),(1019,1116992773615460380),(1040,70376865202232),(1047,8043744286519219970071),(1048,111830250545370408986271794),(1049,11806492734449621663761),(1050,11806492698165737947153),(1053,1139543212312682703),(1054,58830449360938),(1083,188030850195478),(1084,196819561537571),(1085,563013732679901243),(1086,9335169526511208628397),(1087,3383583),(1088,2629919),(1089,4722776342873476685846),(1090,10588994080701652656157),(1091,28723617905),(1092,10551947470165694996502),(1093,113813010653326),(1094,113813010899089),(1095,3449209),(1096,1292603465826500640),(1097,129207784677578),(1098,26296202859679909463449626),(1099,316950433231937187657113927702),(1100,1094503917638443206),(1101,1693419988130340967),(1102,8486484160886587252763),(1103,199027308986435),(1104,114852675792881974466011165),(1105,1121528813803233487),(1106,8121024568),(1108,3088695),(1109,11437499272096421175334),(1111,72539681625892216029675560),(1113,3481959),(1114,14020088512500852293692),(1116,1058466873409683663),(1117,1117024664487215302),(1118,127008023109774),(1119,3547423),(1120,14955417426364607916704153666395979791),(1121,38688983890906357032017937),(1123,1080949679992578107),(1125,14020088508102268911676),(1126,120960977158219),(1127,10551947470165694996494),(1128,13893157006),(1129,1540294300586926102),(1130,282280554095039643588122443794),(1131,1396182408629731366),(1132,1121528813870096557),(1133,9187527987483609186358),(1135,2629947),(1136,1139547611231568050),(1137,118211392684167),(1140,3481935),(1144,3416379),(1145,2580767),(1146,139104865894635),(1147,1134987379708313724),(1149,1040449725382910154),(1151,14765645984),(1152,16980238496),(1153,120960977592474),(1154,139102919450778),(1155,1139530563230318670),(1158,544999330613231648),(1159,2629943),(1160,104576695600647841765384221),(1161,111838699131638170830815314),(1162,11585118260681968443421),(1164,139102919475360),(1165,3449175),(1168,3383639),(1169,1139547061408858332),(1170,2547999),(1172,108207347069405839422177310),(1173,3416445),(1174,819743101433790518),(1175,1747451636638875714),(1176,1062978718233223343),(1177,1139547611231699122),(1178,1094504467595583658),(1179,3416411),(1180,120960171901073),(1183,13577380161132188794897),(1184,279798327746243231345021263889),(1185,711652309847171095),(1186,9150404814659709632569),(1187,1085494517078286505),(1188,2535600816102142132265419658395682),(1190,114363102445728),(1192,27808651550416138681237526),(1196,138548934582331),(1198,1035930179346415677),(1202,13208413754460270542886),(1204,8633787858466026315806),(1206,12765709898993713274909),(1208,8486340030308973068315),(1209,123615100291544634567647238),(1210,3481969),(1211,1139539913106604205),(1216,14698561690),(1218,98967590625448),(1219,3039543),(1220,1135043461848514770),(1226,9298275992726473170974),(1227,14698545312),(1228,1117021357562339383),(1234,990912328639144095),(1235,104576695564619044209549341),(1236,129207784136843),(1237,1116992772810154000),(1238,11806492734450561318944),(1239,1441220608355901472),(1241,1139543212648317098),(1243,11806492700365767835677),(1244,262473513392650549699564290058),(1245,1139544862318485724),(1247,13651108582383788974135),(1250,1062978719373934731),(1252,139104060407989),(1253,11585073225236054728730),(1254,66195662330929307807113371),(1256,9298276039463637147858),(1258,127008761233513),(1259,9298086821201158496334),(1260,2028466290842674116885172300431366),(1261,1058466323049865370),(1264,131953073455153),(1265,12618090908207934595091),(1266,1414199006430904346),(1268,10551929453568162258958),(1269,3449191),(1270,118211661652110),(1273,8855419025868774957083),(1274,936862535503962271),(1275,851282596235452572),(1280,14020966716625668972576),(1283,986402131404865678),(1285,132505044336838),(1288,11031450212346624032774),(1293,4722884453457749270607),(1294,4722722284834474115089),(1296,139104597270716),(1297,206716776947813),(1299,2028466291749516073564784185065478),(1302,12765628834750780792858),(1303,122407096840658888262115334),(1304,1089992070801309903),(1305,134702188298408),(1306,1441220603993653277),(1307,1139543212648267957),(1308,10551929440373620023313),(1309,139104597450972),(1310,13356005721448725102666),(1311,1121528813870252208),(1315,2535581007851665260734022372622370),(1317,19949416044135956002979846),(1318,132506722214096),(1320,1040449725517127830),(1324,1139547061341700304),(1325,139103993348315),(1326,139103993348303),(1327,1099011914909311159),(1331,1121523315976364201),(1333,11806492700365566509081),(1334,34759975013172765759053838),(1335,3210048751038095417370),(1336,1085494518957400233),(1338,6863008500583537827867),(1340,299613227610234528381664591906),(1344,129208053055695),(1345,2312442299146564760276648040136722),(1349,3514711),(1350,1414162721943052317),(1351,1121529913046130869),(1357,132506923581647),(1359,15089999657227509891106),(1361,120960977551507),(1363,8966176093294126874830),(1366,2028456387322359815825276063072266),(1367,15772377298),(1368,1094498968963309715),(1370,62481180045575623294736281731837919280),(1371,9298276039463032750258),(1373,1117024664486985827),(1374,1058466322848276625),(1375,14020102025498287898653),(1376,129758144512221),(1377,130304208887976),(1378,1117005969499996217),(1380,1286289),(1382,1139547061408899292),(1384,13208386729564038815782),(1385,1094504467595583690),(1387,127558852821063),(1388,132502963200081),(1389,132506923581659),(1390,7674759853358191853704),(1391,1139540462795194525),(1393,1058470172011749515),(1394,1094504467595583709),(1396,1089992070801309898),(1397,133056679338198),(1398,16175038624),(1399,11806492736649853075488),(1400,1094495670428213395),(1401,1058466322848104590),(1405,1139547611231781083),(1406,9335151500564874297500),(1408,15906595026),(1409,1914087023150121030),(1410,1139547611231822044),(1413,1044962122311000233),(1414,1044962122311327951),(1415,851275998628765834),(1416,1139543761330290895),(1417,8670987639222433071242),(1418,120410080518298),(1420,4612231017208178212896),(1421,9298194954321929101383),(1422,8892389116448727556303),(1423,1040451924875935951),(1426,282280554205729115229634494482),(1427,9150679567226556440774),(1429,129206508986510),(1430,132506722107595),(1431,1121528813870309583),(1433,129206576603334),(1434,9003105611338009493718),(1435,86441553801713007995387935),(1436,1117025214175772875),(1437,13208332681419164295238),(1439,13355924648406880313355),(1440,1139544860908757149),(1441,515045625596326953934933082138),(1443,9150666051479267508390),(1444,130306088231110),(1447,4612231017208245321760),(1448,10551947455322220896270),(1450,139102919475354),(1451,127008761233447),(1453,1085497266528444559),(1454,13651113095330338922551),(1455,9335169526511208620205),(1456,8707921672960638042284),(1458,98416425255046),(1459,8966135548799832473746),(1460,114852675792886373519163437),(1461,1094498968963571890),(1462,73450582456316567458594962),(1463,8523413684433464967302),(1464,11806492700365230940177),(1467,1040455773166624934),(1468,16980541628),(1470,129206173147179),(1471,1765440743427858438),(1472,1117025214175879376),(1473,13577744960948678787120),(1474,13959954589),(1475,13892845725),(1476,111829881506892948957519927),(1480,15772434602),(1482,810742502202261534),(1483,16175136944),(1484,1094503917571063974),(1485,1094503917638443174),(1486,1139539913509036205),(1487,1139543212648366256),(1488,12322906976431257542726),(1489,73450730012249808406995078),(1495,8486321992267675230262),(1497,1116991675178483832),(1498,856757874586225719177164103711),(1499,1058466873409249419),(1500,13577348635934797389872),(1502,139104060317884),(1503,1121528814205984944),(1504,13355924648408021327914),(1505,124806650757288),(1509,30225396254380090508771338),(1510,9150404784419448447030),(1512,7626800101776549144912080545464376),(1513,1099011914909573335),(1514,14020088508102268911645),(1515,98967926169768),(1516,247604330274300416515931127814),(1517,8486430102296889712670),(1518,1040418382992457758),(1519,62476251402708055010567875212901515298),(1520,11437499272096421175318),(1521,128105185681579),(1522,981870484633411611),(1525,963853886832238615),(1526,711654509138894875),(1529,963870386016215063),(1530,1085495067438088337),(1531,133605361377434),(1532,708177872841491411418101317646),(1534,11437373169657520111647),(1535,8855473044873370263623),(1536,11806492700915456532505),(1537,94911671576630870917136428),(1538,1819518574713471015),(1540,837769598330101899),(1541,1711436585126035516),(1542,2434178864865948503441732438204450),(1543,9150566947541339070491),(1544,1324114368224616471),(1545,1094495670428459155),(1546,1914089222441812010),(1547,1058466873409659027),(1548,1058466322915647623),(1549,34759975013187609233186838),(1550,9298140900131283918875),(1551,132505111453872),(1552,1121530463808970936),(1555,9187573052624927580329),(1556,9150666051479267893455),(1557,132506990280849),(1559,8892371093253386789040),(1560,8043618171433854951451),(1563,8670987639219748421766),(1566,8043618171438351753274),(1567,9297843626821280489496),(1570,139102919458976),(1573,7707855447465569746147547103592506),(1574,133606435152087),(1575,1094495670428688586),(1576,981871590654828571),(1577,309515236066212734298501742626),(1579,1139547061341700303),(1580,11585037196439035527179),(1583,133605830647955),(1584,990912328639307930),(1586,109412029908202684592807978),(1591,927825091356794911),(1604,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2e16c874b10e1 0xee41dd87931245 0x26cc25385210a16 0x2efc253822085df) (w 0x26ea1fec28d0a42 0x4b42b7884708ee 0x1914447830b0b32 0xb641af86550cb2)) (q (w 0x86418e83fd10e2 0x8ec5cf828d099e 0x1e2c08982ef0402 0xd2c3f6804106ca) (w 0xff6112851a85df 0x44c32a828b15dd 0xbbc43980370082 0x21ac020834b0fda))) (q (q (w 0x2334423428b895a 0xc2c17c84fb022e 0x17ac111821d044a 0xbbe37286b50b8a) (w 0xb5403b807901a1 0xd841b184c70642 0xbe602080370caa 0x1ca4577840310e5)) (q (w 0x19543b586ff03da 0x1042e288bf006e 0xd943c582f9049a 0x205c42987b50226) (w 0x118c1dc8c1e898f 0x131c08b812d108e 0x93402082fb05de 0x44c1b2878b05f2)))) (q (q (q (w 0x44e40b88530f6a 0x7b415e82ff06bd 0x1fb2177c04103d2 0x21943ea834b0226) (w 0x21ac11888290516 0x2b72084c8030212 0x38c44141138772 0xa2e12b8b828463)) (q (w 0xbee16b80e30cb9 0x131e24081a3092d 0x13ee07a815313d1 0x209441185611039) (w 0x1eca283c81f1052 0xde407246518082 0xa8e15182b081cb 0x1e3a32dc88f0b69))) (q (q (w 0x1976403876f047e 0xe461c883930a79 0x1a92394c0e9086d 0x101c218474b910a) (w 0xc5e02083168ed7 0x22423d9cc6f0ef9 0x9842a647b58082 0x1dae1bc876a8a9b)) (q (w 0x1dce62287cb0ee5 0x2b323f6c5850acd 0x172c577480388ee 0x13a60d284e8902f) (w 0x192a21ec3c70879 0x63417d464b834e 0x173e2e7883285f7 0x179a1e8c3f907a1))))) (q (q (q (q (w 0x172c0db45d18ba2 0x179e0d689b8836f 0x225a0f1c18903c5 0x111c47a481d8b96) (w 0x1f3e2e487ce9053 0x2f2419c52d0b7d 0x68405740bd86d6 0x14c62168530815f)) (q (w 0x1f1a41cc5cd1569 0x1041b0405780ae 0x1f0e2e687c28f8f 0xa722e8c18f0ba1) (w 0x172c0f7429d8b8e 0x189e220862683df 0x15a248c4910f95 0x11c4f440578b26))) (q (q (w 0xb643bb47cb8262 0x214e1e183e6908f 0x1ba242ec32b16d1 0x5d21d4c4730752) (w 0xe242d846e981ba 0x152c5f185468713 0x21965c885230442 0x21c63a080e30fc5)) (q (w 0x21ce39c82e71009 0x1df440f812d0fe9 0x224609686a8910b 0x5ca44bcc09042d) (w 0x15b23d1c7a31862 0x1e32144c41d0512 0x1e7c3ed48a7908e 0x1fac16c886c8f3f)))) (q (q (q (w 0x22c65f687ae915b 0x8de03f82370635 0x212445bc2d9102d 0x1fd4118873c918b) (w 0x23263be881f0fbe 0x23363c482570e1d 0x201a461c0411185 0x23764ac8759066e)) (q (w 0x10c2472c5891681 0x2b0c28748e786f2 0xfe402c450f8a0a 0x1be602086f891d7) (w 0x2932476cbff104d 0x3a43a248ef8782 0x23e647384350fce 0x2ae28785870155))) (q (q (w 0x176a2c3c9e1090d 0x7b42d98a01044a 0x179a1b0c36106be 0xc1c02688fd843a) (w 0xc8c21249098612 0x120c419490b8ea2 0x24761ea88d2922f 0x1a8a48fc8cd090d)) (q (w 0x24ac14b40338066 0x119c3c48bd50d47 0x11fc3a8847d0f1e 0x23be27188ee924f) (w 0x34a49dc3370f4d 0xd7c288824d1856 0x24ac32a85b306ba 0x24f60208297006e)))))) (q (q (q (q (q (w 0x229c2d8856f1841 0xa5c49e892b059e 0x119c2e58337124e 0x11fc3a8847d0f1e) (w 0x5b2012c0250cae 0x1b9445886f3126e 0x2f520b6cbed006e 0x119c3c380370de6)) (q (w 0x1e242e4847f0ea2 0xb8a493c47d0f1e 0x24ec3c6493d888e 0x11f43c7878b08ce) (w 0x252e23f8751004a 0x1d4423e83370f1d 0x24c4256494f88fe 0x1bdc3bc84510732))) (q (q (w 0x11c43c086e5126e 0x11fc3a885c50bd6 0x253c2d985110f16 0x9449380370de6) (w 0x11f43c787890b92 0x1104017445188ce 0x252c228840f1263 0x943c584710f02)) (q (w 0x1e9c3c544518cae 0x94477878d08ce 0xcdc23e878f08a2 0x11fc3a8847d0f1e) (w 0x1e3c233893a804b 0x11f43c6847f0ea2 0xe3c3be44518f16 0xf041dd877f1436)))) (q (q (q (w 0x1e1423887810882 0x104228878b004a 0x126458186f488a3 0x14142678bdb0f17) (w 0xeec59a86091502 0xcc3c28471078e 0x1dfc228855108fa 0xe224a5c0250882)) (q (w 0x119c4a5856f066e 0xcc23f87510f1e 0xe26228855108fa 0xcb44588b7d1141) (w 0xe6425683470ef2 0xfb403e83d90f0e 0x144455f407d8ea2 0x2f6c03e875109da))) (q (q (w 0xdc37986f511d2 0xe243be81470efe 0x1e1422885510066 0x1e0423e878f004a) (w 0xce233847f08e2 0x9401983f91701 0x12e43bc40258712 0x11c43c084ad04ce)) (q (w 0x1e242e4847f0ea2 0x1144012847d0f1e 0x219a012c025124e 0xb22019c7e9135a) (w 0x10437a407d8082 0xf721c4c8b30593 0x10450e44518736 0x4745f687588973))))) (q (q (q (q (w 0x1d722e4cbe50ff2 0x1bfc38a48a18646 0x1bac07a85e90fbe 0x12743af49278df6) (w 0x104600874c9297 0x254e0c78714929f 0x1f8a4aac18f0e3d 0x97c317495794ea)) (q (w 0x247e020891e8c5f 0x1da24acc37b086d 0x24fa4adc7890312 0x158442d493f87e2) (w 0x20dc435884510c6 0x257e0048ba290d7 0x12f24b0c2e70e5d 0x8aa25ec1f303d6))) (q (q (w 0x23ec0a3422b8a52 0x16fc23b85298776 0x1ff24b1c66f0a5a 0x1fa24b3c7ff0936) (w 0x104245496b975e 0x5de279817692df 0x2b02279c34d0c85 0x63c3c449798a42)) (q (w 0x254c3bb497b8e4e 0x63c327870a92a7 0x4b422b497d831a 0x1cac418872c92ff) (w 0x25543c048318e3e 0x1e042b0878692ab 0x6343c649838f0a 0xd6c3a4498b8e9a)))) (q (q (q (w 0x142a4c6c7890fc2 0x34a02cc3b500b2 0x263e17183b58c96 0x1d743a883b503b5) (w 0x23612b808c83b7 0x2a7c335857b0d8d 0x136c01b865506ba 0xed601b86c50a7e)) (q (w 0x26461ae85390b5d 0x1d820fec29303f9 0x1d7c203840d155e 0x25242f1869f093a) (w 0x1e9c14e82990a32 0x17343ad87530ec6 0x7cc2b887cf0ece 0x1dd42e6859b0b2e))) (q (q (w 0x1db42e6865b0ae2 0x1d641a287568f9f 0x1c3412b8133090a 0x1c324c9c183034e) (w 0x16ac38e84970516 0x173401b86c508ce 0x11a44a4428b9326 0x165c57582e10ec2)) (q (w 0x16bc3b384430d1a 0x1d6c3a9828b0746 0xdc37986e30aa2 0x1db42b887cf0b9a) (w 0xa2c4b0868c8517 0x1f74367428b8eda 0x6b405b82b70fca 0x1a3c37d82530526))))))) (q (q (q (q (q (q (w 0xc9409983e50f5e 0x151434545ab8b96 0x15161c08b0d16ee 0x85a2e5c3c10a51) (w 0x148c067854b047a 0x33e1fa8503074e 0x6e420e80fd14a1 0x21645e8089010a)) (q (w 0x15ac26180c9087d 0x252a044c5a10ace 0x177c4ec869d0aee 0x1afa064c39d0736) (w 0x2f043d640fd87da 0x15fa281c1ad0362 0x18c42a9857f8dbe 0x144c19484f90e7e))) (q (q (w 0x17142f587ab0d72 0x15fa345c3250746 0x58c15f457f8c62 0xb4413588170d1e) (w 0xc942e286410cbe 0x2454096846e8d7f 0x15fc34982731396 0xc942e285eb0c62)) (q (w 0x14fa237c6bf03de 0x1cfc34585530bf2 0x1ae44ba832909f2 0x10ac2e285eb0f56) (w 0x144c0f783250746 0xca41ca827a8653 0x12842db853f05aa 0x171432f87ab12ea)))) (q (q (q (w 0x7bc19283a30856 0xd3c3c6427b8a26 0x9ec256846f0653 0x1c442a88190f72) (w 0xc941d1842b0a6a 0x2014433851303de 0xca619487d683df 0x14d403881ef0d7e)) (q (w 0x1cc09d4071900a 0x2320f7c17502e2 0x57a046c041031e 0xd1c084415f94d6) (w 0x28605081108213 0x115a237c1430ca9 0x66409386fb0172 0x4243ea453f8dd6))) (q (q (w 0x1bec18082be8213 0x154e2e2864101c6 0x2842160c2dd0581 0xc240a0820b016e) (w 0x1043d745f98616 0x104407683a08d17 0xe8c14d83e48743 0xa32349c631153e)) (q (w 0x22c1f542198432 0x2cca1c1c3b10706 0xc0435b43eb87e6 0xf9602086fb07ca) (w 0x5c235bc18b02f9 0x30fc3ba46bf8f96 0x1ebe3a6855111ea 0x1e2e2d2878b1311))))) (q (q (q (q (w 0x142c02c8249161d 0x11f429385bf12ee 0x1ebc084878b0e9e 0xdc421d874509a2) (w 0xe9c59988fb07ce 0x1cf4220874d0b9a 0x1a9c21d8b488493 0xfcc3ba856f0ace)) (q (w 0x1cf441d8749094a 0x142e3a284410e9a 0x1f0c3c5c6570c85 0x1d223d7c4410e9a) (w 0x11041de87af09da 0x1f2e3a2873d07e6 0x142c3e5848907c5 0x1226252873d07e6))) (q (q (w 0x1bd445986f10cc5 0x1d3439e83f30b9a 0x87c53c450b8882 0x165c2d784f90532) (w 0x109c37186f30d72 0xa743af80370dea 0x14442b885c70d1a 0x1ccc62b84ed0e9e)) (q (w 0x1d1424d874d0e76 0xef4491874e8de3 0x1dd428585710776 0x42424d86f10e92) (w 0x11043a687450912 0x12263a3873d07e6 0x904052834d011d 0x2ddc6178aed03ea)))) (q (q (q (w 0x154425480271852 0x22f41dd83810882 0xfcc24488fb074a 0x7fc61740278e7a) (w 0x1cf41f98489117a 0x60c3748a50811f 0x1d3c353894d0abe 0x12640428a3d0e62)) (q (w 0x1ae404787491176 0x11042e286f5117e 0xef41cc83810e8e 0x122447d88bd00da) (w 0x9c084873d07e6 0x9243a440278082 0x1cf41f9802707a2 0x1ebc3a240278882))) (q (q (w 0x1d241ff83b6810b 0x1cda042c441010a 0x8ec5b08345090a 0x148c25189350452) (w 0x114a047c183049a 0x2960c1824d068a 0x197c05287070e71 0x15c42e385970dda)) (q (w 0x23c08488f50e9e 0x11043a68aed0306 0x152c1268609099e 0x23e04283ff0a46) (w 0x4242b8865b0b2d 0x11c43a785cb0b8e 0x1824267808f08fa 0x23e04284410e9a)))))) (q (q (q (q (q (w 0x1cbc572893b0211 0x11f423f83c70e9e 0x186c48940a588ce 0x89c4a485db081a) (w 0x11a462941f58ae2 0x1ccc14c81f5053a 0x16d436987430e76 0x7d626d81f30b9a)) (q (w 0x14644a484d503f9 0x7d42d885af08d2 0x15c43a1873b0e66 0x16d436980370de6) (w 0x7d626d81f30b9a 0x101c21d8abb0aad 0x165c0fa8741155e 0xdc2da86e30da6))) (q (q (w 0x13c408485710d1a 0x1d342e680850966 0x7d604787490882 0x7d4593843b13a1) (w 0x23c04284410b4a 0x60c321890c811f 0xc3c10b84970696 0xc74110822b075e)) (q (w 0x128c2b78505126a 0x23d432685270b7e 0x214052808f0e9e 0x1cd2042c4410e9a) (w 0x1064169408f868e 0x1520fac56f014b 0x16bc26787490a22 0x42202ac5970746)))) (q (q (q (w 0x1542b78571014a 0x11c439c84410e9a 0x1bcc37185c50bd6 0x2143a3808f006e) (w 0x1560478739064a 0x11041d4841916a9 0x1b1c0fa8108814b 0xd2c39b864304e6)) (q (w 0x17ac3a6868f095a 0x24fc38541f58b8a 0x14442968ac90e92 0xc7419185bf0e5e) (w 0x110401b86c503ea 0x11c40478739004e 0x1543a780a5022e 0x23a45d040558082))) (q (q (w 0xfc445d86f506e2 0x1cd2052c5350b9a 0x1d3400986430696 0xd74279873083eb) (w 0x1c2c18e80750136 0xfb4200866f07ba 0x23a40fa8183092e 0x11042e286f50cbe)) (q (w 0x9c02a87410736 0x10423e80850e8e 0x12b41a5848c8137 0x171c0478739064a) (w 0x11043a6809b0e9e 0x1e9a0facaed0306 0x14a43978109065a 0xffc0fa846708fe))))) (q (q (q (q (w 0x23c39c84410e9a 0x7d604d874f00aa 0x1bd405286b908c9 0x1cbc564870b0b8e) (w 0x7d43a485130e02 0xe6c04d874f0b8e 0x23c39c80550e82 0x2143a384410e9a)) (q (w 0x15c41d14055804e 0x19ac3188bb88137 0xfbc362829b0af6 0x1d5401b88210eea) (w 0x1d0c39d87330a26 0x173404280270e8e 0x1d14220874d09a2 0xc4c2df40a580aa))) (q (q (w 0x1c2c5648afc83eb 0x15bc3778a5f0be2 0x20843ba86c50c86 0x2943a7847d006e) (w 0x173404284a5004e 0x11043a6874909a2 0x1af2052c0550e8a 0x19ac18e84970c62)) (q (w 0xdd423e8b790922 0x15c42b986630e9e 0x1dd44f5829b0ade 0x1cec39985b51042) (w 0x13442e680270e86 0x126c220874d0e92 0x1543a280a50212 0x16c2052c0850e8e)))) (q (q (q (w 0x9bc53c8325084e 0x1b4c2cb885d0ab2 0x16d43af86e30de6 0x1d3c2e38571006e) (w 0x1ccc084849b14b2 0x7f63a687450e76 0xc942d7851109d9 0x1bcc05283ff0b8e)) (q (w 0x15439c85c7006e 0x205a0ffc4410e9a 0x51c57681830f16 0x197c0ff856f17a6) (w 0xf3c3a785c70b8a 0x1ce40fe874d094a 0x9c02a80a507fe 0x296422080850e8e))) (q (q (w 0x2941ff844100aa 0x27d40d44027811e 0x2162458ba080ab 0x23e12b818f0265) (w 0x842052c5e70615 0x9845fa41fd8936 0x85e5cc810883ff 0x1f34084422986e2)) (q (w 0x234403380a88483 0x2dac08440a987ee 0x1c5403a87de8493 0x1cac03a882a8533) (w 0xb4e0718026853b 0xc4e2968bbd0a95 0x4221a6c3f907cd 0x9bc18443758ada)))))))) (q (q (q (q (q (q (q (w 0x2b940844327864e 0xebe07a802e8753 0x2faa1dbc8e10211 0x2cec04242d385a6) (w 0x292c315837d0c52 0x27ac1cd84fd0412 0xb4a042c0410b6a 0x257c08442098c9e)) (q (w 0xf1e46687be86fb 0x256c24343d1914e 0xf9e0208801118e 0xfbc2a183591041) (w 0x34c012871c87df 0xfba229c2e3081b 0x10401b86c509b6 0x13742d483b487df))) (q (q (w 0xd5c1aa88390d8e 0xdc36285b5111e 0x291c2ca43578082 0x1041ae82e105ca) (w 0x18c42be86c686bb 0x11a4335835d06b2 0x1bcc1f783570d12 0x76c01b86550d8a)) (q (w 0x256c3a9875b0ec6 0x265c0bc80410312 0x1f6429984010792 0xb8c069818308a6) (w 0x5fc38e4357927a 0x34c1ab840505c6 0x35c2f7806282ff 0x10241128045012e)))) (q (q (q (w 0x5440a785b31402 0xcdc235896d090e 0xdc37986070caa 0x167c5a886e5126e) (w 0x1bec07686eb0bd2 0x1c8a01bc041023a 0x12843bc4045831e 0x10411a40638f1e)) (q (w 0x35e02087b6812f 0x476387818d0e15 0x4740cb818f0e61 0x53e04787f8823b) (w 0x17a449389e912ad 0x1d7a0a8c0410dd6 0x65e020840f0ae2 0x115a11ac12d13c9))) (q (q (w 0xe821abc12b073a 0x198c3fe435d824e 0xb4448443a19002 0x4221dac1ed04e6) (w 0x9fc08443ef8832 0xa0e141810884ff 0x42220cc5890211 0x159c08444538ad2)) (q (w 0x121e2b5810888cb 0x12a2244c4a30211 0x1041b1448b8aa2 0x12362c2810886c7) (w 0x1672248c0410b35 0x1042cb44a38082 0x135602085988953 0x42220fc41f0211))))) (q (q (q (q (w 0x10429e441d883a 0x13ce02085ae89db 0xd7a143c2870211 0x1042a1435f8082) (w 0x129e2a884a689fb 0x422282c9890211 0x104357431b8636 0x14a64e881088a17)) (q (w 0x42229ec5511245 0x10436345439132 0x137e02084de8abf 0x1bda2b3c0410b01) (w 0x2b4c08445698082 0x15b62a88ae88ad7 0x2baa2b9c6850211 0x10450d457b8aa2))) (q (q (w 0x161659381088b03 0x29aa2c4c5510c25 0x2bc408445958082 0x16665b681088b2f) (w 0x3122cdc04116e1 0xab408440c58082 0x16764998108855b 0x4222cfcab70211)) (q (w 0x2d9c08445a9954e 0x16c657d81088b5f 0x30022d9c0410d1d 0x2fdc08445b58082) (w 0x13862a884e08b8b 0x42203fc07f0211 0x2a3c08445c78bfe 0x79e0f381088b9b)))) (q (q (q (w 0x4222f7c5510cf9 0x309c08445f19826 0x1ae020806a8bff 0x20d2303c0411445) (w 0x1045e846098082 0x24e02080928c27 0x42202bc55100ad 0x32240844629989a)) (q (w 0x196e55881088c57 0x10f2337c0411105 0x1544401443d8aa2 0x1a1662f81088cfb) (w 0x422119c0410465 0x313c0844147828e 0x18f6020863c8d13 0x99a324c0410c91))) (q (q (w 0x412133c1090082 0x15440df41058082 0x5a60b48108837f 0x422029c0530211) (w 0x2c14084468f8fda 0x1aee02086ba8d5f 0x1b3a0f1c04103c5 0x1042c746bd8082)) (q (w 0x8c602082308b1f 0x26da17dc04105f5 0x10408746c78082 0x1b3e5cd8108821f) (w 0xd0a1bfc04106fd 0x154451843438082 0x141e2a885068dcb 0x2c421c8c0410721)))))) (q (q (q (q (q (w 0x15443b946e98aa2 0x1bc62a888288dd7 0x4222a8c55110d5 0x1044934237846e) (w 0x1bde47281088deb 0x24fa2c3c0410b0d 0x1040b646fb8082 0x79602081e482db)) (q (w 0x422380c0411191 0x1041b042898512 0x1c3e02088b086c3 0x422019c0410065) (w 0x172c08440ab8156 0x1cd64b181088b97 0x264213dc04104f5 0x1040af475f8082))) (q (q (w 0x32602080c882bf 0x4222bfc0410afd 0x1042a940898112 0x14fe020853e8aa7) (w 0x422020c0410d25 0x8743e340c38186 0xadc2ed8321060a 0x17ac32f82d505a2)) (q (w 0xc1646388008213 0x3fa349c2570f7d 0xb5c07f47738646 0x1ebe16c80fe8f17) (w 0x3fa0aec15d0d95 0x18e45f046cb91ba 0x126c60a47b78caa 0x3143fe47cb8592)))) (q (q (q (w 0x52c0ad47cd8ffe 0x134456840c18182 0x121c2b7855e8297 0x1f3e321801282b7) (w 0x14b42df88d9055d 0x190c0c980fe855f 0xc8c2208443004e 0x1f5608187db0eae)) (q (w 0x15b23ebc31d07ad 0x1c523f6c3ab08ee 0xf8c3ef48038a66 0x14441e183bd0df6) (w 0x1c540df853d0fd6 0x1b14223853308fa 0x2a2c08383710286 0x1f543f1802f0562))) (q (q (w 0x20841b283ca9043 0xbc1588a8b11a6 0x14f2410c7d50fc6 0x208423987d5087a) (w 0x1e4c3e887c69053 0x67c47c831d0e2a 0x10f41e587df0b7e 0x60c4148447074a)) (q (w 0x15b422d83b90bee 0x50c32a882108e6 0x1f5401782b11516 0x132c0ee858688b7) (w 0xc742d082af0f2e 0x26940cf813f11f2 0x1f7c2df85b90306 0xe9421e89190796))))) (q (q (q (q (w 0xdc41588a8b088e 0x10bc22d846100be 0x2084239856d005e 0x1f1a157c8290faa) (w 0xf8418e8715013e 0x16fc0c1819f07b2 0x10f448c83cb0fbe 0x101c4148447074a)) (q (w 0x19dc54582af0862 0xbc0a182b10caa 0x2084239856d0732 0x2b5c3f3409f8faa) (w 0x122c32885a10546 0x10f43f687df0b72 0x15b404f8829074a 0x1f54017882108e6))) (q (q (w 0x1c4c2ca8630813f 0x26943c987db0fd6 0xdcc3bb87e70cd6 0x45c3ef850d0ca2) (w 0x118421e86e50772 0x1f743ca87e50ada 0x101c15181430caa 0x1cdc0c984350816)) (q (w 0x234c3f18471088e 0x1f5401782b11516 0x74c04c42af8eae 0x187435687e712d6) (w 0x176c30a83ff147e 0x94c12782df0fd6 0x199c51a824d04ae 0x15ec0e181930e2a)))) (q (q (q (w 0x1d5c3ca87e508e2 0x1eec4f581430caa 0x15a430f41c38b26 0xf2c07381c30fc6) (w 0x1d5c15784470e6e 0xac40cc81430de6 0x27c3f886950bd6 0x1faa073c7d5005e)) (q (w 0x119c2368aed17be 0xcdc17088b509e6 0x1f743ca8643033a 0x50c37186f30eae) (w 0x39c3f7868d179a 0x153a0e1c09f0fe2 0x14e428887eb07fe 0xcdc17884f3049a))) (q (q (w 0x12a40e18777099e 0x1bcc07387ef179a 0x27c3f881430dc6 0x316424e409f8eae) (w 0x39e30d85d30276 0x1aac2ed851909bd 0x39e19284f301ce 0x127426f83350135)) (q (w 0x18d433086650c32 0xf3425a80e704f2 0x1f9421783930baa 0x1b4c37987dd0f2a) (w 0x7cc34a85eb0f76 0x15c40a186e30952 0x3b4079868d05c2 0x1fac43d87da81cf))))))) (q (q (q (q (q (q (w 0x101c327813d0fd2 0xbc29884310af6 0x1a4454f87a6827b 0x234c21a840b0cd6) (w 0x11fc09e839301ce 0x1e543f28443005e 0x1ddc04f814d0fba 0x12a40f982b11516)) (q (w 0x1a342b881430dc6 0x39e2c9868d0c86 0x1adc08b8c610fbd 0x101c56487151472) (w 0x2a2c46984350fc6 0x11fc39b82b10bd2 0x1104223802f17e6 0x1ddc04f80e70fde))) (q (q (w 0x1b4468829881cf 0x1ddc15180db06e2 0x1104017809f1592 0x2b245f987150316) (w 0x1cdc04f87770882 0x1fbc24087ce827b 0x2b2438a818b027a 0x1ddc04f80e70fe2)) (q (w 0x11443f1413d8e6e 0x1fa414c83ed0cee 0x131c158892d09c2 0x68c378853311fe) (w 0x1fc4240813d088e 0xd9404f877701ce 0x39e0c98756813f 0x1cda09ec34f0f81)))) (q (q (q (w 0x254c564853301ce 0x15ac3f340e7827a 0x1f6c04f82668387 0x1f243f187f10692) (w 0x6243bb81930e6e 0x1d5c0ca871501ce 0x70a0f9cac9032b 0x16dc04b87e909a2)) (q (w 0xfb412b83c30fde 0x1fac04f83b9088e 0x1fc40c1864f092e 0x7cc38a819501ce) (w 0x25c23f8194812f 0x39e1b28776812f 0x25e04b8737031a 0x3fa0cac3cb01b5))) (q (q (w 0x25c3f881c3864a 0x25c00941f38fb6 0x17b43f781f30902 0xeac34441f38c86) (w 0x4b448187e2855f 0x23c3bb42f1822e 0x1fac5648715027a 0x12043eb807e8727)) (q (w 0x25c12b83930fe2 0x2b2438a809f0fb6 0x1b240a8407f8fd6 0x1fc04b81950346) (w 0x4f43bb8ac90532 0x2420cac441005e 0x1fc42d587e90882 0x2e1424986af05e2))))) (q (q (q (q (w 0x1c5403f819507f2 0x4f43bb80971592 0x2e1a03fc7db013e 0x1fc0f980918346) (w 0x54408b8562832b 0x1c543ef80970972 0x1ddc0ca8ac90532 0xf2c06b4151827a)) (q (w 0x25c21681510346 0x65456487150fbe 0x7ca09ec13d0eee 0x4f4017844300fe) (w 0x131c1e185be80ff 0x17b403f41518676 0x16fc1ff8262832b 0x2ff4455877883e7))) (q (q (w 0xcee07a850c85e3 0x48c36383230129 0x48e42187670ffe 0x1b6c35886730301) (w 0xb4416a86190bc6 0x14bc23e81f28727 0xafc60882bc83e7 0x166434285c4857b)) (q (w 0x2c040fa8980885f 0xfbc220850508e2 0x12920fac42f0492 0x10fc1c384318756) (w 0x10f634481f507de 0x25c080850d0eed 0x118408b843d01ba 0x14dc26a410187de)))) (q (q (q (w 0x1acc44783d909ee 0x1b1c32a86590ce2 0x11043f784430c86 0x1fa426185470fd6) (w 0xe941d587df071a 0xdc42b783b91602 0x1f6c21f8757090e 0x17c406385970196)) (q (w 0xe6402f81010f2e 0xfbc04b868908c2 0x17e23881f50932 0x1f243ab89410e29) (w 0x16c2063c097032a 0x21f403d40cb8a42 0x11cc2df80c30196 0x2c9448a407b8a42))) (q (q (w 0x195435d807b0fe2 0x934127825311e2 0x1bfc0f1860b10fe 0x1f943e487150532) (w 0x5841e583cf012e 0x46c02f802f01da 0x1ee3ed81950eae 0x1f6c03d80c70fd5)) (q (w 0x1ee02f81610796 0x1dc1e985f909d9 0x1d5c08d832d047e 0x25d447888bf032a) (w 0x1fc43d582970d2a 0x1f6c04b87dd0f2a 0x31c0f38584818f 0x133c07984f10fd6)))))) (q (q (q (q (q (w 0xbc1bc87e70a86 0x2b6c03d837100be 0x1ec1bc87e70912 0xf3203dc05f005e) (w 0x96a063c40b0856 0xb641af40cb872a 0x78e1c582b08203 0x1f2a0f3c6a31195)) (q (w 0xfb427641f58a26 0x1eec48d843484b7 0xeb21c6c4070717 0x1fca1cac889025a) (w 0xe5440343ad868e 0xb641f2443d9096 0x108622c842088a3 0x3032160c0e90581))) (q (q (w 0x79c07f83d70856 0x220435241e78746 0x116e0c480f50d76 0x9a421a8407076d) (w 0x3a415882f31516 0x133c265878488db 0x22940e68371096e 0x1cc416e82c10e52)) (q (w 0xac454586950c82 0x124e46687c68583 0x21da160c2c10efd 0x227a25ac80b01ea) (w 0x19dc35a83d915b2 0xda41b382b1052e 0x1e4c40c44b789e2 0xfb404e8511090a)))) (q (q (q (w 0x1ad41f083d9113e 0xd9c15882970cee 0x98438c84f106d2 0x1dea04ec4b7049a) (w 0x27425644b78692 0xd3c3bd409d9012 0x2a2c2ec80f50987 0xdb4139855d0daa)) (q (w 0xc0433a44df86d6 0xd6e16b85b506b6 0x1cec22d864f0eb5 0x111c40c44e186b6) (w 0xd6c39d84e105b2 0x1a1c32f88bf0c82 0xd943bd80f50bb2 0x282a1adc1030fe6))) (q (q (w 0x38c1ca880d074a 0xda4221873b031a 0xe0408187f306d6 0x130c04e835b1016) (w 0x9840fd409d895a 0x2821adc405034a 0x23a41ed82fb05ae 0x1adc306860f0bfa)) (q (w 0xd6c38c80750316 0xd9c327873b05a6 0xb4405240a186d2 0x182435d8323049e) (w 0x21fc47886550b36 0x1fcc08d823f0c16 0x203c03a8187068e 0x148c61540038006))))) (q (q (q (q (w 0x1d6c001871904c2 0xe04e88130142 0xc9440b83b50e0d 0x93418e82188143) (w 0x29616c83630202 0x8661b5836d137d 0x203217dc4891535 0x137c140880b163a)) (q (w 0xdac1b682fb04e6 0xc404809d1026 0xda44bf4003875a 0xa8410c428186d6) (w 0xe00187c48433 0x72443242a1896e 0xd3c150848916c2 0xc3bd809d1026))) (q (q (w 0x27604e88130a46 0xa862908b2f0a79 0x1fca04ec2190139 0xc3bd809d0692) (w 0xfbc23c88b88007 0x1fcc59b880c813b 0x1b408b834715e6 0xdac1b384fb02e2)) (q (w 0xfd401c434981ea 0xd1c3f98281101a 0x63c38c40398ef6 0x24dc1a480390106) (w 0x21dc343867f117e 0x202c1a7877b01ea 0xd262a687188073 0x12ec03a83ed099e)))) (q (q (q (w 0x23a445983e107b2 0xd9c07a88770d06 0x2044405836d06d2 0x25bc1f0435b8006) (w 0x20241ad84c286d7 0xfb41a440398072 0x20241f083d900ea 0x1aec406875b013a)) (q (w 0x1a540cc865f0502 0xd9c16488e90562 0x1fcc1a7877b06d2 0xe62678039068e) (w 0xd9c01c83890975 0xe6001881106da 0xe204ec2810985 0x1fca01cc3ad0432))) (q (q (w 0xe43e242198432 0xae422288768073 0x1cec3dd89eb0982 0xd9c16c82d71032) (w 0xf54001881106da 0x3f427b40398072 0x23a435c84bb07b2 0xd9c3dd82c913d6)) (q (w 0xc408836d06d2 0x151a07ec0391026 0x27ac25d84cf07f2 0x13dc28883670f76) (w 0x204c1b682c90d72 0xda400188110072 0x1cea001c0fd1012 0x63c0c687190a66))))))))) (q (q (q (q (q (q (q (q (w 0x3f61a387c48073 0x862140c1990501 0x12d4261421981fa 0x206422087c50573) (w 0x1eec48d89eb0cc6 0x2054408836d06ce 0xc7456f43498006 0xe435d81010eb6)) (q (w 0x1f1416c834f0ef6 0xe42d888188073 0x197c35c889f0a22 0x3f43f986950592) (w 0x1fcc140877a8073 0x3f61a3834f0562 0x274406842f0571 0x122415881991516))) (q (q (w 0xd2410c83470fe6 0x203204ec2b30f8a 0x28f440d803901fa 0x27440982c90d72) (w 0x20541b683690432 0x1f72001c7c50006 0xa32001c0030696 0x29c42e389b317ae)) (q (w 0xab42d640398912 0x23ea04ec1c904fe 0xc3e240fd8782 0x54624081508007) (w 0x72610b81dd0959 0x2dbc10b82451721 0x2e420e4c1c90912 0x173401541dd8912)))) (q (q (q (w 0x774030856b0a1e 0x85c2a181f90912 0x1684229402b8392 0x167a0fcc489058e) (w 0xb2c1638039013a 0x12240fc858507fe 0xac0e48543042e 0xc42015c4891722)) (q (w 0x27601580398876 0x7260ba890d0539 0x223c32a84d5129d 0xb4c0e4860d10fe) (w 0x69432184cf041a 0x2c2c1a7807f098e 0x1bf40c183410696 0x15bc519831d061e))) (q (q (w 0x8ac4e4849706ea 0x27432685bf0636 0x18411083a70752 0x77424485270ad6) (w 0x11042d085a880c3 0x122401c84650a52 0xe9c01cc0610056 0x91c256407f8ad6)) (q (w 0x1fc280803910a6 0x139c2c8409d83ba 0x14c5a341c9838e 0x2742b984c90392) (w 0x8bc01c8a9b0702 0xac0ee806100fe 0xdc4285402b8912 0x1dc09581728073))))) (q (q (q (q (w 0x1863da817080a7 0x1fe411858d0e45 0x2760b9888106c5 0xd61d880351831) (w 0x5262318aa30291 0x7261718ac90239 0xdc41c0850b005d 0x64e0c986c683bb)) (q (w 0xaa0fcc48914b5 0x8661c3843f07de 0x14a2115c1f90055 0x22dc400422f883a) (w 0x91e43787eb10da 0x8bc0da82130959 0x8be2448b910432 0x122453385cd001d))) (q (q (w 0x2dbc21d85ae801f 0x84c1078215001e 0x12245c88219001a 0x225a007c22b045e) (w 0xa0c12281e1038a 0x18ac04483750d9e 0x3c0da841d0512 0x12245c88219045e)) (q (w 0x3d448e400f8456 0x135c2544089906e 0x7164bc8a36836b 0x6ac0d886dd0f51) (w 0x7160e2886483c3 0x5c2107c0031559 0x85a0b8c2bf124a 0xb610c802d070e)))) (q (q (q (w 0x3fa10ac4451851 0xc141194217860a 0x19411f42198f12 0x17a4137821d03da) (w 0x16cc345821707ce 0x21443d882b10a1a 0xc143b488010f12 0x16ca032c00312b6)) (q (w 0x20042868217056e 0x12b41a587eb060a 0x256c3c48145022e 0x260409fc13f026e) (w 0x177a10bc41f028b 0x19d41618c0503a2 0x192115c00301ea 0x8be058806589d6))) (q (q (w 0x9164818459140d 0x91213fc13f00da 0x25ec06d4245827e 0x3d4122808304fe) (w 0xd3c3c4834b0fd6 0x916256841b106e 0x51210cc4eb0431 0x126c4314245848a)) (q (w 0x55c1df846284ff 0xa0606c81a308ea 0x1a9430588f11519 0xa043c4876912b6) (w 0x4fe0818801027e 0x17a435b8ac90e4d 0x1fac41380f50562 0x3d409f87490432)))))) (q (q (q (q (q (w 0x91432b87eb04e6 0x1e2410b81031002 0x106c0a2413f906e 0x1b1a09fc365027e) (w 0x113447341458f6e 0x19dc54583d9042f 0x209c42d88ed0562 0x64e16b81928433)) (q (w 0x24bc103861b04c9 0x10240158863041e 0x10d4328837311da 0x21443d888d3086e) (w 0x1ae41588a8b104e 0x91600188450592 0x40c400818d0461 0xd943c4813f108a))) (q (q (w 0xa06221883684cb 0x55c12281351001 0x11fc47f8497078a 0x36409f80b10012) (w 0x9943a4828101ea 0x1c9a09ac3650f12 0xd144008ac91186 0x4fc4228b87104e)) (q (w 0x1fac1b28789031a 0x209a0abc749026a 0x1c9c0db8075170e 0x21141a28ac91002) (w 0x1fac1b28789027e 0xf20dbc86f026a 0x2408a82cd1592 0x2607d80d9050e)))) (q (q (q (w 0x25ec24380cd09d1 0x16f201ec0d906ca 0xf40db8481067e 0x2409c82cf050e) (w 0xf60ab81350fd6 0x120419f80690181 0xd9409f800d02a2 0xf41768590801b)) (q (w 0x1fac0048139001a 0x2417a8157026a 0x2609a87eb02ae 0x20043f085530465) (w 0x195c3f582d70206 0x240c181a30e92 0x261b28789027e 0x4fc42284430111))) (q (q (w 0x195c3f583650f12 0x4d43f5400d8012 0x9cc0b8403d8cae 0x40c034c8010fc2) (w 0xf40c1874905ae 0x195c3f5800d05a6 0x4fc1b287890012 0x22fc300810e8013)) (q (w 0x29b4343806f0cbe 0x1432006c00311a6 0xd943c4800913e6 0xd94004895b027e) (w 0x3d414082d2807b 0xf61b28789007a 0x1fac1a28365045d 0x1772044c009007a))))) (q (q (q (q (w 0xa5419986550c12 0x116c0b8806110fe 0x1fac45680f5045a 0x3060c388510f62) (w 0x30201bc03710dd 0x20dc38e87270cae 0x21140588443088e 0x1e2400489f30ed2)) (q (w 0x226044813f06ca 0x1da4422847d006d 0x24044828102fe 0xde09f83650f12) (w 0x195c3f582d30a19 0x1e244f98037030a 0x261b28009027e 0x177a002c0030009))) (q (q (w 0xc2f040378006 0x2c6001866a8113 0x175a060c0030ba5 0xc51740cd8006) (w 0x3ee001897281b3 0x5ba087c00317bd 0xc09d41158006 0x4c60018130826b)) (q (w 0x230209cc0030c05 0xc162413b8006 0x54600186bc827f 0xbe2068c00301a1) (w 0xc38241578006 0x61600185f282df 0x57a0c3c00304f5 0xc064415f8006)))) (q (q (q (w 0x6de00181ee8193 0x2120f7c0030d7d 0xd3c3c440038006 0x8b617e855a810b) (w 0x1722018c3470061 0x62c006422f82c2 0x62e4be80d2801b 0x26aa119c11b0d15)) (q (w 0x9161eb835f04ae 0x762132c6950cbe 0x1a6a043c3b3010e 0x219a0a9c0f502a6) (w 0x21a43f487ff116e 0x21e04384ac84f7 0x6e40438c17186d 0x21a2140caa3010e))) (q (q (w 0xa0e3de885702a2 0x238a143c3ef08c1 0xe24568408b8116 0x148c02c80ce8513) (w 0x155415f405987ea 0x83a067c2d90922 0x215c06d82a300ee 0x20b4209840b0f7a)) (q (w 0x111c3a7818d0716 0xa8e327874e841f 0x3941bc89e30275 0xae61cf8b3e855b) (w 0xc7c2ed81150109 0x2163d888511002 0xb16183804d0611 0xb1e4ad8ac912f5))))))) (q (q (q (q (q (q (w 0xb2e2d982b70a19 0xe4a04ac0950f8d 0x126c19088b30da6 0xf5c16487bb0f7e) (w 0x214443184850266 0x38c03442c98f62 0x22f42ad42cd85ae 0x20041398895059f)) (q (w 0x1242f342ed8fc2 0x81c17780d085eb 0x1be40f286550c82 0xb24103c1430d2a) (w 0x218c3d8885110b6 0x209c103815685df 0x1ec442882ef042a 0x3fa103c48b10c6))) (q (q (w 0x1d2442282070642 0x156c03480f1059a 0x200413987e1112a 0x81e037811480d3) (w 0x302a10ac4450ab5 0x4c20a0c32b0282 0x11c08880b3002e 0x2ce06085da802f)) (q (w 0x44660c83b10501 0xdaa177c4890b5d 0x84c4e242f986f2 0x29e05387ea8427) (w 0x9cc16e80e302e1 0x272c46f810082e3 0xbf619e891685bb 0x160c16f829f06bd)))) (q (q (q (w 0x3e606680f8853f 0x14c467888900f2 0xc840f482588613 0x40424288d7063e) (w 0x106c09b89da861f 0x1dbc14587688623 0xabe23c82ae8517 0x722195c3ef1601)) (q (w 0x117a19ec3650886 0x34a09bc41b026e 0x1e3a171c2e30f92 0x3144049433f8792) (w 0xd1603888748683 0xc3201ec03d0d2d 0x1c921a3c09306aa 0x25a1a4cbdd031e))) (q (q (w 0xd645dc434f8cae 0xd6e3af84d486ab 0xd9e4d5818f114d 0x3ea1b4c9ed087d) (w 0x7c06240fb80f2 0x13c41e436b803a 0x9cc161404d809a 0x75e0eb84ac86db)) (q (w 0x21221b9c3250f15 0x5c4f4437591a6 0x73411443898d36 0x22426280ca8453) (w 0x33c21a40cb944e 0x33e44785e51236 0x11b21c5c04d02e5 0xdc312439585ae))))) (q (q (q (q (w 0x1fe21d4c1d5073f 0x15642ab8273081e 0xece1a983b4875b 0x33c1ba43b597c2) (w 0x29442543759236 0xdd44248659116e 0x8b611680f51836 0x22aa1baca371729)) (q (w 0xefe26784a31152 0xdb20ffc4e303fd 0xed40ab436d81ea 0x3d433743c181ea) (w 0x1b440538550878b 0x53c38f40a7852e 0x2820a7c7811096 0xa5c47881430caa))) (q (q (w 0x1fc459b88068143 0xd0c3f143c99096 0x24443ab43d98fd2 0x1d5a1edc1950fc6) (w 0xb6422d43e1832a 0xf9e3f187611092 0x30aa205c32503cd 0xc94035426184c2)) (q (w 0x1fa420587ea8837 0x10763f287950fb6 0x1f7a20fc57f030d 0xaf203dc0f500f6) (w 0x106c3c7443589fe 0x127c044869e8837 0x10fe30388548877 0x35c226cac90e2d)))) (q (q (q (w 0x1c5a229c64f05a6 0x5ec37f82d30e3a 0x1f6c23e8453045e 0x12b415885e90696) (w 0x1166439868c88a7 0x2374625445b900a 0x114c403845b0c9e 0x114e40282971256)) (q (w 0xa7422dc53305a5 0x98414c445f8fde 0x1186052852104c3 0x2a34187864f0ec5) (w 0x140c04f827305a6 0x1d41e7853508c2 0xd2c22f84ad0696 0x23c435a8641095a))) (q (q (w 0x79414b86950caa 0x114c1e781430cde 0x21d419289ca861f 0x1f9447e44618fde) (w 0x3fc13781ed08cb 0x10941eb83410e1e 0x11b614b88f111ba 0x3e223cc2090329)) (q (w 0x13c43f883d905ce 0xd0407f81af04ee 0x11e446e842508da 0x79403c80770cde) (w 0x11840b0829711e2 0xa5c47884ad0696 0x3e6229812d061e 0x24dc54584671769)))))) (q (q (q (q (q (w 0x101414b82b1092e 0x60c19e848f0316 0x27da07cc16101f2 0x14b456484031392) (w 0xd2c39a84950d02 0xc74189430f95da 0x12140808313849a 0x4e21ecc34b0fb6)) (q (w 0x36c28682f300f2 0x21cc1a587db05a6 0x269c4d787590c9e 0xa5c49b83d9100e) (w 0x17a402986950cbe 0x12b43ff88050562 0x1aea201c0f90056 0xa643ab85330c86))) (q (q (w 0x114e221855a884b 0x11b659b846185a6 0x11b423cc1950849 0x3d44d383e088db) (w 0x1433c84170792 0x2244516853f084e 0xd2c236827b0736 0x19bc0f28079095a)) (q (w 0x140c0298403025a 0x24dc35a85e90cbe 0xf3c14b82b10d2a 0x2e1207cc0f90056) (w 0x60c0c5817f080a 0x21c207cc16101f2 0x1d021f0c6c30c9e 0x5e40c684038c9e)))) (q (q (q (w 0xf841f2446d82c2 0x12b41a587e305b2 0x212423686950cbe 0x3e60b080f90ff2) (w 0x22f21f0c32505b9 0x14cc38b44a380da 0xa841dd80fc8953 0x15141fa8c2e81fb)) (q (w 0x1f7c45b882c8543 0x201a1ddc7f51056 0x12d6402879f0d1a 0x12d4251c4a303c9) (w 0xf2418a83da896f 0xeec25b855b081e 0x24dc2f48a8b0cbe 0x195c14b82b10d2a))) (q (q (w 0xfa21edc0f9037e 0xc842a044b79686 0x30401b837f0b9e 0x130603682ce86ff) (w 0xc7407a87350ab5 0x1f7c56280ff07ca 0x3e43fa83db0cae 0x20437b879a8987)) (q (w 0xc3e2e5830e898b 0xa845e1852d1391 0xc3c1a8894703e6 0xf6c0b083810b96) (w 0xa5409c42a18986 0x1434179806f00e6 0x13d2039c0ff01b6 0x1314187c4e504be))))) (q (q (q (q (w 0x11f441944c58906 0x13141178061063a 0xd443ed879f01ea 0x584150855b0cae) (w 0x30ba150c4c307b6 0xe041fa83e90486 0xfa42968b5a8487 0x97e12f8524898b)) (q (w 0x1d5c2a5824d0f21 0x4b4537852d0e2a 0x90c2ad80310542 0x195c1a884c506e2) (w 0x5a2150c4c302c2 0x97c15082fd0102 0x5841a8824308fa 0xfd41ed84c30cae))) (q (q (w 0x2b1407f40818986 0x1fd441683250cae 0x1ce20b4c08101f2 0xef431b42a18e06) (w 0x1e7c17ec3f91416 0x93404e44c3900a 0x110c617806d0c86 0x130c09683f9117a)) (q (w 0x130e32b81690702 0x18611788dd00c1 0x1ce438189210e51 0xbf41b880610c9e) (w 0x1f6c3cf80f507f2 0x156c0b48081100a 0xa8c03042fd8cae 0x21fc16c80f50e06)))) (q (q (q (w 0xa8e43a83c90fe2 0x6543ab846b02d9 0xa8c1e283250fd2 0x195c2ad808102c2) (w 0x5a426182fb05fa 0x2060b483f907b6 0x3e440f80fd0459 0x20432b87e30ff2)) (q (w 0x2c340e683be81fb 0x1c0c3a0416996ee 0x19d431c83f90c9e 0x122c0b4855b07ce) (w 0xb6407c881f01fa 0x195c3f182731092 0x212a07ec0810ff2 0xb643fc80fd1632))) (q (q (w 0x20442486570fc6 0x1bdc187800a81fb 0x90c2ad83e70906 0x207c0b081f306a2) (w 0x20432b87f901f2 0x70c425400b81fa 0x195c3f182d90016 0x2e04087f91092)) (q (w 0x5843d9864f0845 0xc601884ac8103 0x5840c580f90102 0x4542ed400b8016) (w 0xc8418f804904aa 0xa140ab81e50cde 0x1fbc43682730b66 0x3e609688550f72)))))))) (q (q (q (q (q (q (w 0xa9a07ec25501a1 0x113c0644169834a 0x1bbc1ee8019072e 0x95c1f880a302fa) (w 0x49c0a186c500ea 0xb4c564817a8033 0x1c5c25a80a38a66 0x2004158808d0bd2)) (q (w 0x21ba064c7db0f3e 0xf8403487490de2 0x4b43f588ad059a 0x1a600586570192) (w 0x1c84242832101f9 0x5b614c82650e22 0x70e29982d3013d 0x1ef442b80fd0909))) (q (q (w 0x3f619083250fe2 0x70c07e8093013d 0x19bc03b807902da 0x3e403484b903ca) (w 0x2c32b80c9025a 0x2254229873c80d3 0x1f7c562827302e2 0x32409680691056)) (q (w 0x1c7a034c00b0cae 0x23442588710a66 0x1f8c16c88b717c2 0x1a5432f86410cae) (w 0x1a43fc8849108a 0x69449c40698016 0x1db207cc4810193 0x79207ec72b02d2)))) (q (q (q (w 0x200445682ed00da 0x195c034800b0fd6 0x233c103888882e3 0x176c0ef86d7117e) (w 0x130404e41c384e6 0xc7c0e182d5112a 0x12cc12b80950642 0xfaa04ac273025a)) (q (w 0x119c064409d8702 0x3d40a98951045e 0xe641b8855b081e 0x20c44683e9117a) (w 0x12b4046871707f6 0x195c0b887db0f3e 0x2cdc04f40c980d2 0x22fc03688bd0ab6))) (q (q (w 0x1a4064869503ca 0x23442240c98cae 0x694483884a82a7 0x156c41783e7103a) (w 0x54c38f8083117a 0x21243f182d9095a 0xf3c32b80c90ff2 0xb1a034c00b00d2)) (q (w 0x3d41a340c982c2 0xdc1bd810682a7 0xd741ab849d0d3a 0x2a2c0cc8343032e) (w 0x1a541588807117e 0x201438b87390a66 0x41e20787990fea 0x5e40b8cac912a9))))) (q (q (q (q (w 0x41c0968346832f 0x123c07a818d031e 0xb641864107867a 0x3d408387f91092) (w 0x123c2598657012e 0x1ce2083c069067a 0x20c20e1c7170c96 0xd9c4808be1130e)) (q (w 0x9cc19e848f0306 0x20c25b4207812e 0x4b4256820707f6 0x25c07a81db089a) (w 0x123c0b0840f0cae 0x1a419e8189031e 0x1a40cb8107079e 0x3d4167406982c2))) (q (q (w 0x41e0f2866f00da 0x1fac0cbc0f508c1 0x200442286570cde 0x5a438f41db8016) (w 0xaf4078839e840f 0x95429f85a305e6 0x1214080839b04a2 0x20143ed879f0ffe)) (q (w 0x14c320865f0ff6 0x1ad42818695117e 0x117c43a422d852e 0x9ea038c7ef00e2) (w 0x1fc2121c7e908b6 0x84407a813d084a 0x1a7c33d81cb082e 0x28b429f84270112)))) (q (q (q (w 0x5b4121839b1122 0x19bc25c807900e2 0x140c116812d03ca 0x1a5445f865f00a6) (w 0xa5c35a82b10332 0x212c18e820680e3 0x22dc080808d0d86 0x1fe442487e305b2)) (q (w 0x195c34a865f02c2 0x14cc38d408983b6 0x2b1438083bb011a 0x1a5432f808900e2) (w 0x5840ed802b0cae 0x22f2038c0690966 0x1a401540898106 0x156c2d18674827b))) (q (q (w 0x20c1cc88bd0a7e 0x94412a8717111a 0x3fc04684ad0c82 0x1e7c4008695090a) (w 0x1fec3cc88050fb6 0x195c03880690016 0x72e08387ee82db 0x19bc19180ed02a1)) (q (w 0x1e540ca87e90eae 0xb6417082e50fca 0x1dcc3ab41db825a 0x76c0838207832a) (w 0x5b40e584a30ab6 0x41e32b8071027a 0x12b441780890e3d 0x1f8c16c83e5011a)))))) (q (q (q (q (q (w 0x41c3fc8849108a 0x1c600580710cae 0xd22044cac90e55 0x41e0b0817f1592) (w 0x5b60c7844d02fd 0x56a0e5c07102c2 0x2244179840704d2 0x5841b78367053a)) (q (w 0x4b40bb82b10332 0xcf4247809701ea 0x846240805c83b7 0x20b4448840702b5) (w 0x19a20adc2b10332 0xc94250868b049a 0x4b434a865f02b6 0x9a40e684ad00da))) (q (q (w 0xd1416c82f317fa 0x32408381db0422 0x60c0e5812d02ee 0x3d4034816102fe) (w 0x1a54320848f012e 0x1c432b813d067a 0x5840bf81710016 0x24439c400b80e2)) (q (w 0x584048811c80d3 0x20c32580a8820f 0x5840bf8183020e 0x2e25680710016) (w 0x12143f840718cfa 0x4540db40838266 0x82c01b862c8153 0x4f6050882c820f)))) (q (q (q (w 0x3fa0adc3ab1629 0x1b441d981df063e 0xa5c12882550bd6 0x21b413981570d2a) (w 0x5de42a87b90fde 0x21543f780a110e9 0xc7c12a84348397 0x1e406841db8642)) (q (w 0x36c128825500ee 0x1fbc43681df82ae 0x1712105c8550f72 0xb41248b651352) (w 0x2072007c489001e 0x3d4067402d81ea 0x23743d38806819f 0x846233847508e6))) (q (q (w 0x148c30b823b0a95 0x58432b835107fe 0xb43b7422d8016 0x72a016c7570fee) (w 0x20ac40281770b4a 0x2c31384b482ef 0x1c7432141cb8cae 0x1fac191826501fe)) (q (w 0x14cc386423b8eae 0xc3422182d28487 0x5dc0e5809f05b2 0x12cc2788657045a) (w 0x4ee13a813a8397 0x143406d82f3029a 0x3d410880130d96 0x1e643fa87db0f3e))))) (q (q (q (q (w 0x3d422842118896 0x156c108809f0493 0x8b425981770396 0x5de00584f10cae) (w 0x122444984210a51 0x12241d58b128397 0x72c57182118696 0x2c007865b03f2)) (q (w 0x2372007c1770912 0x1c5c20080ff0c7e 0x1fd4400879f0ba2 0x46c28641cb8016) (w 0x82c46e87af0eae 0x8b42288194845b 0x30c0fc81cb0416 0x1224217855b00f6))) (q (q (w 0x30e0058177001e 0x24845fe82290871 0x2b141dd86550c72 0x14a420380c30fbe) (w 0x10bc2ad807b03f2 0x2c0bb8489001e 0x161404e85ee801f 0x444140838507f2)) (q (w 0x2c00783b108e2 0x584148818a801f 0x1c7439c409d8306 0x43e137810e8187) (w 0x1c5a0bbc4750e39 0x72e04b8367061a 0x3d40e5818d0185 0x195c19e848f012e)))) (q (q (q (w 0x63c00582e308ea 0xc32061c161001e 0x72c06181770c86 0x123c32b809701ea) (w 0xcf40b082e3031e 0x2ff2061c00b001e 0x78c2f2837116ae 0x25c24483670f76)) (q (w 0x101c19e848f00f6 0x165c5db821105de 0x58400782e308ea 0x60c02e80c30016) (w 0x58400782e308ea 0xfcc08840c38016 0x58417184750186 0xc52007c00f0016))) (q (q (w 0x2a32061c40707aa 0x20143f7876d04e6 0x5de0ed81008223 0x1aea0edc205060d) (w 0x195408d83230596 0x45c2e241f98286 0x3c40ba420b8596 0x18744ac81d482eb)) (w 0xc5c12882550bb6 0x108c2b11516 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,145657968881091017273216750478759542538250),(2,1805962143481282566),(3,70730646913613845308473515),(4,16107331696),(5,1117019715812147231),(6,19109680905699914192738925119757533201),(7,1117021915707818015),(8,626446022704158281875865084041),(9,1139531660124422176),(11,26127463994128974080537096271970471788561473650703),(12,2047628078051506941291794001784775734800301508877126688785),(18,14832353310),(19,14429650968),(20,837755302798901281),(21,129208120197234),(22,41875712355463882260721434476763406364),(23,14362787926),(24,16174932113),(25,96723216208173269390852128),(26,1058470171944542343),(27,1823976541990764550),(28,109407245885471),(29,1139531116342124698),(30,1080939785864740919),(31,12322888959833724805134),(32,8295815047059457006195102043095072),(34,1035907085977788447),(38,58830448975883),(41,10551947481160811274251),(42,515045625707156075652431675536),(43,9298240003512141242424),(44,132506923425978),(45,9298140883638609731611),(46,14765260945),(47,986406528108871734),(48,623987673119892043589476409366),(49,96723363565939879458504734),(50,72542412077327681185513490),(52,932347387983642648),(53,9150404802557564420126),(56,76473708761180371510255647),(57,282267860447734166629275320337),(61,4766908536861892264854642502131735),(62,517964540790104090),(63,86446682532540587306115098),(64,1085480765128712223),(65,9297978734806208741408),(66,39880612835046621321395870992745816074),(67,14698537099),(68,136349978918928),(69,118211392954503),(70,62126165319697),(71,563012079787958289),(72,13892821145),(73,517946946456313882),(74,11601353052495474909730381347532284220424931843977408671899665),(75,12214255649),(76,891425031574052344718489354278),(77,4612231017211802509372),(78,132505915367455),(79,12214755382),(80,37783175091530654948974624),(81,708178173892170009934991458335),(82,96723400707168341942788128),(83,4868357730336064831845895062315120),(84,7890565455356656166736593024065546),(85,9187537018878160076914),(87,66498594717059124198318225),(88,224307083640904),(89,247603725516224686323537100806),(94,247616118444865889210602700806),(96,1751918947952836614),(97,116004315652127),(98,517972787932479526),(99,517967839459205205),(100,131948911796255),(101,2194618929131117547133707317349356692469336431889643290630),(102,1769933346462318598),(103,15532703508846111809567),(104,136122750940485778154724214206602305159174),(105,86871888756769),(106,12765561280206010277919),(107,355801964828868625),(108,14942272545964605792262),(109,17594266599438),(114,103367400792108542871592982),(115,12214255646),(124,139102113734801),(125,123615579906890551015989263),(126,9335169497366767304720),(127,4026990624),(128,1441218405239021600),(129,187),(130,460562359671187540424050270239),(131,32038157726939636452900870),(132,71952335094390630085134960507564015639),(134,136905372819687),(135,511805451490984387251182630103880235900962),(136,777501304935043455967577399327),(137,914318695018381448),(138,14351814606019314769930),(142,86871620321313),(145,4746623645332425819207001845456928),(152,222846737750257574251306500102),(153,68723436552224),(154,14351832620417824284678),(155,8117553798961654112403),(156,34456525915544701768908806),(157,156544844201038249854373295587863847723023),(158,5111677286176934997575028611407904),(159,309521583996802982460778831906),(160,114859537981668596111482906),(161,413),(162,34758794281953104350126102),(163,995415378846400626),(164,66499000662538279307149450),(165,108203325485551235583762470),(167,76170370253894177145102426),(168,145657469609199642671983077534381105168402),(169,34759827313132031034253338),(170,16174686353),(171,247611886318976968973818789919),(172,9335169515515353694236),(173,129207314391194),(174,37782326473739374294351901),(175,435578046205519662110949182453532078579718),(180,139100838666385),(182,837756396002091039),(183,15053052125886106181711),(184,981871590722191393),(185,1288047087694594062),(186,10551785325735635435527),(187,29233489526839273614888698357685578835960189435936),(188,981871590655082529),(189,86445058993852977741291542),(190,10551893412126692392977),(191,10604478497),(192,921139219441970303187357696050),(194,23575307942155871548686342),(195,20771621603098540048358049804645171234),(197,1085454381278830623),(200,1053928081825472543),(201,1441184320042803225),(202,12215099446),(203,102258272624663),(204,3514715),(217,139104932995303),(218,1693419988130259017),(219,963203790936997240536834424849),(220,124804368777350),(222,14905419600110310195234),(223,139104865886323),(224,86446239720617418101612566),(225,932347381339586576),(226,139104396075234),(228,10604445729),(229,5030498150412183038775670935306256),(233,1324087979945549830),(234,1324114368224616454),(235,136904701427881),(236,13893189774),(237,11585037196439035723821),(238,8523328116590299766815),(239,2292159897098957734867316498489366),(240,1612415116274950179),(241,47834259308566),(242,409860003831472142),(243,2535598340524442599377111775199264),(247,3189129079498501617188107814150684140422447110),(249,16980517037),(250,4612203994514123972650),(251,1121528813870358736),(252,265742616732360733),(253,132505111232672),(254,896306371617738378730550288463),(255,9187564043225038971025),(257,981868287690743863),(259,819687571532988448),(260,1085453825550311447),(261,4442380051873208270412149067874335),(262,1058472916629209118),(263,623997043032719737165170597910),(264,153824579533666828973326343569675781423126),(265,1062978719373975691),(266,136901681160278),(267,103366958025214777568649291),(268,594280739692173385789124304976),(269,1053944578930204810),(272,129758144512209),(277,421969577030705656456758333513648002187274),(279,981886983817388059),(280,3357573164031870754841),(281,270248416054075421),(282,11585118278274758623263),(283,1139547609687761010),(284,139103993192618),(285,614090803152112627430698958880),(286,71335294263840300300902575),(287,10551803340134145040398),(288,139104932561010),(289,1139496477899587600),(290,96723215973965198516518944),(291,792357796619945124310748626976),(292,4464503911444576993311),(300,277328793864097631546246447120),(301,1657439569421631592),(302,950361788171845811),(303,1085494517749375145),(304,596758433159788865334093799439),(305,1139543210836074669),(306,9150404794864540024864),(307,563012631691485213),(316,11289668611578937106450),(317,792357796619918102712984354848),(318,11289920815357093109778),(319,8855491060922825105507),(320,8670960626971927199878),(321,343043508290350041451459899711208093335570),(322,32438948806682),(323,990912328974418034),(324,517972787999858726),(325,9298276037809067155484),(326,1139543212648169648),(327,10551785325185745502233),(331,416),(332,7600878292668978028559),(335,921124107869225121421245808665),(336,1020135437826468415689523150880),(340,139102986346675),(341,1139547611096924190),(342,3813583975953095399874167421898407295639011343),(343,1058466323385000050),(344,428),(348,13355924648407215857675),(350,93702598165047054264844328),(352,7895918115859816964126),(354,1414163272303001611),(355,131951999451169),(356,4868357695575536308212293714706464),(357,18136064266755552825303066),(361,83566574952471),(365,11437526317883373985814),(366,36574249064727902658232346),(369,120407127719969),(372,139103993290962),(373,614054529363309102598229131288),(376,767579045237236939775961128998),(377,30790016974870),(378,32040223802813787805122575),(379,132505916383377),(380,463918595677175822),(385,7505387856700126030729720984199195),(386,1080966175620202557),(388,389298149470488493894053819065873750753298),(390,517946396499173398),(392,8670956121173276205203),(393,139104394649649),(394,1540278906819895327),(395,4026990640),(396,1053921485226065969),(397,1139547610761887858),(403,11585073224685896048666),(404,16643981342),(405,130306826494066),(412,2515266397298923014271456770277404),(413,391843406298734618),(414,1761313),(415,1134993977985957921),(416,65892287042749350055206967),(417,37783175096029308653264927),(418,76171477274726773384159287),(419,4243016879569996300310),(422,132505044336782),(423,442401),(426,111225640025577860217905185),(429,7708246677015855167254775164534840),(431,175925887434784),(432,7870515857365382719099762496520224),(433,175925618933792),(434,159),(436,968387732626915470),(437,517972787932028935),(438,93695994163116321102151711),(439,927828394321231905),(441,562982392705581081),(442,626470506329994801637519245342),(446,8486470661086043594866),(447,53171574250564517535711672885842100230),(449,8670956121173276352647),(452,26127463994133792572641112112475806934302799896598),(453,86442144147048117584379915),(454,14160683030),(455,1035945575999725770),(456,1657386792527667271),(457,33801217365467661710479232388333880489371964375074),(458,9335173960282250076185),(464,886437612163849164542370693178),(465,563013732679901244),(468,30829084315358019092299782),(470,916141522391061676920597569591),(471,963870379506655255),(473,777461105199692869254003482673),(474,6369444173131509922946491580030998),(475,1139547609016713330),(477,792357796619792001923417751584),(480,3501638965414092419356260011880152476537847839),(483,8855148803290304872478),(484,5801393134317497750423480742182943),(485,963870386419859479),(486,63779392733266),(488,74962256073004392680521758),(490,343),(491,4026925088),(492,792358098592902410504822538272),(494,1504246261309063182),(495,15772377242),(498,2176968032515577339926),(503,120410953375858),(510,33853944816827836666282018),(513,1085487367500546072),(517,2535598340524442599377111708090400),(518,711654513299431454),(524,139104664068210),(525,76171477040524195503800350),(526,4868357717036552249655011769237536),(527,170161124192880507379894968313065742172194),(530,53174251895106884669345747629615865871),(535,8338914727845095194738),(536,126459072700619),(537,7600896314770914394139),(538,51509653890049997393332488773183012898),(539,188022327394326),(540,1540278906820018198),(541,34458297014635613919461382),(542,5111707018196975146580953457221654),(543,25234964581),(550,102265117949968),(554,1558296054712582170),(555,1558295504352788506),(556,74960263689518299743150138),(557,1139490424008990743),(560,837716813382148119),(562,450642212826580781818586660874),(566,1085487363003785247),(567,321),(572,6490997545789414632435167934013455),(578,66524144861216),(579,134154512908402),(580,129208120270962),(581,15705333875),(582,139104933027954),(583,14362001441),(584,206716307144760),(585,96722920717973624549802014),(591,194621209395299),(594,15705358563),(595,15436898419),(596,1139512970574250000),(598,174),(602,9298276008123998036026),(604,355801964828901393),(606,1612345298024603689),(611,139102180843673),(614,139103993299132),(633,1711436585663037500),(638,1657386792259289136),(643,7505070978810781986970028349177906),(644,129207784579242),(645,47833453879327),(646,17594266632214),(653,33853944816827836330737698),(654,307042076882518938999410982946),(655,1639378441600868396),(661,1121523315976298665),(665,16979796113),(670,1139547061006073971),(681,18438295717155610491609113),(685,14362820694),(687,8121122872),(688,111829881547431942942285874),(690,16980246688),(691,113652751979878864227467348),(701,129207314858099),(703,20771621605576233810990787261303758882),(704,517970588104056911),(708,136903896154227),(709,139104932561077),(711,2312474499490454489182211777249312),(714,1441184319908610073),(718,1139547610090455154),(721,2312442301262406305528384630046738),(725,450647957179610338971116322833),(727,8338874179505261527154),(729,32989308665882),(730,1441184869798633497),(733,931042139757982528365619109949),(737,136353871740985),(738,120410952908914),(746,13651153631026661179442),(749,14315123789751604543522),(753,15089887040847405711394),(754,3449143),(756,3514655),(757,3547451),(759,120410886234227),(763,120960977207450),(767,9187537021625127215218),(768,3547417),(772,1441182120080048145),(776,11806479223655571611689),(777,931005871798895159290219675704),(778,14499591230488700059682),(780,14794739135668052885538),(782,3186983),(784,30225285546889652440727562),(788,129207314866290),(791,9335137998015349252265),(792,15089945614031377539106),(793,3186995),(795,8892393607397393236000),(796,3383607),(797,1010267275345448851108805279782),(798,1072108970797892674968132771862),(800,3547447),(801,136351656902713),(802,3383611),(803,563012083009732650),(804,50583642456090),(805,13892788369),(806,16980541675),(807,16174522521),(808,56630687948822),(809,9335169526511544615100),(811,183),(814,708177871660773688811612012558),(816,3285347),(817,13208413754460270772294),(822,13208413748962376736809),(826,11437373169657520209951),(827,3514703),(830,1139547061341610099),(834,124255217016946),(836,990912328974811250),(837,32989308600346),(838,68727597850680),(839,1139547610090717298),(841,62126165327889),(842,432),(843,1080944184179867760),(844,1116972981198831736),(845,10551929453568162258970),(848,13892821137),(850,10551803340134145040406),(851,16980541676),(852,12765628834200420999194),(858,3416427),(867,1441184320109936669),(868,16175030432),(869,1135009371148189728),(870,4612231017761558331496),(873,3449203),(880,1085493968732078287),(883,931042135182645058132356423741),(884,1139531116610969715),(885,1139531666701942899),(888,139103992750195),(890,62266394973562410019053594),(891,1139531664151781490),(892,517946396431958042),(893,1657386792527716369),(895,10551893412126692425745),(897,15201202598604196544537),(900,62126433763345),(905,32438814507037),(927,68723436568618),(933,37781108803955435071840278),(938,563012083009781840),(949,1540347077950365775),(954,66528239034471),(965,32989040082969),(975,1116994974383554617),(976,16174547101),(977,86446239720617418101612558),(979,563016481593065532),(981,28455182449),(985,927828394858102817),(989,420),(991,3758489632),(993,66528037625912),(996,14698094737),(998,70730646787462470421659686),(1001,103371644061172647355605014),(1003,12683968544),(1004,1116978477548183583),(1008,8855419042361449373723),(1019,1116992773615460380),(1025,1139510771550961680),(1035,1441220604195176480),(1038,37783174879837282938126358),(1054,58830449360938),(1059,819742001720664094),(1081,1116994972370288697),(1084,196819561537571),(1090,8043708259925788049435),(1091,28723617905),(1093,113813010653326),(1094,113813010899089),(1097,129207784677578),(1101,1693419988130340967),(1102,8486484160886587252763),(1104,927827290380279867),(1105,1121528813803233487),(1106,8121024568),(1107,1116992773749678110),(1109,11437499272096421175334),(1110,1117024661197946937),(1111,72539681625892216029675560),(1113,3481959),(1115,11806479223651947700256),(1119,3547423),(1122,792356586586802898517040226336),(1125,14020088508102268911676),(1130,282280554095039643588122443794),(1131,1396182408629731366),(1133,9187527987483609186358),(1134,138550948626493),(1139,1540287703248683087),(1141,132505044082827),(1143,136905372786909),(1144,3416379),(1145,2580767),(1147,1134987379708313724),(1150,32040223802816536584192010),(1151,14765645984),(1152,16980238496),(1154,139102919450778),(1156,6368939089060312379133258705018920),(1157,94906506713487256041439262),(1159,2629943),(1163,139104395690141),(1164,139102919475360),(1166,63228026216470),(1167,8855148803290573307934),(1172,108207347069405839422177310),(1173,3416445),(1174,819743101433790518),(1176,16711598166),(1180,120960171901073),(1185,711652309847171095),(1186,9150404814659709632569),(1194,981871589849776161),(1195,8043618185727237677083),(1198,1035930179346415677),(1200,702645112874147868),(1202,13208413754460270542886),(1203,8634112156672665083962),(1204,8633787858466026315806),(1208,8486340030308973068315),(1210,3481969),(1211,1139539913106604205),(1213,1080950781652107297),(1217,7505070978810781734718419558088734),(1218,98967590625448),(1221,1116979579208007713),(1222,708174246064032567532456902743),(1223,113810057953313),(1226,9298275992726473170974),(1228,1117021357562339383),(1239,1441220608355901472),(1252,139104060407989),(1254,66195662330929307807113371),(1258,127008761233513),(1259,9298086821201158496334),(1265,12618090908207934595091),(1268,10551929453568162258958),(1269,3449191),(1296,139104597270716),(1302,12765628834750780792858),(1309,139104597450972),(1310,13356005721448725102666),(1324,1139547061341700304),(1326,139103993348303),(1335,3210048751038095417370),(1345,2312442299146564760276648040136722),(1349,3514711),(1350,1414162721943052317),(1359,15089999657227509891106),(1374,1058466322848276625),(1378,1117005969499996217),(1380,1286289),(1389,132506923581659),(1398,16175038624),(1401,1058466322848104590),(1406,9335151500564874297500),(1408,15906595026),(1420,4612231017208178212896),(1421,9298194954321929101383),(1423,1040451924875935951),(1429,129206508986510),(1430,132506722107595),(1435,86441553801713007995387935),(1436,1117025214175772875),(1447,4612231017208245321760),(1450,139102919475354),(1454,13651113095330338922551),(1455,9335169526511208620205),(1471,1765440743427858438),(1474,13959954589),(1475,13892845725),(1476,111829881506892948957519927),(1480,15772434602),(1483,16175136944),(1486,1139539913509036205),(1497,1116991675178483832),(1500,13577348635934797389872),(1505,124806650757288),(1509,30225396254380090508771338),(1516,247604330274300416515931127814),(1517,8486430102296889712670),(1520,11437499272096421175318),(1522,981870484633411611),(1532,708177872841491411418101317646),(1534,11437373169657520111647),(1537,94911671576630870917136428),(1543,9150566947541339070491),(1550,9298140900131283918875),(1556,9150666051479267893455),(1566,8043618171438351753274),(1579,1139547061341700303),(1586,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f429784191289 0x106451d42298b7e 0x97c1148263128a 0x3ec286422988ee) (w 0x11cc37540fb81b6 0xa46238809c845b 0x8fc3e481f90531 0x17a43cf86430fee)) (q (w 0x195c00582b101fe 0xa8e03888dd053b 0x14343cc813b0fe9 0x53418682f301b6) (w 0xa9e32182d30277 0x112c151809f0c9e 0x4a151c6570016 0x17ac08882cd8f3e))) (q (q (w 0x2c23986570d2a 0xbb622d870c859f 0x1bec3a9876303be 0xb3c45083230476) (w 0xc7418285bf0a22 0xa8c0a186c5053a 0x8ee00584730cae 0x8ec04f81a3054d)) (q (w 0x195c005844b045a 0x40404d87f08477 0x4ea04dc8dd0222 0x27c1a282d9032e) (w 0x8ec123827b0136 0x50c34a86550bd6 0x3c005844b0546 0x109411f409b8cae)))) (q (q (q (w 0x98c5d941118eae 0x8a44e485bf0c6e 0x11cc1ff825f0a5a 0x7e414c823e8277) (w 0x1e7c32187f7034e 0x11c457688dd01fe 0xd4409d82b10bd2 0x2c04d865702c2)) (q (w 0x9c3cc80168277 0x11241f280db0a1a 0x654327864305a6 0x17ec2f4813b029a) (w 0x195c22581430562 0xb3440240178016 0x4ee32b800b08e6 0x1da404682ed07c9))) (q (q (w 0x195408881f90fee 0x44615885e90286 0x1ee4132835302ad 0x22b416c853310aa) (w 0x156a114cac50c86 0xc7407a85bf0656 0x65411480ff07ca 0x195c239813b0222)) (q (w 0x44600b800b0136 0xaf40ea800104f9 0x9542ed861d0c66 0x4042c789af066a) (w 0x1f6c3cf8807090a 0x12cc3fd8799100a 0x91c3dd85e50136 0x195c00b81430caa))))) (q (q (q (q (w 0x2dc0a840018222 0x1f943ca809b8526 0x46c0fc8a8d0d4a 0x3fc1eb87f703da) (w 0x17ac15885e911ba 0x11841f242298d2a 0x6541a282d90492 0x91c13d80010452)) (q (w 0x5c08881430caa 0x1fda000c657001e 0x7e41f286430122 0x156c09d809f01ea) (w 0x424580711852 0x52200bc00f0cae 0x1a22038c087074a 0x2442248111874a))) (q (q (w 0x584239801700e2 0xe2200bc00b0002 0x1bb430687390c02 0x124406780f50c9e) (w 0x15c42ad88dd066e 0x1e7c4038b1f169e 0xfe42258799100a 0x40058017013e)) (q (w 0x243c1af40cf8cae 0x4ee32182d3057e 0xb41b8811b14dd 0x110c1d2855b07c6) (w 0x9cc1fc88dd0276 0x2c00b809f019e 0x1d3a016c6570002 0x207431c88750e06)))) (q (q (q (w 0x193c32182d3057e 0x27c0678273005a 0x195c00b800107f2 0x65411487e8805b) (w 0x195c00780170fb6 0x5c32b84b4819f 0x22b416c83448277 0x3d409d83e50477)) (q (w 0xb4614855b019e 0x5c00086570916 0x68c224402d801e 0x11c424b80710222) (w 0x11c4088413b87f2 0x11c05d81848223 0x143403982f3003a 0x1e64400858f01b6))) (q (q (w 0xf9407a83cf0ff6 0x4442ad80f50476 0x5c016813b019e 0x195c007800b02c2) (w 0x1f2439c40018002 0x8ec0e5830d002f 0x6340c1822d012e 0x123c07a8161031e)) (q (w 0xa4432b8097067a 0xb6005800f0002 0x1c5a061c0c31231 0xc941084017802e) (w 0xdbc4bd872d0e42 0x9ac02e833d091e 0x17940d78bfd002e 0x3d425987bb05e6)))))) (q (q (q (q (q (w 0x30c11d818d031e 0x5840bf8475013a 0x60c19e848f012e 0x3c32b800b0002) (w 0x121c0e3859080bb 0xc54265840709de 0x9a45fe81cd03ba 0x1eec1798a8b0bca)) (q (w 0x472067c0f50562 0x4460c180911272 0x30c11d80cf00b9 0x5840bf8475013a) (w 0xcf42478097005a 0x2c32b80010306 0xc8c1194001801e 0xb623780a48017))) (q (q (w 0x45c08d815908c5 0x25e32b87ee80bb 0x4b409a883f0bb5 0x30e1a587ee813b) (w 0x9cc24282d902ed 0x216c42687a90fce 0x1eec2f281430caa 0x13cc17283fc819f)) (q (w 0x30e05080c28277 0x1dd20acc1350bb5 0x145c27c41778ae2 0x147c27c41c7840a) (w 0x1b0436f818105fe 0x1b4c18f83210bc6 0x2d5442441cb8f76 0x9bc0a88117025a)))) (q (q (q (w 0xf342ac840704ee 0x1eec36987b910aa 0x81411284f883bb 0x8460f48288840b) (w 0x3fc3df81cb03e2 0x6fc43a41f18936 0x1db424084cc837f 0x8ce402831d0646)) (q (w 0x8cc1eb83b3012d 0x1a542f5880510aa 0xc7407e409789e2 0x25c07f808d0d8e) (w 0x25e0a18655100a 0x20f400d804b006d 0xc0417f850d02e6 0x6f436f818104ee))) (q (q (w 0x17a418f83210bc6 0x12e3dd86d30562 0x3541cc805d1091 0x155421581510606) (w 0x1d340c0829f04ee 0x1cac31885330dbe 0xf5c0ee82570536 0x1ee442a84bd0096)) (q (w 0x6640a1865510ea 0x1eec36989eb0562 0x954025405d8936 0x126c02e80ff0f7e) (w 0xa5c35a809710ce 0x201443a81bf10da 0x442a87b910be 0x1d94327874480bb))))) (q (q (q (q (w 0x934110828c812f 0x194c18e852107ae 0x5ca06ac001094e 0x37c0af803700de) (w 0x176c12c81b701c2 0x136445240df837a 0x1d3c17387bf01be 0x237418f83210c9e)) (q (w 0x1ef442b88070a6a 0xac42f481430caa 0x2c02488fc81c3 0x1d3c327876f0cba) (w 0xf5c17082e705ca 0xac42f480e101fe 0x3f642b880702c2 0x21820afc2d317c1))) (q (q (w 0x427880d501fa 0x19f43d140d580ba 0x1fd203ac64f00ea 0x14cc38b807518ae) (w 0x86a07ec2b10bd2 0x35c31e843311d6 0x19b4169828f04b2 0x1d64197834b0fb6)) (q (w 0x17a434a853502c2 0x1fec3dd89eb0562 0x1efc11187390f32 0xa5417940d790e6) (w 0x1f6c33682d30672 0x2d7c06b814d0696 0x1e643fd87bb13d6 0x1efc11189670ffa)))) (q (q (q (w 0x35e25680fd10e6 0x35c07f86570f3d 0x35e00080d500ba 0x1d7207ec34b0e6d) (w 0x14cc386807518ae 0x17a407e80758c9e 0xb9c25680010562 0x84207ec32305b2)) (q (w 0x1d8c39780df09b2 0x5363b387650ea6 0x5340dbc34b0329 0x50c32a853502be) (w 0x1eec2f282b10bd2 0xac42f480750f7e 0xc7c19080fd095a 0x406a805d0646))) (q (q (w 0xd2c3fb407581ae 0xd2c3f281bc81fb 0x12400d8277006e 0x8fc54681ad043a) (w 0x17a407e800b0d4a 0x12b434a85eb0562 0x50c32a810107ae 0x3f607f82e505c2)) (q (w 0x3f40a6c1b70959 0x195406b80750202 0x2d5203ac05d0286 0x9dc14140d7880e) (w 0x193c3b7811b151a 0xb8417382e50e9e 0x1a542f580e101fe 0x35403a880710c2))))))) (q (q (q (q (q (q (w 0x147203ac05d0002 0xb941a98bb9044e 0x1b143e180d585c2 0x20043cc87fb0286) (w 0x43fe805d00ea 0x95c25440e189e2 0x3f607f83d710e6 0xd4c5dc851517b1)) (q (w 0x1b1416c82e105ca 0x3f43cc87fb0286 0x1fe405181d2836f 0x1c5c30a8a210c46) (w 0x94412a856f0aea 0x6dc3df8613011a 0x259c0a583a10046 0x3f418e80e10ffe))) (q (q (w 0x1fec3cc87fd1002 0x50c371807500ba 0x1eec4f582b10bd2 0x3543a240a38002) (w 0xb9c3a487430e66 0x1d5a070c4f10de2 0x120400941b78cae 0x17940af81b7037f)) (q (w 0x90a0dbc3230f76 0x6fc0e9c305011a 0x1b1419180e1036e 0xbd411f40e18286) (w 0x6de15885e90016 0x14f424b851104b5 0x6dc4b08481034a 0x134412b82510e16)))) (q (q (q (w 0x1b143a487430e8a 0xb9417382e10286 0x1da412b8242837f 0x6c13b810683bb) (w 0x2a340d6821d0092 0x17a400586a5047e 0x84634a85eb0562 0x3fc1eb86f1037d)) (q (w 0x1d402e84f101c2 0x1dd2070c0a30002 0x120428885c10ade 0x1d243a289611772) (w 0x86e0118b7e837f 0x52c110c6150cc6 0x1d9c3a987630936 0x1eec4f5830512ba))) (q (q (w 0x1fa113c2e505b2 0x21042998091025a 0x24410c807c80ff 0x13f210cc7e1108a) (w 0x156c03f821909a2 0x131c11683ed0886 0xd4c0df82270346 0x17a40a186c505ce)) (q (w 0xc7c191831d0562 0x86c25d41bf8642 0x9540a5849b0c2a 0x1d9c3a9876309a2) (w 0x37a10dc30512ba 0x1d24564872704a6 0x1c8a113c7b110a2 0x89c04687c31592))))) (q (q (q (q (w 0x50c32a815f0436 0x27ac2f282b10bd2 0xc8418f83230f76 0x156a0afc1bf0f7e) (w 0x1fc22187c30432 0x68c263822d07da 0xc8c0df815f03a6 0x88203fc2b10bd2)) (q (w 0x1d1424d814b040a 0x1d1c3a487430e66 0x7340a5884c82bf 0x12b4125806502a2) (w 0x6b4100806d04ee 0x2c11f8a8d0422 0x17a40b081dd0236 0x17ac3dd89eb0562))) (q (q (w 0x3fc17282e10d2a 0x57c0a683d7049a 0x40417082e705ca 0x38403f80ff07ae) (w 0x195403a805d0146 0x1ad43dd89eb0286 0x15a032c001052e 0x21840a186c501aa)) (q (w 0x13c443787bd10ae 0x40432b87f080ff 0x50c32a805d00fe 0x1fe03a80650002) (w 0x215c16c82e517b1 0xc8418f80230f7a 0x198c0a58057100e 0x27ac43088690936)))) (q (q (q (w 0x2f6202bc86f0f76 0x40417082e504a2 0x8c02b80ff07ae 0x21a424d814b0cc6) (w 0x215c3de886f00fe 0x19544f5806510c2 0x17400081430f76 0x87406f402380ea)) (q (w 0xac42f4812d0616 0x7b419286950bd6 0x19542ca88170266 0x93c06f40578286) (w 0x212423a82f70e56 0x193c3a6859500ae 0x205c0f682110eda 0x21543dc88050266))) (q (q (w 0x17a40a186550a6a 0x116401140578562 0x3fc09d83d680bb 0x1e6402e864f11ba) (w 0x15c437985350b4a 0x19542788057135e 0x21e202ec0230286 0x25c2a4851b099e)) (q (w 0x8441738511044a 0x205c279824d03da 0x26bc02e83250266 0x1bcc4f580570ae2) (w 0x40a187bb0caa 0x15e27885350046 0x1760f682df01bd 0xacc08d832705d5)))))) (q (q (q (q (q (w 0x1d3432782290eda 0x17ac35a820500ba 0x3fc0f685e90caa 0x50c24d8695052e) (w 0x219c19281330562 0x21543dc885f100a 0x14d401185a50002 0x145c30c405d80ae)) (q (w 0x9e446e863509e6 0x21cc16c82e50c9e 0x1a343cc87fb0b4a 0x1b4c4d78559017e) (w 0x1eec1e686550de6 0x15c43ff89670286 0x6d406380b080cb 0x9c24d85e30ab6))) (q (q (w 0x1b8c3a387330e8a 0x1eb428d40758286 0x193c32b822880ff 0x12bc112807500fe) (w 0x7b417082e709e6 0x4cc07f87a70de6 0x15c429a85a50286 0x15c02e8065064a)) (q (w 0x30a02bc0230002 0x2014256885509e2 0x134c1c884ba80bb 0xe8c02085770162) (w 0x17443385130936 0x3fc4ba88b303da 0x21b419287ab0266 0x21543dc885f100a)))) (q (q (q (w 0x1ff43ba88008083 0x534145405d8ae2 0x3fc16c85a50422 0x1960998041064a) (w 0xf340da8427115d 0x194289885b0936 0x7b417084f3044a 0x3fc3d386e30de6)) (q (w 0xc942b881430266 0x402b804100ba 0x9bc0a840238046 0x10628685b3016e) (w 0x201432788730025 0x16ec2de40578902 0x3f402ec31d0b7e 0x1b8c24080570fc2))) (q (q (w 0x20143fe81430d8a 0x19660e822f0002 0x235a03ac65712ad 0x3c404e807f839e) (w 0xf94111831f0602 0x1e9424282d90202 0x17940a18655025a 0x212442080750f76)) (q (w 0x1960008065025a 0x156c47380710fe9 0x2d54239840707de 0x1ff4011816100ae) (w 0x15e00082b11516 0xc742df85bb1441 0x15c400847301fa 0x1ff40a186c50dc6))))) (q (q (q (q (w 0x15e0008805100e 0x12b41a583150fdd 0x101c2ad82b11516 0x1db423d803b050e) (w 0xee08d811710ea 0x17c21780a50949 0x1d607a83e480e3 0x65204ec7f70eae)) (q (w 0x156c32b809d0492 0xec08d8b5507de 0x8c032811700ae 0xbe40b586508077) (w 0x28c1d2882c8147 0x118c14383990ab6 0xec430876f08ea 0x403280570236))) (q (q (w 0x12b201dc1170046 0x50c32a880707b2 0x195c3cf87c280af 0x1ff440280571002) (w 0x8243b640578002 0x195c28687ef03f2 0x95412880d080cb 0x23205fc15700ee)) (q (w 0x8043958285056e 0x422061c2391656 0x1a54046806f022a 0x1a1400840c78a1a) (w 0x222c02181130d32 0x1b43dc808b030a 0x12b439581a11056 0x20ac06184a5018e)))) (q (q (q (w 0x156c032886d017e 0x3c4036876d0e9a 0x7e411880f501d6 0x195c3f7850d03ca) (w 0x21543dc88751092 0x15c01d80230002 0x1d1429987228023 0x294130835080cb)) (q (w 0x4a052c1610a42 0x1aa43ef401385b2 0x101c00987e30fd2 0xdf405284a50b5e) (w 0x6640a18655028e 0xac42f4817301ba 0x14cc37a40138a1a 0x584009855b0796))) (q (q (w 0x401186570a1a 0x296037837e8027 0x4e0008c570025 0x30e3f5845b0e4d) (w 0x1bfc061805d00c9 0xac42f486e30d8a 0x1954080850d01c6 0x17441140c38286)) (q (w 0x11e408080c3104e 0x1b8c3628655028e 0xac42f481730286 0x156c34d847880bb) (w 0x5cc0a1865500ba 0x432b82b10bd2 0x15c00880130046 0x2940c2405d8076)))))))) (q (q (q (q (q (q (q (w 0x2434b80eb0086 0xf3c3d888510fd6 0x22c25640098036 0x31c03240098012) (w 0x21343d487e701c6 0xac42f481730a1a 0x1962e182068087 0xaec0c280490509)) (q (w 0x12ac03280eb018e 0xda41b889650cc6 0x6c03680dd079e 0x5cc00484d110f2) (w 0x50c32a82b10bd2 0x10c3dd89eb0a1a 0x14340a186550012 0x2615885e902e6))) (q (q (w 0x1e5405281a70e29 0x1a6c076892d0fca 0x6c004855b0796 0x143432a85e902e6) (w 0xf3c32b81430562 0x40b0801300ba 0x2600880570076 0x51c05f8aed10dd)) (q (w 0x7943de8857105a 0x19c05640139096 0x1cb40d0801307ee 0x156c3b780a50e9e) (w 0x7e407580e3049a 0x195c3f880830792 0x1b400d86550bd2 0x7940a182b10a1a)))) (q (q (q (w 0x2442b87bd1096 0x15c01d80230022 0x1c43e188008013 0x1f6c3cf80f50ab6) (w 0x8c00088050ffa 0x10bc21886888023 0x3d43b6855b08f6 0x200a009c7ef03f2)) (q (w 0x3b43f28795014a 0x15e2ad83cb0d36 0xfbc21782e90949 0x584008801300ae) (w 0x50c32a80230012 0xac42f481730036 0xec00086570a1a 0x10bc15784a48023))) (q (q (w 0x7e407a876f0ab6 0x143400888070fe2 0xec01180010cae 0xb2c07f40098012) (w 0x4b432b80118fde 0x2440283251092 0x193c24a82a08027 0x74406c403b95da)) (q (w 0x1f8412a858f037a 0x1fe419a847f0076 0x4043fd87990ffa 0x255c24288b705b2) (w 0x50c32a89af045e 0x193c12a88008077 0xb4c46e83350bb6 0x1f6c2428101022a))))) (q (q (q (q (w 0x19544d787fb0f32 0x15e00485a50286 0x22dc34582e508c9 0x15c1928083102e) (w 0x19544d784f100ee 0xec0b9850d0286 0xac42f480230026 0x242d280010cae)) (q (w 0x1761d381d880af 0x5cc03680570776 0xac432a85e90076 0x169400086570286) (w 0x4e00980230012 0x19d409581d10271 0x1f6c3cf869b17fa 0x8c00087fd0ff2))) (q (q (w 0xfe459c834c8077 0xb6c2d182be80af 0x4e403f85da80cb 0x49c03280f1022a) (w 0x110c39c40658256 0x194286806781c6 0x1e7c4d78101066a 0x20143fe87f90fb6)) (q (w 0x1eec2f287fb0f32 0x2400081430caa 0x2312032c0230cae 0x1f8a038c957025a) (w 0x12400d81850612 0x5cc16581af016e 0x16ac28685b30d16 0x205c321810b00e2)))) (q (q (q (w 0x17a42168065064a 0x50c32a827b0562 0x195c00980090b4a 0x20144d7803a80cb) (w 0x1c434d81948077 0x1942ad803b0452 0x19542f485e504f6 0x195c0a182b10f76)) (q (w 0x4e00485a50026 0x4c4233833706c1 0x2d407984630182 0x28c3288399009e) (w 0x50c37986550896 0x12bc279403b822e 0x1004057404f8962 0x193c413808f0e36))) (q (q (w 0x1963ae873d08ea 0x45c01185c50025 0x2ec16d85a280e3 0x3fc17985e5066a) (w 0x1c42ad80f50f76 0x1e643fd80230012 0x1f6c00087fd100a 0x1434038c6570f3e)) (q (w 0x19e32b87db00ce 0x1c4033833b0ab5 0x17a033c6570fb6 0x1c619280ff0416) (w 0x20ac57980570475 0x3d44f4865100da 0x17a42d2885f0fde 0x3fc038855b0562)))))) (q (q (q (q (q (w 0x2432b8067064a 0x15e01180130002 0x27402b88b70329 0x50c32a81170236) (w 0x195c03380710ab6 0x4e01180090026 0x143417080b71505 0x4416585b30d16)) (q (w 0x7b4379804f0026 0xc94099814301fe 0x8c004865700ce 0x45c0368af28013) (w 0x4e34d89e90023 0x5840b187d31109 0xcf41588a8b091e 0x21242c0882a8047))) (q (q (w 0x15e19e848f10be 0x6240228ac90ec9 0x1c6000800900cf 0x211429981771095) (w 0x1de23689550e82 0x63424780710b02 0x240b08057067a 0x43c366407f8002)) (q (w 0x20b42ea846909a2 0x103c03e882713ae 0x208c3ce80810a66 0x1ecc1b787f5103e) (w 0x123c011805700fe 0x1eec36981430dc6 0x4004833d02c2 0x6340c781c28047)))) (q (q (q (w 0x14cc0bb8c1c80af 0x11b44aa8741108a 0x22746078057025a 0x240008161031a) (w 0x2444c540578046 0x23fa03fc1610fb2 0x123c03e84670306 0x1fc0338077067a)) (q (w 0x634000802300ae 0x1942011c00902c2 0xcf424782f902ce 0x159a033c21700af) (w 0x50c37186490812 0x2a2c03386610db6 0x19e19e848f0562 0x1f0a02bc39b00ad))) (q (q (w 0x1de1f684fd06b2 0x226c3e185a706a9 0xb842be835a80fb 0x116564804480ff) (w 0x5840bf818f0111 0x113c21c40838012 0x2212044c37905f2 0x59409680890386)) (q (w 0x6340c7848f02c6 0xac4545807102c2 0xfa044c009067a 0xe740b380f30196) (w 0x19dc0f080570ca2 0x10443dd89eb0562 0x20201fc33d091e 0x10fc1cc803f071e))))) (q (q (q (q (w 0xbdc233864908aa 0x5840bf818b080a 0xac40cc81430dc6 0x14cc4034081867a) (w 0x125a045c7170e72 0x13440c1848100ee 0x15c033849e80ef 0x1dc4168b1b0cc6)) (q (w 0xcf424782c709a2 0x50c362816102fe 0x32202bc7bb13d6 0x8c03880890102) (w 0x1922033c0010012 0xac40cc8455007e 0x276564836e807f 0x2240b0817f007e))) (q (q (w 0x4004802300e2 0x50c37186c500fa 0x8c044808100ae 0x24038808300ce) (w 0x1b9c027403f8002 0xfc051c4b1095e 0x1b8c362805700ce 0x22404081430de6)) (q (w 0x2401180710106 0x192c3a7403f8002 0x63c16380770e5a 0x1b140b0817f031a) (w 0x20c04480810286 0x4004802300e2 0x192c4bd4057807e 0x19e19e848f131a)))) (q (q (q (w 0x1fc1bb850b11a9 0x184411a813f0282 0x1924208844d064a 0x50c37986e30caa) (w 0x134443c86950bd6 0x123c03e87bb13d6 0x50c37186c5031e 0x15c03380a3067a)) (q (w 0x20c0448081007e 0x1c40b0802302fe 0x50c37986e30d8a 0x400482b10bd2) (w 0x240b0817f02e2 0xfe02282e28047 0xbe41cc876b08b9 0x123c1bc843702ce))) (q (q (w 0x11d41588a8b067a 0x5841718071013a 0x11d408880230012 0x8c004816105c6) (w 0xb5412a83628013 0x11603c81748047 0x1cf202bc5210635 0x8141c94067842a)) (q (w 0x21a2038c49b03e2 0xb2203bc84f0142 0x2c042dc407180e2 0x15642ae856f080e) (w 0x1eb432387bc80f3 0x56203ec1ad0362 0x24c16a82d1043a 0x55c19288170e7e))))))) (q (q (q (q (q (q (w 0x19543d8885110de 0xac42f480450286 0x6ac1d4408184e6 0x2f8409282c303d6) (w 0x38c033408384e6 0x1b43d1406781ea 0x276235815c8113 0x6b4024821f020d)) (q (w 0x6c04986f901d6 0x28e0d8843a8037 0x2963e6837106d1 0x1ee03d86290ab5) (w 0x1ff43fc80e50fe9 0x1a3a057c3d5015b 0x2d7205ac59d04ba 0x1de43c28969132a))) (q (q (w 0x1e041a08266816f 0x2bb205dc751065a 0x22342564025804a 0x32655e84ac8187) (w 0x12b2065c5ff0959 0x18f425640d5847a 0x37e29584ac81b3 0x12b2070cb9d0959)) (q (w 0xe0c256405580aa 0x3960ff84ac81c7 0x12b2042c0850959 0x18bc25640eb8426) (w 0x3c619e848e81db 0x3ce24c8b890911 0x229c07ec7c30f11 0x1e1401680fc820f)))) (q (q (q (w 0x1de420d82b3114e 0x2962016c2b30012 0x1e143e1878907fe 0x4263e1878481fb) (w 0x5fc202864f0239 0x60c18b824d03f6 0x1e3c0848789064a 0xb415988a701fa)) (q (w 0xb61b280090ef2 0x3f640385710c25 0xb601680090651 0x1562084c4a714b9) (w 0xb2085c4b10956 0x45c06b410f8882 0x3d434d80af03c6 0x1fd41bc8695117e))) (q (q (w 0xd943bc40d78ffa 0xbc08480d70227 0x250a084c2b3021e 0x1d45f083c70a66) (w 0x56203ac6950c82 0xdb434d801d0356 0x111c398412593d2 0xf5c1908125024f)) (q (w 0x1d416b82d10766 0x1a542f58641117e 0x1eec36982730216 0xd9403ac07505aa) (w 0xacc087802f0212 0x722084c02d09e2 0x4ae1b2810f888e 0x1932084c02d0212))))) (q (q (q (q (w 0x4260168109091a 0xec401a88930501 0x1ce416b808c806b 0x4c635080910e2e) (w 0x110401780f502f6 0x129c15980350ff2 0xb440088870bd2 0x1c5a09cc109100e)) (q (w 0xf5c39c8257034e 0x41608288dd0f16 0xcdc2fb846706c1 0xab408b81190182) (w 0x27a434d80af008e 0x414220802f01ea 0x1bcc09c87f5008a 0x50c2f48a8b0caa))) (q (q (w 0x201c4008779110e 0xacc3cc87fb0ffa 0x1432060c02d0212 0x1e3c5fc8c1d0036) (w 0x22fc369810b0142 0x6e13986950f76 0x129c08484f1006a 0x65c0ef40358182)) (q (w 0x1e3c3de886f105a 0x1eec369810b0142 0x13c40608273006a 0x1de201ac3650212) (w 0x30740a940c182da 0x44208cc0f10f1e 0xc941a0811188fe 0x263a09cc0c10232)))) (q (q (q (w 0xcf42bd41118222 0x4fe2848b848277 0xc9439f83410402 0x304139813b0232) (w 0xd40c184a70212 0x66c5c3403586ca 0xb5c22387388283 0x52e2238744828f)) (q (w 0x23da009c013005d 0x4c043831101c6 0xacc3c781f90ede 0x36a009c695117e) (w 0x1cb2008c2cb0022 0x307403680c71656 0x1ef442b886f17f2 0x1a5445f81090f1e))) (q (q (w 0x208c00f84be818f 0x15fc0ef81850a72 0x4cc3dd89eb011e 0x36c16886f3009e) (w 0x195440b82cb0252 0x18ea00fc3250286 0x209c02280fb0146 0xb2c094801f10b6)) (q (w 0x6bc3dd89eb117e 0x242413882b7056a 0x7b434a85eb05a2 0x13c32a88170266) (w 0x7e19281430de6 0xf5c16b806911b9 0x32438b8257011a 0xba034c8010212)))))) (q (q (q (q (q (w 0x1fd403d86510c52 0x1ff401a82b300d2 0x244044805c80d3 0x4c40e0405d85a6) (w 0x200434a88bf00ba 0x7040be844c80bb 0x1a402e87f5032e 0x17634a88bf0ef2)) (q (w 0xb4400882b71211 0x4cc40b804f03da 0x4242788013064a 0x17ac0a186f30caa) (w 0x20b2008c05d0d2a 0x1ef442b886f03be 0xacc008807b003e 0x424016859309e2))) (q (q (w 0x1cc2008c05d006a 0xc941b984930f92 0x195408480110f1e 0x1d02008c05d0286) (w 0xb2c0968be50122 0x31c1928373102e 0x2fa009c1430caa 0x21bc5fc882d008a)) (q (w 0x4c00f87bd10ae 0xd4084859309e2 0x1740168695117e 0x2b2424940138022) (w 0x4c3c780bb064a 0x50c32a805d0022 0xa2008c3650212 0x7e5648013888e)))) (q (q (q (w 0x46016812b0021 0x3542a5402980b2 0xd629183f5074e 0x16659b88f30469) (w 0x1eec369810b0279 0x3a440e405d84e6 0x45c0ad406985ae 0x19c0fc850d0eba)) (q (w 0x19e01680290efa 0x1e3c43080f50ca1 0xb5c2a985b480f7 0x50c32a878f0e9e) (w 0x4bc00286048113 0x16cc16280ef01ee 0x1634a85eb05e6 0xcdc3e4878b0e71))) (q (q (w 0x278c0be81ef0e2e 0x1a5445f80f5008a 0x112c3cc82b11516 0x28e46e878a811f) (w 0x1de40ce819b0e72 0x2fe40386c9011e 0x2fc05680f50225 0x11040178379038a)) (q (w 0x4415987fd0fea 0xac454584a70052 0x19041e040ad805a 0x9cc08586950bd6) (w 0x1d3a05fc7bb0da6 0x28e0ce819b0146 0x1e8446e805b0125 0x2fc3c780a30d92))))) (q (q (q (q (w 0x1743de8441005e 0x9cc08581c50142 0x13c43dd86d3015a 0x442538029005a) (w 0x3d43a5405b8566 0x15e23e805680bb 0x8bc38b81a50f41 0x3d434d817d0076)) (q (w 0xd943bc8441005e 0x1ff43fd87990566 0xa434a88bf0fea 0x4402d8057100e) (w 0x194404b403b805a 0x2f6c494409783f2 0xadc56d8499012e 0x7b41688909056a))) (q (q (w 0xc940998817009e 0x13c4033807b06e6 0x50c379865500ae 0x1eec4f586950bd6) (w 0xacc01d8441005e 0x44014805b06ca 0xf243c74067805a 0x2cdc04b881e80f7)) (q (w 0x1cc2051c695117e 0xadc05180bb0c9e 0x13c0f682d11212 0xdcc1928133102e) (w 0x1104017806700f6 0x195437988bf0bd6 0xa427881430d2a 0xd9401d80570566)))) (q (q (q (w 0xa6016805b0022 0x60c3d0836502fd 0x1d42008c0110052 0xc74191878f02d2) (w 0x1e0c03583c70142 0xacc3c688470ef2 0xd94008800f09e2 0x7a40d584348053)) (q (w 0x1efc4558321063e 0x42c34a864101fe 0xb613987bb0da6 0x33430a83210589) (w 0x15d417881d50c46 0x190407b80ef09ba 0xbcc452855f11e2 0xee13982970d2a))) (q (q (w 0x211c01480f10966 0x1de43c482b30f1a 0x4400787830ee2 0x211c01d80f08053) (w 0x1de43c187710566 0xa61b280288077 0xdd202bcb190f1d 0x15c0f9848101da)) (q (w 0x6ec60140578f1a 0xdc312862d057a 0x18e432288d70042 0xb7432a8121023e) (w 0x1d4419186c7028a 0x1e3425984f100ae 0x1122010c2730ee2 0x193c2064057867a))))))))) (q (q (q (q (q (q (q (q (w 0x211c3bc802100ae 0x4400782b30f1a 0x832010c3650052 0x84008800f06ca) (w 0x2f0c1c381d6801f 0x52409b89770372 0x11dc1d580eb1392 0x8600780110a4e)) (q (w 0xeb2014c2d70059 0x261202dc7bb0da6 0x11f45c889c901be 0x2722033c0e10a4e) (w 0x2734010407b8a4e 0x19c2bd83df099a 0x3c008847300f6 0x841d589768043))) (q (q (w 0x1104007402188e6 0x126402d802e80f7 0x149c2dc856f0042 0x44007806708fa) (w 0x10f2010c07b0566 0x1e3c42580f5081e 0x19e22085ee80b7 0x1ce203dc147001d)) (q (w 0x2b240488717001a 0x1e6407a807b00c2 0x19c3fc80210ff6 0xacc0078441005e) (w 0x30c396400d8226 0x1e3c02d80950732 0x1ef442b886f1096 0xbc010859309e2)))) (q (q (q (w 0x4400780670882 0x1d8202dc00d0566 0x16402e87410122 0x24404e875080b3) (w 0x1643c08731081e 0x1104017805b00d2 0x9cc159800f00ce 0x4a006c365001a)) (q (w 0x4e2009c0c10282 0x19c010800d06ca 0x3c008810d001e 0x2e141dc8588801b) (w 0x1e2c12b801680b3 0x41402c88dd07ae 0x5e40087f50ef2 0x68c2598029004d))) (q (q (w 0xeca014c57b00b2 0xf5c2f586d30216 0x9cc34a87bb005a 0x13c400b802911ba) (w 0x8400780110966 0x6425c4017801a 0x70408a83608033 0x1c5c56488dd187a)) (q (w 0x22fc33b80530032 0xac432a85f50de6 0x1fd43bc81430d2a 0x1fec40088070ff2) (w 0x8400884b30f32 0x84278801b001a 0x440868365002e 0x3cc0b8400d801e))))) (q (q (q (q (w 0xc941008341027e 0x1eec08c873f0da6 0x4ec13981830022 0x8400680f10182) (w 0xeac055400d86ca 0x3424480cb0056 0x602006c011001e 0x1b64068849b038e)) (q (w 0x4d4094808305a2 0x3d44f4869b0cea 0x1ad434a8641117e 0x1b4c139810b052e) (w 0x1114101400f8f76 0x12c02080ff025a 0x9cc08585930936 0x8c2d287bb0da6))) (q (q (w 0xd1a008c1430caa 0xdb40d5822b0252 0x3c434a864101ea 0xd64002401784e6) (w 0x1e243b88325030e 0x15c40e38579002e 0x15645c482970d6a 0x126c2ae84130216)) (q (w 0x3c413987bb0da6 0x5e067885e800b 0x2e4128831f0165 0x1efc07f81ab03a2) (w 0x1a5432088ab17c2 0x1eec36982730216 0x660a186550046 0x27ac3d8807110b5)))) (q (q (q (w 0x9cc08582970d6a 0x29200dc7bb0da6 0xbc06e82bb00da 0xacc34d850d02e6) (w 0x860068695117e 0x1e448281170226 0x343dd86d312ce 0x35c498402988e6)) (q (w 0xae15987790012 0x1ce438b82d70d25 0xa4015819d033e 0x2f2a014c801045a) (w 0x944310402b8662 0xac07f83d705a2 0x201c0fa8a3d00a2 0x1ffc40080230052))) (q (q (w 0x19543fd87fd12ce 0x3414b86b50286 0x2403a89308053 0xd9400682b30f0e) (w 0x10c04889708097 0x1e1416b874510b6 0xd94025849b005a 0x2b2418c40538566)) (q (w 0x7e40ab876700b3 0x1d1202dc787104a 0x10c4b882d70346 0x16c24d802d0f0a) (w 0x1b4c139810b0566 0x10e00681b10f76 0x1d9a02ec27f10b5 0x1d12030c7470326)))))) (q (q (q (q (q (w 0x18424d802d05ae 0x174021819d0336 0x8b4239807900a6 0x1eec36981430caa) (w 0x10e0148273001a 0x7e43a280910ec9 0x14e016878505ae 0x9c030c125005d)) (q (w 0xdcc0e385790e62 0x190445f82b30112 0x42c14b86b50d2a 0x9cc3dd86d30ab2) (w 0x1114128806080cf 0x9141eb891f05a2 0x2443e488dd01fe 0x1a5432088bf0566))) (q (q (w 0x1eec36982730216 0x1860a186550046 0x19a034c0091329 0x50c32a802300c2) (w 0x56404940618936 0x71c2bc81ed002a 0xb2401e8325102e 0x1843d8886f0f12)) (q (w 0x1954029849b0ab2 0x42c14b86b50286 0x21c3dd86d304e6 0xa4006804300ee) (w 0x11041d7401586ca 0x1e14411801703be 0xacc0d8805d0936 0x1eec36982730216)))) (q (q (q (w 0x27a41b5800e807b 0x124a007c695117e 0x19a030c78f064a 0x50c32a8023088e) (w 0x209a033c077007a 0x1a403387890102 0x1b4c03b803d0ab2 0xa4139800d0f76)) (q (w 0x561b280150086 0x8ba014c5611261 0x2401480210262 0x1ff43dd86d30566) (w 0x1fe4400800d0ffe 0x1702010c0150226 0xf74233853b0fae 0xc0268049145a))) (q (q (w 0x156421484150ade 0xac40cc86770aba 0x144463287bb0da6 0x1ad41cd84f70a2a) (w 0x109c0b74003852e 0x124516845707ba 0x9b431085e3009a 0xe6c27b85150006)) (q (w 0x19dc01087f518ca 0xa5c35a82b10332 0x259c3fe87fb0f32 0x8c00a87f90ffe) (w 0x340a186551002 0xac38487168007 0xe6402887f50186 0x201c0fa8a3d03fa))))) (q (q (q (q (w 0x20043fc80230006 0x1fec3fe89670ffe 0xa5c35a81430caa 0x12c001c015001a) (w 0x1e0407c890a8043 0xae159800907a2 0x8c0078011005d 0x164c0a186550566)) (q (w 0xa43d287810036 0x14c010802b0b26 0x17ac15985a506ca 0x343dd86d30d2a) (w 0x3e0018273002a 0x53c0fc86a10ec1 0x1a40148781108a 0x1b4c029849b0ab2))) (q (q (w 0x5413980770f76 0xc006800f0566 0x16c431400f86ca 0x41c3c640118f5a) (w 0x77a010c2b30012 0x141c4c180f503c2 0x42c4f582b3005e 0xa63dd86d304e6)) (q (w 0x861598021002d 0x164c22080290035 0x9cc08580110042 0x3c2d287bb0da6) (w 0x4600680150006 0x266401980590245 0x340a186550566 0x11042c0802e8043)))) (q (q (q (w 0x209442c88430042 0x1f0a010c00d0566 0x186436d818105b2 0x50c32a80230216) (w 0x9cc3dd86d30936 0x1e72015c321063e 0xce0d687a518ca 0x50c32a81010651)) (q (w 0xacc00b80330056 0x80a00bc2970d6a 0x158415c8019088e 0x1574220802f0a0e) (w 0x1eec36982b30936 0x6613982970d6a 0x6401682d70295 0x3c2d28021002e))) (q (q (w 0x58400680150006 0x2145f040118022 0x19b416c81010572 0x209c00d805d040a) (w 0x4442d88630592 0x19040a186550b4a 0x1ad43dd89eb0d2a 0x3c001800d052e)) (q (w 0x156422080688023 0x1eec369803d0052 0x54007807704e6 0xd94001800d0022) (w 0x29c22082468007 0xacc00a80110006 0xe00681430caa 0x1f32007c1831201))))))) (q (q (q (q (q (q (w 0x1fd41bc85610576 0x1ff43ff87f9015e 0xd944c14011801a 0x1eec36980f10012) (w 0x440958273001a 0x1eec369822d001e 0x3e00180f10306 0x56402879f01f9)) (q (w 0x1fd437d801f0e2d 0x201c28980150026 0x1b1415987ff1002 0xc00681430dc6) (w 0x2405b4013801e 0x5e1b28110802b 0x1b4c0048365016d 0x66006800f0f76))) (q (q (w 0x6440c78ac90e49 0x14107401b8f0e 0x7e078818901ea 0x232c0e884d30179) (w 0xc9406284bb0126 0x1df43c78bdb0572 0x1bcc24d855d003e 0xa5c35a89eb0286)) (q (w 0x1b4c139810b01e2 0x1e1200fc2c70f76 0x1f400d801f007e 0x5c00c8365058e) (w 0x34001800f0026 0xd0c00288408033 0x4644c1801b0312 0x5c139850701e2)))) (q (q (q (w 0x4c3dd86d3001e 0x340018019067a 0x74041400386ca 0x3d44f4869b0252) (w 0x4089400586da 0x1ba43fc400f8006 0x11040074013923a 0x9b412880b2801f)) (q (w 0xb5c33a87bf04ea 0x1fd4022817d0116 0x27a434d80470026 0x190445f85a501ea) (w 0x8c3fd87990d2a 0xbc0a186551002 0x3e00781130566 0xacc0008365114d))) (q (q (w 0x49a009c4b3005a 0xacc220802f000a 0xb5c34a8641117e 0x12cc007802d0026) (w 0x1e32007c3650006 0x616380010076 0x3c00184b3021e 0x1104004400f86ca)) (q (w 0x1b2c35087168033 0x20040048147011a 0xdc44ea8754803b 0x23c117401f87a6) (w 0x1bec38b8ac9003e 0x27a434d801d0fea 0x1de42898019005e 0xacc3ff8801100e))))) (q (q (q (q (w 0x1b1400780030916 0x3434a88bf0286 0xb5c22380268033 0x1f241a0401d805a) (w 0x18439883251592 0x7401780050f1e 0x64016801305ae 0x3c00184b30566)) (q (w 0x190445f81430caa 0x2009c3650d2a 0x600980030966 0xcfc0c78ac90e59) (w 0x100408e40038f1e 0x232c2338497088e 0x6c1638003064a 0x60c00780c10002))) (q (q (w 0x340a186f30026 0x24089400186ca 0x2d4152858a801f 0x415980138b3a) (w 0xbc1ca87388033 0xacc0078441088e 0x51c046401d8002 0x1de44008ac90e2e)) (q (w 0x1e642c981e711ba 0x2004403800f0ff6 0x74000800d0ffe 0x2b2437d8716803f) (w 0x237400f81410fea 0x1b14007859303ce 0x1fec3cc80010286 0x200400e88070a26)))) (q (q (q (w 0x302007c00d0ffe 0x1d42007c00f06ca 0xf440358ac90646 0xacc007800906ca) (w 0x2f0c01c81d6803b 0xd940d286f7123e 0x7e18e8237094a 0x2bf4154838d076d)) (q (w 0x9041e18565003e 0xbc1e5847d0d4e 0x12341b28441088e 0x34159801d0032) (w 0x111c00e40198002 0x1d24399840a803f 0xc941b9804f0e8e 0x50c379801f0112))) (q (q (w 0x3c00c801d0b26 0x661b2800d0002 0xf0c353401d8256 0x12042af84970ade) (w 0x60c0bf88a70f1a 0x7400482b30032 0x136c452401d86ca 0xe8c318842b0162)) (q (w 0x18c192807f1196 0x1e1c3b887830f1e 0x24453878d0f12 0xa5c495800f0566) (w 0x340a186e30caa 0xbcc22383ca803f 0xe8c20f829b04d6 0x6c1928513009e)))))) (q (q (q (q (q (w 0x164c163807d0006 0xacc14b892b003e 0x6419e800f0002 0x61b2800d003a) (w 0x229c03583130f7d 0xd9400082b30012 0x5fc32782c0801f 0x241b2833d0f1a)) (q (w 0xaaa007c00f0002 0x76c1c9401986ca 0x1a542f5849b0396 0x42c14b86b513d6) (w 0xb543dd86d304e6 0x3d400380d88037 0x1a540f9800d01ae 0x40078441005e))) (q (q (w 0x3c00080190566 0xf5c1998758800f 0x22c39c824f0c9e 0x1ff400382d70726) (w 0x343cc87fb12ce 0x164c2d280010a6a 0x3c3dd86d313d6 0xc7448b8766800f)) (q (w 0xb407f86c703e2 0x16940008535001a 0x1ad40a186550b26 0x1b4c139810b052e) (w 0x190445581ab0f76 0x76003800f0d2a 0x6c19083b507ad 0x3d400281250356)))) (q (q (q (w 0x17ac32088bf06da 0x1b4c139810b0d2a 0x6416a82d10f76 0x14d41598441005e) (w 0x164c003801d0002 0x129400985a5001e 0x6cc007800d0566 0x3a002c00f0002)) (q (w 0xe2a002c0050256 0x1e34a88bf00de 0xdc08a827505e5 0x176c358809903a2) (w 0xcc419a8a9f037a 0x27ac0a1865506be 0x6c430400f8f76 0x1ef40f840198f7a))) (q (q (w 0x50c32a8817005a 0x9cc08582970d6a 0x3a00dc7bb0da6 0x69438b8609000e) (w 0x14d41af88dd0f42 0x1e640a186550002 0x201c00687ff0ff6 0x51c0048593000a)) (q (w 0x2400689670ffa 0x52003c3650ef2 0x49a007c00d000a 0x8742ed82590152) (w 0x1cfc09982c5035a 0xb5c16a8019064a 0x3c2c9801b05a2 0x1a542f588bf0a6a))))) (q (q (q (q (w 0x9cc08580770002 0x143dd86d3000e 0x42003c365001a 0x3c40c180010d92) (w 0x1eec3698007002e 0x2b243648178801f 0xc012818b046a 0x1434a85eb0002)) (q (w 0x3c13980070306 0x1cc38b400386ca 0x1e8432781a505a6 0xc000835f11ba) (w 0x51c00281430caa 0x106a003c1130012 0x3e00282b30012 0x152c1de8445071d))) (q (q (w 0x193c3b7401187ea 0x443a040158112 0x25c01740119146 0xacc0cb842f00ca) (w 0x7e400184a50002 0x45c099824d06e6 0x195440b83250596 0xe003800d0286)) (q (w 0x4400184030ec1 0x205c165824d025a 0x5419283730266 0x50c32a800103f2) (w 0xe003800f000a 0xc3c78373024d 0xd940038005001e 0x60c3d0817e8007)))) (q (q (q (w 0x7ea001c0010006 0xa003c40502aa 0x3c3bc400386ca 0x34a006c3650012) (w 0x400380570c9e 0x1e1b2800d0306 0xb5c39c81330e9d 0x2e5c12687bf088e)) (q (w 0xc00384e3000a 0x23bc57640058002 0xc00380050306 0x195c3bb40018002) (w 0x404f40038002 0x1e20e87f0800b 0x6da006c001069d 0x3fc10e82550526))) (q (q (w 0xc8c00583d70b66 0x1f6c278800f8236 0x6543ab87eb0fca 0x4600080e70002) (w 0x1f6c1eb82550081 0x5600087e50f2a 0x111c1de80c30351 0x1c480847d0636)) (q (w 0x2408d8593002a 0x1d5c19187eb0eee 0x443f487db032a 0xd3c32b83650002) (w 0x4601a80078002 0x16ac4ab805f0dc1 0x1c5400280130fe2 0x1f6c00380090062)))))))) (q (q (q (w 0x4400084a50fd2 0x152002c00101ce 0x7dc5968aed088e 0x236c07283f9032a) (w 0x1c29a87770012 0xd9400284b30002 0x16000834f0cae 0x16cc07f82550135)) (q (w 0x46c19187130a1a 0x6543bb8757001e 0x1f6c3ca87e50fd6 0x341b286570002) (w 0xa4c37f8258800f 0x16cc45f821d03da 0x1a5400580ff07ae 0x1f7c3ab811b0646))) (w 0x43ed87950fca 0x6540038535000a 0x3400186570002 0x10306ca))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h102 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4061,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,(R u112 (R u102 Z2052 102) 112),Z3439⟩,⟨Z335,Z1268,(R u112 Z2371 112),Z3719⟩,⟨Z556,Z1453,Z2736,Z3882⟩,⟨(R Z772 u111 111),Z1789,Z2990,Z3971⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R (R Z2112 u97 97) u106 106),Z3498⟩,⟨Z372,(R u18 Z1308 18),Z2513,Z3784⟩,⟨Z626,(R u32 Z1502 32),Z2781,Z3910⟩,⟨Z814,Z1872,(R u108 Z3111 108),Z3995⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),Z4127,(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,Z1161,(R u112 (R u108 Z2255 108) 112),Z3579⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨Z659,(R Z1547 u96 96),(R Z2883 u55 55),Z3930⟩,⟨(R u82 Z902 82),(R u102 (R u98 Z1942 98) 102),(R Z3229 u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z517,(R u32 Z1407 32),Z2673,Z3854⟩,⟨Z724,(R u32 (R Z1630 u31 31) 32),Z2947,Z3951⟩,⟨Z964,(R Z1984 u55 55),Z3327,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u23 23),Z2065,Z3460⟩,⟨Z344,Z1280,(R u63 Z2398 63),Z3733⟩,⟨Z563,(R (R Z1470 u31 31) u61 61),(R Z2749 u119 119),Z3886⟩,⟨(R u32 Z780 32),(R (R Z1793 u97 97) u100 100),Z2998,Z3977⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),(R u34 Z2125 34),Z3517⟩,⟨Z401,(R u82 Z1323 82),(R (R Z2539 u97 97) u114 114),Z3791⟩,⟨Z632,Z1507,Z2788,Z3915⟩,⟨(R Z824 u96 96),(R u102 Z1882 102),Z3195,Z4005⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4131,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1169 95),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3593⟩,⟨(R u65 Z446 65),(R u95 Z1379 95),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),(R (R Z2907 u119 119) u128 128),Z3936⟩,⟨(R u82 Z910 82),(R u102 (R u98 Z1949 98) 102),(R u63 Z3266 63),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4161,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1235,Z2335,Z3639⟩,⟨Z522,Z1414,Z2691,Z3861⟩,⟨Z731,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z3957⟩,⟨(R u18 Z971 18),(R (R Z2009 u111 111) u119 119),Z3337,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2077,Z3465⟩,⟨Z350,Z1287,(R u112 (R u108 Z2472 108) 112),Z3745⟩,⟨(R Z590 u44 44),Z1478,Z2753,Z3898⟩,⟨Z788,(R u34 Z1800 34),(R (R Z3017 u106 106) u114 114),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),(R (R Z2191 u44 44) u59 59),Z3546⟩,⟨Z406,(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨Z643,(R u32 Z1513 32),(R u102 Z2795 102),Z3919⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,(R Z3200 u61 61),Z4009⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1197 32),(R Z2297 u61 61),Z3602⟩,⟨Z460,(R u32 Z1395 32),Z2652,Z3835⟩,⟨Z695,(R (R u95 Z1600 95) u96 96),Z2912,Z3940⟩,⟨Z937,Z1959,(R u63 (R u32 Z3273 32) 63),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z304,Z4165,Z304,Z304⟩,Z1247,(R u112 (R u102 Z2357 102) 112),Z3680⟩,⟨Z529,Z1428,Z2700,Z3868⟩,⟨(R Z747 u31 31),Z1746,Z2966,Z3961⟩,⟨(R u18 Z983 18),Z2021,Z3384,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1071,Z2102,Z3491⟩,⟨Z359,(R u18 Z1299 18),Z2488,Z3765⟩,⟨Z619,(R u95 Z1487 95),Z2768,Z3904⟩,⟨Z805,Z1852,(R Z3093 u59 59),Z3985⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,Z1156,(R Z2196 u59 59),Z3572⟩,⟨(R u1 Z421 1),Z1349,Z2610,Z3806⟩,⟨Z652,Z1525,Z2872,Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),(R u102 (R u98 Z1932 98) 102),(R (R Z3224 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1205 u23 23),Z2307,Z3616⟩,⟨Z486,(R u32 Z1401 32),Z2656,Z3842⟩,⟨Z720,(R u32 Z1623 32),(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨Z952,(R Z1979 u55 55),Z3321,(R Z4033 u23 23)⟩⟩,⟨⟨Z318,Z1256,(R u102 Z2364 102),Z3703⟩,⟨Z536,(R Z1441 u96 96),(R (R Z2722 u55 55) u61 61),Z3876⟩,⟨Z752,Z1763,Z2972,Z3965⟩,⟨(R u82 Z1000 82),(R u112 Z2045 112),Z3424,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4062,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1031,(R u102 Z2053 102),Z3445⟩,⟨Z336,Z1271,(R u102 Z2375 102),Z3721⟩,⟨Z557,Z1464,Z2745,Z3883⟩,⟨Z777,Z1790,Z2991,Z3973⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R (R Z2114 u97 97) u106 106),Z3500⟩,⟨Z378,(R u82 Z1316 82),Z2525,Z3786⟩,⟨Z628,(R u32 Z1503 32),(R u102 Z2782 102),Z3912⟩,⟨(R u112 Z816 112),(R Z1875 u38 38),(R (R Z3119 u123 123) u128 128),Z3996⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R u95 Z1163 95),(R u112 (R u108 Z2256 108) 112),Z3582⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),Z2623,Z3823⟩,⟨Z660,(R Z1548 u96 96),(R Z2884 u55 55),Z3932⟩,⟨(R u82 Z903 82),(R u102 (R u98 Z1943 98) 102),(R u63 Z3235 63),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z4158,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,Z1224,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z518,(R u32 Z1411 32),Z2678,Z3858⟩,⟨Z725,(R u32 (R Z1631 u31 31) 32),Z2948,Z3953⟩,⟨Z965,(R (R Z2005 u111 111) u119 119),Z3328,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u23 23),Z2067,Z3462⟩,⟨Z345,Z1282,(R u63 Z2399 63),Z3735⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3895⟩,⟨Z782,(R (R Z1794 u97 97) u100 100),Z3004,Z3978⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),(R u34 Z2134 34),Z3521⟩,⟨Z402,(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z633,Z1509,(R u102 Z2789 102),Z3916⟩,⟨(R u18 (R u1 Z833 1) 18),(R u102 Z1886 102),Z3197,Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1178 u119 119),Z2276,Z3594⟩,⟨(R u65 Z449 65),(R u95 Z1384 95),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z670,(R u127 (R u95 Z1597 95) 127),(R (R Z2909 u119 119) u128 128),Z3937⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u102 (R u98 Z1950 98) 102),(R u63 (R u32 Z3268 32) 63),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4162,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1236,Z2339,Z3641⟩,⟨Z524,Z1418,(R (R Z2696 u100 100) u114 114),Z3862⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z3958⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),Z3339,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4093,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1065,Z2080,Z3467⟩,⟨Z351,(R u18 Z1290 18),(R u112 (R u108 Z2474 108) 112),Z3749⟩,⟨(R u108 Z606 108),Z1479,Z2755,(R Z3900 u23 23)⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),Z3071,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R u82 Z1114 82),(R Z2192 u44 44),Z3553⟩,⟨(R u1 Z411 1),Z1341,Z2594,Z3801⟩,⟨Z648,(R u32 Z1514 32),(R u102 Z2799 102),Z3920⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,(R Z3201 u61 61),Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1199 32),(R Z2299 u61 61),Z3613⟩,⟨Z471,Z1397,Z2653,Z3837⟩,⟨Z699,(R u32 Z1617 32),Z2921,Z3941⟩,⟨(R Z938 u23 23),Z1965,Z3317,(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z305,Z4166,Z305,Z305⟩,Z1248,(R u112 Z2358 112),Z3683⟩,⟨Z530,Z1429,Z2707,Z3873⟩,⟨(R Z748 u31 31),Z1751,Z2968,Z3962⟩,⟨(R u18 Z985 18),(R u112 (R u102 Z2039 102) 112),Z3385,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4101,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z2103,Z3493⟩,⟨Z361,(R u18 Z1303 18),Z2499,Z3771⟩,⟨Z621,Z1490,(R Z2776 u38 38),Z3906⟩,⟨(R u112 Z807 112),Z1866,(R (R Z3094 u44 44) u59 59),Z3986⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R u95 Z1157 95),(R u108 Z2198 108),Z3574⟩,⟨(R u1 Z423 1),Z1355,(R (R Z2615 u55 55) u59 59),Z3809⟩,⟨Z653,Z1536,Z2875,Z3926⟩,⟨(R u18 Z890 18),(R u102 (R u98 Z1936 98) 102),(R (R Z3225 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4154,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,Z2320,Z3617⟩,⟨(R (R Z509 u66 66) u106 106),Z1403,Z2664,Z3847⟩,⟨Z721,(R u32 (R Z1627 u31 31) 32),(R (R Z2935 u59 59) u61 61),Z3947⟩,⟨Z961,Z1980,Z3323,Z4034⟩⟩,⟨⟨(R Z323 u23 23),Z1259,Z2365,Z3706⟩,⟨Z541,(R Z1446 u96 96),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u95 Z753 95),Z1764,Z2977,Z3967⟩,⟨(R u82 Z1007 82),(R u112 Z2046 112),Z3432,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4063,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,(R u112 Z2057 112),Z3446⟩,⟨Z341,Z1274,(R u63 Z2394 63),Z3722⟩,⟨Z558,(R Z1468 u31 31),(R (R Z2747 u119 119) u125 125),Z3884⟩,⟨Z778,Z1791,Z2992,Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4109,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),(R (R Z2115 u97 97) u106 106),Z3505⟩,⟨Z387,(R u82 Z1319 82),(R (R Z2537 u97 97) u114 114),Z3787⟩,⟨Z630,(R u32 Z1504 32),Z2783,Z3913⟩,⟨(R u112 Z818 112),(R u102 Z1880 102),Z3177,Z3997⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4129,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1166 95),(R u108 Z2259 108),Z3589⟩,⟨(R u65 Z441 65),(R u95 Z1368 95),Z2630,Z3826⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),Z2904,Z3934⟩,⟨(R u82 Z906 82),(R u102 (R u98 Z1944 98) 102),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,Z1227,(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨Z519,(R u32 Z1412 32),Z2680,Z3859⟩,⟨Z726,(R u32 Z1632 32),Z2958,Z3955⟩,⟨Z967,(R Z2006 u111 111),Z3333,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4083,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,Z2070,Z3463⟩,⟨Z346,Z1283,(R u63 Z2401 63),Z3737⟩,⟨Z586,(R (R Z1473 u31 31) u61 61),(R Z2751 u125 125),Z3896⟩,⟨(R u32 Z783 32),(R (R Z1795 u97 97) u100 100),(R (R Z3015 u106 106) u114 114),Z3979⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),Z2170,Z3524⟩,⟨Z403,(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z634,Z1510,(R u102 Z2793 102),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),(R u102 Z1887 102),(R Z3198 u61 61),Z4007⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4141,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2281,Z3595⟩,⟨(R u65 Z450 65),(R Z1391 u123 123),(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),(R (R Z2910 u119 119) u128 128),Z3938⟩,⟨Z917,(R u102 Z1955 102),(R u63 Z3269 63),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,Z1239,Z2348,Z3644⟩,⟨Z525,Z1423,(R (R Z2697 u100 100) u114 114),Z3864⟩,⟨Z737,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z3959⟩,⟨(R u18 Z981 18),Z2011,Z3341,Z4047⟩⟩⟩,⟨⟨⟨⟨Z88,Z4095,Z88,Z88⟩,Z1069,Z2083,Z3488⟩,⟨Z353,(R u18 Z1293 18),(R u112 (R u108 Z2479 108) 112),Z3756⟩,⟨Z612,(R u95 Z1484 95),Z2757,Z3901⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),Z3086,Z3983⟩⟩,⟨⟨⟨Z146,Z4119,Z146,Z146⟩,(R u82 Z1115 82),(R (R Z2193 u44 44) u59 59),Z3559⟩,⟨(R u1 Z417 1),Z1343,Z2597,Z3803⟩,⟨Z650,(R u32 Z1515 32),Z2859,(R Z3922 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1894,(R Z3202 u61 61),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4149,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1200 32),(R Z2300 u61 61),Z3614⟩,⟨Z472,(R u32 Z1399 32),Z2654,Z3840⟩,⟨Z700,(R u32 Z1618 32),Z2922,(R Z3943 u23 23)⟩,⟨(R Z940 u23 23),Z1969,Z3318,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z309,Z4167,Z309,Z309⟩,Z1251,(R u112 Z2359 112),Z3684⟩,⟨Z531,Z1430,Z2710,Z3874⟩,⟨(R Z749 u31 31),Z1752,Z2969,(R Z3963 u23 23)⟩,⟨(R u82 Z997 82),(R u102 Z2040 102),Z3392,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),Z2106,Z3495⟩,⟨Z362,(R u18 Z1305 18),Z2511,Z3773⟩,⟨Z622,Z1500,(R Z2778 u38 38),Z3907⟩,⟨(R u112 Z810 112),Z1867,(R (R Z3096 u44 44) u59 59),Z3993⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4123,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1158,(R u108 Z2200 108),Z3575⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨Z654,Z1545,(R Z2880 u55 55),Z3928⟩,⟨(R u18 (R Z900 u2 2) 18),(R u102 (R u98 Z1937 98) 102),(R (R Z3226 u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4155,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z512,Z1404,Z2665,Z3848⟩,⟨Z722,(R u32 (R Z1628 u31 31) 32),(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨Z962,(R Z1982 u55 55),Z3324,Z4036⟩⟩,⟨⟨Z330,Z1260,(R u112 (R u102 Z2369 102) 112),Z3716⟩,⟨Z551,Z1447,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z755,Z1765,Z2978,Z3969⟩,⟨(R u82 Z1008 82),Z2047,Z3434,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z2064,Z3451⟩,⟨Z342,Z1277,(R u63 Z2396 63),Z3724⟩,⟨Z561,(R (R Z1469 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3885⟩,⟨Z779,Z1792,Z2995,Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),(R u34 Z2122 34),Z3506⟩,⟨Z393,(R u82 Z1322 82),(R (R Z2538 u97 97) u114 114),Z3789⟩,⟨Z631,Z1506,(R u102 Z2787 102),Z3914⟩,⟨(R u112 Z821 112),(R u102 Z1881 102),Z3194,Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,(R u112 (R u108 Z2268 108) 112),Z3591⟩,⟨(R u65 Z443 65),(R u95 Z1378 95),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z664,(R u127 (R u95 Z1594 95) 127),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨(R u82 Z907 82),(R u102 (R u98 Z1948 98) 102),(R u63 Z3265 63),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4160,(R u102 Z288 102),(R u102 Z288 102)⟩,(R Z1229 u96 96),Z2329,Z3635⟩,⟨Z521,(R u32 Z1413 32),Z2682,Z3860⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z3956⟩,⟨Z970,(R (R Z2008 u111 111) u119 119),Z3335,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4087,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,Z2076,Z3464⟩,⟨Z347,Z1286,(R u63 Z2402 63),Z3739⟩,⟨(R Z588 u44 44),(R u95 Z1475 95),(R (R Z2752 u119 119) u125 125),Z3897⟩,⟨(R u32 Z785 32),(R (R Z1796 u97 97) u100 100),(R (R Z3016 u106 106) u114 114),Z3980⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2185,Z3525⟩,⟨Z405,(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3797⟩,⟨Z640,(R u32 Z1512 32),Z2794,Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),(R u102 Z1888 102),(R Z3199 u61 61),Z4008⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1196 32),Z2294,Z3596⟩,⟨(R u65 Z452 65),Z1394,Z2647,Z3833⟩,⟨Z694,(R u127 (R u95 Z1599 95) 127),(R Z2911 u128 128),Z3939⟩,⟨Z926,Z1958,(R u63 (R u32 Z3271 32) 63),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z302,Z4164,Z302,Z302⟩,Z1242,(R (R Z2351 u38 38) u48 48),Z3670⟩,⟨Z528,Z1424,(R (R Z2699 u100 100) u114 114),Z3866⟩,⟨(R Z745 u31 31),(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2965,Z3960⟩,⟨(R u18 Z982 18),Z2017,Z3375,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1070,Z2088,Z3489⟩,⟨Z356,(R u18 Z1297 18),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3763⟩,⟨Z618,(R u95 Z1485 95),Z2762,Z3902⟩,⟨(R u32 Z794 32),(R u34 Z1815 34),(R (R Z3092 u44 44) u59 59),Z3984⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,(R u82 Z1120 82),(R (R Z2195 u44 44) u59 59),Z3560⟩,⟨(R u1 Z420 1),Z1344,Z2604,Z3805⟩,⟨Z651,(R u32 Z1516 32),Z2871,Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),Z1898,Z3221,Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1202 32),(R Z2302 u61 61),Z3615⟩,⟨(R Z483 u2 2),(R u32 Z1400 32),Z2655,Z3841⟩,⟨Z719,(R u32 Z1620 32),(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨Z950,Z1971,Z3319,(R Z4032 u23 23)⟩⟩,⟨⟨Z315,Z1254,(R u102 Z2363 102),Z3686⟩,⟨Z532,Z1440,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R Z750 u31 31),Z1754,Z2971,Z3964⟩,⟨(R u82 Z999 82),(R u102 Z2041 102),Z3415,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),Z2109,Z3496⟩,⟨Z363,(R u18 Z1306 18),Z2512,Z3774⟩,⟨Z624,(R u32 Z1501 32),(R Z2779 u38 38),Z3908⟩,⟨(R u112 Z812 112),Z1868,(R Z3097 u44 44),Z3994⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4125,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u95 Z1160 95),(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨Z657,Z1546,(R Z2881 u55 55),Z3929⟩,⟨(R u82 Z901 82),(R u102 (R u98 Z1938 98) 102),(R (R Z3227 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4156,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,(R Z2324 u111 111),Z3619⟩,⟨Z513,(R u32 Z1406 32),Z2670,Z3849⟩,⟨Z723,(R u32 (R Z1629 u31 31) 32),Z2946,Z3950⟩,⟨Z963,(R Z1983 u55 55),Z3325,Z4038⟩⟩,⟨⟨Z333,Z1265,(R u112 (R u102 Z2370 102) 112),Z3718⟩,⟨Z554,Z1452,Z2732,Z3881⟩,⟨(R u95 Z758 95),Z1768,Z2989,Z3970⟩,⟨(R u82 Z1009 82),(R u112 (R u102 Z2051 102) 112),Z3437,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
