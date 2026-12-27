import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 2287612463763440320526) (lf 136903762026649) (lf 128653061865496)) (node (lf 96217938911367) (lf 12685058197) (lf 66528037642281) (lf 12214362166)) (node (lf 972878684850667656) (lf 851282596235411612) (lf 16443662515) (lf 136355548954736)) (node (lf 1482921) (lf 15906611405) (lf 1007727) (lf 1482921))) (node (node (lf 11208351879) (lf 3288719405) (lf 14832803997) (lf 133051376877596)) (node (lf 3422773267) (lf 1515577) (lf 130307900137643) (lf 128655343566906)) (node (lf 711654513434574986) (lf 576494841190875184) (lf 2039991) (lf 711654513434574986)) (node (lf 6715398561535624495238) (lf 16174948553) (lf 3293443) (lf 6715398561535624495238))) (node (node (lf 10403029131) (lf 1080961229026328744) (lf 1859683) (lf 138549069316126)) (node (lf 954862087250813074) (lf 1531963) (lf 139104396091597) (lf 126458199326806)) (node (lf 3468267126628559306774) (lf 1630279) (lf 16712016089) (lf 3468267126628559306774)) (node (lf 32438747504683) (lf 133055269994707) (lf 3260771) (lf 32438747504683))) (node (node (lf 25839664226311) (lf 133603213598867) (lf 495453140528414758) (lf 16241680498)) (node (lf 100615582834823) (lf 1548349) (lf 132507057856689) (lf 15705350250)) (node (lf 18143888220177) (lf 14027399305) (lf 4722929499901061333084) (lf 18143888220177)) (node (lf 3020251149) (lf 423386749323591750) (lf 126453501706256) (lf 3020251149)))) (node (node (node (lf 1204363) (lf 4058562945234340462606) (lf 136903761928345) (lf 138548666662936)) (node (lf 6420178585566483398790) (lf 1499191) (lf 136905372803273) (lf 15369420854)) (node (lf 50029859676187) (lf 516151) (lf 68727597867123) (lf 138555109113976)) (node (lf 1876149) (lf 14027415695) (lf 909375) (lf 1876149))) (node (node (lf 13356032135) (lf 62125695688721) (lf 139103053717661) (lf 95668115193886)) (node (lf 10403111059) (lf 8120639543) (lf 1062978719843958954) (lf 138550948364346)) (node (lf 3394471143134332141588) (lf 581699) (lf 1892567) (lf 3394471143134332141588)) (node (lf 11879653543) (lf 16174948497) (lf 3309861) (lf 11879653543))) (node (node (lf 13624270987) (lf 1466419) (lf 133606435250403) (lf 12483584058)) (node (lf 30238650343447) (lf 4501284810151336230954) (lf 8855504637150434525356) (lf 136353804124246)) (node (lf 87421577519247) (lf 118210990497927) (lf 1121530463204868280) (lf 87421577519247)) (node (lf 102816082665643) (lf 14564368595) (lf 83572547584016) (lf 102816082665643))) (node (node (lf 87420906365067) (lf 1482805) (lf 128108608643271) (lf 102266258800686)) (node (lf 100615985488007) (lf 8389107771) (lf 132506990739632) (lf 16644874360)) (node (lf 352291) (lf 1663051) (lf 139104664527069) (lf 352291)) (node (lf 12685025453) (lf 14564384967) (lf 136349106503696) (lf 12685025453)))) (node (node (node (lf 1006706695) (lf 96218744414351) (lf 4501428942933745877018) (lf 100066027552796)) (node (lf 114910844559501) (lf 279253966913847318) (lf 9150634525732254580904) (lf 133053121708086)) (node (lf 50031738740763) (lf 4228341807) (lf 139104933028053) (lf 50031738740763)) (node (lf 56628540203047) (lf 114362766901390) (lf 8658067569) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 6376087583) (lf 117658348077086)) (node (lf 14161240211) (lf 101717107875993) (lf 68727060930667) (lf 15704342595)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 2039929) (lf 121506572181645)) (node (lf 12416589993) (lf 16174948553) (lf 3309875) (lf 12416589993))) (node (node (lf 42333143965709) (lf 63225878470707) (lf 827491) (lf 737315)) (node (lf 30238650327047) (lf 103916399648923) (lf 7584211047) (lf 15435874394)) (node (lf 10671538318) (lf 1035945575462789254) (lf 8389615675) (lf 10671538318)) (node (lf 129205167055019) (lf 14564368533) (lf 10939924496) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 4094074901) (lf 128108608413863) (lf 15369355310)) (node (lf 1253401) (lf 8389107741) (lf 1990771) (lf 133056342933606)) (node (lf 1400995) (lf 128656552321162) (lf 139104597409980) (lf 1400995)) (node (lf 15906218125) (lf 66526426882073) (lf 10939990040) (lf 15906218125)))) (node (node (node (lf 9597689991) (lf 96768768688270) (lf 68725718605909) (lf 15369207836)) (node (lf 936845489248239752) (lf 100617327796375) (lf 4501501009324950503466) (lf 117660227125306)) (node (lf 102814874558611) (lf 4228243487) (lf 9150688575524852891828) (lf 102814874558611)) (node (lf 100616656707719) (lf 1712333) (lf 1056881) (lf 100616656707719))) (node (node (lf 2885787659) (lf 132503030849681) (lf 1802456) (lf 128653464518686)) (node (lf 117108257235091) (lf 1116994424628740248) (lf 132507057873101) (lf 16912449603)) (node (lf 990895282651824268) (lf 1745101) (lf 576527280542253112) (lf 990895282651824268)) (node (lf 15637881001) (lf 1728595) (lf 3342667) (lf 15637881001))) (node (node (lf 918828891648401546) (lf 102816485367955) (lf 1941733) (lf 15436374118)) (node (lf 118207768879251) (lf 103366643826858) (lf 7449927727) (lf 16643981402)) (node (lf 2214846493) (lf 15638012103) (lf 8255266907) (lf 2214846493)) (node (lf 8633859947400709554314) (lf 1761367) (lf 9664225296) (lf 8633859947400709554314))) (node (node (lf 11745239183) (lf 16443154611) (lf 1044962122311188646) (lf 133052584837166)) (node (lf 828746454143238280) (lf 139100906021037) (lf 549502933931933778) (lf 133056611369066)) (node (lf 1384611) (lf 13758980237) (lf 1056891) (lf 1384611)) (node (lf 26941189316623) (lf 14564384921) (lf 117657945423896) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 4058562945784431853606) (lf 16711885001) (lf 131951596797976)) (node (lf 10671480967) (lf 16443220149) (lf 136905372803303) (lf 117659958689846)) (node (lf 972878684850651272) (lf 1135011022429913260) (lf 16309313715) (lf 138554572243056)) (node (lf 1876137) (lf 14832738445) (lf 1007711) (lf 1876137))) (node (node (lf 13355835527) (lf 3288719401) (lf 16980353229) (lf 136349911810076)) (node (lf 10134659219) (lf 3825655861) (lf 129207851638955) (lf 131953878499386)) (node (lf 837755303000948874) (lf 576494841190875168) (lf 1990887) (lf 837755303000948874)) (node (lf 8486285992611741450374) (lf 14027399313) (lf 3350935) (lf 8486285992611741450374))) (node (node (lf 13624254603) (lf 1080961229026328720) (lf 63229100089443) (lf 11678277678)) (node (lf 954862087519248530) (lf 33539064487979) (lf 139104396091565) (lf 128657222615126)) (node (lf 3468267126628559306766) (lf 14430052551) (lf 16711884985) (lf 3468267126628559306766)) (node (lf 32438747488267) (lf 117661972979858) (lf 3309923) (lf 32438747488267))) (node (node (lf 25840603766799) (lf 6863008549520194945170) (lf 495453140528185382) (lf 16644333688)) (node (lf 118207768879239) (lf 4094124085) (lf 132507057660081) (lf 16107044965)) (node (lf 2214830105) (lf 15638143177) (lf 4722929499901061333052) (lf 2214830105)) (node (lf 11879686315) (lf 423386749323591702) (lf 128652524994576) (lf 11879686315)))) (node (node (node (lf 1335435) (lf 97318524510375) (lf 9150562459341049888920) (lf 86871887822876)) (node (lf 1187857) (lf 31339772796967) (lf 136905372803241) (lf 126456051843126)) (node (lf 50031738724379) (lf 516143) (lf 139104933028083) (lf 50031738724379)) (node (lf 1026919682631073954) (lf 14027382927) (lf 778303) (lf 1026919682631073954))) (node (node (lf 84122371432583) (lf 7583703085) (lf 139103053652125) (lf 100066161770526)) (node (lf 12013723795) (lf 66524279136281) (lf 129758144315562) (lf 14362001475)) (node (lf 3394471143134332141580) (lf 614467) (lf 1892535) (lf 3394471143134332141580)) (node (lf 12416524455) (lf 16174948557) (lf 3326245) (lf 12416524455))) (node (node (lf 11476885643) (lf 32439284441139) (lf 1053968771944571042) (lf 1335363)) (node (lf 47830836387863) (lf 4501284810151336230938) (lf 9298226494919463764140) (lf 138552827412566)) (node (lf 87421510402190) (lf 15503909063) (lf 8389615731) (lf 87421510402190)) (node (lf 129204361732267) (lf 14832804051) (lf 85771570872336) (lf 129204361732267))) (node (node (lf 96216999387275) (lf 3825639475) (lf 128108608643239) (lf 11677491246)) (node (lf 118208171532423) (lf 68723570860061) (lf 132506990543024) (lf 16913309820)) (node (lf 417827) (lf 12175328511995280900106) (lf 139104664527037) (lf 417827)) (node (lf 11879686285) (lf 14430134423) (lf 138548129792016) (lf 11879686285)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 4501428942933745811482) (lf 102265050841116)) (node (lf 936828446616682632) (lf 279253416822489110) (lf 9150666052578913616040) (lf 136351656640566)) (node (lf 87421711769747) (lf 4228341791) (lf 139104933028021) (lf 87421711769747)) (node (lf 100617059377319) (lf 13960298638) (lf 1056893) (lf 100617059377319))) (node (node (lf 900812294115631238) (lf 132503030849709) (lf 6376054815) (lf 10603937822)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 68727060930637) (lf 16107044931)) (node (lf 990878240020267148) (lf 1679561) (lf 66528306077785) (lf 990878240020267148)) (node (lf 11879653513) (lf 14027399313) (lf 3350935) (lf 11879653513))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 958565) (lf 1335386)) (node (lf 47832447049751) (lf 103916399583387) (lf 7584210991) (lf 15704342618)) (node (lf 87421510402190) (lf 1646665) (lf 8255332459) (lf 87421510402190)) (node (lf 129204361715851) (lf 16443482325) (lf 95667175669776) (lf 129204361715851))) (node (node (lf 9731956871) (lf 12416622771) (lf 15504007335) (lf 126455514972206)) (node (lf 3246879176145877778452) (lf 103916399665309) (lf 67627817787443) (lf 136354877866086)) (node (lf 1466531) (lf 14027432139) (lf 139104597278908) (lf 1466531)) (node (lf 1433647) (lf 14564384981) (lf 95667712540696) (lf 1433647)))) (node (node (node (lf 11208302727) (lf 96768768655502) (lf 68725718605901) (lf 126454307012636)) (node (lf 1204243) (lf 12282388647) (lf 4501501008774590709802) (lf 12482986042)) (node (lf 102814874558603) (lf 4094042145) (lf 2040051) (lf 102814874558603)) (node (lf 100617059360903) (lf 16174948557) (lf 3162371) (lf 100617059360903))) (node (node (lf 1812062219) (lf 132503030833297) (lf 1802448) (lf 131951999451166)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 132507057873069) (lf 14362034262)) (node (lf 1302559) (lf 1876173) (lf 576527279736946744) (lf 1302559)) (node (lf 15637749897) (lf 63228026216531) (lf 3162451) (lf 15637749897))) (node (node (lf 918828892453707914) (lf 133603213615283) (lf 2007269) (lf 15704809578)) (node (lf 87421443301511) (lf 103366643826842) (lf 1974385) (lf 16912449626)) (node (lf 18144022437905) (lf 13490512009) (lf 8255266875) (lf 18144022437905)) (node (lf 8633913990596238000266) (lf 52232775721031) (lf 117657408552976) (lf 8633913990596238000266))) (node (node (lf 96217938911371) (lf 12685090997) (lf 1908841) (lf 136351119769646)) (node (lf 972861642219094152) (lf 139100906021021) (lf 549502933931933746) (lf 136355146301546)) (node (lf 1417379) (lf 14832771277) (lf 1056879) (lf 1417379)) (node (lf 61026184060967) (lf 136903762043033) (lf 10201284632) (lf 61026184060967))))) (node (node (node (node (lf 1204359) (lf 4058562945784431853582) (lf 14564270233) (lf 133051108442136)) (node (lf 11745222791) (lf 16443154581) (lf 132506789404873) (lf 12214550582)) (node (lf 1269787) (lf 1135011022027194524) (lf 1099011914909499570) (lf 136355683172466)) (node (lf 1482925) (lf 8707854109071898132620) (lf 1007679) (lf 1482925))) (node (node (lf 11208417415) (lf 3288719377) (lf 14832738461) (lf 138548935098396)) (node (lf 10403094675) (lf 3825655849) (lf 129758144512202) (lf 133053390143546)) (node (lf 837756402512576650) (lf 576494841190809632) (lf 1990871) (lf 837756402512576650)) (node (lf 8486322021408760414342) (lf 1974481) (lf 3178789) (lf 8486322021408760414342))) (node (node (lf 10403045515) (lf 1080961229026295952) (lf 106993846205060452603936802) (lf 12214255651)) (node (lf 954862087519273109) (lf 33539064487963) (lf 139104127393965) (lf 131955757547606)) (node (lf 3468267126628559273998) (lf 15503794375) (lf 136905641238745) (lf 3468267126628559273998)) (node (lf 58827831894059) (lf 133055135768722) (lf 3285391) (lf 58827831894059))) (node (node (lf 25840603750411) (lf 8929043885775664726162) (lf 495452590436827174) (lf 16912769148)) (node (lf 100615985488019) (lf 4094124077) (lf 132506789224625) (lf 16108003440)) (node (lf 2214830097) (lf 14564270217) (lf 4722929499901061201980) (lf 2214830097)) (node (lf 12684992683) (lf 423386749323493398) (lf 131951059927056) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 97318524510351) (lf 67626072694811) (lf 10940022812)) (node (lf 114908697059465) (lf 279253966913945638) (lf 132506789159081) (lf 128655075131446)) (node (lf 50029859659795) (lf 516127) (lf 139104664576213) (lf 50029859659795)) (node (lf 1368103) (lf 13624729743) (lf 576527829895462974) (lf 1368103))) (node (node (lf 92919001325703) (lf 7583703081) (lf 1135028616360984732) (lf 102265185058846)) (node (lf 14161207443) (lf 8120639513) (lf 129207784521898) (lf 737347)) (node (lf 121506572230805) (lf 680003) (lf 1761463) (lf 121506572230805)) (node (lf 11342766217) (lf 14027432081) (lf 3326251) (lf 11342766217))) (node (node (lf 13624369291) (lf 63225610018867) (lf 1089997568963535010) (lf 14362001443)) (node (lf 47832447000599) (lf 4501284810151336165402) (lf 9298240007367613317292) (lf 827482)) (node (lf 10671571094) (lf 14430036103) (lf 8389615723) (lf 10671571094)) (node (lf 129205167038635) (lf 14832836821) (lf 86871082516496) (lf 129205167038635))) (node (node (lf 9731956875) (lf 7852171315) (lf 15638257863) (lf 117659421818926)) (node (lf 118209782210711) (lf 4094074909) (lf 132506722107568) (lf 128658296356966)) (node (lf 811043) (lf 15772262603) (lf 139104127525053) (lf 811043)) (node (lf 15906250925) (lf 972895731106496662) (lf 85772107743256) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 4501428942383386017818) (lf 117658213859356)) (node (lf 936845489248256140) (lf 12416639155) (lf 1925227) (lf 138550679928886)) (node (lf 87421711769739) (lf 4228309039) (lf 139104664330421) (lf 87421711769739)) (node (lf 96218610196615) (lf 13960265870) (lf 8658034801) (lf 96218610196615))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 14832836817) (lf 15369224222)) (node (lf 1220629) (lf 136901614182553) (lf 68727060930605) (lf 16241279043)) (node (lf 990895282651873428) (lf 1745097) (lf 576527280542384216) (lf 990895282651873428)) (node (lf 15637815465) (lf 132505178546321) (lf 3178821) (lf 15637815465))) (node (node (lf 112710479093899) (lf 92487031319405306755432466) (lf 1876195) (lf 1876131)) (node (lf 87421443301523) (lf 102816351084699) (lf 7449960551) (lf 16107044954)) (node (lf 18144022470681) (lf 14027399367) (lf 8255332443) (lf 18144022470681)) (node (lf 129205167022219) (lf 14832803989) (lf 100065222246416) (lf 129205167022219))) (node (node (lf 96217938927759) (lf 12685058227) (lf 127008828350631) (lf 128654538260526)) (node (lf 3246879176145877778440) (lf 139100906021045) (lf 64329148424243) (lf 138553901154406)) (node (lf 1859747) (lf 14832738507) (lf 139104060407996) (lf 1859747)) (node (lf 26941189349415) (lf 14564384969) (lf 100065759117336) (lf 26941189349415)))) (node (node (node (lf 13355786375) (lf 96218677297294) (lf 68725718605853) (lf 128653330300956)) (node (lf 1812127763) (lf 12282290327) (lf 130307900334283) (lf 15369453626)) (node (lf 102815008776339) (lf 3825606689) (lf 2040039) (lf 102815008776339)) (node (lf 127005875364007) (lf 14027432081) (lf 3187075) (lf 127005875364007))) (node (node (lf 5033287691) (lf 132503030800529) (lf 1769680) (lf 133051511095326)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 139104127639757) (lf 14362124374)) (node (lf 18144022454287) (lf 1876181) (lf 16712114409) (lf 18144022454287)) (node (lf 8560118009301034123400) (lf 102158438002440724053245970) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 1171471) (lf 102816619585683) (lf 1892455) (lf 16107044899)) (node (lf 100615985504407) (lf 103366643761306) (lf 62129856946225) (lf 15435874405)) (node (lf 2214846489) (lf 14564335817) (lf 8255135803) (lf 2214846489)) (node (lf 1417261) (lf 48934106488855) (lf 9664413712) (lf 1417261))) (node (node (lf 10671480971) (lf 12416622741) (lf 66528037642343) (lf 138550143057966)) (node (lf 972878684850667668) (lf 139100905971869) (lf 549502933931802674) (lf 138554169589866)) (node (lf 1482915) (lf 15906513101) (lf 1056863) (lf 1482915)) (node (lf 61026184060943) (lf 16711885013) (lf 15369175064) (lf 61026184060943))))) (node (node (node (node (lf 1335431) (lf 4058562945784431820814) (lf 16711884953) (lf 136349643374616)) (node (lf 11745353871) (lf 9002857885867424759956) (lf 132506789404841) (lf 12214640694)) (node (lf 32437673631771) (lf 516155) (lf 2007157) (lf 138554706460786)) (node (lf 1876141) (lf 14027415751) (lf 909407) (lf 1876141))) (node (node (lf 13355901063) (lf 7583703087) (lf 16980353181) (lf 10940039198)) (node (lf 12013707411) (lf 3825655833) (lf 129758144512170) (lf 136351925076026)) (node (lf 1286173) (lf 576494840922374176) (lf 1990839) (lf 1286173)) (node (lf 3825541159) (lf 1712273) (lf 3260709) (lf 3825541159))) (node (node (lf 11476787339) (lf 1080961228892078224) (lf 106994141370980030466244642) (lf 12215148598)) (node (lf 1237015) (lf 67624059232283) (lf 9298240007368016167084) (lf 133055269191766)) (node (lf 3468267126078467915790) (lf 13490512007) (lf 136905641107641) (lf 3468267126078467915790)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3187075) (lf 90068884478223274941366282))) (node (node (lf 25840603750407) (lf 8929061900174174208146) (lf 15638257891) (lf 100067235512366)) (node (lf 118208171532435) (lf 4094124061) (lf 132506990739664) (lf 16242221170)) (node (lf 2214797329) (lf 15638012041) (lf 4722929499900524331068) (lf 2214797329)) (node (lf 15906218155) (lf 423386199232135190) (lf 133050571571216) (lf 15906218155)))) (node (node (node (lf 89070240874630) (lf 97318524477583) (lf 4501428942933745877066) (lf 95667980976156)) (node (lf 114908697043081) (lf 279253966913945622) (lf 9150666052579048063144) (lf 131953610063926)) (node (lf 50029859659787) (lf 4228341815) (lf 139104664576181) (lf 50029859659787)) (node (lf 30239724216359) (lf 13960298694) (lf 8658067577) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 7583703057) (lf 6376087639) (lf 10603749406)) (node (lf 12013756563) (lf 101717107974297) (lf 1941613) (lf 15435874371)) (node (lf 121506572230797) (lf 811075) (lf 1117025763931635894) (lf 121506572230797)) (node (lf 15637749927) (lf 132505178579089) (lf 3277107) (lf 15637749927))) (node (node (lf 13624500363) (lf 32439284424723) (lf 1089999767986790562) (lf 14362632278)) (node (lf 30238650327059) (lf 103916399648939) (lf 7584211051) (lf 1876058)) (node (lf 10671571086) (lf 15503777927) (lf 8389615707) (lf 10671571086)) (node (lf 102816082649227) (lf 16443449557) (lf 9663963152) (lf 102816082649227))) (node (node (lf 87420906365063) (lf 4094107701) (lf 15638257831) (lf 11677679662)) (node (lf 7896026202252887867526) (lf 8389107765) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 1368227) (lf 15772246155) (lf 139104597410012) (lf 1368227)) (node (lf 15906349229) (lf 1777753) (lf 86871619387416) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 792729753094504590) (lf 1810525) (lf 10469720092)) (node (lf 936845489248256136) (lf 12416639143) (lf 4501501009324950700074) (lf 12482797626)) (node (lf 102815008792731) (lf 4228309023) (lf 9298276040563618513076) (lf 102815008792731)) (node (lf 127005338443943) (lf 13557612686) (lf 1056889) (lf 127005338443943))) (node (node (lf 1138699) (lf 132503030849705) (lf 14765719760) (lf 126454441230366)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 139104396091627) (lf 16643981379)) (node (lf 990895282651873420) (lf 1876169) (lf 576527280542384184) (lf 990895282651873420)) (node (lf 12416524425) (lf 16174948497) (lf 3342661) (lf 12416524425))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 1908965) (lf 15435874339)) (node (lf 100615582834835) (lf 846779546229620890) (lf 7449960495) (lf 16241279066)) (node (lf 18144022470673) (lf 14564270279) (lf 8255332411) (lf 18144022470673)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 102264245534736) (lf 6862972516324592599178))) (node (node (lf 10671497359) (lf 12148170901) (lf 15503777959) (lf 131953073193006)) (node (lf 119307280507017) (lf 103916399599773) (lf 67627683438643) (lf 131957099724906)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 1139544861982818492) (lf 10773348927599370633250)) (node (lf 26941189349391) (lf 16711885015) (lf 102264782405656) (lf 26941189349391)))) (node (node (node (lf 10134610055) (lf 1450033) (lf 16980353237) (lf 131951865233436)) (node (lf 3422740499) (lf 828762948696850582) (lf 130307900334251) (lf 126456320278586)) (node (lf 102815008776331) (lf 279256166004293664) (lf 2040023) (lf 102815008776331)) (node (lf 127005338427527) (lf 1712329) (lf 3285391) (lf 127005338427527))) (node (node (lf 2885902347) (lf 797232803100295312) (lf 14765719760) (lf 136350046027806)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 139104127639725) (lf 15369683030)) (node (lf 17044242358287) (lf 125358554317000) (lf 16712114393) (lf 17044242358287)) (node (lf 1400875) (lf 118211795902611) (lf 3162467) (lf 1400875))) (node (node (lf 17043571204107) (lf 133603213631667) (lf 495453140528414790) (lf 16107462768)) (node (lf 118208171548823) (lf 102816283967642) (lf 132507057856721) (lf 15436914790)) (node (lf 2214846481) (lf 15638077641) (lf 2072701) (lf 2214846481)) (node (lf 4094009387) (lf 52232641470487) (lf 15369109520) (lf 4094009387))) (node (node (lf 11745222795) (lf 16443187381) (lf 66528037642313) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 549502383035138098) (lf 133057014022256)) (node (lf 1417385) (lf 14027432077) (lf 1056831) (lf 1417385)) (node (lf 61026049777679) (lf 14564368537) (lf 126454038577176) (lf 61026049777679))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2e11782270ba5 0x134c33980790bc1 0xcbc22f470d89a2 0xd7419f470f8652) (w 0xe5c1aa83928e23 0x1bbc26986728e27 0x134426c86768e2b 0x89419347158e2a)) (q (w 0xc3408881408e2f 0x1c6e02380888e33 0xc9a38ec39d0725 0x11f429a471f845e) (w 0xc2c18486668e43 0x1c9618681448e47 0xa32393c4d10b19 0x1182394c3090552))) (q (q (w 0xdcc388472b831a 0xe8c19f472d872a 0x74410e439d873a 0x1cbe0c882028747) (w 0x187a398c227064d 0x2a40a7473385ce 0x744316473582a2 0x36c0a847378c52)) (q (w 0x15642ad869a8e73 0xc1c184867e8e77 0x133c26a86ee8e7b 0x1d0608881428e7f) (w 0x812396c72d072d 0xc1c3344743838a 0x98400747458616 0xe9c1ca474782e6)))) (q (q (q (w 0x1d2e07681528e93 0x1d361ac84710921 0x80a3a7c2e90641 0x14ea3a8c311044e) (w 0xe6c19f475388fa 0xba4191475586aa 0x1d6625b84e68eaf 0x12923adc3a509cd)) (q (w 0xc34192475d896e 0x1d86202843c8ebf 0xb6a3b1c3a50879 0x37c0a8476585f6) (w 0x1da606f814c8ecf 0x53406e80df0d05 0x1db6043814e8ed7 0x1ec3b7c64f001d))) (q (q (w 0xfe406f80fa8ee3 0x1dd604386668ee7 0x199c323807b001d 0x1de618383248eef) (w 0x18ca3bdc3b10879 0xc3c316477d885e 0x1a6c2a786a88eff 0x194e329800e8f03)) (q (w 0x1e0e34d81190236 0x1e1636d842f0d95 0x3a3c3c665001d 0x168c2db46498c92) (w 0xcfa2d1c5ab0662 0x16ae211841f073e 0xe3a2dbc439087a 0xe6421d47898696))))) (q (q (q (q (w 0xffc19f84230f17 0xcfa3c6c5b7080a 0x1e323c7c423083e 0x21c33747918d9e) (w 0x1e5635f878c8f27 0x1f43294797885e 0x1e6e03e800e8f33 0xe6419f479d8c9e)) (q (w 0x1a0c21786848f3f 0x1afc21786ce8f43 0xcfc32a800e8f47 0x116422d856e8cab) (w 0x191e323800e8f4b 0x1e9e34182a90d91 0x47c3d4c07d029d 0x1a243c686948f57))) (q (q (w 0x1ebe04382188f5b 0x16ba3d8c54b0ac9 0x167e2d382550b3e 0x169e35f864f0315) (w 0x193e22c845b0ae1 0x199637586650315 0xc5c3a3811f0c51 0x47c3a347b38cce)) (q (w 0x1ecc18c83150c56 0x1ed614e821c8f67 0x53a3dbc3090c55 0x3540a647b980f6) (w 0x194a3dec11d0f77 0x8523dfc11f023a 0x1ec0a947c183a2 0x1dd23e2c11f0f87)))) (q (q (q (w 0x3a3e3c30b0612 0x12aa3e4c11f023a 0x21c0a947cb83a2 0x18ec1d8878e8f9b) (w 0x18fa3e7c6350c82 0xd0c1ca47d18b2e 0x1f561dd84108fa7 0x10ea3ebc3a50e05)) (q (w 0x21c1cc839306ea 0xe3c1ba833e8fb3 0x157436947db8876 0x1f6a39dc73b0d42) (w 0xc4c33447dd8732 0xc4431647df8c52 0x18c23efc7df0632 0x10c435d477d8efa))) (q (q (w 0x18e23bec77d0866 0x8723f0c63b099e 0xeec36847e3833a 0x18923f3c6f10fcb) (w 0x16323f4c2e905ce 0xb9c30d47eb8a96 0xb9c35247ed8d3e 0xbc433e47ef8c42)) (q (w 0xc2c31447f18c1e 0x10c436c47f3861a 0x190c00747f58c7e 0xf5409680c28fef) (w 0x110c31c412d814a 0x9dc06147f98c7a 0x1ff60e782188ff7 0x13b218cc319040d)))))) (q (q (q (q (q (w 0x5bc0d147558eaa 0x13a41af84908347 0x134437b47ff89d6 0x95c16c480189aa) (w 0xd741b184ec9007 0x1bdc26b8676900b 0x134c2678674900f 0xdf42664807900e)) (q (w 0x142429c480988b2 0x20361a783949017 0xb32407c2f10645 0xae2408c2eb038a) (w 0xaea15cc2bd0302 0x14e215dc17f030a 0x94416542bd87e2 0xe5c1b983709027))) (q (q (w 0xada40bc395102b 0x48a40cc17f030a 0x6c411f481b800a 0x207e1dc84f8903b) (w 0x1bfa410c4b10ac1 0x132a411c6c50a4a 0x1494378482588b2 0x148c36348278a52)) (q (w 0x209e41386c11053 0xb6a415c57d0ea5 0x762416c27304f6 0x1f2416d82df03ca) (w 0x166a417c07d0106 0x5dc00085a50b8e 0x20ce23d85369063 0x20d63df806f0bb9)))) (q (q (q (w 0x18fa41bc38909d9 0xf7c14748398a12 0xf7e2c5858309fa 0x20ba41dc18d08c9) (w 0xf44061482f84ba 0x20fe29486c8907b 0x147c36048418de6 0x210642088438a3a)) (q (w 0xc9241cc8390c81 0x147c363484585e2 0x149436448478a36 0x1b1a423c8470e0a) (w 0x1a42424c6830a4e 0x2126424852d0a4a 0x2425c2250409 0xd422cdc59d0b36))) (q (q (w 0x924149459d86aa 0x213e2588566909b 0xa42428c0270729 0xa9c14848538556) (w 0xe5c2ce839290ab 0x215e0df82cc8b3b 0xc8a42cc1e303b5 0x216410d485b8f4e)) (q (w 0x87c1924859843a 0x217e170832290bb 0x872430c21f064d 0x2164431c16f02e2) (w 0xa9c154860690b3 0x219e221849a90cb 0xa42434c2a90ccd 0xaac29c486b8322))))) (q (q (q (q (w 0x21be1d0833e90db 0x1132438c1910411 0x542439c17508aa 0x13425648758106) (w 0x12425648778096 0x14241ef4879808e 0x21ee0c8820687bf 0x129a43ec2a9064d)) (q (w 0xb9c191487f896e 0x220e2c5857d1103 0xa32442c1d10431 0x12dc2b7488784a2) (w 0x222e12884fe9113 0x223628e851b0899 0x223e293852b0899 0x20c04387c903ad))) (q (q (w 0x5c40a681510096 0x224e11482049123 0x22562c5858710e1 0xa3a44bc3cf0a31) (w 0x226e15588998192 0xa4244ec251051d 0xa0c2b7489f818e 0x7a410c48a18aea)) (q (w 0x6a410c48a383ca 0x6a401281a4914b 0x872453c219043a 0xe52454c8590096) (w 0x138c26448ab8742 0x36c06a800e915b 0x22c624284e6915f 0xc92459c2490519)))) (q (q (q (w 0x39c0a648b585c2 0x22e61e98574916f 0x16d62da85c70b75 0x1fda2ddc3a5086d) (w 0x1ce245dc083010e 0x11ec29d47398106 0x162c2be871e917b 0x19dc11285e4917f)) (q (w 0x230e0f982271183 0xcfa385c70b1181 0x21c1c948c1879a 0x231e0c28246918b) (w 0x139c27581b50921 0x232e1e7833e9193 0xcfa466c3cf0871 0x13aa467c3f307ea))) (q (q (w 0x100c19f48d1874a 0x23561ab833e91a7 0x10f246bc50909f1 0x5fc12148d9919e) (w 0x94427e4243848a 0x118e2c38462848b 0x1e7a46dc1d30439 0x161c3a1479f873e)) (q (w 0x21c1cb47438b16 0x237e1d2838e91bb 0x2386329842f0edd 0x14e22f8c5f1001d) (w 0x93c41848e38a0e 0x5e4007424b8496 0x2396034814e82f3 0x102c21e837b0871))))))) (q (q (q (q (q (q (w 0x542473c3330672 0x97c16f48e98152 0x168e2d1817691d7 0x23b621d835d0871) (w 0x1a6a477c3cf0add 0x1852478c699085e 0x1b42479c6bb0216 0x19ba47ac6c1085e)) (q (w 0x17ea47bc66d085e 0x159a47cc5f9085e 0x15f425888fb883a 0x10bc36a48fd8b06) (w 0x115422548ff8d8a 0x240617387788897 0x240e2c285790645 0xa3a482c51b0cf5))) (q (q (w 0x18c2ea490790d2 0x5da485c6671213 0x9b613684f30b3e 0x1b52279c55d0da9) (w 0x32c0a0459f8ab2 0x11d4439490d8866 0xc4c17482ca88eb 0xeb61d6843a921f)) (q (w 0x113629285290899 0xc8a407c593101d 0xe0426549118b2e 0x244e2cc858c8997) (w 0x7600e835b0069 0xcfa1adc1110825 0x234a48ac40507fe 0xeac43748d387fa)))) (q (q (q (w 0x139c0f684ca90df 0xa0c16c491789da 0x55c2f6491984f2 0x6401a491b8b92) (w 0x87201ac099012a 0x1141c948a5914a 0x6dc019491d809a 0xdb425e84a4923f)) (q (w 0x248e03b83949243 0x19f2492c0cd07c9 0x16542c78677096e 0x24a606983e4924f) (w 0x502495c2df0cd1 0x3fa496c31701a6 0x15442c640bf817e 0x7c60f88138925f))) (q (q (w 0x117a498c7210ced 0x19dc38a893388fa 0xc5c44c49358ce6 0x24de03e81529133) (w 0x24e63338317120d 0x34c18b815f0289 0x199c2e9805d0c52 0x2e41ff80fc9277)) (q (w 0x199c15082ab0be6 0x3f448f80fa927b 0xfbc1f885f30172 0x14ea48fc93d0a76) (w 0x17cc1f8893d8556 0x1f4007891f115e 0x11f429386671276 0x19ec46f83a70cee))))) (q (q (q (q (w 0xd441cb838f0a36 0x190c292866d11ee 0x1c8c2c6491f8ce6 0x24fe2a7858c9277) (w 0xf4c21c49418cfa 0x240eb4943879e 0x15cc13a82cf04c6 0x12b40f384cd0f1e)) (q (w 0x110449a49458a0a 0xce43388643128a 0x251e187858c926b 0x24e2498c9310ce5) (w 0x2ac0a6862901a6 0x199c321800f015e 0x19b4293836f0492 0x24e628d867b0a4a))) (q (q (w 0x21a633b88690ea5 0x12744a189390a09 0x42c165491f923e 0x424314493985d6) (w 0x252e3c784389293 0xe3a487c111121d 0x21b2011c3930046 0x9c1cb494d87e2)) (q (w 0x51c20683e2929f 0x18a418b80d30b1a 0xd041cb805d0106 0x149c3338715126a) (w 0x250c28d867b0cda 0x149447b866f123e 0x25461d28022926b 0x24d249dc5271275)))) (q (q (q (w 0x24aa49ac91f12a2 0xc5c0a381050222 0xe5c02e80830c52 0x11f422f834107ba) (w 0x25142208503093e 0x19c432186770e2a 0x149c33386730672 0x23dc337891f1286)) (q (w 0x19ec292866d126a 0x51e48f89510a36 0x19a21eec8690ce5 0x24f42f9445f928e) (w 0x199c0698906893f 0x9c0a848698b12 0x18a445d8395120f 0x149c002800310d2))) (q (q (w 0x146c33d85250cda 0x153c49d83a50492 0x149c1ee84b70cfa 0x23dc337851b0cf6) (w 0x1e344a043dd8a4a 0xc5c3b186710e2a 0xfc42f987390c52 0x127428283dd07de)) (q (w 0x199c33788f7028e 0x19ec292866d0a4e 0x148c48f89430a36 0x51c4938904828f) (w 0xe3c0118350828f 0xc5c12f866687bb 0x14941ee47df8fbe 0x51c19f837d06ee)))))) (q (q (q (q (q (w 0xb220a3c5230ce2 0x444208486985d2 0xe041be8436920b 0x249e218858c923f) (w 0xf72495c1110599 0x10e249ac37706fa 0x24d419f83c90796 0x149429181470ce2)) (q (w 0x24d6285856e828f 0x1e7c49dc36d07b9 0x153c4934941867e 0x58c1914927862e) (w 0x165429a4945855a 0x16d4198453588fa 0xd6e2ae835a8663 0x16d62ae810b0825))) (q (q (w 0x18a24a3c3a51191 0x107c2b747df8fbe 0x19f44aac50d12a7 0x249c33349578b1e) (w 0x1e6c0a749278e2a 0x1ce422f87c90f7a 0x153c32183f10be6 0x1f2439c849e88bf)) (q (w 0x22bc24f479b8c86 0x1e6c0a6814f00fa 0xf3421e449f8c86 0x127c33446438876) (w 0x19ec2938667061e 0x18a422f858d0a36 0x149c333854f124e 0x254c33e85250cda)))) (q (q (q (w 0x19dc23e8715028e 0x251c339851b0cf6 0x146c0a386710cde 0x127e43788c888bf) (w 0x19c422f85251281 0x19c44a1894088bf 0x117e29288f708be 0x16544ab849f0ced)) (q (w 0x19c428d867b08be 0x120c2734147828e 0x51e291814688bf 0xc9a24fc5910b19) (w 0x29c3fd479b854e 0x112e0ba844a8f93 0x682133c17304cd 0x116c28c41a182de))) (q (q (w 0x113e0ba844e8a33 0x75a132c17304c9 0x5c40ed41d782e2 0x7660b881d883b7) (w 0x1d320d2c16f0349 0x116c28b474d88ae 0x98e0b982628a2f 0x123a264c4590991)) (q (w 0x115c249448f88ae 0x133622c84cc8927 0x1242263c459098d 0x1f445d449188ae) (w 0x225e22d88968ff7 0x223a446c1751119 0x5d4226488f82ea 0x5a60b481c6889b))))) (q (q (q (q (w 0x9520e3c32b06d5 0xcb41de425582d6 0xef60b6844486d7 0x22b20b6c16d088d) (w 0x10c438c444588b2 0x1c6603d88da888f 0x1eca3a7c3070e9d 0x218c45347b384be)) (q (w 0x20462a8881090c7 0x9b2453c4210871 0xc3c149426d88a6 0x226e18b889a88a7) (w 0x1f72456c317051d 0x164c3f547dd8666 0x20be006882e8fd7 0x5da000c5a10001))) (q (q (w 0x16a40bb45a18b4a 0x16962e385be82ef 0x22d4c5c50b81 0x16cc2d640018b7a) (w 0x5be0b7800e8b5b 0x3a0bec17d001d 0x5c4007417582ea 0x5ce0b9800e82e3)) (q (w 0x3a0bdc17b001d 0x189c00745b38c96 0x16fe32c800e8b7b 0x3a2e0c661001d) (w 0x183400745c58cbe 0x1836331800e8b8f 0x3a313c65b001d 0x1c0c5400f8ba2)))) (q (q (q (w 0x2e005818a800f 0xef2006c00d0315 0xcbc0b6418b865e 0x62e228818a82db) (w 0x113a0b6c45102d9 0x6bc3a643bd88aa 0x11161be8444889f 0x24b2228c5930e9d)) (q (w 0xc4440845d18866 0x9b60b5826c8623 0x1d421adc43106b5 0x10cc494464b89a6) (w 0x196e19d87dc8cb3 0xe3a32fc087105d 0x13542c646618682 0x51c42786748cc7))) (q (q (w 0x1d341d286768e9b 0x10f40a386750ab2 0xf34210860f05d6 0x1244276474d882e) (w 0x1d3e41281ed02fe 0x1c0b947519192 0x15642c647dd8016 0x20be1c084ea9023)) (q (w 0x762457c01f01dd 0x7940ec48bb8096 0x1de246dc2df05b6 0x444165492785d2) (w 0x16c600085b09253 0x24b633380cd07c5 0x47c3d98371129d 0x1f7c3fd8151029e)))))))) (q (q (q (q (q (q (q (w 0x16343d9c261028e 0x19f4282874d0cd2 0x112c20f83cb07a6 0x19c419f867309aa) (w 0x19bc2ac852511ee 0x19a23a6c1470cea 0x149c333830f0f66 0x10e41e483cf0a0a)) (q (w 0x19c419f81470896 0x19cc26a858d0e9a 0x19bc2ac852511ee 0x190a0a3c1470cea) (w 0x165433b830f874a 0xcfc28d867b028e 0xdd41ee41478ce2 0x1d36292814706f6))) (q (q (w 0x1e2a3d9c1090ba1 0x23220a3c1470e9a 0x34c456474d8982 0x22b6082814e8fbf) (w 0xdc24a1c8070b19 0xe541c789478092 0x13b40f68824929f 0x7bc264495389ce)) (q (w 0x45c16d49578ae6 0x23ee17588fa92b3 0x3020a3c523028d 0x4cc09b80a30502) (w 0x10941d6495b829a 0x257643084ea875b 0x10524afc5270ccd 0x5744864961820a)))) (q (q (q (w 0x2596069814492c7 0x15d424381e9047d 0x259e26084e709d6 0x15924b4c3a50875) (w 0x22b4209496b8fe2 0x22b625283690712 0x19bc45689490825 0x25aa456c4a506d2)) (q (w 0x19bc2aa8421082e 0x51c33c867b0a12 0x19c419f841f0cfa 0x25ae2aa87d49293) (w 0x22b24b6c2ab0a6d 0x1c8c2b38943095e 0x1554307867d0fe2 0x105c29086790cde))) (q (q (w 0x108420f88730c86 0x25240a38671067e 0x23da3f8c9490a3a 0xc3c4a487f10a3e) (w 0xe523f8c671067e 0x126024800306a2 0x15542c648ad86e2 0xfc406583e29293)) (q (w 0x1074178856492df 0x1fda4b8c5090aaa 0x15ca4b9c0e901ca 0x79c266497585f6) (w 0x25e63f8843892ef 0x5ba498c5091261 0x1d4c339497b8042 0x19dc15687230a56))))) (q (q (q (q (w 0x1c54295892c92fb 0x19ec4be892d9292 0xeec1ff85f307de 0xcfc4bc83f30cda) (w 0x25f60a386790ce2 0x19c44bfc30f067d 0x1bc0a8497d92fa 0x14d628485349303)) (q (w 0x3fa4c1c5530b19 0x155c2c649858066 0x25f64be866e930f 0x25f421c83f311ed) (w 0x1fc63f88671067e 0x12ce25a84b30b45 0xcfc3f883fd12f1 0xeec27c44b58ce2))) (q (q (w 0x1fc606581448b47 0x14444abc9570add 0x25f608285d092f3 0x23f24c4c4bb09d1) (w 0x107420848fd85e2 0xa0c2ba498b8212 0x15d41418518931b 0xcc41b542838ade)) (q (w 0x10a4215833e8663 0x15d2215c57506d7 0xf34477498f83d2 0xd641aa84e691df) (w 0x13ac1af84e886ab 0x112622484a49323 0x62a4c9c21f0ef1 0xde404945c38b86)))) (q (q (q (w 0x20862848820932b 0xb744cbc27504c9 0x1d624cdc2df1333 0xb724cec35d06c6) (w 0x26860ea899f8236 0x13324d1c86f0875 0x269625684a5039a 0x269e4d183f30871)) (q (w 0x26a6199848512a5 0xa0a4d5c99d0ef5 0x41416549ad8982 0x12b41c08976935f) (w 0x13042b74977894a 0x26ce25c84a49363 0x10062048401067d 0x10261e6837b0e21))) (q (q (w 0x15d2388c4b909cd 0x15ca4dac4bf05f2 0x9924dbc51305ea 0x26e616c82dd015e) (w 0x12d24ddc1e3047d 0x1d624dec3350672 0x21bc38849bf90de 0x27060f785728e23)) (q (w 0x19824e1c4c30ae1 0x1dc0a7466186d2 0xf84330840e938b 0x201c24186728cc3) (w 0xcfa33ac67509aa 0xeec1f049c78972 0xe3c1ab83dc9393 0x27361b6833e9397)))))) (q (q (q (q (q (w 0x198a4bcc979067d 0xeec33049cf8aa6 0xcfc25e82828cc3 0x274602383928507) (w 0x19824d9c36d1365 0x2e405949d38aaa 0x275e28487b093ab 0xe4a460c3751181)) (q (w 0xdb438e49d986de 0x276e1bb84e68e3b 0x24ea4eec36d071d 0x23bc19f493b8666) (w 0xe524efc4b7133a 0x251e1a58789128e 0x27861cb804d029d 0x1d3a4f1c343129d))) (q (q (w 0x276c4a9474f86ee 0x1d3e3a788c893cb 0xdc24f3c26105bd 0x12646480490982) (w 0x153c2c685230e29 0x92427f49e98cfa 0x129c1b781d693d7 0xce44d649ed894a)) (q (w 0x6860d481a0935b 0xe524f7c3390991 0xeec1f149f1868e 0x52e089814a93e7) (w 0x1fc633687f10c51 0x17403b862902ba 0x233c1ab85f3072a 0x10f41d684b5122a)))) (q (q (q (w 0x18a633889bd0f3e 0x10ea4fac0cb13e5 0x27de33889bd0f3e 0x21b24fcc0e50299) (w 0x218427649fb8a12 0x27ec33c89e913fb 0x44c4fc86670556 0x19f433787f10ff6)) (q (w 0x17cc33d836307de 0x17446988cf122a 0x12d421e8357072a 0x26f43cf89f7084a) (w 0x24542f981670ce2 0x19c44de879f087a 0x27dc21286290ba6 0x19ec46489308ba7))) (q (q (w 0x26f43cf83f70696 0x19b2314c3ef0ce2 0x196c1c086290cc2 0x10ec1f7842d0666) (w 0x19c44de879f087a 0x19f4337841d0a96 0x10ea314c5d30c1e 0x19c44de879f085a)) (q (w 0x19e40a383330ba6 0x14744a045d38c52 0x26f42aa89430c53 0x196e20183f70ce2) (w 0x24b2141c78f0505 0xeec20285f307de 0x26f414183f50cda 0x19e432d85d30ce2))))) (q (q (q (q (w 0x19861ab894e8cb7 0x19bc32d88071291 0x19d42c6465b8cf2 0x130427384831282) (w 0x1e7c20188d307ee 0x19d62e98671137a 0x19c425a878f1359 0x19e42aa86750ba6)) (q (w 0xd5c4ce894e8ceb 0x196c33a87f18666 0x174c33889bd0f3e 0x26f43cf843d0cde) (w 0xaac4af465b8ce2 0x10142f984030cf6 0x19cc23e853b028e 0x19ec1f786770a46))) (q (q (w 0x10f432d81470806 0x19ce33889bd0f3e 0x10f419989df0cc1 0x1e7c32d81470ce6) (w 0x51e2e98671137a 0x174e0a385930cf9 0x10f421d84030f1d 0x19ce3c7843a8cb7)) (q (w 0x15ba33ac50f0ae5 0xe0427344df89be 0x1e3c3c5492d867e 0x19c4498c40311a6) (w 0x25a433b49438ba6 0x51c4a1867b0b2a 0x19dc1d287f10f1e 0x19c44a1867b0b2a)))) (q (q (q (w 0x19c42db85d3028e 0xe6446941478ba6 0x19de0f685708ba7 0x250e2c2857f0ac5) (w 0x1624a4c0dd02a1 0x53c315437986f2 0x27a62a7868492bf 0xb724fbc5590d19)) (q (w 0x6fc10249fb839e 0x2806269877493ff 0xb7a501c2ad0d25 0x12042594a0583a2) (w 0x75416f447f88fe 0x12ce11783248903 0x862427c54d109d 0x89c1924a0790ba))) (q (q (w 0x43408780009413 0x1094210833e821b 0x5da505c437021f 0xb7a506c2210446) (w 0x191a507c2dd04ea 0x2846344800d0016 0x682509c41f0ae9 0x1c920d0c021041e)) (q (w 0x18ac2ea80cb02be 0x1364333877500f2 0x68424e84790d16 0xe3c2c384ed09ce) (w 0x27d434841a180ba 0x1a2c315820f8a46 0x68434784d11402 0x1cb44a785870d0a))))))) (q (q (q (q (q (q (w 0x10141fa85f50d06 0xcd41b1835706ba 0x6861f786890666 0x1f6a50ac377129d) (w 0x285e0d086890c86 0x139a508c0071421 0x11bc10a4a198a82 0x2876038821a9437)) (q (w 0x285a50fc1d105b9 0x8944934a21874a 0x53c1dd89609447 0x1a1434888cf0d06) (w 0xe5c19c83690a46 0x1344500868b0e5a 0x16043448a210d1e 0x83c34549618b0e))) (q (q (w 0xffc26886830bea 0xe943cf868f07e6 0x1a2450b858707de 0x12b2107c9610c56) (w 0x83c342496190e6 0x2806272821a841f 0x280250bc2330431 0xf241e1446f88de)) (q (w 0x28064e486908793 0x288645281a50439 0x15ca512c2e10599 0x11dc10e4a2784ea) (w 0x1a444e486849453 0xfbc2918a009457 0x2722500c3410b0e 0x161c107834107de)))) (q (q (q (w 0x22344644a2d8d06 0x1a3c4d9839b0972 0x28be344868b09a2 0xd04515c4491455) (w 0x10ea518c34b0d06 0xdb42c38a310702 0x83c1f781a1145e 0x28c41be8a2a9463)) (q (w 0xdb4517834b0d06 0xd040d0858707de 0x128410e4a2b841e 0x1a445168684945f) (w 0x872516c20f07d2 0xa45174a318052 0xf744648351071a 0x83c46988cf074a))) (q (q (w 0x136433384d10d1e 0x28ac51685230d16 0x11d20d0c6890342 0xbf42b9438d89e2) (w 0xd2c50086829457 0x68434684d50d16 0x234a0d0c685041e 0x86a107c3fd0e22)) (q (w 0x45c0a74a018472 0x28be0438394945b 0x28ce22585050a5d 0x74440ac815145d) (w 0x257e186895e946b 0x940138a350439 0x257c08f80a90c8e 0xc3431587230e7a))))) (q (q (q (q (w 0x257e476840a8e7b 0x18ac18587750e79 0x21c0a8473d861a 0x47c08e86468eeb) (w 0xc343ba862a946b 0x284239ec7230e7a 0xe9c21d4a118d12 0x28e613082da946f)) (q (w 0xe4c1ca837511a9 0x2540d9801c91ab 0x1e410d4a3b8126 0xf7428f8490947b) (w 0x69251fc46d06b2 0x29409c447788ee 0xd9c01a4137826e 0x69201ac0990376))) (q (q (w 0x65c10a4099835e 0xb7405782d89483 0x29160f484ea9487 0x291e08484310285) (w 0xe52449c1bf1125 0x81a524c34d00e6 0xe841c74a4b831a 0x293e13c8264949b)) (q (w 0x5ca528c1bf0935 0xc8a529c0ab003e 0x9d41824a55854e 0x5ca52cc1e914af) (w 0x77c4184a5b8156 0x20c60e7899a83bf 0x87252ec18d0525 0x1e6a52fc17102de)))) (q (q (q (w 0x2152530c58b0afa 0x1f44f048558b16 0x3ac073865293c3 0x1b541d485dc94c7) (w 0x542532c227044a 0x5944804a6781d6 0x29ae0b388be94d3 0x29b62fc80e70be1)) (q (w 0x1b5a537c7a7064d 0x89c3cd4a719026 0x116427386e494e7 0x87c4934a7588ae) (w 0x29e60e282c894ef 0x81253dc1ef0999 0x3943b74a7d844e 0x240774a7f81d2))) (q (q (w 0x240430a40ef8006 0x2a062be87789203 0xe52455c3471155 0xe844a98a8386b2) (w 0x29860b38a60950b 0x10f4543c4210f3d 0x35406d86529513 0x2f43cf843c9517)) (q (w 0x10ea546ca8b01fa 0xffc48a879f084a 0x2112546ca8d151f 0x1b6c546861702ca) (w 0x15f453085fb0f1a 0x10bc3d1877d0b16 0x29865458150908b 0x33442a4a9180ee)))))) (q (q (q (q (q (w 0x21142ee8a9111f2 0x72422c42f0efa 0x13b404b83950376 0x177447f80771522) (w 0x87c112822714ca 0x76217877d108a 0x2032422c0cd10a5 0x89419248538106)) (q (w 0x1316262857490ab 0x10f4532c64311a9 0x1dc1d38a371523 0x2a4c38b85dc9527) (w 0xaa42be877d0f46 0x64447a851d0db2 0x762c5842f003a 0x59c30b8a8d0bf5))) (q (q (w 0x2a4c2ee801d02ca 0x76217877d0f46 0x194c0918083029d 0x24c649885b6951b) (w 0x23d4291880b0dad 0x1e8254bc82b152b 0x292c14f401d803a 0x1e644fc80e5015e)) (q (w 0x161c2c5805d0106 0x3944704a4b8efa 0x292a54cc77d01d2 0x7454c8151044a) (w 0x1e8c3be8a930bba 0x594441401d885e 0x1dc2ee801d0542 0x44c30b87bf11e2)))) (q (q (q (w 0x5340a880830f32 0x1e66217877d1532 0x1e3a441c3450f1d 0x23ba525c4090cc2) (w 0x10ec1d2879f0992 0x24c447382bb1496 0xaee3d1878d0b6e 0xe9436c8a9711fd)) (q (w 0x10e421d83ef0a86 0x1b5a525c2a10afa 0x20ac47a85231042 0x28fa54dc5830afa) (w 0x6e419f87db06ea 0x2a6c47f891706c6 0x150c20483cd0db2 0x105c3d182a107de))) (q (q (w 0x2a6e36986db1496 0x12c430b82f10acd 0xe943cf88ff0842 0x292c20b8a9b087a) (w 0x15f436982bb0db6 0x20aa15dc7a30b06 0x64423e846307b6 0x14dc23f856087b7)) (q (w 0x1b5c1ef8509049a 0x15f41ed88f50a46 0x1ab432886cd0b06 0x227c0a8424d885e) (w 0x25dc47a83890322 0x93436c888d0a3a 0xe943cf88ff078e 0x1b6c3be87a30b16))))) (q (q (q (q (w 0x2a5a126c417085e 0x202a1e3c42f0afa 0x21ec47a43df8afa 0x162c1ef86d70a46) (w 0xf7e1f7842f0b0e 0x118e2758805138d 0xf1c47f83df043e 0x150c46a86d900ba)) (q (w 0x93421e864307de 0x10bc36d87a30542 0x23fc1ed8a94849b 0xfbc2a183a50db2) (w 0x1b6c12684390876 0x10bc3d082a10afa 0x1e3449882b8849b 0x1e8c3cc82bb049a))) (q (q (w 0x10ea00ec01d085e 0x1672126c4390ba6 0xd4215cc00306de 0x14ac2ce42bb86b2) (w 0x5440a780ef009a 0x7403e80f10006 0xd5c1a843c78efa 0xae42918a7087b7)) (q (w 0x23c417583110da6 0x37408287bf0f42 0x160c2c58151029e 0x1f43c686db0006) (w 0xf1c2fd87a30efa 0x53a188c01d085e 0xc4430b83c7822a 0x10bc3be801d00fa)))) (q (q (q (w 0x12c5148350803b 0x54454580db13c2 0x7447b8793029e 0xc461cf842f0efa) (w 0x12c07787e306a1 0x53c0a8800313c2 0xf44512813887bf 0x2a3402c84210872)) (q (w 0x6fc0e881cb11e2 0x94013821d102a 0x162c18883df0ca6 0x53c05481050b06) (w 0x743c988f702a2 0x1e7c1cc83a70efa 0xc461cf87a3085e 0xe5448e80270ca5))) (q (q (w 0x5440a780a90622 0x743be842f0f26 0xc4622184fa803b 0x12b21efc48909cd) (w 0x24ba23fc4a706ee 0x89c3af45438b22 0x1e4e06983e28acf 0x129a3ccc1170299)) (q (w 0x1664381489f8976 0x129c53d82dc91ab 0x154443448f188fe 0x23d6293867890d3) (w 0x1b9c00580070b81 0x1c0b88214925f 0x2c003816f0016 0x2c0038648938f))))))))) (q (q (q (q (q (q (q (q (w 0x1c3294a258d3a 0x2040a84a4b8016 0x1dfc3154a7181b6 0x11452185bc8eff) (w 0xb7410c82150042 0x1144bd4a7b8392 0x28924bdc219042a 0x47c16e4a25801a)) (q (w 0x2a56521897a951b 0xb724e3c00d138d 0x2a5e0e48a95952a 0x13f254dc30d0f6d) (w 0x2c2de44fd8776 0x18d40068635000e 0xbc420e884e953b 0x15c41e98518909f))) (q (q (w 0xa5416c4a9f8aea 0x18b40f181e91543 0xa5c10a4aa3953a 0x18b454e81c91546) (w 0xac415787f3060e 0x2092551c30d1536 0x2a9627484ed06fa 0x2a9e06a811d02a5)) (q (w 0xb62554c14d1545 0x6ac10a4aab84f6 0xbe44dc41ab8362 0xf0e1e583c2955b) (w 0x216245cc8b90a31 0x129a557c21d0396 0x2ace0e58ab1897e 0xb7255ac08102a5)))) (q (q (q (w 0x53a55bc1c91146 0x37406d80d50eee 0xc241858aa31552 0x2aae1398aaa9553) (w 0x1c8c33f8a711469 0x2aa418483071546 0x145e45c85169573 0x2ae245cc19b0439)) (q (w 0x21c4a4caa31292 0x20c3fb4ab99546 0x2a8c3a2811d023e 0x252455c830b1552) (w 0x1fde43784ec8e8b 0x22da4a4c4b709d1 0xdfc09c4aa38226 0x22da554c4250876))) (q (q (w 0xc243bb48b7823a 0x179a3bbc1f30102 0xb7255cc5eb0a12 0x2aee08f814f008e) (w 0x2af634183150cd9 0x294e0a78a5305b5 0x294a55fc50b0ae1 0x20f407c4a539576)) (q (w 0xb606d802d0202 0xb6241ec3810991 0x296c0a64abb85ea 0x2b0e08e814e9583) (w 0x2b163918777029d 0xe8c013811f1029 0x1c8c51a8151004a 0x2b260128150958f))))) (q (q (q (q (w 0xc245634acb8746 0x1dde56287230eee 0x28ca562c1d10959 0x2b0c3bb4a338a46) (w 0xcd421647778f8e 0x2b0e47687c78666 0x112a4a1c4b11285 0x290c28281d10a46)) (q (w 0x18e2563ca390162 0x20f42b94acd8962 0x2b3e13f883d8ae2 0x2b4610a81d11549) (w 0x2b4e28285250785 0x2a6a56ac19f0435 0x101c21c47778eee 0x7c012821a95af))) (q (q (w 0x8dc1198a9c95b3 0x7bc0f68a7a95b7 0x2b7631a888e94f7 0x18ca56fc1cb113d) (w 0x1e3c570c6410a9e 0x15543194ae38c6a 0x21bc4d44ae58c7a 0x263444449a9866a)) (q (w 0x1e3c2ba498d896e 0x144c17a857095cf 0x1e3c201877a95d3 0x2bb631a89b715d7) (w 0x13b42b481b10a91 0x1f3c201848b09ce 0x136c2af86350f1e 0x2bc6437843695df)))) (q (q (q (w 0x234a579caef0871 0x2bde2b78af58982 0x2bbc31a8af30a7e 0x2bee3fc84fa95f3) (w 0x2bb65768af91539 0x18f42f780cd1139 0xacc315877f0c62 0x148428f851b0542)) (q (w 0x1dfe289862d0a92 0x10da57cc4b70ae1 0x1dfc244878f09be 0x18d45798a9d0a26) (w 0x1e3c4d844df95da 0x12242a2863511a6 0x15b4273454589be 0x144c57a85708eff))) (q (q (w 0x1dfe31a84090efe 0x137c3bf8aef1539 0x18d457b45458a8a 0x137e2a284df0a7e) (w 0x18f429389250c55 0x18cc4a783411392 0x136c3e784230eb2 0x18fc31883f10abe)) (q (w 0x182c3e889448a8b 0x15cc17082fd060e 0x17bc31f862d0a8a 0x1dfe2ac86328a8b) (w 0x12c0908ac703b1 0x1f4612d82d905b6 0x18f44e48341129d 0x1f3c21386330fa2)))))) (q (q (q (q (q (w 0x15cc2b884b70982 0x18c41f8854505ea 0x137c31f84db0abe 0x1f3c21e45458bde) (w 0x136c2af8635119e 0x1f3e2b884c10ae6 0x15123e8c3b5067d 0x15d22a2c2f50f9e)) (q (w 0x1e41c947cf882e 0xfc42fb4925874e 0xfc433649458d4e 0x17cc290852d0cf6) (w 0x14b42fc49b18cce 0xfc42fa4aed8bea 0xd7c2494aef8d26 0x1ec620b87b095e7))) (q (q (w 0x2a7257ac0470429 0x16243954af78326 0x2bf61b080328e57 0x1dea57acaf50435) (w 0x18f257fc333122a 0x6bc10d4b018a46 0xccc5424b03836a 0xccc1b88712950b)) (q (w 0x2c162458aa48e27 0x9740a9821105bd 0xc243414b0781ca 0x16b62d685b89613) (w 0x1e7a2dcc4bd0ae9 0xcfa585c43b07e6 0x36c3234b0d8a2a 0x11544464b0f81aa)))) (q (q (q (w 0x223e22a888e911b 0x72226c4550899 0x7b4222401d87b2 0x10e0218378888b) (w 0x29fa1bcc4590995 0xa423b44cb81da 0x29fe06e8b0e88ef 0x1f72493c593124d)) (q (w 0xe841ef47dd801a 0x275e2c789d687bf 0x27ca3c9c4330f25 0x36c4c049f3885e) (w 0x285e0e58a169303 0x24e24c5c4311315 0x10c43a049398a9e 0x1fc61ae87f08e83))) (q (q (w 0x25aa4b2c43312c9 0x163c405496b885e 0xcc619683309017 0x208247dc55111f5) (w 0xc2453948218aa6 0x2c3e1858a7c94e7 0x2c12016c1810059 0x163c2c64b0582fe)) (q (w 0x15862c885609623 0x25ba4b8c58f12e1 0x164c2b244338866 0x25be21784148acb) (w 0x8124fac43113e9 0xc243cd4b138616 0x21a618388688f37 0x1cc2427c599109d))))) (q (q (q (q (w 0x165c4ae4b158616 0x262e2a7898a962f 0x2722189c3130e81 0xc5c4b24741885e) (w 0x9861308ac692cb 0x288a410c5951041 0x102453249c98b26 0x20c600488309447)) (q (w 0x2c3a539c59914e5 0x140164ac789a6 0x20560438814805b 0x274a587c5991629) (w 0x140c439442f885e 0x1a7451249d388e6 0x2c561788564944b 0x48a499c4d11265))) (q (q (w 0xc40d4b1981de 0xa423880989037 0x2c760f381da9637 0x2c7258fc4a1009e) (w 0x209257ac21515ea 0x14842484b1d8666 0x115c22c84e89643 0x60429581a29647)) (q (w 0x6740c987fe8347 0x2c7658e8490964b 0xd42593c11313f1 0x2ca640a83518e26) (w 0x25ba595c04f0b39 0x25ea596c39306d2 0x230421d4b2f8096 0xf1e03d83c69663)))) (q (q (q (w 0x22aa599c0dd0299 0x1d40a84b358106 0x3940748a5e966f 0x13c3da87cc9673) (w 0x1ed64628087123a 0x25ba59dcb3902a1 0x1fc2de496f8776 0x27cc3194b3d810a)) (q (w 0x2d062958636967f 0x2cee10681d31675 0x1336253847f0999 0x18325a1c00d14bd) (w 0x1ba4003800b001a 0x2d1e0728152968b 0x2d2636385090d95 0x4825a5c3e9071d))) (q (q (w 0x72c10a4b4d8152 0x86c22783948397 0x2d4605482da969f 0x15d25a9c41d13ad) (w 0x145c4e14b558986 0x10944674b578986 0x42420e896a96b3 0x1b9c28486ea92d7)) (q (w 0x14244974b5b8dd2 0x2c006860d0f0e 0x4823c3cb5b000e 0x340ba4b5d800a) (w 0x2d7e22a80070016 0x5ba5b0c2570fb9 0x110c27f4b63801a 0x1c0c28486fe89ff))))))) (q (q (q (q (q (q (w 0x188c20e86d896cb 0x188420e86d696cf 0x73c052812096d3 0xa1e16c82db050e) (w 0x290c16e804d0241 0x2bbe577868296d7 0x2a52424c0cb1091 0xdbc2564b6d83a2)) (q (w 0x250e4a1863896df 0x2d825b8c0710439 0x1c414f821b046a 0xb625b9c0e10336) (w 0x66c2de4b7584be 0x29ec56e84a696ef 0x29ee183862d03a2 0x16f256ecadb0fe5))) (q (q (w 0x7c0548b79808a 0x2df6290851896f7 0x132419c83810ae6 0x2dfe293817f0302) (w 0x7441d18a431679 0x64c5bf83070c5a 0x2dfe3f982371536 0x131c0e8888f0999)) (q (w 0x5fc183862d16fe 0x131e3f982371536 0x16242c287f9092d 0x2dfe32086390962) (w 0x18ea59fc3f1167d 0x14ec41c847d0a8a 0x18b42c5857f0a72 0x18fc3a282a1060e)))) (q (q (q (w 0x14ac31b863d04fe 0x148431f83f10a4e 0x14b431887450bde 0xfc4150857f117a) (w 0x1d142f785210c7e 0x72454e852d0c62 0x2a6c3f983070c5a 0x13a43a9863a8a77)) (q (w 0x16142bf8497095e 0x1f043fc86390b12 0x1fcc31b83070c5a 0xa5c15081b90362) (w 0x18c41f885270a56 0x18fc3a285ef0a5a 0x2b3a14bc1bf0a76 0x6ac3f9453b830a))) (q (q (w 0x148414b8aab057e 0x1d14183862d0f6e 0xafe1f889f2852f 0x14622a2c2f91539) (w 0x1d4e41e8a9f13de 0x1eda45ecadb0429 0xbd42a249ef8a42 0x64c31e8b530c82)) (q (w 0xa7c30586330a4e 0xb7c17080a90232 0x27bc31f82971486 0xc1c31687b704ba) (w 0x2b3e12e82d88a8b 0x1fca2a2c5450fe5 0xc1c316811b16ee 0x2d4c3194b778f6e))))) (q (q (q (q (w 0xb844f7863f0c82 0x182c3db85270c7a 0xc1c31682df16ee 0xbe457b4b778a8a) (w 0x18b45bb87f305ea 0x2de257bc7b7060e 0x8743f94b77803e 0xa5c57b829f16ee)) (q (w 0x18b416f85450f6e 0x21e41d14af7860e 0x64c59e821c90f3 0x151431a82f916c2) (w 0xc1c3168af70f6e 0x223c478894296ef 0x20e432082d105c2 0x27bc12f863d16ee))) (q (q (w 0x2bdc12b88bd0c76 0x22f6183862d0f6e 0x2d8431b8a7b15f5 0x20e445e8193033a) (w 0x27bc2c2863516ee 0x2bdc12f863d0492 0x1fcc183862d0f6e 0xc1c31682d904bf)) (q (w 0x1d4c0f68a9e917b 0x13340f684a691e3 0x129c263897a9287 0x1edc31a8a7b16c2) (w 0xc1c31682dd0a8a 0x2bec263c7f304be 0x117443988bd0492 0x97c5ba863d0b0a)))) (q (q (q (w 0x22f6183862d0f6e 0x2d0253dc52b0f6d 0x25ea45ec7b7117a 0x29ec43984c711e2) (w 0xb742a284db0fe6 0x22f441c82d904ae 0x97c4f78b750c7a 0x131e183862d0f6e)) (q (w 0x18ec56e897b0fe5 0xb6416e8257098e 0xc1c316854504be 0x1d4c5bf425f8f6e) (w 0x7440e481bf0c76 0x148412f83070c5a 0x131e3db852b0c6e 0x2b7410d80190379))) (q (q (w 0x2d8414d85bd098e 0xa5c31a825704ba 0x97c0e781c90f6e 0xa7a0dec3070c5a) (w 0x64c10d854596f6 0x1edc14b8a9d15ba 0xc1c316825f0392 0xa5c1088544917b)) (q (w 0xe5a2a2c25f0f6e 0x16242c2849b06d2 0x9c24dc25f037e 0x1edc14b819b053e) (w 0x18b43f981d10c72 0x21ba4f7c25f060e 0x82c55284ed0a2a 0x2a408c829f050e)))))) (q (q (q (q (q (w 0x18d445e89ef0b7a 0x73c0e487b7052e 0xb6c2a2825f03a2 0xa1e3f983070c5a) (w 0x2dcc2f782ad0579 0x86c05482470b7a 0x20f4283872b053e 0x131c5bf847d0302)) (q (w 0xb6c2a282870c76 0xa5c2bf8635037a 0x18fc0e781c9037e 0x1fe429686310a42) (w 0x7443db852b0c6e 0x97c183862d0fe6 0x2a4395829e837b 0xb6c2a289ef0b7a))) (q (q (w 0x1fcc0e787b7052e 0x18dc183862d04be 0x214581428788f6 0xa1c12e8b610b7a) (w 0x14ac31b87f9037a 0x73c0e487b70c6a 0xc1c31687f303a2 0x1fe424d41bd84be)) (q (w 0x14ac00f80270c6e 0x1edc14b819b053e 0xb3c3f981d10c72 0xc1c316825f037a) (w 0xaf658e8aa4850f 0xbd45bf863b164a 0x18d40c9820b153a 0x18b40e881c9037e)))) (q (q (q (w 0x148422e825f060e 0x2cfc2f7449b8f6e 0x126c14f80c701ae 0x1edc14b85210c7e) (w 0x16f40de82cf0c7a 0x18b43f981cf050e 0x202a0dec25f060e 0x6f45a0425f87e2)) (q (w 0x149c3db852d0c62 0x14d431d41bd8f6e 0xa5e4eb863e850f 0x2c0224dc4d10c6d) (w 0x14242b144c78a96 0xb6a2a2c4b10b22 0x27fc255472b85ea 0x8a42fb87430c02))) (q (q (w 0x180c2f885c9116e 0x232402e807d00ee 0x162c2fe80230726 0x23142f987890b0e) (w 0x23041c084310bde 0x17ec47c83f5119e 0x1d0e29884350bfa 0x23e23dbc2f10965)) (q (w 0x1d0c21e47f38a3e 0x1eda3a1c7f30c0e 0x17b42c5857d02ca 0x180c21085c90c12) (w 0xe943cf83a70f1e 0x1d0e2fe8743073e 0x29b23dbc5091629 0x2d3a3f9c3d901d6))))) (q (q (q (q (w 0x342f848bd810e 0x17f400385fd0016 0x2c003862693df 0x290a536c6e1001a) (w 0x1c0b84a7b8392 0xc1c1664add801a 0x136426b86ec95ef 0x2c76083861695f7)) (q (w 0xb3253cc30714f1 0x155c4094b258ab6 0x2c760888b1c9027 0x2cfe2ab85530d41) (w 0x2d0606980c90bf1 0x4e409a804100b1 0x221e183888680b3 0xc01081db0431))) (q (q (w 0x42c088860a969f 0x17d4065868296e7 0x2c0074b779682 0x3400385be96f3) (w 0x24ba5bdc6df0016 0xea4276492f801a 0x150e183854296ff 0xb2a5c0c0d30521)) (q (w 0x5941914b83860e 0x2e1e1138320970b 0x2ac25c4c2490e51 0x6444224ab1839a) (w 0xa9c0ae83229717 0x2741278292971b 0x38c0b84b8f860e 0x18c39240d981b2)))) (q (q (q (w 0x9161dd82449723 0x16325c9c30d0379 0x2340194b95860e 0x6c4120408d86c2) (w 0x16642cb8700972f 0x17fc0ae86369733 0x2e761e7840a9737 0x27c25cfc3570879)) (q (w 0x86a5d0c79f0106 0x2e7c19f4ba3832a 0x2e7e35f886f11be 0x14da5d2c05d0625) (w 0x3743ba4ba79692 0x2eae08a876e9753 0x2eac0a74bad94e2 0x45c529814c9757))) (q (q (w 0x2ebe0f78a9494a7 0x28b25d8ca530c61 0x96416d4bb380ea 0x2ede08b89c4976b) (w 0x1eea5dcc1190edd 0x1d40a74bbb8226 0x2efe2678542977b 0x8623fec06b0ff9)) (q (w 0x4544724bc180fe 0x2f16040876e9787 0xba42a883071255 0x249a495c1bf0d76) (w 0xc1c1914bc7843e 0x2f2e17485931793 0x24ae34c892b0c61 0x2f3611b82330b4d)))))))) (q (q (q (q (q (q (q (w 0x1df42c985511729 0x23241aa8394979f 0xf7419a8b9e97a3 0xdb42554b9f874a) (w 0x23225eac4b917a7 0xcc42828353093a 0x93c20d84190772 0xc1c165835b082a)) (q (w 0x146c29184f10aa2 0x232a24ec11106d2 0x106419885bb06a6 0x105412784170836) (w 0x44424e82cb06b6 0xe945cf83690d76 0x161c26886c517aa 0x154418386bf0d7a))) (q (q (w 0x13c4413852305d2 0x1b0c3188683179e 0xc1c49486ba8663 0x94417483538aa2) (w 0x10f21adc6830d8e 0xd6c3184419874e 0x2cc449243318662 0x176c4d483a50832)) (q (w 0x1b045e586bf02be 0x125426786c509aa 0x14743d3435b8abe 0xd6e26a86c106b6) (w 0x106e21c84210739 0xeb448a849d887a 0x18c41ad8bce9197 0x176c465861486b7)))) (q (q (q (w 0x24ac1ad83309253 0x56449443318d32 0x5742fc86bf02be 0x24a628d87a686b7) (w 0x215a495c1050f99 0x5440a78863020a 0x2f2c34c4857860e 0x17e45dd8614973f)) (q (w 0x176c3b7816702ca 0x2eee03a808100f6 0xba42a88b9f10ae 0x1dba42bc3310d32) (w 0x24a442b4b9f8096 0x52e06a814a90af 0x86242bc52310ad 0x21a449381bf043e))) (q (q (w 0x1b1c1288699010e 0x2e0a5e7c6830d32 0x2eec0a78bd7820a 0x154434c868304a2) (w 0x1b1c5e7869905d2 0x2f661548bca979f 0xcc61988857179d 0x2a410c8ad9173d)) (q (w 0x17e45d6861490af 0x53c054816702ca 0x53a5cfcbbb02a2 0x86a4d7cbbb135e) (w 0x6fc57b4bad80ba 0x2f3e29186c09777 0x114e0c680c708a5 0x1aea479c8f31705))))) (q (q (q (q (w 0x9241a94bdb883a 0x18c434c82e90662 0x346068859a86a7 0x17e22cdc3991229) (w 0x1ec52d4bdd94aa 0x414538814d029e 0xcc412485511706 0x2f741a9869905d2)) (q (w 0xba42c98683060e 0x154418389af0d32 0x1a6417483310492 0x111c35d433186a6) (w 0x2ac057814c86a7 0xbf417f85a6935f 0x2f86494832297bf 0x121c4a44be3860e))) (q (q (w 0x2f9e48a843897cb 0x21f25f4c55d0d75 0x8404c4beb8b2e 0x18541738be297db) (w 0xcc43ca86ca97df 0x2ddc1a986988f2b 0x1b0a1a9c7950c62 0x1344362894909aa)) (q (w 0x1e560cb81af0d82 0x19d65ef86750b4d 0x1b225f8c79f086d 0x2e5256bc59715ae) (w 0x13543604bf38aae 0x2fde3d3883297eb 0x19d2244c4890fed 0x10fa33ac231046a)))) (q (q (q (w 0xd6c1a94bf9873a 0x2f8c36343538c62 0x2f8e34c868304a2 0x1dbc5ef80b70269) (w 0x854040807b0f2a 0xb2408281bf0432 0x1aec2ae83070596 0xd4c5f189930d96)) (q (w 0x1dc2165c6990662 0x1dc60a6814f01aa 0x15743cb82cb0b19 0x1b2c34c83070d76) (w 0x1a641838bdd0662 0xff421c42cb8d06 0x1b2436287959346 0x264e35f85970b32))) (q (q (w 0x2ee05d8bd70269 0x2ec2fc82a70641 0x2f7c2d3855704a2 0x19d411882350d8e) (w 0x176c4c98307043e 0x29c45d540bb973e 0x215c0a7414b8296 0x176c03a8b370ceb)) (q (w 0x264c16580bb173e 0x1a0c19886cb06a6 0x44c3b740bb8d32 0x29c40a5877100f6) (w 0xc1c430414b86a6 0xb2e2fc82a71326 0x5423b8c95f0871 0x44c5e246758cea)))))) (q (q (q (q (q (w 0x4d242bc14d02a2 0x1dbc42b81130146 0xb2c33a808100f6 0xb841a986830296) (w 0x4e2051c6990176 0x10ec1ce809107a2 0x176c35f81358872 0x176c03a8675173e)) (q (w 0x2ec17080a3173e 0x29a42ed40a386a6 0x52e18388128177 0x87c34c80a31201) (w 0xffc1ce42cb95ae 0x176c33ac4390876 0xd4c35f82cb173e 0xa9c0b1831e8597))) (q (q (w 0xc1c10f82cb0bf2 0x28c30a82e70d06 0x8bc3bc42cb8d32 0xc040c081a49027) (w 0xc060f78af5169e 0x215e34c80a317dd 0x1b1c2ab825111e5 0x1854173868310ae)) (q (w 0x13a242bc6990146 0xc0229ec56b0a7a 0x147429e856f1112 0x144429f8af08603) (w 0x1b2436283010ae6 0x1b2c35f85970b32 0xb2e16580a30662 0x58c2ed86750bf1)))) (q (q (q (w 0x1afc1658857173e 0x28e051861506a6 0x2c62165c2511705 0xecc0a780a90ec2) (w 0x1b2c35f878f166e 0xd4c03a80a30662 0xcc421386ca8603 0xc0405d43538146)) (q (w 0x1a641a98615043e 0xc045c285da8177 0x185417383070f4e 0x1b1229ec69906a6) (w 0xb9c35f84891026 0xc042ed861502ca 0x2ec29e878f083e 0x1b2c34c86bf06a6))) (q (q (w 0x1b1205dc0a30662 0x165c2cc86c915d6 0xcc436586bf0176 0x13642c640a38146) (w 0x93c5c78b828177 0x11441458202849f 0x10ea145c869060e 0x164c3648b490f62)) (q (w 0x147436383a50d96 0x136436286c10a46 0x10f2180c66d09a6 0x176c1db864308c6) (w 0x87c11382250d8a 0x19b422883318d7e 0x1e9c34c80a30d96 0x118e1c0833e86a7))))) (q (q (q (q (w 0x10f4244c4eb100a 0x176c1db86431346 0x114410f82250a7b 0x1afc0c8864b0d8a) (w 0x14fe36181c50d96 0x13ac32184631345 0x1b142ed89a9076e 0x114410f8227044a)) (q (w 0x1e9c1a9853f0d82 0x1b2c33686830d7e 0x176a1a9c6990146 0x5dc20c800100c2) (w 0xa2c0e181c1040e 0x193435e86ab049e 0x6441748551060e 0x706183820280c3))) (q (q (w 0xa9c2fc840700c1 0x1b2c22882a50546 0x14c434188410662 0xe0c01a84ee80c3) (w 0x10ec46984070702 0x1b142ed83b7087a 0x1afc10f8227044a 0x7040c88840806b)) (q (w 0x18436181c5006a 0xba418083530a62 0x1b2c051866d0d06 0x13645e740618d32) (w 0x70e0fd88868383 0x3420fdc3070591 0x234c21e40cf819e 0x1084212879f01a3)))) (q (q (q (w 0x234a126c24d049f 0xa2e21d843d084a 0x1ca2164c51110dd 0x4c12543018322) (w 0x19c03280008027 0x19628685728003 0x4a125c4b709d5 0x71459282090076)) (q (w 0x176c1db824b0d86 0x89411182210d8a 0x1ca4148821f044e 0x193435e86ab0642) (w 0x64426c8597060e 0x8861db824a838b 0x89c11286c50bb6 0x1b0c1908353843e))) (q (q (w 0x80a1c1c597060e 0x4a29fc4d906a6 0x824148803d0446 0x1b0c18384990406) (w 0xb0c2ba84af0a7e 0xc1c32686bd0d56 0xb94170819109b2 0x7141738615084e)) (q (w 0xf61db843a8027 0x4e0c880130e51 0x4c36082511051 0x19b403086c90f4e) (w 0x71634c86830146 0xe0a101c3070641 0x1b243d381c514f2 0x1a64051866d00c2))))))) (q (q (q (q (q (q (w 0x148c27d86c68413 0x63c2d085a50316 0x1b0432686bd0e52 0x109c00985730a0e) (w 0x109c4b486c48027 0x63e21385748317 0x1322111cb770c61 0x245420583d103e2)) (q (w 0x10ec476843906fa 0x1afc0c584db031e 0x7140098427092a 0xb9417382e30c2a) (w 0x1a643d3820905c2 0x184051866d0d06 0xf3424440138d92 0x63e1f784368317))) (q (q (w 0x71628280b115a5 0x176a0f8c3a509d9 0x1afc0b3865b076e 0x146c0094209863e) (w 0x15dc28980c08587 0x2aa41bf837d026e 0x10e4469840707fa 0xb9c30a84270516)) (q (w 0x252a060c6bf05c2 0x17e209bc40715fe 0x166436281370412 0xd418386bf0406) (w 0x23ca01ac0c10cda 0x17e42038439084e 0x9440608035054e 0x1a0c34c82c30d8e)))) (q (q (q (w 0x2fa400980610146 0xd629380138d32 0x1860f181ed0955 0x169a051c3af0fa1) (w 0x15c2060c23d0476 0x273a09bc27f04f6 0x26445734203860e 0x9fe59d80128413)) (q (w 0x1b12161c6630d85 0xed4458431f8e62 0x12141da84ec86fb 0xebe1be842a8707) (w 0x17e41dac9150ec5 0xe9449d8911055a 0x1a6417483070d7e 0x1c9c362442b8d96))) (q (q (w 0x164c2a883070856 0xb0c36086990d96 0x164c2a883070d82 0x14ac36486990d96) (w 0x2ea43be42c38026 0xc8c15685f90857 0x1a641748593060e 0xb0c36580130d92)) (q (w 0xcc419242c38cda 0x1a6417483070b26 0x14f2198c2c30d96 0x249c4e486c5043e) (w 0xba42a886bf0a8a 0xd436383310d86 0x1a6436586c90586 0xb0e2908012806b))))) (q (q (q (q (w 0x2a0c4644035806a 0x12dc1d28bd08663 0xc4c268805d0d8a 0x1aec18386bf130e) (w 0x1e342fc44858d82 0xc1c35f8327055a 0x12dc46844898b2e 0x126636084d10d8a)) (q (w 0x149c363852b0909 0x1a643648597006a 0x198c36044858026 0x1574264c3070a56) (w 0x121436180130d32 0x121636485970d76 0x1264362827f10fd 0x14ac360888f09a2))) (q (q (w 0x1214318858d0026 0x155c3648597060e 0xd434c85270d8e 0x132434c427f8026) (w 0x1b242cb86c30026 0x9fc34c86c70aae 0x122213fc0130a4e 0x19b4364803506a6)) (q (w 0x2e521a9c69904fe 0x1a6426b855d0b2e 0x1226246833e890b 0x1b241a984850d85) (w 0xb0c35d827f0cda 0x1dc4466857684ff 0xb841738615084e 0x17e415683230587)))) (q (q (q (w 0x15f434c83070856 0xd413f80130d92 0x10ae10f8a8086a7 0x1e5c16183a509d6) (w 0x1a6401a827f0d76 0x1b141138a80890b 0x1aec3cb82c3090a 0x19b413f80350d32)) (q (w 0x1ed41b842c386a6 0x12dc26083a5118a 0x22fc54985da86a7 0x4c35f83530d8a) (w 0x1e5c2fc82ad0586 0xd413f86bb0efa 0x10ac3aa43538d92 0x107c30a835905ce))) (q (q (w 0x253c4b484270f1e 0x1afc25b84c1074a 0xab41a9866d063e 0xc1c35d87970bf2) (w 0x9fc2be80350d32 0x4c29082c30d92 0x9fe4698438806b 0xa2a161c1670bf1)) (q (w 0x24a18fc42110de 0xecc3b040f781ee 0x10ec35f859a86a7 0xe9c2ed442b8872) (w 0x10ec21585f902ce 0x12160b286148857 0x1dc3b785db164e 0x1dac0a88875008a)))))) (q (q (q (q (q (w 0xd6c318828901ba 0x4bc51d872c8933 0x106403b8421138a 0x58c2ed8615074e) (w 0x10ac24c85f902ce 0x4c35f835b0c62 0x14243124035806a 0x2004376442b8c42)) (q (w 0xaa419144998e7e 0x15342a786d28993 0x14fe15486108a7b 0x9522a2c54b0dad) (w 0xbdc508456b8b62 0x89443e45a585e6 0x192e0e7899e8b63 0xc12326c0c713e5))) (q (q (w 0x198e16d82df03ca 0x1af6194832d07cd 0x6340fc821b028d 0x15aa0fcc21f00ba) (w 0x2c4a050c16b0142 0x21456a416b844a 0x18ec291849a8ad7 0x1bb61f787928937)) (q (w 0x1512396c07f1149 0x174434a45458a9e 0x1d560e88b708e7f 0x1dae38385550db5) (w 0x1b523b8c0850439 0xd9c0194793899e 0x15162a2876a86cf 0x13b2086c0670219)))) (q (q (q (w 0x1dae1d4848b047a 0x1ec64328a030be9 0xf645bb80cd0bdd 0x8d40c9821a8f6b) (w 0x20060058adc8fa3 0x212a402c4bd17a5 0x2c0904813837e 0x156437c4829801a)) (q (w 0x2734252484b8aaa 0x218626c887a90af 0x1cc2434c2a90fbd 0x8f412547318552) (w 0x1b9c497487b8752 0x17a415485d4917f 0xc941918225119b 0x2941eb80c291e7))) (q (q (w 0x187c17887029203 0x257e0228120925f 0x261e30f81090da9 0x264e3ee880105bd) (w 0x18fa4cfc54b0d8d 0x13f24e4c62b0992 0x2c0431b44fd8b02 0x280e17f8b54939b)) (q (w 0xc4a51dc5510db5 0xba449382cd03ee 0x1a120fbc55d0222 0x2c4a166c6bb01a6) (w 0x1745234a79837e 0x1b4c2a986d69503 0x46c5dc484b9096 0x2aa60018b5c9507))))) (q (q (q (q (w 0x2b4e003800d16f1 0x28ea56ac0570265 0xfbc4f94a3b8aba 0x1cc62cb873095af) (w 0x7da4bec97d05b5 0xbc07c41f7861a 0xc061808636805f 0x1bda258c4b10ac1)) (q (w 0x1bf256ec7030a9a 0x14f629e86db0ab2 0x1a122cfc59f0ded 0xbcc54e49f793ee) (w 0xbcc2d34af185ee 0x14fe29f862295eb 0x284650882a91689 0x2c003800d0b8d))) (q (q (w 0xbfc17e8a249603 0x2c9618583249633 0x2c003800d0b89 0x2d3e2ae86329677) (w 0x2d5627481ef1549 0x1b0a5aec1e31001 0x1b625b8c6c70aa6 0x1a825bcc6fb0ab2)) (q (w 0x15343544b838aa2 0x1534320455b8ab6 0x28ec3c04b858c72 0x28ee5a7862c8f03) (w 0xb625a7c54f0bb9 0x153c36849ff93fe 0x2d3e5a785ea971f 0x1b3a5cfca470da9)))) (q (q (q (w 0x27a434a4ba98a9e 0x15542ae86a493d3 0x1a6c2ab86d69757 0x15742fb4bab9756) (w 0x15543024bb98bf6 0x157433f4bc58bf6 0x345254bcf8d0a 0x2cee3728b3a9497)) (q (w 0x2b4a525c6cf1495 0x45c16e4ad38bbe 0x2e0e2ad8b8297a3 0x1bf24f6c4b713d9) (w 0x1b6a2adc55b1706 0x12b25c1c6a90222 0x1c5b14bd383aa 0x19dc41e4b638016))) (q (q (w 0x13ce27986a28cef 0x13aa41ec4871549 0xd2e1a58789142a 0x1bfc37b8b650621) (w 0x28562a586648623 0x12b2580c6191601 0x4543d44bd796d6 0x23600c808c8f53)) (q (w 0x2cf2142c2851201 0x37c3f94901810e 0x1ed614487b48fe7 0x24e258cc2fb1631) (w 0xcdc4d44939860e 0x14ee13d853a9353 0x2d42388c33b0e21 0xc245c64b3d8156)))))))))) (q (q (q (q (q (w 0x1c5e185871696a3 0x2d5a3ffcb230ffd 0x4745834b57830a 0x9162aa8244960f) (w 0x21822d8c30b0b61 0x57c5c84861862a 0x1cc618a8730971b 0x14da5c8c30b0641)) (q (w 0xc2443e4bdd8b1e 0x2e8619a8ba090fb 0x127a4e4c1bd1391 0xcdc57f449f8a96) (w 0x2e0618b8b8095ff 0x16c244ec3071139 0x165c43e45b18b2e 0x62e591818a90fb))) (q (q (w 0x5c2188cadd0621 0x1bba56ec0e901ca 0x2002188c7010622 0x15742ee4bdf83ce) (w 0x14ac38a4be38bae 0x10f4321840a97d3 0x2fee074887497df 0x2d4a34cc9450d31)) (q (w 0x42c312494585d6 0x1a6c20e861296a7 0x9d40d1829e97fb 0x9d60ad85ca8347) (w 0x9d248dc91b0bdd 0x268a13ac91b02aa 0x19825ffc43907fe 0x107c3c785b70f3e)))) (q (q (q (w 0x10f43308bee9803 0x1af4355466191ce 0x300e0f784cc8d7b 0x301636183f10c01) (w 0x301e30d810b0da1 0x54a604c1930f81 0x9740b94c0b85aa 0x1be426a86f0981b)) (q (w 0x1bf426a86f4981f 0x2fd65fa86c29823 0x208215ec2bd0ffd 0x1fc15c4821882e) (w 0x10f457e81029827 0x1a8426a869e95fb 0x1b4426a86d2982b 0x306603185e2982f))) (q (q (w 0x306e37f854b0e05 0x1e1c29b847d16f5 0x8341c947879676 0x1b4260fc4ab183b) (w 0x1732610c69f0aba 0x9d448d860b02c2 0x1a8c268869e84eb 0x308e2ab86a29237)) (q (w 0x18ca612c5570d4d 0x2002613cb73163a 0x13443794c298392 0x5c42664c2b8e02) (w 0x30be1568b0e985b 0x17c2618c5c50be2 0x2c1c14f4c33855a 0x2022583c25d01ca))))) (q (q (q (q (w 0x864255839303da 0x20260e9836f00fe 0x30d62e284d10b7d 0x2c1e58387c50b89) (w 0xb7a61bc2fb14a5 0x9740b84a7994f2 0x182a61cc2dd05b6 0x171a61dc11f0236)) (q (w 0x276261ec11d022e 0x2dbc24c4c3f80da 0x149c4b0884a96df 0xb7a4b0c04b009a) (w 0x212a620c1d104ba 0x1ec3a54c438a4e 0x1a9c2ae86d8988b 0x47408f860c988f))) (q (q (w 0x274602789d09893 0xb7a0d1c82d0345 0x310662081d102e6 0x312e2df84d50c4d) (w 0x23223a6c74d067d 0xe3c199833b06ee 0xe6c3a64c4d929e 0x64c10a4c4f8672)) (q (w 0x7944f64c51846e 0x27ec61c4c5390fe 0x9e613c8a2693f7 0x1b2a513c2e715ed) (w 0x135431c499f933e 0x1142ce4c558c6e 0xea461f4c57809a 0x219e1b4886698b3)))) (q (q (w 0x30a262dc2e915ed 0x30a610d821d0362 0xc3be8a9910e9 0x1b4421886369533) (w 0x1b6c218864098bb 0x18d421886ce98bf 0x2a662968a9898c3 0xb7a52fc08714bd)) (q (w 0x10c431d4c63839e 0x10c42f74c658daa 0x1e3c21b4c678bf6 0x18dc143863c98d3) (w 0xa1c21886d6850f 0xa1e6328c5d0a6a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,117660227911766),(14,778327),(17,13960298631),(22,6789163014883785252999),(23,6789163011584847675537),(26,14362820694),(30,16175038609),(33,111611974123661),(36,42041866001037499677377997790921711816),(44,66498447197157976588845200),(48,129206173704365),(50,1139544311153205436),(70,114910240563337),(76,1049465169229701254),(80,282270278373146871828672757766),(81,1085492868750647441),(93,4722915978655341985839),(95,65289853400927223210492040),(96,8892294512816187121750),(103,117570471175457090184601610),(104,136904500183244),(108,968367938397724810),(119,963870386017198219),(123,65591900248762061748813964),(134,1002758937318736161087940681743),(135,125359158263965),(150,121508115734677),(154,8412706192895549612177),(155,139104060121269),(163,95663820357678),(165,517946946456313882),(180,10994736874783114616842),(181,495421800352718862),(182,194621209395299),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,1085489020795486384),(199,14765654105),(208,119309226336310),(209,467997858884264306003884032134),(210,1035927981128999046),(213,101716571013289),(222,10603716638),(224,1094492364644991023),(225,34760712756848120325087279),(226,9003105606939358675099),(227,1486246156249423882),(229,1058442681200779430),(235,837765199746654346),(236,1053937981860438154),(237,1053944578930204810),(239,16616688737389691836617105506075492358),(248,16175136944),(251,4612095878432226017311),(252,423372453121941519),(253,549472143847866410),(257,4722884455657577889851),(260,9335137998564903846064),(263,9187564045425740382425),(272,1139543212647907473),(273,7896026205551489368087),(289,131953275027600),(290,4280162589091381600311),(293,1139543212648169648),(294,16711975069),(295,136904500289693),(298,11289920815357093109778),(303,4612231017210057261081),(304,9003105586046356021395),(305,837769598330101906),(306,1089971177462849682),(307,1089973376486105234),(310,37178785752499914044407826),(314,711654513233231905),(316,139102986346675),(319,136904500281548),(321,76473708765686172980248776),(322,134700644655253),(323,599235523049514842176774463576),(325,136904500183197),(331,74959230550247482564509726),(348,1058472370631721099),(349,1049465171377447046),(350,623996742093032377854448730280),(351,4464630029828476837910),(353,963853888912629777),(356,9335174032310597877969),(357,4501523500931586908186),(358,963870381855465495),(384,69519064343934264601337886),(391,1974485),(392,623996742129952889802278699058),(393,409860003831472142),(396,4058499894839288782862),(399,1121528813669032093),(408,614091105974093065720967069838),(421,8892384612848831692976),(424,70730646913609444308893830),(425,13490135185),(426,132506990485703),(429,117653515804703),(435,1049431081818857606),(437,1139536064882999453),(444,1135037413930541228),(446,1085497268072161425),(449,1085494517279621265),(454,124807925784691),(462,125358554357905),(465,1058448728514674830),(470,13758603409),(471,626470506366937860168507170961),(474,132506453639321),(478,16242262243),(481,121510397894802),(483,96217939026059),(484,119311374639250),(493,1035947225669755014),(494,1035945575999684808),(495,136905372827849),(512,1121521666105114777),(516,125359158403281),(524,1769617),(525,1026939476323311761),(533,9298248970029465772060),(535,7674363499203963584599),(537,544983389170819097),(546,130307833077937),(547,409860003831472150),(548,1094504467595583690),(549,15705358563),(550,1859799),(551,136355079839911),(552,68723436617776),(553,752184154858643506),(559,1121528814205984976),(561,1067478470845169864),(567,8892380109248801398926),(570,133056142303399),(571,109413622153383),(575,129207784546474),(576,1058448728715903115),(578,963856087935885329),(580,8892380107599735521449),(583,1117024664621465768),(584,1117020816129196200),(585,1117024664621220008),(588,131957100691567),(589,1094506661450473502),(590,125358822367377),(591,4612203994514325225534),(600,4612235521361185693788),(601,4722875423716425334801),(602,918844286824349742),(610,1139531665762648237),(611,1040418383730794526),(612,4722911452513444487200),(613,824246153117778006),(614,9298240006267967209642),(623,9335174030106943537182),(633,131953878589552),(638,4280162600086766542898),(639,4501523526773063172146),(651,9150688575525389566132),(652,1117027414004367540),(669,1139542662825058485),(670,16913350779),(671,1116992773615460380),(673,563012083211026491),(674,16913416315),(685,138554170097787),(688,4612235521361185701980),(690,563017031415988284),(691,4722875422616041291807),(693,127005405601927),(717,125358889902233),(718,1035945575596540038),(719,131957099815024),(720,14315123789751604543522),(721,4501528034770401583191),(722,6973711533059362496566),(723,963869287847886934),(724,3285347),(725,139103523545297),(726,2711851),(728,544965794635972625),(729,80273610948675),(730,3468402267055859392541),(731,16980410584),(732,1139539913106628796),(733,16175038680),(734,711649014735487006),(735,1035908187906162790),(736,1089951383434608754),(737,222108463186019),(738,1080944184179867760),(739,702641815480746012),(744,391843406298734618),(745,136904500256977),(760,684627416971264024),(774,1116972981198831736),(787,1053922586415644778),(788,9187537019978477371592),(801,1745104),(803,819735405792378934),(804,837749804301860922),(805,846779546028187787),(806,680106771759169623),(807,16980418748),(809,80273610948698),(810,7822338331537795268742),(812,396364600662482975),(813,139104932888784),(815,8633918500242373894287),(816,1117021364811333784),(817,9298001285247925452954),(818,1135006073687965820),(825,139103523438792),(826,125359090770065),(827,9335151511563211866289),(844,9150548933144977547322),(862,117654052954134),(886,977328953398583327),(901,131953073455153),(902,1035906536960811024),(903,60480119693379),(904,1085496718383546573),(905,128656350494858),(906,131956831797359),(907,576491541783379985),(908,1058442130840871051),(909,6420237140058287759494),(910,129206374768782),(911,4722875423716156899345),(912,4722911482203815600216),(913,12215238719),(914,423355959239426062),(915,4722915984153504366654),(916,66524144877606),(917,1139513522210095258),(918,96218677321867),(919,33249260347934903160397866),(920,544997681010171936),(921,1080949679992578107),(922,10671513742),(923,8670739917045080899614),(924,10671562887),(925,15704998011),(926,12214329398),(927,76169041809058652980764698),(928,517963990832963654),(929,121506236194840),(930,12416393279),(931,1094477525801844870),(932,13288743054),(933,968374535870169230),(934,626472622171585122908642083016),(935,5111781311226121239412233716981960),(936,5111781311226121239412233716990152),(937,626472622208523650349258932396),(938,8670811983992216232071),(939,4722929466911886868512),(940,1139543212648366288),(941,16175169768),(942,1139543212648317130),(943,576493740873744415),(944,13960290457),(945,1974488),(946,1139513522008596634),(947,118208171548814),(948,118208171557017),(949,136905372278929),(950,11745353882),(951,963850593868234838),(952,96218677297287),(953,968361341327933576),(954,11745353878),(955,12550848575),(956,576493741612072992),(957,16175005897),(958,14362591327),(959,86869673861150),(960,16912957563),(961,707150362641645626),(962,138552827412575),(963,343045836833112708385579077856493898244152),(964,127008023118026),(965,1802445),(966,16980410521),(967,139103523545288),(968,16979796058),(969,131948845293658),(970,136905372762332),(971,1139528363737342043),(972,102815008792726),(973,576490992094674969),(974,7895922616162386493526),(975,15302557905),(976,117659958763574),(977,15369683039),(978,16980418780),(979,1117010367546572857),(980,10671595659),(981,12550660235),(982,100065826799670),(983,96768768688287),(984,136351656902713),(985,3357699264821437128733),(986,711652309847171095),(987,4612235524110098858013),(988,96217939001483),(989,87421510426771),(990,102815008759955),(991,842260551895662682),(992,1058448728581857446),(993,788217356300238987),(994,842269348257251467),(995,138553297805468),(996,116560246309013),(997,1062978718233223343),(998,96217939001494),(999,139104060145757),(1000,824254950418817166),(1001,118211460276366),(1002,36876480672772091640733722),(1003,138552491868272),(1004,13758750879),(1005,1026937277233299654),(1006,1026919683100868776),(1007,391843957598208031),(1008,1080992564033478686),(1009,1040432130981970062),(1010,1035891143059628115),(1011,1089997560506671187),(1012,138548934582331),(1013,563013182722654270),(1014,1035930179346415677),(1015,1089973374874959933),(1016,139104395927753),(1017,968361341193633816),(1018,136350046027871),(1019,1085495068847669424),(1020,8929278060856559296542),(1021,87420973473838),(1022,842269899086766219),(1023,9150670557827942449320),(1024,1026919682631098536),(1025,846779546565255338),(1026,139103993176234),(1027,131957100232815),(1028,1135039063264714891),(1029,563016481593032760),(1030,127007552815239),(1031,562984042040131613),(1032,4722861937658837033022),(1033,6309281903255692124174),(1034,1053951176201199754),(1035,128656149168266),(1036,136351858475181),(1037,102265051635847),(1038,833263249520951440),(1039,950326599370039394),(1040,8154023897061215051883),(1041,131949046661206),(1042,1135037413930401964),(1043,7651246166),(1044,68915413320611903885770907),(1045,4464621029226829250616),(1046,102816753819802),(1047,1085489020191482032),(1048,8929066404873044705419),(1049,1049409090042626104),(1050,6899798441129872670736),(1051,1085495067169652879),(1052,9298275992726473170974),(1053,752161617823416390),(1054,76171219020334484220641449),(1055,136354944974934),(1056,8053899350),(1057,16710942806),(1058,4464503913093844484121),(1059,8053997654),(1060,513440046414766103),(1061,16242262139),(1062,806178421851078678),(1063,563012083009675293),(1064,114359343890567),(1065,127007552954503),(1066,4722645739035045396497),(1067,8707921674062834335944),(1068,8633913992245169733770),(1069,614082943732089349876553842720),(1070,797207506949996576),(1071,851250702478409760),(1072,463901001410535438),(1073,8486322025257252348046),(1074,136349642858551),(1075,61357486868970853215559722),(1076,544983387359035423),(1077,3800308533151081553942),(1078,4722911482202137485337),(1079,132506453704913),(1080,33249260347934903093248014),(1081,16242229475),(1082,10671538311),(1083,129207784136843),(1084,8670987630975357599883),(1085,1139543212647850129),(1086,66524144861216),(1087,1139543212648317098),(1088,4722645738485893562397),(1089,1139537714620375239),(1090,1058448728581857422),(1091,517946396499173414),(1092,1139544862318485724),(1093,4501523521823851372599),(1094,2040035),(1095,1859767),(1096,94569476907158),(1097,51685748248116102602825742),(1098,3800457151388492054542),(1099,1117027414004408500),(1100,252231819058208793),(1101,544965794837291033),(1102,517946396499173398),(1103,1085496717980573866),(1104,139104060407989),(1105,103915594293390),(1106,96218677321870),(1107,14497259677),(1108,8633913992245169840270),(1109,132504641192071),(1110,70730646913614396272500936),(1111,7896026202252887867535),(1112,1085497268072218825),(1113,806178421918326822),(1114,851250702478344224),(1115,118210050646163),(1116,824254950485901447),(1117,1053937981860438171),(1118,9150634513634136809631),(1119,1089970077414260850),(1120,1026942225639629000),(1121,131951059410991),(1122,114362766712991),(1123,1080963428250878096),(1124,74962293209726508034818248),(1125,125354862911633),(1126,1116992772810154000),(1127,125358889951436),(1128,16175169712),(1129,136904500256972),(1130,138554572284028),(1131,4612235524110098907218),(1132,125358755676364),(1133,8633918497494601515146),(1134,111063963394207),(1135,16174891206),(1136,963850593868234847),(1137,1103452285570842680),(1138,87421510361227),(1139,136353804820632),(1140,87421577486478),(1141,1094477526070542490),(1142,1802441),(1143,139104060383445),(1144,626472622208523650349258932401),(1145,614073270923579870046956412960),(1146,100616991817774),(1147,117659421892654),(1148,117657945497624),(1149,4722929492202801815581),(1150,4612194984015528943645),(1151,131955757547615),(1152,96217066496030),(1153,67623992098848),(1154,36875705900513246224801823),(1155,109412078436487),(1156,6715263390866586460175),(1157,6715398548333900587023),(1158,3210012709596625584153),(1159,4612235507613666000927),(1160,544969643799281696),(1161,549501284328915006),(1162,125358889861273),(1163,76171219020335037466517712),(1164,134702725243050),(1165,1080990366889271354),(1166,13959913611),(1167,15906570445),(1168,139103993348301),(1169,114362498146449),(1170,13557424273),(1171,68723436552224),(1172,1094492369409720377),(1173,96217938968603),(1174,72846340947973834312122568),(1175,1135039057962598461),(1176,16980582628),(1177,544997684231815238),(1178,1139547611231781084),(1179,87421510402187),(1180,562999985160208413),(1181,1058472370632261837),(1182,4722911475605067718681),(1183,4722929493302515032126),(1184,8671005667916473073864),(1185,9298240006267967250602),(1186,4612231017210325721117),(1187,1053969320827814092),(1188,1139543212648366256),(1189,139103523504328),(1190,4722911482202070376473),(1191,128656820764870),(1192,16174891143),(1193,9298244509318241714380),(1194,139104530301141),(1195,9335151511563212128460),(1196,846779546229530781),(1197,66498742214450520209424524),(1198,72846488431803294082859040),(1199,711654513434574991),(1200,1035928530012168315),(1201,391847254522282009),(1202,391843406298734606),(1203,626470506182420868841535291536),(1204,1974492),(1205,4612203982418153299997),(1206,4722911482203211227161),(1207,4501523517975896342554),(1208,563016481593057309),(1209,6752292044734167334958),(1210,1139544860908806301),(1211,9298240006267967611082),(1212,626472924366164552817562976456),(1213,792729753094414482),(1214,56826413405859704702500895),(1215,132506453639368),(1216,87421443252359),(1217,4722884457307113766974),(1218,4381495706021261461097490666356870),(1219,1080949679992332315),(1220,1085496718383251629),(1221,562999986703556637),(1222,1139543212648267957),(1223,1139540462862213293),(1224,132506990485680),(1225,8412557569709464420506),(1226,7674768884196946591880),(1227,1089975025887764626),(1228,73146911988722182323912850),(1229,8929066404872709161106),(1230,1139543212648243401),(1231,1135040161366630486),(1232,1058449279075721355),(1233,132506453770452),(1234,76171182131347189529133243),(1235,132506453770455),(1236,1135039612953878729),(1237,139104396075209),(1238,9335169527061703000269),(1239,12013789331),(1240,783709904019308590),(1241,132506923581645),(1242,1139539913106481325),(1243,1139547609687875765),(1244,8929070911221921120426),(1245,797232803033186448),(1246,117109666349102),(1247,9335137998015416795348),(1248,1139544862049927341),(1249,1139544862318100653),(1250,10671571089),(1251,8412526042313250930856),(1252,74960116142588953004081182),(1253,1035947225669828810),(1254,86869069840414),(1255,4722884455657577889854),(1256,13960044683),(1257,15235178663),(1258,64383048328715367900954771),(1259,563016481593065532),(1260,129206576070795),(1261,1085495067505434827),(1262,129206576586950),(1263,9335137998015148269772),(1264,13288857739),(1265,1053960524264997065),(1266,9298244509318241714379),(1267,1094477525197996179),(1268,138550679920694),(1269,806211411226935378),(1270,76473450479738993033724076),(1271,810742502202212376),(1272,114362699333767),(1273,517963990832963606),(1274,4243161012903637934105),(1275,128655075270710),(1276,100615985512595),(1277,6936818045462168944774),(1278,72846340857850704406446112),(1279,465521978620906287563681423374),(1280,1085463728604979342),(1281,1139543211641249949),(1282,1058448728716075162),(1283,52896777140706607632973856),(1284,4722875423716425457696),(1285,1026939476256555165),(1286,14905419600110645796898),(1287,102816485294234),(1288,9150404814659709632569),(1289,139104060350652),(1290,9297969755651815989363),(1291,1085496714558021774),(1292,1121528814205870288),(1293,1049465718582927530),(1294,792729752825897095),(1295,1058449279075868826),(1296,8486322025257252274310),(1297,125359158403214),(1298,837768498281513018),(1299,549471592951029786),(1300,1040440927074992270),(1301,1139544860908757149),(1302,102815008792718),(1303,114362498277535),(1304,896312544523829383),(1305,614092012926716688527107997874),(1306,6899902026121131114550),(1307,1802385),(1308,1094478076094660755),(1309,102265185591326),(1310,96768768655505),(1311,1049453075944235176),(1312,1040428282691272873),(1313,103366643761299),(1314,1085497266528559277),(1315,3357586662186302021646),(1316,118211459817607),(1317,98967590600794),(1318,132504708784326),(1319,1103514961828012178),(1320,6309335972843526832202),(1321,103366643671197),(1322,4722645739035582267417),(1323,1135011021960085660),(1324,1135011021960126620),(1325,98416425255046),(1326,752135226322731030),(1327,788217355763269766),(1328,716156462922023002),(1329,968361341193633882),(1330,1026942225639669902),(1331,118208171458695),(1332,576493191117905937),(1333,508958988453486609),(1334,1053941280395296874),(1335,614082943732089349876553744416),(1336,96217938993287),(1337,508936997617008665),(1338,15369633904),(1339,797207511177846816),(1340,56523849801488973494083598),(1341,846779546028318867),(1342,4169459590705384341518),(1343,716156463526002742),(1344,5276178666734030675997),(1345,7896048723000072126550),(1346,1135039612953632910),(1347,125359158337693),(1348,125359158395037),(1349,716156463526002778),(1350,846779545692659851),(1351,125358889476249),(1352,125359158329486),(1353,15302123665),(1354,846779546095444138),(1355,846779546095444141),(1356,12282028127),(1357,12215107647),(1358,810742502202261534),(1359,9335169527061367193780),(1360,846779546699489450),(1361,118208171581587),(1362,9298244509318241452204),(1363,842260551761551502),(1364,86871888846983),(1365,102816753819818),(1366,76473487157030168680571050),(1367,6862977020473640075402),(1368,1139539913509134509),(1369,1139539913509036205),(1370,788217356300238983),(1371,842269349196808334),(1372,9298248963432396005392),(1373,1139513522210095274),(1374,963870387493060671),(1375,1139547611231781052),(1376,806231754809622662),(1377,16913080476),(1378,1058470170803527855),(1379,62125561430030),(1380,91819892392071),(1381,8670811983991746445447),(1382,8633787863964255625246),(1383,846779546565165203),(1384,623994626140594960057253593254),(1385,810742502202146832),(1386,8117490716677812420753),(1387,977344347165614102),(1388,96768768532615),(1389,8892141388779454971934),(1390,824252750724522122),(1391,1085496717980590253),(1392,138549069307934),(1393,995405479415865374),(1394,133051511169054),(1395,1139540463399272636),(1396,1139547610761617589),(1397,1139547611097497821),(1398,83568655515672),(1399,9150548930945954291766),(1400,6973711525362110013470),(1401,1117024664621293736),(1402,64684505060910222651138134),(1403,549472143847800858),(1404,1139544862318485692),(1405,128658296397871),(1406,65288783417697960520188038),(1407,16174882969),(1408,810742502202245148),(1409,128104850071694),(1410,9298280541963685331113),(1411,4868241350068433632791428345151600),(1412,117659958689855),(1413,125359091294423),(1414,9335156008563756302517),(1415,62126165450784),(1416,4612235524109763330110),(1417,495422350444281870),(1418,563017031415988253),(1419,72846488431799445792161824),(1420,1139514620849135674),(1421,128106460790951),(1422,85765866643483),(1423,130305752514731),(1424,1049465170437791912),(1425,16175112368),(1426,576493740873867296),(1427,100615985537171),(1428,579425459516180490733518667910),(1429,8486466138244425801862),(1430,62869382044766838754787354),(1431,792729752087707787),(1432,1026940026012393672),(1433,100615985512601),(1434,132504641331335),(1435,96217938968721),(1436,6752296548333794738314),(1437,1080962878159519856),(1438,103366643605651),(1439,128655343706227),(1440,963853886832238615),(1441,564555066033151200969620537478),(1442,1116991675178483832),(1443,824246153319178382),(1444,9298249001915302977622),(1445,119311441723594),(1446,711654513434615946),(1447,138548129783824),(1448,576493741343498265),(1449,9297861642867312123931),(1450,9298244509318241558704),(1451,9335169527061702738093),(1452,1026942225639727261),(1453,1135043461781430389),(1454,1026919682966642856),(1455,124806650757288),(1456,8412557571359201657000),(1457,1026919682631073959),(1458,9298249016208954138736),(1459,1116978477884440669),(1460,1089956880120168541),(1461,7490224873471770607772),(1462,1058449279075877039),(1463,8855473107551103574127),(1464,1089999767046414422),(1465,711654509138894875),(1466,1094478076094898346),(1467,963870386016215063),(1468,136355146326136),(1469,1035926881885814886),(1470,1103514963841310900),(1471,132506721845393),(1472,391843957598109727),(1473,1135009369000501275),(1474,1135035759562022942),(1475,4722875423716425531439),(1476,98414411309094),(1477,36573806464468972835561497),(1478,423364205576634385),(1479,126452226809958),(1480,576493741410746415),(1481,1294399),(1482,576527829895462971),(1483,1080965627274182828),(1484,16644964481),(1485,1035914785915191329),(1486,9150688561780017922200),(1487,72539681526791032585560078),(1488,125357815750791),(1489,792729753027199111),(1490,644064778452729887),(1491,623994927707701334441653354552),(1492,15368953979),(1493,16241868923),(1494,96768768655375),(1495,8744598960837414461610),(1496,7896053243092507738142),(1497,842269348257308817),(1498,846779546430816403),(1499,102815008792721),(1500,102264782938136),(1501,770182610516664346),(1502,96217939001489),(1503,563012083009699899),(1504,96768768688267),(1505,87421711687819),(1506,133051108515864),(1507,97315168149536),(1508,576493741612138528),(1509,68723436617760),(1510,8892294512816187367510),(1511,102266796204086),(1512,846779545692659869),(1513,1058470170803527819),(1514,132506923409578),(1515,71032730677460326423969948),(1516,563016477834666016),(1517,963839045975851037),(1518,563016481660272696),(1519,1067478468093370536),(1520,601703543339235547127562600480),(1521,102264246067216),(1522,9335137998015349260457),(1523,125359091187865),(1524,131953677680751),(1525,544969643463671840),(1526,1049465169229701263),(1527,1117010369292337304),(1528,125359091286228),(1529,576523981604765755),(1530,1053968771004096598),(1531,614088687310567357556127072342),(1532,1026941675816779921),(1533,12282224775),(1534,837755300987248698),(1535,132506453770393),(1536,1139539363887816908),(1537,76171182140359338062487722),(1538,8634040080387332194393),(1539,1035913683047768091),(1540,8670811988390934077609),(1541,6899888521919587336334),(1542,842273747645841542),(1543,1089999768120082543),(1544,1135035764393869423),(1545,1058472370631991435),(1546,1053968769125048378),(1547,128658296397914),(1548,8633724803119682150415),(1549,1135040163111460976),(1550,936859785047171243),(1551,8707921663066107158703),(1552,126456320450662),(1553,1080966173405634672),(1554,1116994970424639603),(1555,86871888060443),(1556,68915671633582329186009230),(1557,1117024664419237999),(1558,623994324019996159026714984582),(1559,544997680473178137),(1560,594257163425198727807384281120),(1561,5608467799828595679289),(1562,8855473063568490938479),(1563,139100771573917),(1564,6936818045460759527558),(1565,842258351797813276),(1566,6899798441129537486876),(1567,129206576095371),(1568,71031291808897980798419078),(1569,15704973435),(1570,7932924206644854997131),(1571,136351925100664),(1572,9150427321111833264248),(1573,8634112134683976319087),(1574,9150670556728431083718),(1575,76473708761179824573751496),(1576,1085468127255675049),(1577,76473450479738993235148974),(1578,1053968767246000158),(1579,1035945572442398854),(1580,132506922918027),(1581,563017027590373402),(1582,126454441230431),(1583,138549069316191),(1584,15369224287),(1585,842270998598467723),(1586,131951999451231),(1587,86871619919896),(1588,1139536064547520712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d636984310c71 0x31ae36b84310c79 0x1c82636c52d0ef9 0x53a390c57d16b6) (w 0x31b403e8a9918ae 0x53408e803498df 0x742658a990ede 0x2a662968c6d18de)) (q (w 0x31b61f983f50e99 0x1d3e3a7845713c9 0x254e4a984570ea1 0x31b61d283f718d9) (w 0xd0c464838112a5 0x74411f4c6f989a 0x115c22c84e698e3 0x31cc6368c6898e7))) (q (q (w 0x1f44ec4c69874a 0x2a662958a9893b3 0x1c8636f87210dc9 0x2a6431584310d09) (w 0xfe44368c668863 0x1df42be85bb07de 0x31ac3fa85090862 0x14a40c7828690db)) (q (w 0x63e3fa877d10da 0x233a143c36d119d 0xa1c3c488c90972 0x317a436c5bb07ea) (w 0x233c3be418f831e 0x63c1cc843918c2 0x16da0c7c77d0a3e 0x63c633c399119e)))) (q (q (q (w 0x63e21d877d18c2 0x1df2111c7b50445 0xcfa0c7c18f0a4a 0x1ed61fb83f50dd2) (w 0x60c0c387870dd1 0x25b43a147878312 0x12c437040d981b2 0x160c37286eb16b6)) (q (w 0x12c628484b092db 0x31bc3c48375128d 0x1df40c783a50f13 0xd0c3c74b5b98c2) (w 0x63c1d28b5b189a 0x2d6e3be852918c2 0x278a410c821031d 0x208462f878f0846))) (q (q (w 0x14d4630877d031e 0x30042588c5e9043 0x2d6c63288210732 0x63c20b85830a6a) (w 0x12c663587f518c2 0x31844d988cf0ec5 0x10f229ac77d089a 0x63c3c789771182)) (q (w 0x15f429b482198c2 0xfd421e49e388fa 0x14d4226882116b7 0x129a410c77d0962) (w 0xe1c25783ed01b2 0x25dc284856106de 0x1e7c2db83cb18be 0x319423e8821086a))))) (q (q (q (q (w 0x14a462e84b10a6a 0x160c2be8c6b089a 0x31843be818f082e 0x1d0a06cc7f50862) (w 0x63e1f783f9127a 0x147c3be852501b1 0x5942e440d98efa 0x58c0b385ca8863)) (q (w 0x1be442786d68963 0x10ae215850916ca 0xbc449789e30c35 0x10ae2c1842b0aca) (w 0x10f432183e90fb5 0xaac63987868a6b 0x10f421d83f90e86 0xcec3748689128e))) (q (q (w 0x149454c857d0a6a 0x10ea2b0c6730a6b 0x1b9423e843d031e 0x1a244a38c690dbe) (w 0x14d42b0833b0dd2 0x10aa0c7ca990afa 0x187c38186d5083a 0x10c621885ec8857)) (q (w 0x14d62f281670c05 0x2ae42f58b150b95 0x3ac1f645618b06 0x2d2a3bec0d9069a) (w 0x20ac36f4787850e 0x17f459d85290556 0x61c374868918e6 0xfe43c381890306)))) (q (q (q (w 0x63c54c843d07de 0x1fd60bd8c2c831f 0x3641c980230f39 0x2fbc21d87bd1182) (w 0x4c3d1843d01b2 0x63e0c7801d1532 0x6fc0b5482196b6 0x176c0a680ab05be)) (q (w 0x2a4c47b805d023a 0x2764517839511c2 0x10f45d0866106ae 0x161c3b088210026) (w 0x63c19b80d91532 0x15842f4416b803a 0xd261a483ec831f 0x16a2b0c1750fe9))) (q (q (w 0x16e049809703d6 0x3a3fac7b1064d 0xb8452a482182ce 0x6d40f18c709057) (w 0x23de27584a709ce 0x21640ed817f08ed 0x24f628e83dc925f 0x100c1fb87a31182)) (q (w 0x5ae0b5843d0876 0x2322c1c5831629 0x1d9c3b980fd036e 0x5ac21a80d901be) (w 0xe942158700836f 0x1c7c0c7442b82d6 0x15f43d884b10856 0x5ac1d38a990b16)))))) (q (q (q (q (q (w 0x1c843da40f181e2 0xe641f783f3119e 0x63e0b583a50a52 0x23e430a8915114d) (w 0x1aec3d18a6b109e 0x47c2e2471f803a 0x43c21c4721823a 0x5ac1cf8399119e)) (q (w 0x1dcc2db842a8ee7 0x1a3c38082a9119e 0xe941cc8a990dca 0x10ae294852502d6) (w 0xf5407881b70e85 0x105c4b6879f0ee6 0x5ac1d2818f0872 0xc9a078c5290a4a))) (q (q (w 0x2844580822f02ca 0x60c0c385df084e 0x15f42db84390312 0x5ac1d38a990b16) (w 0x10d43d288ce831f 0x3c40b58399031e 0xaa438f40f18856 0x1b241cc8a990f42)) (q (w 0x176c1d288ff0d86 0x743d1879f074e 0x63e078878502d6 0x1e3c4ab83cf0b6d) (w 0x3c43d1879f031e 0x5ac1cf83a50732 0x63e0e78a2081e3 0x1aea0dbc51f01e1)))) (q (q (q (w 0xe9447f86c311fa 0x1e8c126861502d6 0x10ae0db801d01e2 0x10ac365878f12f1) (w 0xe7c07881b70f46 0x5ac00e8399074a 0x6de372833e81e3 0x2392215c0cd1139)) (q (w 0x20c0a9471f823e 0x15823b9c0eb0e87 0xe241b7815101ce 0x1e7c1e589770efa) (w 0xe9407880d90872 0x5ac1cc88cf02d6 0x39c07586548efb 0x1334252889106de))) (q (q (w 0x1df40c3833d08b2 0xe6407880d9089a 0x19560b5839f074a 0x1df654c801d0026) (w 0x12d23d0c7ab01b1 0x17404381bf112a 0x15f439a811d13ce 0x3640b5839f0732)) (q (w 0xe8c0c884b48e6b 0x21d406380250522 0x15f439a88e10106 0x1e841cf83990b16) (w 0x3c44138a990d06 0x5ac00e84f101b2 0x17e434188470556 0x1df454c84f10a4a))))) (q (q (q (q (w 0x250c4424735803a 0x224c25a47a383a2 0x296c02e808705be 0x1dbc08e814d029e) (w 0xe642c3858b0afa 0x23fc3d080d9073e 0xe943be83a70bb6 0x161e00e865502d6)) (q (w 0x28b430a841d0b05 0x1b245a485870106 0x3643c286bb0e6a 0x160e3be801d0caa) (w 0x1e8c25a82290f35 0x269430a838902c2 0x176c2c1888d049a 0x1afc2fc868311fe))) (q (q (w 0x2a642be801d0caa 0x1df41cf83a70732 0x8a6078816b074a 0x4c3de87a10ac1) (w 0x8a454c87390caa 0x5ac1d280f101b2 0xb4c0914229803a 0xdbc448814f01ce)) (q (w 0x15c425284a70712 0x115422d818708b2 0x36421a84270b6e 0x366078822902d6) (w 0x3643d28c6702d5 0x1afc4a540d98452 0x364114816b073e 0xaac53540f1803a)))) (q (q (q (w 0x17e407885d30d92 0x1aec47f85db0f2e 0x7406c86bf0d06 0xe9c1d282291532) (w 0x12c4218401d82d6 0x3c600e858c81b3 0x5ae2ca858f0e05 0x1c02114cb530db5)) (q (w 0x172a218c58f0b22 0x24122bec15f02b2 0xc1c3ab4583803a 0x18cc0ac86168b0f) (w 0x16360ae85ec8b17 0x150a2dac01d0b69 0x1dec0874543803a 0x1a1415485868ba7))) (q (q (w 0x32422345878b26 0x1cd65e384ea8cab 0x8ee11e823b1495 0x232211ec37b105d) (w 0x10f21bdc37b0702 0x745ca47578766 0x1e1611785e08efb 0x1c223cbcacd0c75)) (q (w 0x5642c6416b82d6 0x104600e84108b1b 0x5023d0c21f1645 0x8e41c14141803a) (w 0x1e8e25b89908707 0x160a3dac2e71791 0xfd43c745838aba 0x20be1548b1687eb))))))) (q (q (q (q (q (q (w 0x213e2c985970e11 0x5942f8871f0b91 0x2394258489182c6 0x22442f685c71876) (w 0x58c30548918276 0x1bc06c48938bde 0x22dc44880eb02a2 0x224e2c688929123)) (q (w 0x282244ac1590c49 0x10c40b548a78616 0x10c60bf883c82d7 0x25ea41ec19f1439) (w 0x238608d811902e2 0x103a0a1c01d0285 0xfe421e440f803a 0x23f63d88b9091f3))) (q (q (w 0x5d608d811902e9 0x5c246ac59311a9 0xb8454a48ff839e 0x1f2a482c323043e) (w 0x1a3a4a3c38106ea 0x17324b6c6ef0322 0xc9a4bbc60b02ca 0x744084905920a)) (q (w 0x18042ac85fa9023 0x264625b8ae692f3 0x15f44bb49a58c9e 0x25de21e83b70afb) (w 0xf820a2c01d0289 0x7420943e1803a 0xf9600e83e48827 0xf8a1f3c01d07cd)))) (q (q (q (w 0x7420a43e3803a 0x1c9600e8724882b 0x2c423f5c01d0fd5 0x745f949d9803a) (w 0x51e00e814693c7 0x260a4e7c01d139d 0x7449f4983803a 0x287600e8bbe927f)) (q (w 0x127a101c01d0405 0x740fc449f803a 0x29ae00e8b8c83f3 0x1c9a489c01d1225) (w 0x743ea4727803a 0x2ee00e80ba8fab 0x87200ec01d0d79 0x97414c8173003e))) (q (q (w 0x22e600f88b88d7b 0x3c2549c1050829 0xddc4564a9989aa 0x2ae61d284eb07ba) (w 0xe94469854113b5 0x2ddc111862a93b7 0x1baa566c3e30447 0x3341f246eb8b26)) (q (w 0x2d2e1a083e49623 0x18625d806109d5 0x2d4e10c80210349 0x862107c20f0a91) (w 0x264a5adc21517da 0x25ac36248299052 0x264e0e88bd692d7 0x229a5bbc8cb0c41))))) (q (q (q (q (w 0x56c0a24b8d85c2 0x2e560b387169723 0x10f25d0c7170cf1 0x69c0ef4bbf8316) (w 0x81404e803f002e 0x9bc0a28143040e 0x291200bc327064a 0xa8438b403f8986)) (q (w 0x53408985c0813b 0x77e26980f0834f 0x81606d80d50b81 0x4e2097c12f0125) (w 0x62c21d40918122 0x3f406d8afc840f 0x10e409680fa84df 0x120608f8480948b))) (q (q (w 0x1d8257ec1110dad 0x594310810f073e 0x10623b0c5e70dce 0x544102804101ee) (w 0x1d8403b83a7029e 0x18f40ac8b7681ef 0x3de373876101ee 0x10e23b0c009165d)) (q (w 0x1b9c2cdc43b0b36 0x2ecc33c40f781ee 0x2cbe183830b0d4a 0x17040128bbb0425) (w 0x2ef405486a5020a 0x18f403a8b371766 0x18840b385e702ba 0x87c07b860502c6)))) (q (q (q (w 0x62c2e942138636 0x89c37f83b7007a 0x1b9c10f82130cf2 0x58c31081670bce) (w 0x3c2109c0f70c0a 0x179c0b18621165e 0x18140ae863d02ce 0x248a18dc59301ee)) (q (w 0x43c1ce875706ae 0x57431e86e70842 0x58c31081670bce 0xc6a2c9c0f70c0a) (w 0x164c01e86ff09a6 0x3dc30281670bce 0x77e2cc81de8637 0x1c1c213803d0dfe))) (q (q (w 0x57431e8b2f0636 0x58c31081670bce 0x4d218dc0f70c0a 0x1c1a09ac42705fa) (w 0x8d445f813508a2 0x9456c82a7155e 0x2ce435285c10d22 0x2cdc5d98bbd0152)) (q (w 0x84c18d814700ea 0x58c3108b2f0dce 0x57431e81670bce 0x4ca09ac0f70c0a) (w 0x2eaa029c053022a 0x4d42a2857305f6 0xe741e883cf00a6 0x188424e85930876)))))) (q (q (q (q (q (w 0x59c0b1863d0bce 0x1b9c07b860502ba 0x3de185891280a7 0x1bfa09ac0a90b81) (w 0xab41904213961e 0x15cc382860505c2 0x166411383fd07fe 0xc6e1e783cd0616)) (q (w 0x165c2c9c84b01e1 0x135c18583fd0e0a 0xc6c37f88890df2 0x10fa18dc3cd079e) (w 0x2f9443943cf922a 0x179c11086fe9113 0x151410f8225044e 0x147438249139096))) (q (q (w 0x3de26980f6965f 0x3a459c8b2b0439 0xe8a595c52b053a 0x1fc0b94b778336) (w 0x2a416f4bbb8ee2 0xeec1f34bc984ba 0x5cc14d877097af 0x7445104bed84ba)) (q (w 0x103e1dd840e97e7 0x2ca600c0cd057d 0x3c2062c3c1018a 0x1e8c5734c2d8aaa) (w 0x121c3a64c3b896e 0xccc19c83ab0e22 0x122624489be8e9b 0x276a26fc4df0c7d)))) (q (q (q (w 0x24f442788d50dd6 0x234c1d5840307ee 0xeae46a86eb109e 0x1d8a375c20d1375) (w 0x103a1d5c8d50756 0x1c5a1440f86d2 0x235650b884f8016 0x12243d186eb094d)) (q (w 0xd0c1ca8c4d096e 0x16ec20f84230f1e 0x2e641d28c7318da 0xeac22685290a3e) (w 0xdc460e81d88dd7 0x6da49ec1e313a2 0x4dc4004a178b32 0x21bc28885490362))) (q (q (w 0x2d0e0f184e509c6 0x253a60ec5990dfd 0xcf42db48839106 0x10f41cf8399142e) (w 0x117c49d4c5d8756 0xf7e1ef886f067e 0x85222fc3a518e5 0x22342534b5396a6)) (q (w 0x21ae435814698bf 0x318610f87af0e15 0x3172632c36912dd 0x100c5cc4c5d8ec6) (w 0x31a62cb8b4498cf 0x31741d587f118cd 0x319c33983aa98cf 0x285a339c3a508be))))) (q (q (q (q (w 0xff44e583998732 0x2e6462e86eb18ce 0x19cc5cc851d0ce6 0x13e4283856e98d7) (w 0x307660e83bb0886 0x277c50b83fd1731 0x319c62e83ab06da 0xe940248c6f98d6)) (q (w 0x1bac1d58b990dd2 0x1262cb8c6b18ce 0x31ac02489db18b9 0x1bbc60e86f693b7) (w 0x24d44ed86c50daa 0x230463788d306ee 0x319c37583ab0af2 0x12462e859918d6))) (q (q (w 0xe6249ac59914ea 0x31741fe8935074a 0x2e62024c04918ce 0xc3e62e83fd061e) (w 0xe665cc89670755 0xe6411988a118d1 0xddc27584e7090e 0x117c1d289151182)) (q (w 0x1bac1d58b990816 0x1246358c6718ba 0xe9c024851d061e 0x1e3c3f8877a8093) (w 0x196a187c43b08be 0x19cc5cc8a17066e 0xeac21d841f0846 0xd644a740498092)))) (q (q (q (w 0x14144478a328733 0x102e173814a8757 0x10e232dc4231359 0x1d5c4a54673884e) (w 0x144628885488dd7 0x188a3bdc77b1295 0x18c0a148a18212 0x252e57d80f0926b)) (q (w 0x16da4b3c04901e1 0x252c0a349ad98e6 0x276e02483229297 0xb224d6c3a51359) (w 0x212c4b342c988b6 0x1c8c0a34a1795f6 0x28ce1198a968e47 0x3c253ac15d0f35))) (q (q (w 0x2e3c37a4b998616 0x30760e88904971f 0x5a262ec1b5091d 0x13120b4c1c70b5a) (w 0x2e4c4b341c785f2 0x16b61d484ea898b 0x169a633c5271251 0x854520846b1312)) (q (w 0x2ec2235c1d1179a 0xac04b498986b6 0x2a0c5da4bb180e2 0x2efc01e4a838ede) (w 0xd6c3184bb5876e 0x260438f876e86b7 0xd40ac86310f7a 0x30417989888e3f)))))))) (q (q (q (q (q (q (q (w 0x17e2060c035176a 0x185438fc1630e3e 0x24fc35d40c18182 0x19b417088fc9313) (w 0x234c113876f167a 0x1274336806f0996 0x28b44728799075a 0x1b1435f8bb31196)) (q (w 0x185401a80490182 0x109456a40c18e3e 0x306060835a8997 0xd4060811706b5) (w 0xd2060c71f0c2a 0xd6e06d814d022e 0x176c1ad815f0c61 0x3042ed84850182))) (q (q (w 0xb0e06085db0586 0xd6e57f810f17fd 0x18c43de879d1459 0x5940af85f90c2a) (w 0x176c161803502ce 0x2a1c21c40c18182 0x1740a142c3887a 0x17e617b8af4890b)) (q (w 0x902061c3d50185 0x3c21eac181030a 0x7e414845918b22 0x1c7e40886ba83f3) (w 0x3c23cec0c114dd 0x89c53a48119612 0x146c3d38b0e91cb 0x30407b85550d8e)))) (q (q (q (w 0x1aea47ec6bb0cda 0xd4c3c74a2d985a 0x28b43634a878cea 0x8ac136853695ab) (w 0x1b2423e8327045a 0x1b1c060809f0a36 0x3c414682910d82 0x319c16086c109a2)) (q (w 0x4c34186c70a46 0x28b2115cb090092 0x3c2116c84109a2 0x9b63618b71099e) (w 0x2c2434182a90459 0x1dc2116c22b0092 0x30460e447d833e 0x8ac278822d04da))) (q (q (w 0x4c47e80491612 0x124267871e8457 0x22d44dc422d9612 0x12406089b70a36) (w 0x74410a821f1612 0x1b0c115818d0026 0x250a136c8fd045a 0x74410a84db111a)) (q (w 0x1b0c115818d0026 0x1dba29bc8fd045a 0x21e42b68a43010a 0x22341d181d1094e) (w 0x4c47e853704da 0x8b4361822b031a 0x8ac3d38c1c8457 0x124584822d0d86))))) (q (q (q (q (w 0x8ae060801311fa 0x86c276838b08f1 0xbd448c8570845b 0x14de060887c84db) (w 0x1a0a38fc1d110fd 0x4dc54f45378a6e 0x7c4236894e911b 0x1b1438f865b074a)) (q (w 0x87c29880130456 0x2fd407845378a6e 0x124584853711fb 0x8ac362871f16e2) (w 0x12447e45378026 0x14dc364851d1612 0x1b14009871f16e2 0x117442045378456))) (q (q (w 0x87c5848a6e8e3f 0x11ec3d38bdc9083 0xe244424a2d8a62 0x74425384ad09c6) (w 0x14c4060884095eb 0x2bd427648418b1e 0x1b140098841145a 0x2ebc55248418456)) (q (w 0x192c5414a2d89d2 0x87c43e4a838bf2 0x28b257ac6830182 0x1b140098af517ee) (w 0x1b2c2c785310456 0x203a516c6cb1082 0x2a6c29880c10f4e 0x2ebe36580871537)))) (q (q (q (w 0x86c22788151535 0x1b2c5418615175e 0x1b142b584310a62 0x2a940e780130456) (w 0x8ac36284310b4e 0x28b457a80130392 0x1b2c38f8b491082 0x2fd440844318a6e)) (q (w 0x1b2c2c7801303a2 0x10c4298852e8b1f 0x2464270820e8a63 0x2f3435f84a71556) (w 0x1b2436288fd03a2 0x13b41c484ac8e3f 0x2d4c5ad8219160a 0x23f2408c22b0d8a))) (q (q (w 0x2c2438f881103a2 0x267c11580130092 0x14c436484310a6e 0x14c657a86c88863) (w 0x17e430a8bdb0ac9 0x2d242988a9505c2 0x1b240c086cb133e 0x1b14439846b0a3a)) (q (w 0x10c41de81d10456 0x12dc13645318026 0x21cc23581d10a62 0x1b140098431077a) (w 0x12419244318456 0x2f94170821f08d7 0x9b455685a71372 0x21cc2188abd0182)))))) (q (q (q (q (q (w 0x1b141de84b70026 0x8fc3d145318456 0x1e9c4ae8ae70146 0x1afc06085a70a26) (w 0x15d41e98049157a 0x8ac36284b70ae2 0x12dc28e8a9e8a6f 0x22d41de88730302)) (q (w 0x159610f80490182 0x4c2d382f50a6d 0x14dc2b28be48a6f 0x8ac3628431157a) (w 0x4c29881cd10e6 0xaa44884531877a 0x1c7e2d885da8acb 0x3041db87170bb5))) (q (q (w 0x10c4336822b0d8a 0x204634182a90092 0x27f4419c0491065 0x1b243d38b491022) (w 0x1b142188abd0182 0x147402485310456 0xe94362453190e6 0x2af456a48118456)) (q (w 0x2af43ce48418862 0x1364360851d0862 0x1b14276821f1082 0x2044218866d0456) (w 0x2106060895c8f3b 0x2dc447ec4d701e1 0x2e9c33684b70d86 0x10c455e87a71082)))) (q (q (q (w 0x120c364847b1022 0x1e7611586c50f3a 0x1e7436084d915a9 0x10c6218866d157a) (w 0x2aac41684b71175 0x1242184137826e 0x96c1e183aa8863 0x2145d1479d84c2)) (q (w 0x2a540e7876f1023 0x12dc3ce85a7179a 0x9862b9857104c2 0x1dbe19f848d0fed) (w 0x2f3428686bf0982 0x169c5e682090a1e 0x10c435f82610a1e 0x146c11586c50026))) (q (q (w 0x3045f042098862 0xb8458480490862 0x30442f42098412 0x2574051871e84c3) (w 0x13b238fc6bf0182 0xc9c2ed821f0146 0xcfc24680a38b62 0x1b243d3871f0982)) (q (w 0x1a0c060850b0a1a 0x10c411586c50d7e 0x8243368b090092 0x1afc06080a28a17) (w 0xe0435f833f091a 0x107c33685710ae6 0x13c442382a90ae6 0x10c40248b0904c2))))) (q (q (q (q (w 0x24a4341822b0d8a 0x82421885a70a16 0x98645d82d88147 0x96c17a85370e56) (w 0x4c21880a30302 0x98416d40a38412 0x1b243d3871e8413 0x28cc55f850d0cda)) (q (w 0x28c17c84c31386 0x10c411586c50d06 0x28e58480490026 0x124060848b10b5) (w 0x16ba130c22b0d8a 0x27c12a816d0b52 0x644146829108c2 0x1b2c060880e813f))) (q (q (w 0x98463385f90c2a 0xb8400980a30862 0x216a0b6c0130eee 0xaf212ac0490182) (w 0x2622130c1d10a46 0x1b2c02484310382 0x2a520e0cb090146 0x7040a38a3304c2)) (q (w 0x8ac36280a30862 0x706584816d0026 0x4c051858f1529 0x1b1424386c902da) (w 0x2ea130c1c10456 0x9843368b090092 0x8ac36284870d82 0xbbc04f40bb8382)))) (q (q (q (w 0x1b0c5b6866d04aa 0x1e9c05d85810a9a 0x1a0c0e084870d82 0x1b2c21884f10582) (w 0x4c11586c50146 0x4e584816d08f6 0x4c04fc51b0861 0x28e26c872e8027)) (q (w 0x4c10f809f14dd 0x4e02480c11612 0x30428d887d0d91 0x27e10f84310d06) (w 0x7c205dc2a70519 0x27c11586c50026 0xbdc17989c68027 0x5b61998398813f))) (q (q (w 0x5b44a7846d0ea1 0x14a41f48c4c8383 0xf741ba88ac8457 0x98628f878884ab) (w 0x704177c375071d 0x98412a851d08da 0xc8a0e0c91702da 0x2bdc33f42618f62)) (q (w 0x41417081bf05a6 0x28140128a5a8733 0x27cc34243e98746 0x142e10683948863) (w 0x191a29bc8cf0b75 0x149407580e71062 0x20c429188628b1f 0x148c59445a7839e))))))) (q (q (q (q (q (q (w 0x135443345a9810e 0xb7c0df868b0b3a 0x296c2d486910aa6 0x169c1f4868d0b1e) (w 0x167651a87cd010e 0x167428e8aef0861 0xfa453f85a90d22 0x31c2c785a70026)) (q (w 0x10c60438a350f9a 0x163e29183bd08f1 0x11e42728b0315e5 0x1f3c209459d8a3a) (w 0x2bdc1cc82e90d2a 0x19fc5e781bf020a 0x1a1440a81d10942 0x943b8876d0006))) (q (q (w 0x21c013839706d2 0x28821ccc08702a2 0x24ba2d4c0871452 0xe541c985a9009e) (w 0x12c3dc45af810e 0x10c404385a9125e 0x27841b845b18732 0x16bc2d8839706e6)) (q (w 0x16be1cc8431010e 0x2f3c1dd8a930ed9 0x1a4400983690d0a 0x16a42918529072e) (w 0xe6421880871442 0x191c04388e88863 0xe642d7843103a6 0x299a1ccc087029e)))) (q (q (q (w 0x12dc3e544318102 0x2e4c0ac88808b5f 0x19dc54a45b18276 0x1bdc22184fb0a0e) (w 0x21cc0268961095a 0x2dd42e282490dfe 0x6743778a4305b2 0x3c227dc19b13f6)) (q (w 0x141e0248b930b3e 0x1c8427d81d10932 0x13ee0ce819b13f6 0x13ec17a82f91675) (w 0x207c05944fb8326 0x73c37b85c50886 0x110e37782df140a 0xb4c26689cf0ded))) (q (q (w 0x306c5838b930886 0x223c38086ff16ca 0xa0402485210a4e 0x1b945b08b3b04f6) (w 0x1bbc27d819b0326 0x1745cf4281833a 0xbdc30f81591146 0x66c390863b1726)) (q (w 0x12643f544438502 0x2e4a266c6ff0e06 0x21cc25384cd0f9a 0x7bc0f2844311d6) (w 0x79627d819d0502 0xa060f2819b13f5 0x110e08c811b0b89 0x7940e4829b05b1))))) (q (q (q (q (w 0x133602582d88537 0x5ac37f84991859 0x2b3c290852703a2 0x2d8426685c50daa) (w 0x64c0ce86e50536 0x66c14081e509f6 0x66c14087211726 0x1f145b7850682d7)) (q (w 0x149c295887310f2 0x2cea0f2c1cf02d6 0x9ec10a81ab03d2 0x1f3214dc16b0503) (w 0xa6e5c9829b05a6 0x171410e80811725 0xa6c14f825d059e 0x1bda14dc1e502d6))) (q (q (w 0x1f8c1d186ef09fe 0x92412e85c50102 0x1b541dd858503ca 0x149c37f852d0d8a) (w 0x2a8414f44cd82d6 0xa6c0b584cd09f7 0xb5455a85c4899b 0x1c0a27fc1e504ba)) (q (w 0x204614880b0a76 0xb6c380872107e2 0xa843a285210c06 0x13340e884ff053e) (w 0x1b945c9852d0d8a 0xa6c0b585270dfe 0xb3c3a983108537 0x133612487c1042a)))) (q (q (q (w 0xe8a188c8f10621 0xc9227fc311010a 0x874040863b02be 0x179427f82e1059e) (w 0x5fc266821f046a 0x129c18844cd8492 0x72410a81e903da 0x21cc29084cd1676)) (q (w 0xa6c0b585270a56 0x9742e282570492 0x13ea0f2c04903ca 0x5ac0f2829f0502) (w 0x796024898282d7 0x1bdc14d85270dfe 0x14ac0b581d10932 0xabc1588b3a82d7))) (q (q (w 0x17143908c628503 0xa6e0b580e501d2 0x87445c80450b89 0x5640a042af82d6) (w 0x110c30f863b1726 0xb7c08282af0336 0x5ac5e480c70536 0x18ec0af875e8537)) (q (w 0x87c03d85e50092 0x87410a86bd00d6 0x5ac170829b0532 0x87402286bc80d7) (w 0xb6416e82998532 0x3c2035c16b00d6 0x744295829b8932 0x73c56e8b930092)))))) (q (q (q (q (q (w 0x1bfc2a9816b00d6 0x1ac0e886f70a4e 0x1e4532841880d7 0x5ae1d3843b074e) (w 0x1d041f282cd0c65 0xac615486a6855f 0x18fa157c2af00a5 0x684078431190fa)) (q (w 0x196418844cd8092 0x2e4c20383ef099a 0xe9c2028b308623 0x42420944cd8832) (w 0xfbc157831089f7 0x11a425442af87f2 0x14ac15785308623 0x27742a2834110ae))) (q (q (w 0x87c3c6893b0892 0xe9c3218353099a 0x106448a838107f2 0x1312157c0770cea) (w 0x70440344498a7a 0x1e341d382af0892 0xe4c0b580770cea 0x25920b5c4cd074e)) (q (w 0x706348863d00a6 0xabe36a81110d45 0x112624081d51331 0x13fe0bf84c30ffd) (w 0x2c42283c2371481 0x277c4d6453187e2 0xf7e25c83de8a77 0x2cba2a9cb8d0ae9)))) (q (q (q (w 0x74c256459f8552 0x167c19145db86de 0x19662cf83268c8f 0xc9233bc0d307cd) (w 0x21fc37f46838fde 0x1bc44398c0f09a2 0xdce1b989948d7b 0x1afe12581b50eb1)) (q (w 0x1bde45f85551495 0x16e238fca731789 0xc6c192833f05c2 0x15142c285791226) (w 0x1e3c21b86e71096 0xc6e02985450dce 0x100c3828053185d 0x267437f8405178a))) (q (q (w 0x19e22dcc5451096 0x2f1415685b9183a 0x15e420184050e0a 0x14c5d5884b0b0a) (w 0x1cbe213843a8b73 0x1c1218dc5b90635 0x1d0615686910a42 0x1d160298b0f14e6)) (q (w 0x16aa18dc31b0879 0x16ae18d85450dce 0x15e42a984bd17cd 0x14c2a286e71096) (w 0x1d145e244bd8dfe 0x5a25ec6ff097a 0x16ac25e455380c6 0xec445a8990897b))))) (q (q (q (q (w 0x244c37385850af2 0x12f418d85451096 0x2b04502431b80a6 0x1ec0408179023a) (w 0x51406488488763 0x161402e83b115ca 0xec6029884b1756 0x74410c81a90745)) (q (w 0x2eac42583b1097b 0xffc20382828763 0x9e416c45ab8dce 0x2f141d886f705ea) (w 0x26d447684390b56 0x212c18d867903a2 0x1e3a18dcbab0a8a 0x1b9c2a2831b0b72))) (q (q (w 0xc6e2a286e70b6e 0xc921d8c2fb17a1 0x26e22d5c5850af2 0x9b437b45b98a42) (w 0x151425b82370466 0x1d165d5884b03a2 0x59431983b10c2d 0x2a1c2ee43b182be)) (q (w 0x1b3c2a283b10ea3 0x212c0e8831b0aaa 0x1145f647539756 0x15cc1238a4f097a) (w 0xb6450f8b6d136a 0x293a3afc1d11486 0x290c16c891916fa 0xa6407f478983a2)))) (q (q (q (w 0x6040d581b31372 0x1e242b884bf048e 0x108c20f89150f92 0x1b3c045875f084e) (w 0x74416c8a1f0a8a 0x15544258b6d0e8a 0x40a045cbab0636 0x251c3c789150062)) (q (w 0x1bdc13c8aab04ee 0x22c2ee82350462 0x7443678b6d05b2 0x1514425831b0aaa) (w 0x1e425e408b9756 0x252425986d48207 0x16142bc8215035e 0x1774170875303a2))) (q (q (w 0xbd417c86f70206 0x2eac42585450116 0xb8442e831b0aaa 0x1d4c2c285790116) (w 0xbd417c86f68117 0x1b5214cc5451756 0x40c4a485dd045e 0x2db410a8299035e)) (q (w 0xc6c2aa8545043e 0x6be5d5884b03a2 0xb8415685b90db1 0x17740b38325064e) (w 0x16142bc81810206 0x212c0e8831b0aaa 0x6bc0458bc51756 0x11404286528207))))))))) (q (q (q (q (q (q (q (q (w 0x290c50f831b0aaa 0x212c0e881030532 0x21cc55941af9756 0x1a12259cb61033a) (w 0xe8c0c684b30176 0xa6416c8249035e 0x1b3c2a285850206 0x212c0e8831b0aaa)) (q (w 0x22e0458bc51756 0x2f12081c0af12bd 0x151457288990f22 0x53418d85550d0a) (w 0x9cc13280ab015e 0x6be14a82490542 0x1cba14acb0f0da9 0x40c44784ad0712))) (q (q (w 0x16e645386d48967 0x162c2bc888f10fe 0x12cc16e82e105f6 0xc6c2aa884b0a8a) (w 0x2eac2c2808b028e 0x12dc56386d48967 0x6fc1678521153e 0x12cc37bc25700ba)) (q (w 0x15542c2808b028e 0x2eac2a2884b0636 0xb841d888548967 0x1efc03482dd0bba) (w 0x15145d585790ca6 0x22c0a3831b0aaa 0x1bdc25980830b0a 0x212c2a28bab04ba)))) (q (q (q (w 0x22c0a3831b0aaa 0x1c7c36a40698b0a 0x641d884b381f2 0x1efc41a8149096e) (w 0x99416e827704da 0x212c2a28bab132e 0x6bc2c2808b028e 0xc6c2aa80690d0a)) (q (w 0x15e42b343b1935e 0x159c43d86d48acf 0xb8417d82990b16 0x140048a430112) (w 0x155442585451756 0x161404581470636 0x40a044c3b115ca 0x99416e8279084e))) (q (q (w 0x2eac1d88089132e 0x2f12044c0690a8a 0x226213cc15d01f2 0x230c58943b1854e) (w 0x293c0b88af900de 0x22c0a385450b02 0x6fc034805d0b0a 0x224167884b03aa)) (q (w 0x160453e45679756 0x6fc02e8585028e 0x2a7a37bc08b0112 0x12dc35f8af90592) (w 0x96400686f70daa 0x155436785450ace 0xb3c42581cd0636 0x1c6a164cbab0112))))) (q (q (q (q (w 0x2ac053800d005e 0x22c367800504b2 0x2eac04481cd035e 0x2b941d88bc51096) (w 0x155403486850592 0x1b52017c2490636 0xbc5278af914fa 0x1a404481bf059e)) (q (w 0x212c2a28bab0b02 0x22c0a3831b0aaa 0x2f12017c05d0b0a 0x15140ae815f0ea2) (w 0x2b9418d85550d9e 0x16042c289fe80d3 0x89c03480168113 0x1ab436685810af2))) (q (q (w 0x51c18d85550ca2 0x2b9402e85850116 0x6be10f8be480d3 0x12940df88731626) (w 0xa6435f83890956 0x161404581470b02 0x151442584b700ba 0x92c10f80888593)) (q (w 0x15d457c83d310de 0x51c3678bab0592 0xbc02e85850116 0x155403486d5096e) (w 0x1a62a2884b0636 0xa1448a84230ae5 0xb407c81010532 0x45c18d85550d9e)))) (q (q (q (w 0xa0a016c5451756 0xb2141c3ff080a 0x16042bc8a79013a 0x1bc2ee82250032) (w 0x17454587bd0ca6 0x2eac425802f0902 0x51c18d855500d2 0x185a00cc5850116)) (q (w 0x640a68165022e 0x1ef4329806f0bba 0x120418d85551516 0x2eac4258069005e) (w 0x58c61b86168033 0x1be17d8958805b 0xb6c16c88131069 0x27602e85810b0a))) (q (q (w 0x27417082c90b71 0x1a400c8bc5005a 0x15145d58579005e 0x22c0a3831b0aaa) (w 0x222443f40198b0a 0xbe10f82270daa 0x15e45e2802d0649 0xb4c017c02f05c2)) (q (w 0x22c0a382991756 0x212c18d85550b0a 0x155400c8a610a8a 0x2a2c0a940698636) (w 0x16142bc8a08813b 0x2524245852e8593 0x298c56e821f17ca 0xb2436a81530b56)))))) (q (q (q (q (q (w 0xb7c04e8bc5005a 0x1554425848100d2 0x161404581470636 0x2eac14c82e10032) (w 0xb3c01740698a8a 0x51c14c8bab00d2 0xc6c2aa85850116 0x1122017c5451096)) (q (w 0x274553815301ba 0x212c03482d1005e 0x2eac00c831b0aaa 0x1a60ea8a8c805f) (w 0x6418d855514c1 0x2eac425802f00d2 0x26941d08b16813b 0xab461786d5096e))) (q (q (w 0x148430b86d902c6 0x51c2a28b6100de 0x2745e285850116 0x2eac42581cd005e) (w 0x37618d85550d9e 0xb6c14f81990f7d 0x155456e80dd1816 0xbc03480190636)) (q (w 0x54206ecbab1096 0x290c32980e90032 0x1a418d855501ba 0x3765d5884b005e) (w 0x2be41e98b3510ad 0x1b520ccc4b70aea 0x119c4df42c994e6 0x12dc0cc8a1310e6)))) (q (q (q (w 0x51c36785450592 0x2745e285850116 0x1a432980dd0d0a 0x15545d5884b005e) (w 0xb45d540dd8636 0x2f1418d85550a8a 0x2cf40a9402d813a 0xb406e811d013b)) (q (w 0x3760178bab0032 0x2be444685471359 0x15140168295096e 0x22c0a3831b0aaa) (w 0xa84425802f0b0a 0x2be41ea402d81ba 0x290c4dc8a4f005f 0xbc13240dd85b2))) (q (q (w 0x2be4259402f949e 0xc6c2aa884b0a8a 0x9e42c2808b028e 0x10020ccc02d15ca) (w 0x2f1407f88970e3a 0x212c36a824314e6 0x161404581470d9e 0xc6c2aa86850032)) (q (w 0x9e60168ae504f2 0x1afc54f84091685 0x66413c84b70aea 0x9640538b5d0366) (w 0x1a14367802f167a 0x22c06e831b0aaa 0xbe5d585451096 0x2ba436c82a912b9))))) (q (q (q (q (w 0x18c2ee823b0752 0x15545d585790112 0x161404581470636 0x12dc10f802d15ca) (w 0x162a044c5451096 0x15d404482c9884e 0x15544258545096e 0x9e2044c02d0636)) (q (w 0x4b41ce812f169a 0x1b3c2b8857507a6 0xb6c0ea802d0032 0x9040d9824307aa) (w 0x1554342802f0112 0x22c06e81cd0636 0xb464258bab0a8a 0x7540168b4d0331))) (q (q (w 0x4ba0ccc84b1756 0x4b40cc8429073a 0x155436785450ad2 0xf5416d80190636) (w 0x22412081b30486 0x212c5d581cd0116 0xe741eb8090825f 0x155400c86cf0726)) (q (w 0x2462a285730636 0x2445a6828504f1 0xb44250812f0ae6 0xf5412182410366) (w 0xb401782db0112 0x75418d85550d0a 0x151404580dd039a 0x8ea017c84b1756)))) (q (q (q (w 0xbc5cb881d026e 0x3740e6831b0aaa 0x212c5d585450116 0xbec2c58324805f) (w 0x15e410f802f05c2 0xb42c285451756 0x1522017c31b0aaa 0x292c28989b71446)) (q (w 0x94c000817703ba 0xc6414982a3054a 0x147c35d82cd1702 0x1b3436785810b0a) (w 0x155434286510d5a 0x2ac42aa8a4b0566 0x89c22e88730032 0x252436a88e5178a))) (q (q (w 0x6440168ae5005e 0x15e42c2808b028e 0x212c18d85550d0a 0x1442044cbab0a8a) (w 0xe5438e839d0802 0xad418c80630bba 0x89c4728bc50112 0x16042bc89490daa)) (q (w 0x2b9400c86cf1096 0x51c0c8802f005a 0x155434285850116 0x1182044c5450636) (w 0x16042c2829309ee 0x147c16640918322 0x2b94044847b0122 0x16140458147005a))))))) (q (q (q (q (q (q (w 0x22618d85550d0a 0xaa42c2808b10d5 0x24618d85550d0a 0x376367815f0ea1) (w 0xa52097c5790e2d 0xaa409785dd0442 0x2440648bc501ba 0x212c2a280890db2)) (q (w 0x2b942c2808b028e 0xc6c2aa8685005a 0x154c2ee4089805e 0x15142c08579150e) (w 0x194435686cd0d9e 0x51c113802d15ca 0xc6c2aa85850116 0x29ac3a485dc8123))) (q (q (w 0x640488bc50192 0x51c342802d15ca 0xc6c2aa85850116 0x2f1433a85dc8123) (w 0x15140ae815f0592 0x15540168ae50d9e 0x2b9a048c0910636 0x12dc3d18be50532)) (q (w 0x22436880910daa 0x1554367884b0a8a 0x1292044c02f0636 0xa645f28873070e) (w 0x12dc12587a315ce 0x1554367884b0a8a 0xbe044802f0636 0x23945e287910a89)))) (q (q (q (w 0x2b942c2808b028e 0x15e401786d5005a 0xbe18d85550d0a 0x196c1da40898a42) (w 0xc6c2aa86cf0a8a 0x57c2a940898112 0x16042bc8a870bba 0x194435686cd0d9e)) (q (w 0x89c2a2802d15ca 0xc6c2aa80890daa 0x2262c2808b028e 0x1b62048c5850289) (w 0xc6c2aa8521185e 0xbc2c2808b028e 0x2b940448bc502ba 0x57404840dd805a))) (q (q (w 0xb45728089178a 0x2ba429583308123 0x16b41d4823b0eb2 0x1b3c5d580630bba) (w 0x642c2808b028e 0x12dc017802d15ca 0xc6c2aa80dd0daa 0xba00cc5451096)) (q (w 0x32c048402f8a5a 0x2f1400c802f0d76 0x2b9418d85550112 0x10240c54019805a) (w 0xbe11987dc805b 0x3c2044c01901e1 0x152c302408b8e2a 0xeb413f40918c12))))) (q (q (q (q (w 0x108c0e340dd821e 0x4de0248088825f 0x19e433689f30cdd 0x62e0248b9882ef) (w 0x1c920ccc1d1094d 0x1e7c14541c78196 0x776144877683ab 0x1db2110c02510e9)) (q (w 0x250211dc08711d2 0x542120c79f13e2 0x47c08e89730ff6 0x5da121c3070cd2) (w 0x1484336867b07e2 0x1fec0a9874b018e 0x17cc16d817784ba 0xc1c33486710f1a))) (q (q (w 0x5dc33442538486 0xd045eb4177860e 0x25cc02783910cde 0x19b433c8153018e) (w 0x1fec4b980c484f3 0x14b416f827900fa 0x94c17a82fb02ee 0x26f42f9879f0486)) (q (w 0x19a4338857f0f1a 0x19b2062c527060e 0x10742c2852d0faa 0x183c29386790cfa) (w 0x199c082866f022e 0x5de0de83070cd2 0x19b433789b10c99 0x199c47a866701da)))) (q (q (q (w 0x3140bb8b33029a 0xc2c18481bd0cce 0xc241cc81bc818b 0x74c3f14177818a) (w 0x21c0768b391826 0x94e45182d68487 0x1dd407680871655 0x31606281bd02ee)) (q (w 0x315a076c00318ad 0x2e4a0bbc04b0fc6 0xc3a062c0c50276 0x2e742b94279874a) (w 0x123455c427f8a5a 0xa5606280f0850b 0x22fa14cc1851559 0x15e426442a385f2))) (q (q (w 0x11645ef42b38b0a 0x180454385e2856b 0x18e40ae815f0593 0xb46370873b00de) (w 0x18740b181650591 0x25e2164c6e105a2 0x185c0b181650ea2 0x8d45d842d18d9e)) (q (w 0x25e42ee839d0412 0x14343c181e717be 0xb640ae815f0a1e 0x15d4319857305b6) (w 0xb4417d806f084e 0x212c16485590d9e 0x1be29e873b0582 0x30f2164c3390e21)))))) (q (q (q (q (q (w 0x73444f42d1823e 0x28e18a80a2861f 0x5b218cc30d12c5 0x2c8c016416d86be) (w 0xc6e6398916805b 0x2b9a198cc731191 0xe9443643878c9e 0xec626c88708723)) (q (w 0xdea18bc3170281 0x60c244437b8666 0xf4e19d874c876b 0xa0a115c51f0455) (w 0x1140bb4283880e 0xf560438b2882ef 0x1122185c30b11e5 0x1a240ea43ff8012))) (q (q (w 0x5e186801683ab 0xe4a186c59701e1 0x1c9a200c3a700ee 0xc541d844498b2a) (w 0xdee19d837a8763 0x4a0bbc00302ed 0x7bc41244618ba2 0x120628d884a88f7)) (q (w 0xb844fb8a5512f1 0x310c2c2857905b6 0xd0440a448980de 0x146c5bc83f107ca) (w 0x27dc066884b023e 0x1564313448b9886 0x12ce41582d8891b 0x1226244848b12f1)))) (q (q (q (w 0xf8c1dc88e30755 0x2afc5bc83f10556 0x15e416981d903ce 0x33424483d91096) (w 0x47c4bc8c4313ee 0x1bc2bc84b30a7a 0x25e462189f70b0a 0xee441582da8773)) (q (w 0x16142bc897913ee 0x1efa1dcc06f1886 0x29c4244c11d091a 0x122e0e783b9029a) (w 0x35454580db0919 0x3561dc81cf0916 0x229453685591495 0x122417c82f50102))) (q (q (w 0x14f416f82d9023e 0x146c18540d581aa 0x2454096826e8917 0x310c40c812f0aea) (w 0x12244c0820902fe 0xee406a82db023e 0x79c29e884b157e 0x35429e82090c9e)) (q (w 0x4b417082b2825b 0x1bc425851b16f2 0x822096cc4313ee 0x4b429e818505ea) (w 0x15e4245412d81aa 0x51c621806f1096 0x260416c82e10b0a 0x4b416f811f0912))))) (q (q (q (q (w 0x35639d83b901aa 0x2de2096c5d10d25 0xaa431541e78902 0xec00a80a08413) (w 0x17445c087df05da 0x18e200ac32312ca 0xbec4be426f8efe 0x1bc3d9861d0567)) (q (w 0x310c4fb873b0a7a 0xbb62ac80d504de 0x161415486ad0029 0x1bc42584f10af2) (w 0x310c4fb873b0582 0xbb406a826f03ce 0x541598616802b 0x9bc39d853d00de))) (q (q (w 0xbb462189f701aa 0x1be10f8bac802b 0x310c00a85250025 0x32434240159096) (w 0xab435340d58bf6 0x27042b741e78bee 0xbb6104863e8567 0x1c02158c2b10cfd)) (q (w 0x276a1dcc68f0552 0xbc435444819726 0x28aa244c7e90c26 0x67c42c448b8a1e) (w 0xbe11b802e891b 0x1b82259c5250031 0x87227bc6cf0ab2 0x128410b450f9776)))) (q (q (q (w 0xd6424888c9036a 0xad42564217889e 0x2cc420c42b5894a 0x113e56183a70802) (w 0xd6a252c3a513a1 0x134437a451198e6 0x14941e2453d8e06 0x1ebc58f84e8878b)) (q (w 0x1672274c087110a 0x129a105c4a30416 0x138c105821d08e6 0x28bc23788dd09d2) (w 0x2da438344e9810e 0x19fc2ab86908a8b 0xf34204892c8a8f 0x154e28d80188a93))) (q (q (w 0xab431f4555988e 0x8d454e45678bde 0xbec44945698462 0x15bc5b6826e8adf) (w 0xb3c0d580f88af3 0x2492167c0ab014e 0xb6c05384cb06e2 0x132e44981190012)) (q (w 0x63415388b31409 0x1c410a862b11c2 0x7cc44287371812 0x125a2bfc2c1037a) (w 0x25c3fc83b70f2e 0xb7c0df82110a4a 0x15a431c864111c2 0x18dc62a81ad032a)))))))) (q (q (q (q (q (q (w 0xbcc5708af1032e 0xa3414882490446 0x6340c9862b054e 0xbcc2b4857f037a) (w 0x3c20cac5ef15e2 0x65451e428d837a 0x15bc44982f30ad2 0xa2c1d980dc832b)) (q (w 0x18ea145c63501bb 0x6c04b83b70892 0x18fc10d8071037a 0x132c2de80710516) (w 0x2e140ca864b0c6e 0x1242bc80f080e3 0x1c662a81bd00e2 0x20f43fe84cb0b79))) (q (q (w 0x164a038c19500e2 0x8e43f081bd04b6 0xa2e03885690092 0x12414580150519) (w 0x1c603882390fc2 0x1d54315818d0175 0xb642de824904ae 0x287c4d085690232)) (q (w 0x7cc038873716da 0x6542f782c1037a 0x105c14b40719126 0x133449240bb8c7a) (w 0x1c60388635032b 0x18ca145c19f0439 0x190402481bd127e 0x2364467841a851b)))) (q (q (q (w 0x94449c4297875a 0x18ec24d85908767 0x125e20384188837 0x2ea265c0f7028d) (w 0x1e3c32085230a3a 0x14a400940bb8c6a 0x190417880ba899b 0x18d4087860b0f1e)) (q (w 0x105c58a860a8177 0x20e43208ae3021e 0x15a631e86350f1e 0xfdc20488c11395) (w 0x15a62b480bb0c6a 0x6f431d84d10b21 0x18d43c7864115c6 0x1d8a2b7c0bb0c6e))) (q (q (w 0x146c2b4c56f0ad2 0x190c23183308adf 0x15bc05d8635074a 0x19042b4841b0177) (w 0x18d40de878f15c6 0x106e2688784837b 0x6dc231c4d10dbd 0x15be211841f0f1e)) (q (w 0x1c5403c8a650ead 0x15e62b7839f066e 0x16da27dc4fb0c6d 0x15fe2b7833706ae) (w 0x187c36a8a470c75 0x15fe13c857e8b0b 0x160436884fb0c35 0x13ec268858489f7))))) (q (q (q (q (w 0x28bc2c48427082e 0x1741c783690e2a 0x15fc2b7839f072a 0x1e3413a44fb84f2) (w 0xcdc1cf8a2f09f6 0x9e438a856f0af2 0x205a13ac4270afe 0x133c35044fb8006)) (q (w 0x42c209456f8d46 0x104608484108af3 0x9f6080827d01f5 0x40e16e810305b1) (w 0x60c0c38c73048d 0x4245b986128aff 0x109c30c878e8b0b 0x2c742c2869a8b23))) (q (q (w 0x12dc4aa83b48b0b 0x164e0af85dc876b 0xccc19a851912ad 0x18ec0ac861e8a33) (w 0x2a5c5cc84b48b2f 0x7b4097884b0092 0x15d426189b50a32 0x4be0c2852105f2)) (q (w 0x130c097852b0931 0x4be17c89b50aea 0x9d425ac0c5026d 0x4be293812f0a56) (w 0x146631f83f10bdd 0xff61fe84030c51 0x1921efc33907bd 0xa427d40658852)))) (q (q (q (w 0x100e043821d1442 0x24da214c10f0875 0x1afc11f44fb923a 0x1d1c50245ab8496) (w 0x64426c84648b73 0x6ee0dd83668b7b 0xd9e2f2815f0c75 0x57c2e485df06b5)) (q (w 0xeec2c145df82ba 0x142412884fc8b07 0x17ce1d3864289fb 0x1d0a314c1110829) (w 0x2145bb464d81d2 0x180426a85fe8c9f 0x89403180168ca3 0x1b1c18c86048ca7))) (q (q (w 0xbc430d43198c7a 0x128455546698dea 0xdc418788f7000e 0xccc1a383a1149a) (w 0x149c4398b210006 0x19b629581b908ae 0x6e43368521091d 0x204404541b98a56)) (q (w 0x314290848f18ba 0x123e29380190092 0x1c4c2488b031295 0x149c00c8049018a) (w 0x19b6001852b0a42 0x19b40428a17028d 0x19b62958527018a 0x25c42ff835b0c35)))))) (q (q (q (q (q (w 0x190c3b7466f8866 0x84270829f16c2 0xe941ca88f7003e 0x123c18789b308ae) (w 0x149c29588730372 0x13643f541b98cda 0x19c636086c70d96 0x19ee4b787eb0db5)) (q (w 0x19ec36b85450825 0x25c437a45458032 0x1bc4379861b0cf7 0x19c42a284d90da2) (w 0xb5443f84ad06d2 0x21cc3268105022e 0x193c0a385270a56 0x14442ff4545818a))) (q (q (w 0x10cc338c3a50c36 0x6e41a3897e8cfb 0x21cc247866d1366 0x6e622b85270a56) (w 0xd1e02480c50115 0xa6a247c5930c65 0x6402480c50c9e 0x18ea14dc52b0a4e)) (q (w 0x22a2c9c5e500c6 0x6402480c50536 0xe5214dc5270a56 0x19b600f8027074a) (w 0xe9414d46bb8536 0x1bd433786368d97 0x1b0437886f30fce 0x31409b84d90da2)))) (q (q (q (w 0x1afc14f85450a4e 0x8fc1b885210352 0x139c0f68377103a 0x1b2c01184ed0afe) (w 0xc06281470d76 0x6a614d81b90a56 0x22ac1d2874f0045 0xa6c042864f0a56)) (q (w 0x135453640238352 0x259c1c382f516f6 0x24f20dcc0c5088a 0x8c0dc857f189e) (w 0x22ac29585270032 0x86c11b87710392 0x6a432780850336 0x259a011c5210536))) (q (q (w 0x8a0d4c4991886 0x57431f41b9874e 0x641a341ed8c0e 0x22ac5f7429b8a4e) (w 0x6e414d802300e6 0x14441b9805a8373 0x1cc00183a912a2 0x22c01181b90056)) (q (w 0x31402485270032 0x14ac0d441b98a56 0x6e40cd87551402 0x1484062802300e6) (w 0x6a61f789f48047 0x18243208b831219 0xa6e00f88508373 0x7de31b81f70da1))))) (q (q (q (q (w 0x3132133c52704cd 0x99c14f434790de 0xdce293801884cf 0xe1e2fd854f0c11) (w 0x11161b789d10955 0x63e001807f031d 0x12ae31a81590c31 0x1cc015816b012d)) (q (w 0x134c2624073874e 0x65430b81470a9e 0x15f45438895018a 0x1316305858d0c32) (w 0x14465028a57143d 0x18922a2c181118d 0x14a430d457f93ae 0x13f430b458d89a2))) (q (q (w 0x14ac30d44fd8c2a 0x184c27e861109a2 0x250c4e9850e89fb 0x74416c8b6d1486) (w 0x19be60184a68c9f 0x185c284854b0b45 0x744327866f0882 0x18742c6861509fa)) (q (w 0x127c26984cf0c1e 0x11062af862309b6 0x188426885230c35 0x39c306449f8882) (w 0x307c0eb44fd81d6 0xdb425c806109d6 0x4a030c39b17aa 0x14a411141d78a3e)))) (q (w 0x1a9c50e86fa8b1b 0x183e03f860c8b47 0x744337894316d9 0x20403d85c08c2b) (w 0x1aee25088de8c9f 0x2cba365c0490529 0x19e426c86f1055a 0xd9b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,14362787926),(10,15704932475),(11,21269879245223012554406362475783249934),(12,1982587),(14,14361845782),(17,117660295028871),(22,132505983983792),(23,8892357563211104788655),(26,14362820694),(30,16175038609),(31,1139543210836074669),(33,111611974123661),(36,129),(41,16241279009),(44,66498447197157976588845200),(45,62871669594184056575180936),(48,1085496716571394186),(50,1139544310683238557),(52,1058449279075737739),(53,1080966727188471920),(55,96218407903247),(56,6899870500373311791134),(57,125354594410631),(68,133049497796670),(69,8855473078960982540350),(70,114910240563337),(72,1135040157205880856),(76,1049465169229701254),(78,6936818032266620067982),(79,68915745429563624255717533),(80,282270278373146871828672757766),(81,463901001410535466),(93,1085489019654225950),(95,65289853400927223210492040),(96,14362001441),(97,995394484165582994),(98,63),(103,117570471175457090184601610),(104,136904500183244),(106,819738701105192983),(108,85772108693537),(110,136904499765393),(118,126458199761035),(119,963870386017198219),(120,70376932360254),(123,8188207151),(129,6936818038314202529935),(134,1002758937318736161087940681743),(135,125359158263965),(150,74960115971429625296576538),(151,139100771770541),(154,8928922272640055427186),(155,16241246270),(160,279240771163602966),(161,279240771163602958),(162,279240771163570190),(163,11677450286),(165,517946946456313882),(180,32039338462682140754927626),(181,125356205088913),(182,15705383113),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,1022419930287661190),(187,963870937316548747),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,8188182575),(199,1035930730847658123),(202,125356070871185),(204,1062978719843836079),(208,119309226336310),(209,467997858884264306003884032134),(210,1035927981128999046),(211,73145878858448118838509682),(212,8006404891980710797337),(213,101716571013289),(215,9335137998015349202993),(219,1080980472493310064),(220,623978000680299481416920973344),(221,128102769434758),(222,121509457936414),(224,8929043873676674129934),(225,34760712756848120325087279),(226,9003105606939358675099),(227,391830761847857166),(229,1058442681200779430),(234,1121512867662897206),(235,16711598166),(236,1053937981860438154),(237,1053944578930204810),(238,12549873719),(239,67077793103919),(242,63229301448766),(243,1116994972370288697),(246,1116979579208007713),(248,16175136944),(251,69519064361974502238052384),(252,2287648496958975426575),(253,549472143847866410),(257,576523981403512891),(258,8928940288138948984946),(259,132505715474608),(260,819742001720664094),(261,4766938248330156740082952647827598),(263,75264635367615354770325688),(265,8929305058261913165856),(267,337600155745887182784435654594837435768974),(272,11208482951),(273,963870386419859479),(276,1134992876326314011),(277,1085496167621124304),(278,72846340961487379557114022),(285,11745353875),(286,132505983885488),(288,71032878431571747420618887),(289,1058446529491361943),(290,4280162589091381600311),(293,1139543212648169648),(294,16711975069),(295,136904500289693),(297,56523849896099208473297038),(298,8634112175920763240648),(303,4612231017210057261081),(304,74960116115567355374305312),(305,837769598330101906),(306,1089971177462849682),(307,56221839838157080735432850),(310,1139540460647653546),(311,128653464657950),(314,139103657762927),(316,2072817),(318,972877035583225992),(319,626472621396763309622911492248),(320,8855270421928506237040),(321,9335142501614775640217),(322,72846414757473075223462057),(323,1058471271322017995),(325,1040427732599685255),(326,138549069201438),(330,8590934126),(331,125358755258513),(332,9335142475223409205418),(333,13959880839),(337,76473487166040116714340466),(343,1080966172666748955),(344,1116994974383554617),(345,139104597278893),(346,1058470170803470504),(348,1058472370631721099),(349,1049465171377447046),(350,623996742093032377854448730280),(351,4464630029828476837910),(353,15302590621),(356,132506923630797),(357,4501523500931586908186),(358,963870381855465495),(359,467997858736663329067597193352),(360,842260551895662620),(374,1116992773749678110),(375,121509995192518),(384,69519064343934264601337886),(389,74960116079538558221017120),(390,67078330368062),(391,1085496717980688557),(392,71335294376443485124878506),(393,409860003831472142),(395,247715573772009494),(396,8929187988867300343834),(397,9298244509318241820880),(399,1121528813669032093),(408,9150670557827942711496),(419,74962293200719308780110022),(420,7969961829224621981831),(421,8892384612848831692976),(424,70730646913609444308893830),(425,13490135185),(426,132506990485703),(429,132506453254297),(435,1080950781652107297),(437,1139536064882999453),(441,1499259),(444,1135037413930541228),(445,1117025214175879373),(446,1085497268072161425),(449,1085494517279613073),(451,138548666654744),(454,124807925784691),(456,9150670557278052778199),(460,100067303481398),(462,125358554357905),(465,1058448728514674830),(469,74962403921718345767469234),(470,13758603409),(471,626470506366937860168507170961),(472,463901001343385614),(473,4612203982416274448413),(474,9335147008513407549609),(476,1117024661197946937),(478,16242262243),(481,121510397894802),(482,118211728793746),(483,96217939026059),(484,119311374639250),(487,1026941675279843481),(489,9335169526511544410281),(490,70730646913596251310211206),(493,1035947225669755014),(494,1035945575999684808),(495,9187564045425471832269),(496,48384350765126),(497,48384350765078),(498,48384350666774),(499,47834259308566),(500,71031291772857638706069642),(506,1139536064883138775),(510,1121525515134116054),(511,73148682898672905106964619),(512,13557293201),(513,8634112154477668941983),(516,125359158403281),(517,517946396431851546),(519,7489927596308710514775),(520,4501419935184130924573),(521,549489738181591066),(522,549489187821797402),(524,1769617),(525,1035907086716624945),(532,125358285848733),(533,4243142982560129671193),(535,7674363499203963584599),(536,118209245339783),(537,544983389170819097),(544,74959156763271189135605788),(545,8855279414832968810608),(546,129758144364683),(547,409860003831472150),(548,549505682576826430),(549,15705358563),(550,1859799),(551,1135032461094518929),(552,68723436617776),(553,752184154858643506),(559,1974501),(560,7896026148918587023386),(561,126459206049903),(565,34088887386144),(567,8892380109248801398926),(570,133056142303399),(571,109413622153383),(573,1135037413930401981),(574,127005338452103),(575,129207784546474),(576,86865445584928),(578,644048833722179610),(580,138550948626493),(581,1139544311152943261),(582,70730683680983608022089863),(583,86871083008033),(584,1117020816129196200),(585,1117024664621220008),(587,16711360657),(588,131957100691567),(589,1094506661450473502),(590,125358822367377),(591,74959156763270089489760284),(594,16174637195),(597,125904685858849),(600,85771570913305),(601,1761403),(602,1982574),(606,1058448728514699406),(610,711654510615076892),(611,1040418383730794526),(612,4722911452513444487200),(613,95665699823678),(614,15503638614),(623,9335137963375833579550),(628,8892389116447317942431),(633,131953878589552),(635,15705350267),(637,114359880827019),(638,9150553421901131235448),(639,9335169526511208628397),(643,1085494515534741673),(645,936857586023915691),(647,806240551976616082),(648,76170997447705630625464474),(651,9150688575525389566132),(652,9150296712869919252510),(664,544983388365709337),(666,1080947483117223969),(667,1085492869287567564),(669,1139543212648333516),(670,1135039062928752751),(671,1116992773615460380),(673,68727060938811),(674,131953543487632),(675,1089973376619864118),(676,8892375604000712237256),(681,2039931),(682,12483256440),(685,138554170097787),(688,9298240006262598221958),(690,544969643799273504),(691,1116979579207491614),(692,1089992619281596446),(693,127005405601927),(695,1080992565912526906),(700,4501419935183594283037),(702,86871888756769),(703,76168082564871418391527452),(705,4243165518152532975647),(706,837756402578743323),(707,6715177859310191861792),(709,86871888314401),(710,1040431580085157911),(711,1053969871657287846),(712,139103053611036),(713,8855148803294063091727),(715,1080950782457413665),(717,15302623385),(718,571996610170284746407102693518),(719,1089998111067545655),(720,14315123789751604543522),(721,9150639005135713271921),(722,6973711533059362496566),(723,56523997470041351514079371),(724,7342623892687260213382),(725,76473450479729096623751312),(726,132506990280849),(727,9335137998013403193519),(728,576493191654793245),(729,80273610948675),(730,414381198463688733),(731,16980410584),(732,73450914353572713774268550),(733,16175038680),(734,463924642386993199),(735,1035908187906162790),(736,1089951383434608754),(737,222108463186019),(738,1080944184179867760),(739,702641815480746012),(744,391843406298734618),(745,1085492869354684573),(749,129207784300683),(751,1085453831523016735),(760,684627416971264024),(761,1745041),(764,7896057746692873887830),(774,1116972981198831736),(775,9150373270768673931384),(778,9298240006267967332527),(787,1053922586415644778),(788,4501415426636164587551),(801,1745104),(803,599232799203086725202068299808),(804,837749804301860922),(805,846779546028187787),(806,100615985512583),(807,8929012349031186292850),(808,1053968766843346968),(809,2596420806301637270197061332230161),(810,3357573164031870754841),(812,599232799203086725201732698144),(813,1139547061408899277),(815,8633918500242373894287),(816,1117021364811333784),(817,9298001285247925452954),(818,1135006073687965820),(820,1135033560404377661),(822,16174473351),(823,9298240006267967348906),(824,1085493960878817304),(825,16980312221),(826,125359090770065),(827,391858252256043039),(829,76170812682994328076509213),(830,596756616634752614512885751836),(833,599219199820696807733807415328),(844,9150548933144977547322),(861,1085497818096386219),(862,9335142498862103412847),(863,1139543212648169641),(869,999534),(870,8929007820690197782553),(885,139103523504273),(886,977328953398583327),(901,131953073455153),(902,1035906536960811024),(903,60480119693379),(906,131956831797359),(907,576491541783379985),(908,1058442130840871051),(912,8855279415932480438384),(913,12215238702),(914,17594266599438),(915,576527830096863294),(916,66524144877606),(917,1139513522210095258),(918,96218677321867),(919,16980246685),(920,544997681010171936),(921,1080949679992578107),(922,8892393607397661696032),(924,10671562887),(925,15704998011),(926,12214329398),(927,76169041809058652980764698),(928,1089933785812090905),(929,87421510402183),(931,1094477525801844870),(932,13288743054),(935,623996742093032377856596467912),(938,8670811983992216232071),(940,1139543212648366288),(941,16175169768),(942,1139543212648317130),(944,96768768565387),(945,1974488),(946,1139513522008596634),(947,118208171548814),(948,118208171557017),(949,136905372278929),(950,11745353882),(952,96218677297287),(953,118208171556999),(956,576493741612072992),(957,139104396017880),(958,70376932360251),(960,16912957563),(963,1058471271322018000),(965,1802445),(966,16980410521),(967,139103523545288),(969,131948845293658),(970,136905372762332),(972,102815008792726),(973,576490992094674969),(975,15302557905),(976,16175112241),(978,16980418780),(980,10671595659),(981,12550660235),(982,100065826799670),(984,136351656902713),(985,3357699264821437128733),(986,576493191654801437),(987,4612235524110098858013),(988,96217939001483),(989,87421510426771),(990,102815008759955),(991,842260551895662682),(992,1058448728581857446),(993,788217356300238987),(994,842269348257251467),(995,138553297805468),(998,96217939001494),(1000,824254950418817166),(1001,118211460276366),(1002,4501523518525920698394),(1003,138552491868272),(1004,13758750879),(1005,1026937277233299654),(1006,1026919683100868776),(1008,1080992564033478686),(1009,1040432130981970062),(1010,1035891143059628115),(1013,68727195156542),(1014,1035930179346415677),(1015,1089973374874959933),(1016,139104395927753),(1017,968361341193633816),(1018,74960116115567355374207008),(1024,1026919682631098536),(1025,846779546565255338),(1026,139103993176234),(1027,131957100232815),(1028,1135039063264714891),(1029,563016481593032760),(1030,127007552815239),(1034,1053951176201199754),(1035,128656149168266),(1037,102265051635847),(1040,5387097863744825597977),(1041,131949046661206),(1042,1135037413930401964),(1043,7651246166),(1044,68915671611059932532818076),(1047,72846488431799445792153632),(1048,8929066404873044705419),(1049,128101225758776),(1051,1085495067169652879),(1052,9298275992726473170974),(1053,752161617823416390),(1055,136354944974934),(1057,16710942806),(1058,4464503913093844484121),(1061,16242262139),(1062,806178421851078678),(1063,8412526041763293757582),(1065,127007552954503),(1068,8633913992245169733770),(1070,797207506949996576),(1072,463901001410535438),(1073,8486322025257252348046),(1074,136349642858551),(1076,544983387359035423),(1079,132506453704913),(1081,16242229475),(1082,10671538311),(1083,129207784136843),(1086,66524144861216),(1087,1139543212648317098),(1089,76473192207308664451236044),(1090,1058448728581857422),(1091,517946396499173414),(1093,4501523521823851372599),(1096,7932942212247070113825),(1097,86871888822305),(1098,1134992876326101023),(1099,1117027414004408500),(1101,544965794837291033),(1102,517946396499173398),(1104,9150287688078612226075),(1105,103915594293390),(1106,96218677321870),(1108,8633913992245169840270),(1109,132504641192071),(1111,7896026202252887867535),(1112,1085497268072218825),(1115,118210050646163),(1118,9150634513634136809631),(1119,1089970077414260850),(1120,1026942225639629000),(1121,131951059410991),(1122,114362766712991),(1125,125354862911633),(1126,1116992772810154000),(1127,125358889951436),(1128,16175169712),(1129,136904500256972),(1130,72846451628415734097707150),(1131,4612235524110098907218),(1132,125358755676364),(1133,8633918497494601515146),(1134,111063963394207),(1135,16174891206),(1136,6899875013319594303622),(1139,136353804820632),(1142,1802441),(1143,139104060383445),(1148,14430109849),(1149,4722929492202801815581),(1150,576527829693874223),(1151,842269349062525062),(1152,96217066496030),(1153,67623992098848),(1154,56523739193092021818949664),(1155,109412078436487),(1156,6715263390866586460175),(1157,6715398548333900587023),(1158,3210012709596625584153),(1159,4612235507613666000927),(1160,544969643799281696),(1162,125358889861273),(1164,134702725243050),(1165,1080990366889271354),(1166,13959913611),(1167,15906570445),(1168,139103993348301),(1169,114362498146449),(1171,68723436552224),(1173,96217938968603),(1176,16980582628),(1177,544997684231815238),(1178,2287607951916737445905),(1180,562999985160208413),(1181,1058472370632261837),(1183,576529479162880062),(1186,4612231017210325721117),(1190,4722911482202070376473),(1191,128656820764870),(1193,623996742093032377856596476104),(1194,139104530301141),(1197,66498742214450520209424524),(1202,391843406298734606),(1203,8188182590),(1204,1974492),(1205,594275901000535908575720235037),(1206,8855473083357954695207),(1207,4501523517975896342554),(1208,563016481593057309),(1210,1139544860908806301),(1211,1085486268056567841),(1213,792729753094414482),(1218,4381495706021261461097490666356870),(1219,1080949679992332315),(1221,562999986703556637),(1222,1139543212648267957),(1223,1139540462862213293),(1225,71032730677460326759514268),(1229,8929066404872709161106),(1233,132506453770452),(1235,132506453770455),(1236,1135039612953878729),(1237,139104396075209),(1238,16980517080),(1241,132506923581645),(1244,8929070911221921120426),(1245,797232803033186448),(1250,10671571089),(1251,8412526042313250930856),(1252,74960116142588953004081182),(1253,1035947225669828810),(1254,86869069840414),(1255,576523981403512894),(1258,64383048328715367900954771),(1260,563017031751680062),(1261,34088887451680),(1263,9335137998015148269772),(1264,13288857739),(1265,70376462598203),(1266,9298244509318241714379),(1267,1094477525197996179),(1268,138550679920694),(1269,806211411226935378),(1270,76473450479738993033724076),(1271,810742502202212376),(1273,517963990832963606),(1275,128655075270710),(1276,100615985512595),(1281,1139543211641249949),(1282,1058448728716075162),(1283,52896777140706607632973856),(1285,1026939476256555165),(1286,14905419600110645796898),(1287,102816485294234),(1288,9150404814659709632569),(1290,9297969755651815989363),(1292,1121528814205870288),(1293,1049465718582927530),(1295,1058449279075868826),(1296,8486322025257252274310),(1298,837768498281513018),(1299,549471592951029786),(1303,114362498277535),(1304,896312544523829383),(1307,1802385),(1308,1094478076094660755),(1309,102265185591326),(1311,1049453075944235176),(1312,1040428282691272873),(1313,103366643761299),(1314,7969804172997873025160),(1315,3357586662186302021646),(1316,118211459817607),(1318,132504708784326),(1319,1103514961828012178),(1320,6309335972843526832202),(1321,103366643671197),(1323,1135011021960085660),(1324,1135011021960126620),(1325,98416425255046),(1326,752135226322731030),(1327,788217355763269766),(1330,1026942225639669902),(1332,576493191117905937),(1336,96217938993287),(1338,576490992094666777),(1339,797207511177846816),(1341,846779546028318867),(1344,5276178666734030675997),(1346,1135039612953632910),(1347,139103522988177),(1348,125359158395037),(1351,125358889476249),(1352,125359158329486),(1354,846779546095444138),(1356,576527829694210110),(1361,118208171581587),(1362,9298244509318241452204),(1363,842260551761551502),(1364,86871888846983),(1365,102816753819818),(1367,6862977020473640075402),(1368,1139539913509134509),(1369,1139539913509036205),(1371,842269349196808334),(1373,1139513522210095274),(1377,16913080476),(1378,1058470170803527855),(1380,91819892392071),(1381,8670811983991746445447),(1382,64684246675877801038110802),(1384,623994626140594960057253593254),(1385,810742502202146832),(1387,977344347165614102),(1388,96768768532615),(1389,8892141388779454971934),(1390,824252750724522122),(1391,1085496717980590253),(1392,138549069307934),(1397,1139547611097497821),(1398,83568655515672),(1399,9150548930945954291766),(1400,6973711525362110013470),(1401,1117024664621293736),(1403,549472143847800858),(1404,1139544862318485692),(1405,128658296397871),(1406,1089933785946120219),(1407,16174882969),(1408,810742502202245148),(1409,128104850071694),(1413,125359091294423),(1414,9335156008563756302517),(1415,62126165450784),(1419,72846488431799445792161824),(1420,1139514620849135674),(1421,128106460790951),(1426,576493740873867296),(1427,100615985537171),(1430,62869382044766838754787354),(1433,100615985512601),(1435,96217938968721),(1439,128655343706227),(1440,963853886832238615),(1442,1116991675178483832),(1443,824246153319178382),(1445,109407313256470),(1446,711654513434615946),(1447,138548129783824),(1448,576493741343498265),(1449,8486322025807343861928),(1450,9298244509318241558704),(1451,9335169527061702738093),(1452,1026942225639727261),(1453,8597218666330316988586),(1455,124806650757288),(1456,8412557571359201657000),(1457,1026919682631073959),(1459,1116978477884440669),(1461,7490224873471770607772),(1462,1058449279075877039),(1468,136355146326136),(1469,1035926881885814886),(1471,132506721845393),(1472,391843957598109727),(1473,1135009369000501275),(1475,4722875423716425531439),(1476,98414411309094),(1477,36573806464468972835561497),(1479,138553901146214),(1480,2287535890473804767246),(1481,1294399),(1482,576491541783322641),(1485,1035914785915191329),(1486,9150688561780017922200),(1488,73146432130146144218251281),(1490,644064778452729887),(1492,15368953979),(1493,16241868923),(1499,102815008792721),(1500,102264782938136),(1502,96217939001489),(1504,96768768688267),(1505,87421711687819),(1507,97315168149536),(1509,68723436617760),(1511,102266796204086),(1513,1058470170803527819),(1514,132506923409578),(1516,563016477834666016),(1521,102264246067216),(1524,131953677680751),(1525,544969643463671840),(1527,1117010369292337304),(1528,125359091286228),(1529,71032878246906568029356166),(1532,1026941675816779921),(1533,12282224775),(1534,837755300987248698),(1536,4464630029828477083673),(1538,8634040080387332194393),(1539,1035913683047768091),(1542,842273747645841542),(1543,1089999768120082543),(1544,1135035764393869423),(1545,1058472370631991435),(1546,1053968769125048378),(1547,128658296397914),(1548,8633724803119682150415),(1550,71031291772843339081515040),(1551,8707921663066107158703),(1552,126456320450662),(1553,1080966173405634672),(1554,1116994970424639603),(1555,86871888060443),(1557,1117024664419237999),(1558,576523981604741182),(1560,594257163425198727807384281120),(1561,5608467799828595679289),(1562,8855473063568490938479),(1563,139100771573917),(1564,6936818045460759527558),(1565,9335137998015148032176),(1567,129206576095371),(1568,71031291808897980798419078),(1569,15704973435),(1570,7932924206644854997131),(1572,9150427321111833264248),(1573,8634112134683976319087),(1574,9150670556728431083718),(1576,1085468127255675049),(1577,76473450479738993235148974),(1578,1053968767246000158),(1580,132506922918027),(1581,563017027590373402),(1583,136905037275306),(1584,1080957379728769073),(1586,7489927596308643373082),(1590,9335137995266369200343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179c0b380491741 0xdcc07846df8c0a 0x1b7c15386cd0d22 0x1b363028049018a) (w 0x1b7e02480c5064d 0x81c3b146f780a6 0xedc37b821f040f 0x14c33c82130d9a)) (q (w 0x84c15387408427 0x5ac01642138c0a 0x12a2366c6750832 0x12e40da84691376) (w 0xb446087db0a92 0x10f457f8643122a 0x136437886cd074a 0x134c37f84d70df2))) (q (q (w 0x11a637382130cf2 0xe1424381eb047d 0x12e4164836d09d6 0x1b3423485bb122a) (w 0x1be437f86f1074a 0x1b9c26b84d309b2 0x7ae25a82130cf2 0x16aa109c52b0d21)) (q (w 0x92e25b824b131e 0xfe2d5803f16ad 0xb2602480c50649 0x27820d3c205034d) (w 0x8162ed871908ea 0x7ac538823b0b82 0x2f0c03487ee864b 0x82c46e406985c2)))) (q (q (q (w 0x3c426886f1145e 0x943aa821d1756 0x1a42e08ad9004e 0x2ef402481510152) (w 0x1bfc0f580c500ea 0x3a43cd869080d3 0x179c37f822f0b32 0x1d411d85c080eb)) (q (w 0x44c327407583d6 0x1fbc03a8151029a 0x170203ac05303d6 0x287c08e864f1596) (w 0x1a4170807503d6 0x7ac10283250c0a 0x4416280a080d3 0xe5c251859c8023))) (q (q (w 0xd3c0cf847d101a 0x4203ac0850ad6 0x3d4147803b04e2 0x1ad40e085d101e6) (w 0x1a440698053018a 0x1a441f882ab0c7a 0x443c686048023 0x1474382852b104e)) (q (w 0x1bfc37384d10de2 0x165414a401180d2 0x1bfc28e87050032 0x1c9c37f40118022) (w 0x29c41e381a680d3 0x8dc11640f383d6 0xe8a07ac487032e 0x1c120d3c025003e))))) (q (q (q (q (w 0x81628e86910992 0x1bfc07a8233117d 0x7ac1de86f9099e 0x8b62398ade8417) (w 0xe940f884831179 0x42e08586d684e3 0x78401c805102d1 0xe60958af70826)) (q (w 0xa8a028c1d11231 0x154462d412b85ea 0x786062885c82d3 0xe94138834b0631) (w 0x1b9c61d835b181e 0x9c617087ef03d6 0x21bc1b585150aed 0x196434842a38742))) (q (q (w 0x138c15142ab8a56 0x8dc11988bf0dce 0x20bc34842a383d6 0x303c289852b0e0a) (w 0xb16062898d0aee 0x22c41aa850b0d79 0x22fc37382c506d6 0xb160f582370466)) (q (w 0xb1425b82ab181d 0x9c410f87ef0546 0xb040628af705c2 0x1243be81690e0e) (w 0x134414a42718032 0xa62151c6ff0de2 0x1a92155c1c9025e 0x7ac0df81d102d2)))) (q (q (q (w 0xe5c027881682d3 0x30745e586a4858b 0xc6602981eb018a 0x2c6c1ca43258552) (w 0x11d4256434b8436 0x42c138436b91ba 0x13b2138c1bf00a6 0x26441b434b8696)) (q (w 0x1f044428ac50042 0x26606281428043 0x29320a1cafd0c79 0x20bc3824385868a) (w 0x11a622e88268743 0x4402980c50991 0x1c142ca852b0d22 0x1c12008c6ff0a3a))) (q (q (w 0x1c1c28e8475864a 0x14ac34880110092 0x2db410f8bea8023 0x120e0f58053018a) (w 0x4ac38380490649 0x141c38286910906 0x7ac0e8851d0a56 0x196c29d412b8022)) (q (w 0x14c0628646864b 0x14ac348804905c2 0x8540ce82048907 0xbac0248053018a) (w 0x30ec31086a50e0e 0x120c008812b0dce 0x42c0b4419d83d6 0x1b9c61d8707033a)))))) (q (q (q (q (q (w 0x120c09586a50022 0x9c4352410b8c42 0x81628e8324833b 0x42c10f80490d05) (w 0x42e0958053018a 0x2342016c02d0ba5 0xedc02c82718976 0x10ec21c833907a2)) (q (w 0x44373802d1346 0x1c1c5e3810b0906 0x4ac3528053040a 0x2d42008c0110dce) (w 0x7e443e402d8092 0x1a440e080d30552 0x31409d846900a6 0x16628e87050a56))) (q (q (w 0x53c0f587610269 0x16431e821102a2 0x1fba085c1eb033e 0x33430287bd01e6) (w 0x86432782910646 0x14c062818d0216 0x167c024846903d6 0x86a079c0590c7a)) (q (w 0x18f40f580f3010e 0xe8202cc21300b2 0x9e421d851d06f2 0x82c37f8185074a) (w 0x1be402980c5099e 0x14ac34880590022 0x44425804901e2 0x23140a14011818a)))) (q (q (q (w 0x1bfc1d281eb0942 0x303c0b486f109a2 0x282a02cc7070022 0x18841aa82170a82) (w 0x307c106819d072a 0x1b9c02c84eb09ce 0x1bfc1d28c0f03d6 0x1a9400886f109a2)) (q (w 0x14c0f084ea80b3 0x134437f83a50af6 0x3ce00886f1096a 0x13b2085c4e116b5) (w 0x7ac144810b14ee 0x1bc426886ff074a 0x164079857b0022 0x1a9425a870705d2))) (q (q (w 0x83c23a405980a6 0x8dc45f80511556 0x664187810b0042 0x1b9c383805903a2) (w 0x15ec144887303d6 0x12d426886ff181e 0x22fa028c0110de2 0x9d4559898d0d7e)) (q (w 0x134437f83a500a2 0x1bc40f584b5181e 0x1a2028c01110e6 0x1bc4062837304f2) (w 0x14434880490022 0xccc260833080a3 0x12400882a280b3 0x24ec60740f38032))))) (q (q (q (q (w 0xfdc25a812b8022 0xc6209ac6e711a6 0x4ac48a8605055a 0x1c140788c0f0722) (w 0x31437380f3026a 0x14438380490022 0x71c31e40518032 0x1814363805d010e)) (q (w 0xdec48a88cf1522 0x7ac00880530dce 0x4ac078405180a2 0x1b9c02880d107ee) (w 0x1a400c8049018a 0x12400886f1018a 0xe9407940518032 0x1bc4034876300a2))) (q (q (w 0x6406280490022 0x1462fe87868023 0x165430084d50529 0x181c2fe8c6d0c06) (w 0x14e25985ff07ee 0x14c304854d13b1 0x17fc30084d5018a 0x14e29483f70c0e)) (q (w 0x14a034c5250021 0xfcc2fe879f00a2 0x14e20e857880a3 0x3ce1ec830915d9) (w 0x4da095c0510ec5 0x14a42ff84d10a4a 0x3ce079812b0c06 0x982095c6731125)))) (q (q (q (w 0x148c00841358092 0x50e28d8010826f 0x94444381f503f5 0x180c066868e82d3) (w 0x7064f986d8833b 0xeec2fd83f10db1 0x71e1a083e507ce 0x2be0578501149d)) (q (w 0x7863bd83f5134d 0xc5a0f5c0c901e5 0xe9410341f58212 0x7ee1d2839283f3) (w 0x124419a8359068d 0x7ae0f58b40840b 0x10b2105c37711bd 0x113c51b833b067a))) (q (q (w 0x2140e882c4841f 0x212c54c4213869a 0x12429280c50df6 0x138c3938700842f) (w 0x149410b81990032 0x1bcc109897b089a 0x2141ca8005018a 0x21d2109c049069a)) (q (w 0x14001812509fa 0x85e26a8966824b 0x1212092c2130249 0x281c31f8213818a) (w 0x290c1708049018a 0x17a210cc11d020a 0x5540ab8607032a 0x8640aac6230dd2))))))) (q (q (q (q (q (q (w 0x86608c811d0c7e 0x5dc36481550259 0x1834294863f0236 0x5de082847d1892) (w 0x3b430680230259 0x4b60bb810507b2 0x21cc4e78ac50df5 0x1340c785270022)) (q (w 0x98602486f3018a 0x1834092812d0d91 0x18fa092c17704c2 0x31402e8087028a) (w 0xb840628a06825b 0x23520bbc12d0092 0x134437d87011006 0x1f8c37986e909aa))) (q (q (w 0x5dc1b980c501e2 0x97416b42618092 0x1fc042860d0432 0x87203fc17704c2) (w 0x1a4c062812d14ba 0x5dc16b824900fe 0x31442682d884c3 0x63403f869302ee)) (q (w 0x1dc4307821c80ff 0x1fe130821900fe 0x21c31f815f0259 0x4b645280790bd2) (w 0x31437984d10111 0x85411b870113ce 0x1cb4042860d0432 0x20fa044c049114a)))) (q (q (q (w 0x224295869301a6 0x2294043863f025a 0x32416786068113 0x290c16f82490526) (w 0x634043863f018a 0x2143068219035a 0x64c349872d114a 0x34c36440898112)) (q (w 0x2d4c0aa852900fe 0x1f340f482f70c7e 0x97452d8b450d26 0x86452182df141e) (w 0x1fe04480050012 0x228c5e0808502f5 0x283c16e8b4503d2 0x492096c07f0112))) (q (q (w 0x7a45a282f302aa 0x5de03f897b0112 0x7b210cc07f0249 0x1834012801b01f2) (w 0x9dc10c81550c96 0x4ec0448b4504e6 0x4b40bb82d90a1e 0x57c092408980fe)) (q (w 0x25ec04482310bd2 0x872044c07f025a 0x18fc4808c490442 0x1fe03f812d0112) (w 0x226384854f0db1 0x42092c1d100fd 0x108c441412d93ce 0x15f424b889282ab))))) (q (q (q (q (w 0x2a1c57080f082ef 0x15f42558b930936 0x3c210cc0491126 0x153c0ac8597093e) (w 0x2a1c44a858b0092 0x15f42558b930432 0x13aa078c1771126 0x25dc48a838102d6)) (q (w 0xedc44984ab0cea 0x24fa078c57d01e2 0x57c2f042198092 0x8c60248b868443) (w 0x9862e6815d0b91 0x9840b3815f0bdd 0x9ce174814a84c3 0x72a13bc3bb11ad))) (q (q (w 0x1243be41cb8466 0xa8e18a8966852b 0x42167c04913c5 0x96c00842d78a4e) (w 0xbae282801084b7 0xef218ac7470021 0x140c008431789e2 0xc8e02483268633)) (q (w 0x992190c0490641 0x1434008426589e2 0xc9e0248538864b 0x158a199c4f10781) (w 0x13c429743358092 0xcee02487788673 0x225a1a3c4f110e5 0x2554008435589e2)))) (q (q (q (w 0xde6024894c86ef 0x20c21c0c04911f5 0x124534439189e2 0xef627885168743) (w 0x273a0e2c1c50021 0x28e400843c18092 0xfd62788b5687a3 0x42101c0490405)) (q (w 0x1244e4441d8936 0x11d6024871688d3 0x1fd2241c0491649 0x12448244858092) (w 0x1246278865a890f 0x30b200bc049002d 0x13c44dc44978092 0x127e0248a748937))) (q (q (w 0x2e521d5c3ab0021 0x1242d844a98092 0x12d602487b48957 0xffa185c0490615) (w 0x13c400c43ff89e2 0x1326278899a8033 0xa0a270c4f11095 0x13c4048428389e2)) (q (w 0xa6627882988123 0x421dac3b50021 0x13c42a3448b8916 0x1406278856889fb) (w 0x194a032c0650021 0x12404545038092 0xfe278803e8117 0x23f2282c5b90021)))))) (q (q (q (q (q (w 0x13c415540498092 0xdae278836a8557 0x1552008c0f10021 0x1a8a078cbcf0552) (w 0x118c19f44f18e66 0x126415a836d036e 0x47408f8a5e836f 0x10c452f44638862)) (q (w 0xa9c4ed4431916e 0x1f1403d85a68a17 0x10c62318431188a 0xc03d81d31441) (w 0x143608a87c288c7 0x2c32289c01912cd 0x6242ba85730982 0x162426b81468a2b))) (q (q (w 0x146e06281468a2f 0x1a3a291c7930da5 0x259a292c68d099e 0x125c34245278932) (w 0x2992297c1a10e7a 0x12bc19a41498292 0x12be167867e866b 0x259a29cca870ba9)) (q (w 0x18422a0c1a10e7a 0x17d4213854782c6 0x1a240b285388a9b 0x112434545398a9a) (w 0x14e421386108a9b 0x15463448a868a73 0x151e2a885470be9 0x1a3c5e781370a99)))) (q (q (q (w 0xf461b852f0d26 0x1cf4344867301ba 0x18aa29cc5470a72 0x15442fa853902ba) (w 0x59c3d685f48a73 0x14e629c85d50abe 0x1a522a3c9e912cd 0x864342454d8432)) (q (w 0x14e42a8c6950e7a 0x113c31545638342 0x1754344853902b2 0x2fe2227c61102ca) (w 0xada098c0bd0262 0x23c1e7427b84f6 0xc6018810f00ae 0x15c48a813101f5))) (q (q (w 0x23e34482c280af 0x151a098c563089e 0x10240d0873d12ea 0x374465835d173a) (w 0xade344849d052e 0x1a3c0d085430d29 0xb8409a435d8cfe 0xe7415b835d00ca)) (q (w 0x232c39e8131076e 0x1a2424e852f01ba 0x18ac111844680cb 0x153c2a041358262) (w 0x10ec34284270d2a 0x196344849d00ca 0x4dc1a0818f102d 0x51402e890b07ca))))) (q (q (q (q (w 0xade062813113e6 0x41425e85a5143d 0x5140a0805d1216 0x4d433f82b70262) (w 0x314032862b0446 0x1532032caef0026 0x1b2a09ac0c5186e 0x1a140328135179e)) (q (w 0x4d6585843880cb 0x43c212839f11b1 0x1963448065026a 0x4d60d086891511) (w 0x19409a81a10871 0x199c1cc862a80cb 0x23c5478064826b 0xade0a180658d12))) (q (q (w 0x14bc21c842103a9 0x144a032c065056e 0x14bc04741d589a2 0xade09b84fe811f) (w 0xfd21aec1870ef5 0xcfc1b184ef03d2 0x61c20483cd0846 0xd741aa82b30986)) (q (w 0x108c19f42b3830a 0x21bc21e87f106ab 0x61c2ba8571064a 0xada192c2b30986) (w 0xace159832503d2 0x1e5215bc165001d 0xace0c382b315d6 0xc960bf81c916a5)))) (q (q (q (w 0xcea1aec3090ac9 0x77c31d433b85c2 0xf3e2698294879b 0x186203ac07514bd) (w 0x53a1f2c5fd02c6 0x1dc02d80930082 0xf943758365073a 0xf943c780d91126)) (q (w 0x106213841f0846 0x16e56981651601 0x60c1aa84050b6d 0x16e20f804100b6) (w 0x10402d81890f19 0x16c0c3878c80b7 0x5640de405b8082 0x16c02083530b22))) (q (q (w 0xd562ab83ce8127 0xcca1b2c50906f1 0x47c1c843338796 0xa2e040828a8723) (w 0x1c8a1e5c2a708e9 0x84404e441f8a56 0x276a04ec11d1486 0xf961088aa707ca)) (q (w 0x2d141f28b8905bd 0xbd458c8a1116c6 0x5bc08e809d05c2 0x63418483910582) (w 0xe6428e8197033e 0x21c1d1409d8a56 0x6d4579416f813a 0x214c1a7847909ca)))))))) (q (q (q (q (q (q (q (w 0x31c0e38814836b 0x71e553811d02a6 0x87410d81b511fe 0x2740b78317010e) (w 0x14ac00983910a3a 0x21c0e3409d883e 0x67c0da416f8722 0xc5c0b78a5f0ad6)) (q (w 0x5be29583910a3a 0x16a423984e90c29 0x21c0e883a30516 0x14ac009816f0a56) (w 0x6d6267896682df 0x146c0b7c09d02dd 0x11543ad81b6838f 0x116422b833d066e))) (q (q (w 0x1b3a0dbc1890306 0x28544b3433d892e 0xe460c381830312 0x50a1f2c3090d11) (w 0xf9428e81b7067a 0x1e84372433d8a42 0x1ba450884490642 0x61c09b8b7b05ae)) (q (w 0x18d21f2c1890306 0x25bc08281110eda 0x66436783690d3a 0x51c3708013056a) (w 0x133c09b852b0a52 0x11542c081b709a6 0xe440c4818308b2 0xcf422486e8836f)))) (q (q (q (w 0x6dc09b8b7b1752 0x6240c381830cca 0x6dc22f86e4836f 0x6d437241b7818a) (w 0x6406286e108be 0x1a740cc84ca8723 0xda422f85b50dca 0x62400c8391056a)) (q (w 0xcdc2c8818308aa 0x1b3c3d2841708b2 0x8c21c8c0c5036e 0x1a740cc81471422) (w 0xda422f85b50dca 0x164419e8455056a 0x116c2b882e1066e 0x1b3c3d2841708b2))) (q (q (w 0x60c0c380c5036e 0x60e1c882d70312 0x15c4170833d07c9 0x60c27b845908b6) (w 0x60e0628391036e 0x1a7a0c3c1df0d45 0x30620c4c6d1088e 0x11aa0dbc1470a2e)) (q (w 0x6445c041df8e16 0xf241e184388463 0x134436840ad815a 0x18c39242b58daa) (w 0x2b61f580ac866f 0xcfa14bc183052d 0x60c3c6433d8306 0xe460c185b6867f))))) (q (q (q (q (w 0x1f6a1f2c1830f1d 0x60c3cf43eb8306 0x111e0c188ce883f 0x234a227c18310dd) (w 0x60c48a44558306 0x360c1800c88af 0x1a005c1830015 0x60c4ef40078306)) (q (w 0x116e0c189a288b3 0x1f72204c1830811 0x60c460445f8306 0x130e0c189c688eb) (w 0xeba265c18316c1 0x60c12743af8306 0x13960c18674849f 0x2002274c1831195))) (q (q (w 0x60c63644ef8306 0xa1e0c1828689ef 0x43a27fc18316b1 0x60c427410f8306) (w 0x14e60c188288a2f 0xd6a04fc183013d 0x60c532435b8306 0x151e0c188d88a83)) (q (w 0x2a1a0b5c18302d5 0x60c1ce454d8306 0x14ee0c1853a873b 0x9022b1c1831261) (w 0x60c14142418306 0x15260c185488507 0x3721fec18307f9 0x60c01740dd8306)))) (q (q (q (w 0x6560c18194805f 0x2a421efc18307bd 0x60c5f845698306 0x10a60c184288ad7) (w 0x166a2b8c1830d99 0x60c03945738306 0x15de0c1879480e7 0x8120f0c18303c1)) (q (w 0x60c06842058306 0x15e60c18c3a81a3 0x55218fc183063d 0x60c0a441558306) (w 0xc60c180308293 0x127202bc18300ad 0x60c161449d8306 0x9360c1824c8587))) (q (q (w 0x27320c1c1830a6d 0x1c42be453789b2 0x15ee2ac86ac80e3 0x1aac00ec0d30039) (w 0xcb419788d68b13 0x1d8a2cac6b90b23 0x14a435583e107de 0x222a2ccc32d0652)) (q (w 0x18ba2cdc32d065e 0x8e410345898b12 0x16462a585908b3b 0x159410f82e10af1) (w 0x222a2b2c2a90646 0x167e196832f0032 0x1696196832b0c51 0x8ec0a8866d0b65)))))) (q (q (q (q (q (w 0x16641448463010e 0x16962ae85a48b4f 0x1aac2d3801d0c5d 0x24ac317401d80d2) (w 0x722d2c5a5082a 0x11dc1d145a78b3e 0x121a23bc087145e 0x11dc317448782be)) (q (w 0x8e42ec8237090e 0xd1c0cc810b09da 0x1a5c0e88599003a 0x1a5a085c2890b4e) (w 0x138c01044878b3e 0x1692010c3470332 0x121a2cfc32d0656 0xa2400e810b0042))) (q (q (w 0x16f4335401d8b32 0x1abc1978329003a 0xca42de401d8b32 0x862cc86af065e) (w 0x16641448b5b03e1 0x138c62f410b83a2 0x147c23b85888b4b 0xaa435b85a50512)) (q (w 0x19ac0e8810b046e 0x50a010c01d0042 0x842a986970b36 0x8415486b68043) (w 0x85a00ec309003a 0x166435783090af6 0xa8a00ec01d0d62 0x6400e86b309a6)))) (q (q (q (w 0x42e0a180218cd6 0x1acc19783291265 0x4dc3574217803a 0x8408586b7042e) (w 0x42e2ae89668043 0x63408287710a09 0xcac1948465082a 0x85e0e8832d065e)) (q (w 0x15741f380c70b3d 0x100a151c32d0652 0xcac10b86b114a2 0xa8c34b818f065e) (w 0x134403486ab0d5a 0xa2400e86b30d5e 0x20ec1d142178042 0x1a5c10b85590d62))) (q (q (w 0xcbc19486ad0546 0x7435986af09a2 0x8404380690d56 0x1aca10bc0690b12) (w 0x85c062801d03aa 0x2742c441d58d5e 0xa2414c81d503e6 0x1ae40ea85290042)) (q (w 0x1a5c27081d10a96 0x75409b80210aae 0xc1c0ee8696813b 0x41420a86ac83bb) (w 0x85e196832b140a 0x1acc10b81b50d61 0x8404e81dd003a 0x274196832f13d6))))) (q (q (q (q (w 0x760ea8137090e 0x1a02010c155086d 0x51204ec01d05ae 0x1aaa037c32300de) (w 0x14cc35983e103c2 0x164435c870f1266 0xcb4197832909f2 0x9e435941b5813a)) (q (w 0x1adc2ca86af09a2 0x1adc35781b5013a 0x148400e86810a56 0x27400c801d0d02) (w 0xd141b6833c803b 0x2adc5078516813b 0x9820dac1d1097a 0x27520eac893052e))) (q (q (w 0xea452441dd877e 0x18945db8b4e83c3 0x85e3c0816302ce 0x85e10b815d0c81) (w 0xa8e0f987150315 0xc8a045c1f30115 0x34c266430783fa 0xc1c0a2868f0613)) (q (w 0x22e04583b90316 0x740a2810d0281 0x51606989f2821b 0xa3a10cc0c50431) (w 0x132c55d428f818a 0x3145234007800e 0xbdc0e6849a8647 0xca626c86ca839b)))) (q (q (q (w 0xcae0628c2312cd 0x1b2a196c0c50781 0x314285432f8932 0x15e0188056868b) (w 0x1c520efc7cd03bd 0x101408743bf826e 0x125c11d87148783 0x31436a82d70a56)) (q (w 0xf9e279896687c3 0xecc09b4415818a 0x1a8c36a84150e2a 0x1c8411d833f0e06) (w 0x1eec089861f000a 0x31821f0c3e10d1e 0xa9c2544415837e 0x11de11d83be88cb))) (q (q (w 0x67436a8ad70585 0x11dc1f0811313f2 0x190c04e41138d8a 0x201c1d384011246) (w 0x6765de809d8e2a 0x6740548b370139 0x2a60358be8813b 0x2a427880c503bd)) (q (w 0x180c2f2816101ca 0x44c04e861f07c2 0x67615384b48153 0x77e34785e502c2) (w 0x10060628465028d 0xf540e381c904a5 0x1f3404380ab07d2 0x77c351840103e6))))))) (q (q (q (q (q (q (w 0x2400280a90d1e 0x179430f83e10c06 0x2a623b8113013a 0x1604235841515ed) (w 0x1c8435184f1018a 0x17940b080a9020a 0x14089861f013a 0x1c5204ec3e10c06)) (q (w 0x27604e823b0a52 0x314054c10b0da9 0x31404e80a88217 0x44e296868e8153) (w 0x1c020b0c0c51715 0x276c34782ad0a42 0x180c16d82e1068a 0x2a4351811d07c2))) (q (q (w 0x144c18a41df818a 0x274004800503be 0x58c06280a90d46 0x2630f83e10c06) (w 0xfbc380824f0871 0x180c36a89f3057e 0x39c36280c707c2 0x2a435180090f32)) (q (w 0x51c09b896c813b 0xd141488535177a 0x2741e882e1054e 0x1e6406380e50d1e) (w 0x2a4351811d0012 0x2606283e10c06 0xf440ae82e10689 0xf9c004863b0232)))) (q (q (q (w 0x110c351409d818a 0x10ec1bf81330216 0x141618457084a 0x27604e8603016e) (w 0x5ac04b80310129 0x2fcc24c4031874e 0x28da04ac1370e2a 0x179424e83a70a82)) (q (w 0x1b54301865502b6 0xa2404e80950d46 0x256004863b000a 0x15cc16184090ad1) (w 0xf042b94095812a 0x180c0f58b90812f 0x1e42f282c3012e 0x2741df809500ba))) (q (q (w 0x25606280090c76 0x25604a82d70d1d 0x180c04bc0970585 0xabc29686c5121a) (w 0x27606280090c76 0x17941f880dd0e01 0x1b8c32e850313e6 0x180c5f4801d0daa)) (q (w 0x1ac0a380c701ae 0x2431d8095013a 0xccc09940a9818a 0x180c05b80570166) (w 0x179406e87010866 0xeec0548be90a06 0x1b54371865d07b2 0x46412e806b028e))))) (q (q (q (q (w 0x2431d8095013a 0x1b1202bc01d018a 0x15e02b809d8a5a 0x3140a387150a05) (w 0x13a41b340a9803a 0x18ec02b815d0c06 0x1bb431d40578012 0xeec02b868f0012)) (q (w 0xfe436286d5012a 0x13fc3c540b38586 0x1c0206bc2c3088e 0x109c3818365049e) (w 0x2cc30180570d1e 0x15e04a80d70d8a 0x1b1402b81a90871 0x180c04a86d501ae))) (q (q (w 0x15e004863b0166 0x50204ac89d0d45 0x2431d8057130e 0x2402b8597018a) (w 0x2cc19f81ea8167 0x291a06bc0090c76 0x17940ab81470b26 0x149a085c0c50c76)) (q (w 0x1c0c1d986a30c2a 0x3141a380190daa 0x187c36a810b01ae 0x34c362852900ae) (w 0x1064004863b0166 0x34c0f586c507f2 0x2ce004863b0166 0x1b54381896b0226)))) (q (q (q (w 0x2402b863b0c3e 0x6cc540821a81af 0x2e407f80330326 0x10dc2b58281073e) (w 0xd1c24c82831566 0xcac49a81470a56 0x105c2cb861f000a 0x64059868f0faa)) (q (w 0x31c36a8057130e 0x32c301854d0bca 0x31406b80090c76 0x1ac29580a88067) (w 0x180c2a685e50066 0x18ec371865d0196 0x15c059868f0b2e 0x261c0a080d70012))) (q (q (w 0x2402b85970c76 0x108c21d4033818a 0xcc04e406b8a8e 0xb5c019c0b30d1e) (w 0x2743d9868e813b 0x208c31d861f0daa 0x15c00480330022 0x276062814080af)) (q (w 0xc82054c0c50401 0x31414840b9818a 0x35e06289da8197 0x1faa085c0c50525) (w 0x3144864113818a 0x50606289108267 0x7920a3c0c5162d 0x3144224157818a)))))) (q (q (q (q (q (w 0x600e800082b7 0x282067c01d019d 0x31422440a1803a 0x77e062830c8353) (w 0x5a0f2c0c50909 0x31424b4017803a 0x6e606281b88403 0x110200ec01d0a05)) (q (w 0x3140244253818a 0xa0606283cc8093 0x6da148c0c50a25 0x3140c341b7818a) (w 0xa4e0628564830f 0xc1a037c0c500dd 0x3140454307818a 0x316062810c8117))) (q (q (w 0xd2086c0c70139 0x17e401a430d8582 0xcae09d85848643 0xff2199c3c50785) (w 0xc7c2bb43458a3e 0x7360c281cc863f 0x72a13fc52104fd 0x10c40b741cb845a)) (q (w 0x1c54609849882df 0xdfe2ef857c845b 0x6921cfcafb0d95 0x65444941a582fe) (w 0x2cfc19741958afa 0x1f8406985248767 0xf06267861c877f 0x1bea1e1c4e10d95)))) (q (q (q (w 0x1bf434686a117b2 0xf3657d83c2878b 0x1821e8c5530d95 0x1861cd84b9088a) (w 0x2721ecc1050131 0x13d414741098212 0x10ea193c2a9064e 0xf9e3eb83e18ad2)) (q (w 0x1b7a1f4cc110d95 0xafc30143fd843e 0x99c0d885168803 0x17cc12041b18436) (w 0xc55781b10a8a 0x14b4295821b000a 0x6c60cd80850746 0x7ec45584a10661))) (q (q (w 0x1484295821d074a 0x6c60cd80850362 0x18b429081e700dd 0xff410d42678336) (w 0x1c22204c19b010a 0x14844938609055a 0x3a407082670812 0x86c10f81b1018e)) (q (w 0x99e0cd80850746 0x3a4133874904c1 0x2140d880e1004e 0x145c17e827e84cf) (w 0x224c09587d111da 0x15d2095c2610082 0xe94250891b0676 0xa4413a8395072e))))) (q (q (q (q (w 0x2abc133852b0256 0x86c10f821d0006 0x6c4070802701d2 0xb5c0cd80850746) (w 0x2dc01585c48007 0x25205bc0fd0202 0xd2070c2a70192 0xabc074c5d10a52)) (q (w 0xabc0a586a281fb 0x17c05b85e48203 0x31c06783fb006e 0x2642e8809d006a) (w 0xa941dc85a10cba 0xa2432e86e30542 0xb8c0708603055e 0x1a8c08084f105ca))) (q (q (w 0x17e5648a5e806f 0x1ea439c823b14bd 0x1d611d8074816f 0xa42067c3730d95) (w 0x69442c410189b2 0x94444d412b83b6 0x50617481408337 0x256a00bc227002d)) (q (w 0xa420d2c3f309fe 0x94c30f41b189a6 0x63408541db8c4a 0x86e0758874831b) (w 0x94e10d88f903a9 0x15f41fc810f0871 0x94c1b0821b04c2 0x99e14b889284a7)))) (q (q (q (w 0xae10d82530056 0xd2210dc21b03a9 0x2f421c810f0666 0xfe407180fb000a) (w 0x10e205ec02b0436 0x9f407d80bd0186 0x1410d80e307f2 0x1540d240058056)) (q (w 0x14441083f9022a 0x1094551843f07f2 0xfe406c402b800a 0x151a02ac43d00a3) (w 0x2912015c0550056 0xfe43b48767011a 0x5e40b380f30fe6 0x2a8c002800f02fa))) (q (q (w 0xfb2007c02b0f52 0x11409180b10716 0x36406f8767029a 0x3e015800f00a2) (w 0x188a015c3f90831 0x13fc24481630afe 0xfdc035843b082e 0xac079843d00d2)) (q (w 0x1902007c00f074e 0x168c3844045912a 0x15605985c480a3 0x1ae13080970af9) (w 0x982046c00f074e 0x23421e40bd91f2 0x37e03c851a8187 0x2f413383f90185))))))))) (q (q (q (q (q (q (q (q (w 0x146a007c08d001e 0x10642be408d8472 0x2f60ea809707f2 0x30e466815f05d9) (w 0x1e645db88210fe5 0x3c05e88b70f56 0xac15b40e3800a 0x1eac07188910b8e)) (q (w 0x3c05e88b7000a 0x3e2698016800b 0x54200bc23b0a35 0x14c2015c087015a) (w 0x8cc28d40ad8682 0x38e0e4851a817b 0x146a079cab70a35 0x105c2c140fb897a))) (q (q (w 0x45639d86ca821f 0x97a091c1b50a35 0xc9c1f141798ace 0xa9c1838724834b) (w 0x6960d281c0836b 0x148a0e0c30d01a6 0x246c36541c993e6 0x1bcc26a86fa83ab)) (q (w 0x8ce11983248437 0x184211cc1a90c75 0xba44a2814b00ca 0x1a3c268868a84a7) (w 0x1b6415484aa84bf 0x187a133c6850c2e 0x133c37e427d8782 0xba4234427f8e06)))) (q (q (q (w 0xc745c042a58c82 0xef40c0823e856f 0xfd42bc8af9075e 0x6bc5a2423f896e) (w 0xb8417e82ff0592 0x9cc38441af847e 0xd6c2fd423f8d26 0x4ec2c5815d04e7)) (q (w 0xb96248853a85c7 0x8fa176cbfd0f6d 0x1a401a423f8222 0x44417ec09d01a6) (w 0xc1e1f2843685ff 0x12441d284591162 0x5140d0430d896e 0xd41d2802107de))) (q (q (w 0xa44295830d0a52 0x17dc1ad86128043 0xd41dd83791316 0x19fc35485090a52) (w 0x51629580210d4e 0xd408882530e7d 0x14ac0a2823f0a52 0x122c51240218042)) (q (w 0xbbc4a741459406 0x8601081368343 0x142417483350e69 0x99a129c3a5047f) (w 0x70401a83f104e6 0x1a1436c869b0a52 0x8609b80210a56 0x15c421d810f0bed))))) (q (q (q (q (w 0xb8c00280c102ba 0x8409d837f0752 0x3f43474021826e 0x3a207ec52b0042) (w 0x8bc36f40e98222 0x1a4c07486a6821f 0x7060f5828e81d3 0xd0401a83bb0ced)) (q (w 0xe9c03c83950a52 0x1cc428d810f0bae 0x3f4074867f0562 0xe8430840e98a56) (w 0x9440e0410f845e 0x23c08785d48383 0x44429480350ba2 0xe4c6328034811f))) (q (q (w 0x444189805d0a52 0x3f4074808f074e 0x2272047c52b0032 0x1a141548529059a) (w 0x14ac047869b0db2 0x1cc0368054811f 0xd9c2cb86030062 0x175c27485f680ab)) (q (w 0x4c4061889c80db 0xe9c03c8b2c8187 0x4441e7851b0186 0x34c02a84c500da) (w 0x4ec1dd852b0262 0x57c06080190042 0x23c002815d02b2 0x1e40d8851a80db)))) (q (q (q (w 0x162c24785fb0062 0x23c0ae806d0daa 0x8609b80210276 0x120a036c427146d) (w 0x12241ae408f941a 0x3a6042848c8187 0x3f637d84cf0e01 0x55a087c107144d)) (q (w 0x1420abc68d0a4a 0x982028c3b90552 0xf0a0f5c097146e 0x19cc31142678932) (w 0x12440df8459021e 0x1b2a087c34710fe 0x84612810f0436 0x1b2a087c7090d4e))) (q (q (w 0x3094087821b9856 0x9d42dd410f8042 0x8424884590d96 0x14b40dc803484e7) (w 0x4ec0e0869506b6 0x1824156835b0d52 0x115c07f41b986b6 0x2d408680fe8383)) (q (w 0x16ec20b81070252 0x13ac0dd84b908ae 0x15c4164821f03e2 0xe9415082ad0c12) (w 0x146c00186a90c4a 0x41c0a5869501ae 0x13640dc84890c4a 0x9cc35486f50d96)))))) (q (q (q (q (q (w 0x305a05ac10f0042 0xd432881330222 0x16ec02c84f708ae 0x1b2c60a8275074a) (w 0x2d41f480b50042 0xa0c33940b58042 0x1a3a083c61b01ff 0x25c001860301c2)) (q (w 0x246c02b8733186a 0x12641a387150bb6 0xd4296825e81c3 0x246c08881330336) (w 0x134408385fe821b 0x126448d82e701c2 0x153420d82c881c3 0x30d401984d10bfe))) (q (q (w 0x3840a5825f0006 0x176c15a8111021a 0x126448d8715068e 0x8405a86cb0a7a) (w 0x44c05ac019021e 0x41e10f81f881c3 0x43635380b5124e 0x1b7c10f883303e1)) (q (w 0x1a6a087c50903ce 0x43c1ad861312e2 0x94a087c0b5021a 0x152c11f41298a96) (w 0x2d4094810e8337 0x30ac2a1410d821a 0x752087c6a70e02 0xe040ed41298a96)))) (q (q (q (w 0x137420d80790062 0x134415a85ff124e 0xc4048c350066 0x157c15482ad04be) (w 0x50424c8715021e 0x434087812901c2 0xed205ac021016a 0x2d4213814507a6)) (q (w 0x1b7a070c7810e76 0x175c117852d0562 0xfbc339410d852e 0xb5c33f80d307c6) (w 0x384157810d006a 0x1e0405a869b081a 0x240a070c6cb0656 0x38416382d701e2))) (q (q (w 0x19fa070c6cb016a 0x43e16b810d85fa 0x4a61ce87d30679 0x43e05a80e1021d) (w 0x12dc3ac83590661 0x27403482cc8283 0x43c365855d05ae 0x7ea070c0e1016a)) (q (w 0x43e1d28a850e9e 0x1742fb80ad0729 0xd44b2835b074a 0xb5c33f832b00d2) (w 0xb5c08686a71236 0x2b601080b501c2 0x384010827512d1 0xad417f825e821b))))) (q (q (q (q (w 0x38405682d7021a 0xd2086c021016a 0xb5c5c180690e7e 0x7da01ac0b5021a) (w 0xe42f4410d89b2 0xd6c2b8862316ce 0x1a4c088802d0c0e 0x43417485810db2)) (q (w 0xda41ee402d8276 0x18443e380530073 0x115c154835b0b76 0xe942af85810f62) (w 0xb403485871796 0x2d424a82d700c2 0x8407080ad006a 0x305c5d2810e805b))) (q (q (w 0x2b401a855f005a 0x97a016c02101c2 0x2b401a82d717b2 0x384010802d1856) (w 0x1c34377402d816a 0x19c430d8b9b0062 0x5640af813b0442 0xe9c2ce403182ba)) (q (w 0xdfa01ac2610c06 0x1712030c13b0ae2 0xcc1b3807380e6 0x146c01a8061045a) (w 0xa4401884d109b2 0x57400280210276 0xd6c30440ad805a 0x2f8c2748bb8816b)))) (q (q (q (w 0xd9c02b807281c3 0x146c01a835b045a 0x1b2c01884d109b2 0x4ec056801101c2) (w 0x5740af80050042 0x78c2bc402d805a 0xc6629887f13da 0xd651b83a70ad1)) (q (w 0x1ce1cb8a311441 0x1e61d480790695 0x42c065826b0141 0x1c9401d819100ce) (w 0xd8c18d403b813a 0x8ec02f88a880cf 0x12c02fc76d010e 0x297a025c76d0806))) (q (q (w 0x18da050c23b08c6 0xe6428d40ad865a 0x42e462851a81c3 0xb2a074c0e90b89) (w 0x206c3b6410d980e 0x1dc2b441118142 0x146a09dc3a7146e 0x74c28d41458326)) (q (w 0x64e0e8851a82bf 0x146a042c0850a35 0x20428d419f833e 0x6e610a851a8103) (w 0x7620ddc2370a35 0x87428d41d183e6 0x73e0e7851a83a7 0x146a0eac1f30e29))))))) (q (q (q (q (q (q (w 0x84428d407b80f6 0x21e043851a83b3 0x146a0f1c20d0a35 0x8d428d4197832e) (w 0x7de0f9880683cf 0x146a106c8a90a35 0x237428d421190c6 0x876451851a842b)) (q (w 0x146a110c7190a35 0x286c28d422d914a 0x8d6237851a845f 0x146a11bca210a35) (w 0x290428d423b902a 0x9ae54a851a84a7 0x146a139cad10a35 0x2abc28d428f95b6))) (q (q (w 0xa864bd851a852f 0x146a0d5c1ab0a35 0x130c28d42ad8746 0xb1e3e6851a855f) (w 0x146a165cad90a35 0x2c0c28d42e7945e 0xbf61ea851a85df 0x146a17fca7b0a35)) (q (w 0x314428d430d983e 0xc763dc851a8627 0x68a018c1f30061 0x310428d41a383e6) (w 0xc9e470851a864b 0x146a195c1f311b5 0x2d6c28d432d8706 0xcce28b851a8663)))) (q (q (q (w 0x146a19ac9930a35 0x281428d433b943e 0x27e04f851a867b 0x146a1a0c76d0a35) (w 0x176c28d41998332 0xd662d7851a8693 0x146a1b0c5070a35 0x221428d438188fa)) (q (w 0x90e121851a8707 0x146a1c5c50f0a35 0x7cc125402f805e 0x3d607a851a8497) (w 0xfa0e5c1cb0a35 0x100c28d403f83e6 0x63e0c7851a8733 0x146a1cec3c70a35))) (q (q (w 0x144428d43a18c2a 0x69e0d3851a8747 0x146a155c2ab0a35 0x1fc28d4125824a) (w 0xdae1b5851a80ff 0x146a1a5c34b0a35 0x8cc28d43af91fe 0xed6231851a8467)) (q (w 0x146a145c28b0a35 0x7cc0db43b994be 0xef6218851a836f 0x146a0b7c16f0a35) (w 0x1c428d43c18a1a 0x1be037851a80e3 0x2fa21e3cbf30a35 0x65428d43cf83e6))))) (q (q (q (q (w 0x4ae095851a832b 0x146a1e9c7d90a35 0x1d428d40038006 0xae015851a80eb) (w 0x6ba05bc0b70a35 0x1e428d41af83e6 0x17e02f851a80f3 0x146a074c0e90a35)) (q (w 0x1cc28d40a18142 0x12e025851a80e7 0x302088c1110a35 0x20e412240c1800a) (w 0x91603e82b883e7 0x53a15cc15b1771 0xf56002814d115e 0x54410680c70319))) (q (q (w 0xc420c6c0870682 0x152423a83eb0972 0x10ec3b18aff08ae 0x12ba188c3a50c86) (w 0x1cc4279425f84be 0xf8e25a862287bb 0xe521f4c14105cd 0x5061d480770282)) (q (w 0xfae15484b50c49 0x8e631b82930471 0x18b411c8bd90c81 0x8e60168a3b005a) (w 0xfb633980930871 0x9820d4c1a90c6d 0x6540fc835b011a 0x28ec0d4863b07e3)))) (q (q (q (w 0xca20d4c02d0472 0xb431b81a91476 0x8e61d283e88353 0xfa60d486cb1236) (w 0x84447784a10429 0x1cbc0a8841f004e 0x187a108c0870ce6 0x2461a8211096a)) (q (w 0xaa414483b509a2 0x84610880a0842b 0x85410887ed06b9 0xfa436582390512) (w 0xe9412542158352 0x1b2c13a81d5007a 0xf5c1754215842a 0xc0c131896f0272))) (q (q (w 0x15141b480430946 0xa5c1cb87490842 0x904165801303a6 0x4140758025004e) (w 0x5c050802b056a 0xa241da814f02a2 0x30c00bc1d5010e 0x21c1fe834a804b)) (q (w 0x9e1548289074a 0xae1d2808707c1 0x85436580270049 0xdec21640258352) (w 0x9e1d2843b0c86 0x136434f8bd90de9 0x9610a86cb004a 0x442021c2890421)))))) (q (q (q (q (q (w 0x10e0d480430512 0x51a061c02507ba 0x640788377089e 0x9414480c3096e) (w 0x10a012c0250f02 0xddc22d40c38546 0xc44d5834707ca 0xc602180c3096e)) (q (w 0x30840c8833f0571 0x9401880430182 0x44400b86ca804b 0x6a40128289002f) (w 0x6a401580250f02 0x943c082a30063 0x30e19480308087 0x89410383b70bc1))) (q (q (w 0x59c2f040eb843e 0x3ac05c40f18ce2 0x30c34f86f505d2 0x10c01880250552) (w 0x86c012c0250f02 0x18fa018c0250aaa 0xc4012802d0056 0x155401286f30652)) (q (w 0xc61e88025804a 0x147c00980d30311 0x252021c289004a 0x34c02184d1006e) (w 0xa24012851f0026 0x18dc268863a806f 0x9401b81428087 0x10aa018c0310086)))) (q (q (q (w 0xeb44494037854e 0xfb4203845504c2 0x30e2b18024812b 0x940618553002d) (w 0x7aa00bc0310512 0x30e0ca8031849e 0xb0a00bc017004a 0x5c1e9811108aa)) (q (w 0x154c15180250512 0x248429d4017804a 0xdb418684ea81d7 0x1e2088c4b90736) (w 0xe940684079811a 0x34601280170222 0x4e614d881b0e85 0x1a7c35484d90225))) (q (q (w 0x1b2c26c810c8227 0x3ac12684890226 0x5c0688553068e 0x5e0128143004a) (w 0x9624482290295 0x5a068c0ef0781 0x146456640eb8a52 0x18cc1dd8013012e)) (q (w 0x182a077c2890026 0x18b40778c270816 0x3be07580170042 0x5c086c39d00e9) (w 0x17dc06681a48227 0x3ac009833f0d32 0xbb4354414b8512 0x3bc08986130296))))) (q (q (q (q (w 0x102a089c0190d4e 0x33416385ed020a 0xfac19f889d018e 0x43608683e31796) (w 0xcfc29f89390e11 0x219415486d9016e 0x3bc0898251021a 0xa240758013002e)) (q (w 0x7cc21381ea816f 0x18b40ca80c10c66 0x2de05b80170042 0x1340af836b0441) (w 0x10e2026c34100ea 0x16e141854d00b6 0x13600b804d016d 0x9841db832d17dd))) (q (q (w 0x300436d4075800a 0x5942f540b5816a 0x1cc435140b78c4a 0xa52075c04d0d4e) (w 0xaa42ab86df0386 0x1c02077c0eb009a 0x155c02680ef01ee 0x3fc02d40eb81d6)) (q (w 0x3be0c3804c80b7 0x16c29a8041146d 0xba40b4845080b7 0x134c02d870301ff) (w 0xaa400c80ef059e 0x1c0202dc0eb009a 0x13402d86a706aa 0x12e422b876280b7)))) (q (q (q (w 0x1aa41b281470bee 0x14a41d2801304f2 0xaa402d80170512 0x66c05a802481d7) (w 0xa4c29483a50026 0x16c00b828901d6 0x181c1ad8622804b 0x1b6438480371272)) (q (w 0x94429482790026 0x5c14480250d4e 0xfbc405402580b6 0xac413c87630d52) (w 0xde02d82890d4e 0xa2410480ff0c81 0x1dc05b40eb8aae 0x30426d83e7016a))) (q (q (w 0x155c07582a901fe 0x105c21740b585ca 0x1d8c21d86d907de 0x30401b80b5074a) (w 0x5c010805b004a 0x4dc00b4025809a 0x5e00b851d004a 0xeca012c0ad0c71)) (q (w 0x5c08a4037802e 0x301406681c8809b 0x16e14480130c02 0x3a40ce80d104f9) (w 0x16c26780b30c06 0x3f429487e1067e 0x15bc01b82890042 0xdc28e8017009a)))))))) (q (q (q (q (q (q (q (w 0x1f8404a802c8043 0x1342b78251031a 0x142010c0170042 0x9fc2b78bcb0a3a) (w 0xdc00b8289009a 0x30c01640218042 0x114c10640378fc2 0xdc043834102a2)) (q (w 0x84026856f04a2 0x7dc3654021802e 0x5c59f8021006f 0x1cec00b832e8043) (w 0x8409b4051802e 0xe7402f402180a2 0x178c0b2861c80a3 0x17ac0b3860880b7))) (q (q (w 0x180c0b1861e812b 0x2ce10f81e4815b 0x286205ac2790041 0x4aa05bc4c10736) (w 0x42c1cc8139009e 0x243c62a8051010e 0x30442ad8289182e 0x30541288afb016a)) (q (w 0x8400b804d074a 0xedc0468206809f 0xb40258c5480a3 0x5c0268afb0512) (w 0xf12025c04f0286 0xac316404f89ae 0xa92046c021005a 0x23401680b50512)))) (q (q (q (w 0xae0158020811b 0x134144804f011a 0x652027c017016a 0x84015807506b6) (w 0x16a015c04f0096 0x7e42148bef02d6 0x1401584d7074a 0x2d400b89a9009e)) (q (w 0x147402680210096 0x10c16740178096 0x542010c02d0c5a 0x384015c243010e) (w 0xecc010804b802e 0x18ac20e80ce8043 0x136010802d002e 0x5c02682d701c1))) (q (q (w 0x5c07040218042 0x5c295862a809b 0x132027c021005a 0x86010804f0a56) (w 0x84290801704bd 0x8428e80210286 0x17c076831c8043 0xdcc197404d800a)) (q (w 0x16e1a88816809f 0x1f1c029851f0071 0x1a542a9867f0d0a 0xe9430884370a76) (w 0x18ac016811108aa 0x38400b80650042 0x4d201cc51d002e 0x5c01c8053805a))))) (q (q (q (q (w 0x1a34101867e8073 0xb40a180170d16 0xe600b81350072 0xe400b851d00a5) (w 0x9e40cd86408073 0xb431f862d074a 0x14e01c85210042 0xa740e9404b8096)) (q (w 0x1641b884a509f6 0x8402583a503f6 0x12e02980870072 0xb9c29683db0879) (w 0xe401083a50006 0x84025810f00a6 0xe42908053010e 0xe4295803905ae))) (q (q (w 0x12e1d283e08073 0x1d8c49d845704c1 0x1401583a500a2 0x98420280ba8057) (w 0xe9402887630876 0x4c4010802b009a 0x14ac01680170072 0x148400b80390262)) (q (w 0x8600b80390262 0x75400b8bcf0315 0xdcc151402b8042 0x33a015c0210056) (w 0x18ac010863709b2 0x1a2a016c02d002e 0x8400b80398652 0x13400b8bce809b)))) (q (q (q (w 0x1bd2028c0cf009b 0xe9416b8279047e 0x14426c869f0de6 0x1341b9802b0042) (w 0x14e194863680a3 0x19245938279004d 0x91400b81310056 0x1660288005005a)) (q (w 0xba405c8c330c19 0x87c0138095164e 0x9e449d807708ae 0xe94025876303f2) (w 0xb41228bfb00b2 0x14409880050056 0x19c23a402d802e 0x1d8c13c843b1396))) (q (q (w 0x144002802d074a 0x1b4449402b8056 0x14619f802d84c2 0x3da024c0490c71) (w 0x2d2a02cc01709fa 0x1f427d8395018e 0x1643b1868e80bf 0x4dc00b80210a5e)) (q (w 0x5e015852b0056 0xe4a010c3df0a75 0x1484026402b93ca 0x5e00b851d002e) (w 0x1361a981bd09c9 0x5a02ccac317dd 0x95c00b40678582 0x1f612c801680eb)))))) (q (q (q (q (q (w 0x5a046c25b002d 0xbcc00b409585ea 0x2ee0c98016816b 0x5a061c315002d) (w 0xb5400b40d1823e 0x3a608d801681c3 0x5a075c117002d 0x46400b40ed823a)) (q (w 0x3fe16c801681df 0x5a085c2dd002d 0xbec00b410d85b6 0x44e16f80168223) (w 0x5a071c0e3002d 0x97400b4115839e 0x46617c8016822f 0x5a08dc2f7002d))) (q (q (w 0x1ef400b411d85a6 0x4ae3df8016823f 0x5a09ac65f002d 0x4b400b41399232) (w 0x51e5218016825b 0x5a0a5c26b002d 0xab400b415f84e6 0x3ce079801682cb)) (q (w 0x5a0b3caab002d 0x2dac00b41698996 0x61e395801682d7 0x5a0c4c2ff002d) (w 0x68c00b418d95e2 0x66e19280168327 0x5a0cecc39002d 0xb4400b41a39892)))) (q (q (q (w 0x5d60ba80168353 0x5a0dec327002d 0x198c00b41c394a6 0x73e19580168393) (w 0x5a0f9cbd3002d 0x126c00b41f98a72 0x80e19a801683f7 0x5a106c33b002d)) (q (w 0x9b400b4211867a 0x27e04f8016842b 0x5a0ccc199002d 0x3ec00b421b86b2) (w 0x8861ff801681f7 0x5a114cab1002d 0x132400b42398706 0x90e1878016847f))) (q (q (w 0x5a122c299002d 0x40c00b412f825e 0x92e4ba80168207 0x5a0c7c18f002d) (w 0xe8c00b424f8742 0x8e011801684a3 0x5a0d3c1a7002d 0x49400b42578556)) (q (w 0x1fe03f8016824b 0x5a12cca0f002d 0xebc00b425b986e 0x8ce119801684bb) (w 0x5a12fc3bd002d 0x1eac00b416f82de 0x71e0e3801684c7 0x5a038c071002d))))) (q (q (q (q (w 0xf1c00b426b981a 0x48e091801684db 0x5a003c007002d 0x1d9400b41cd839a) (w 0xee033803a802f 0x3cc033c22d0665 0x9ce296802281e7 0x84e0338213051d)) (q (w 0x44c0b9808501e5 0x1b2a079c12d04b2 0x1264070812d802a 0xa0e05d826681c3) (w 0x23422f83190451 0x3ec554811101fe 0x41404c805d04da 0x8a643e862a81f7))) (q (q (w 0x27dc13784b308c1 0x113412742898d96 0x2744b782cc851f 0x18ca14ac0130032) (w 0x69c0ba42978402 0x1740914299969a 0xa7604e8725020a 0x2d7c03383890d7d)) (q (w 0x21fc25b821b042a 0xcc455240678176 0x28fc1c7421b8466 0x3a4077817c854b) (w 0x3408c8188854f 0x8ec483805a8233 0x62612f8087031e 0x5440c481a70141)))) (q (q (q (w 0x1ec13540a1810e 0x1ee09182110102 0x15b421b82870671 0x62619881f08103) (w 0xe24040824f005e 0x834256819904b2 0xd1c05d81230422 0xf9211dc267034f)) (q (w 0x12440c1894f0686 0xce411d82ab874a 0x8ac48f42ad834e 0x57c27582bb104a) (w 0x313404281d903c6 0x69c11d83a5021e 0xce20afc2ad01c6 0xab60d381d98556))) (q (q (w 0xc6c2dd887d0a5d 0x87c0dd83a5040a 0x8ec156821b8436 0x57e0d3815f00fe) (w 0x61a11dc0bb065d 0x92443442ad811a 0x544fb82b18026 0x8ec259826f16f2)) (q (w 0xbc4164423b8176 0x9be03286110d2a 0x7c2114c2290c7d 0x13bc0dd8285850a) (w 0x1a407180bb055a 0xaf20ddc15f0476 0x78c0874285850a 0x1a40dd8285850a))))))) (q (q (q (q (q (q (w 0x57c05d80e30476 0x3ce0c780f28377 0x254a0afc15f0376 0xd0c2dd81e3047a) (w 0xaac626822b021e 0x2ec14183a50672 0x2aa403682468377 0x1b6136822d0472)) (q (w 0x20421b84270405 0xce4143806d0712 0x664256824f04ae 0x151c19c4081868e) (w 0xd1c23f8081074a 0x205c01481d28103 0x86a014c18f046e 0x1fc040826703b2))) (q (q (w 0x6e20ddc1bb02be 0x92a0d6c1b3035a 0x3fc09080af084e 0x82424040af828e) (w 0x57c05782e101f6 0x2ec03f818f0376 0xdb422b80be81f7 0x6c120833304f6)) (q (w 0x1cc0b2821d0446 0x174147826d045a 0x2ec082829d0132 0x57c07d824f0532) (w 0x1514182401b831e 0x6c18c80fe80e7 0x3ec12780bb0376 0x6c021828c8037)))) (q (q (q (w 0x2d4013401b81f6 0x624109808d01fe 0x2ec00d823300ce 0x6e0dd815f020a) (w 0x10e00d80e102bd 0x10c03482790509 0x10e00d81bb01c6 0x57c08284990511)) (q (w 0xf242dd40bf8036 0x4e41d581c50162 0x6240348213011a 0x112c02180bf0466) (w 0x6ec0af81050036 0x2ec04081a68037 0x10c05d80f28087 0x9c04b82608103))) (q (q (w 0x1e600d805100f2 0x214120842103d5 0x1e4127801102ea 0x10c00d800500a2) (w 0x78c02540438102 0x10c13383a5040e 0xa406f806a80f3 0xa6021801b00f2)) (q (w 0xb0c04b84350cc1 0x44035c00503d6 0x6e014801b0086 0xa61c4856d086d) (w 0x2ba021c123041a 0x12fc021806d0052 0x664127836f08aa 0x6c05d84ad08fe))))) (q (q (q (q (w 0xa600c832f068e 0x6c4d680b708a9 0x147c00d40438052 0x9540b6831a80db) (w 0x6c02183a50aee 0x10f2021c06d0052 0x6c1d28043068a 0x6e00d81430052)) (q (w 0xa644980dd04c1 0xa7a00dc0a10035 0x2d340fc81450356 0x2ec07f8111012a) (w 0x59c3e389848087 0x4840fc8437014a 0x25c22b8571169a 0x4cc4f7406d874a))) (q (q (w 0x41405a818d0642 0xfc4296806d004e 0x7bc021824f0626 0xd24135819b01fe) (w 0xd1c290819908fe 0x2ec00d800305ae 0x10e00d804f004f 0x1e604f811b048d)) (q (w 0x13b2040c52d0035 0x20402d82bb03c6 0x313400d8273022a 0x5a4089405b874a) (w 0xc4c10284ed017a 0x2061d2801b00b6 0x10c04085210035 0x9c02d408d804e)))) (q (q (q (w 0x312c365405b8086 0x3fc04a800d0016 0x1e621812f000e 0x1c04c805d021d) (w 0x23408280250626 0x16c02183f105ae 0xa82003c01b004e 0x1c03a8117005e)) (q (w 0x23400d805b0086 0x13a003c01b0a42 0x2e003801b00f6 0x3b406880030771) (w 0x97c13982fc8007 0xc197400d81a2 0x6c00582d70032 0x6c03d8081000e))) (q (q (w 0xc006400b800e 0x1484003801b0016 0x84409640038036 0x5c084827c800f) (w 0x76c04b86008017 0x2c13f898b057e 0xefc29184cf0776 0x4c00380fd0fc2)) (q (w 0x15c10880030a52 0x1c40ac84c4800f 0x2e108805700d6 0x1a006c06b0329) (w 0xbbc24940078016 0x2141ca847906be 0x974005c19f069e 0x8440018317000e)))))) (q (q (q (w 0x1e0898003026e 0x20340c08af30b1d 0x9940cf834f010a 0x5e05d800304ba) (w 0x1ba00dc0bb0785 0x3f43f083bf0552 0x13bc0cb801b0a4a 0x14a400b801300fa)) (q (w 0x2ec00380e30006 0x6e07c8260802f 0x4dc00b80bb0019 0x69429740178006) (w 0x704111839107de 0x6b429488050026 0x96400181190356 0x5c11f80ab014e))) (w 0x25800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942074387581001416719),(1,1884206),(2,1761313),(3,74962256073015388737323054),(4,131952066846832),(5,9150666051479267237934),(6,1117021361051910177),(7,34155843964615892427595790),(8,86871888511009),(9,14362787926),(10,15704932475),(11,74962256073011540446625838),(12,1007731),(13,55616417549021551885615137),(14,33249149599904920546566161),(16,1139547611097555158),(17,14362796167),(18,5132063720527578132209402448338990),(20,136899802103841),(21,9298244509318241714318),(22,139098825359393),(23,1085466478256726062),(24,136899802144801),(25,131951261278320),(26,1187982),(27,131957099806767),(28,1035927978041065519),(29,34458186136019935823126550),(30,16175038609),(31,626472622171607629907098492975),(32,139103053217825),(34,1134993977985957921),(36,1053929182410956830),(37,1974414),(38,86871687438366),(40,16979836961),(41,1035914783901474846),(42,72541378865980576190701592),(43,16107331696),(44,9298276023518905991320),(47,936836142996324439),(48,132501419073567),(50,12215099446),(51,1139543212647874606),(52,1761394),(54,343044672987716453665753920063187742441606),(57,76171181924154666487349392),(60,8855288428079671803950),(62,12148170899),(63,136350851334190),(66,9597673518),(67,10671480878),(68,138555109105784),(69,614090801749889837661069508639),(71,122105197400136856654594080),(72,1134990677236408344),(73,1139532212364083233),(74,16980091061),(75,1286297),(76,17594266632206),(78,17594266632214),(81,463901001410535466),(84,216198623455920142),(86,1080949682677350433),(89,1116992775025524768),(92,4026990640),(93,15771983918),(94,132503030833198),(96,704545),(97,98415552807026),(98,122407096755090495409217558),(101,30790016876566),(103,1499246),(104,10671579275),(106,819738701105192983),(107,4026990624),(108,85772108693537),(111,9731956782),(113,11611234350),(116,10537361547),(117,10671595675),(118,10671579283),(119,10537361555),(120,8892366550613981667356),(122,1085494518957285422),(123,8188207151),(127,12617924778),(128,7718363183),(129,846770199038492815),(131,1974321),(133,12617859226),(134,12617924762),(136,16980091037),(137,11946770586),(138,11476754478),(142,12684976283),(143,10671562899),(145,129202952192046),(146,136355213410350),(148,968390481808597134),(149,87421577379930),(152,12214255649),(154,1053942928790151311),(155,1892466),(157,1302673),(160,76473708761182573486661777),(161,2039922),(163,12617859219),(164,8154438276058642079895),(165,103365905563694),(170,1139539364089143504),(171,1080992565644124214),(173,544983387358937113),(176,4464575984431777832985),(181,914334089859023004),(183,1040426082593824814),(184,94018043199622),(185,98416089710726),(187,136899802136609),(188,5030428816701821821678905138069529),(189,95117554827398),(190,99515601338502),(193,132505916858572),(195,139100369076378),(197,8188182575),(201,57128497300358411217584175),(206,846777345595490438),(207,127004801294382),(208,128657693212870),(209,1116980129165262968),(212,87421577379868),(213,101716235460654),(214,93469830881326),(215,42041866001037801945406582338802278432),(216,7718445103),(218,33549720847840844401811478),(219,8633724805868461219855),(220,96768433111086),(222,792719856482959406),(225,12617769117),(227,8523359626942741372974),(228,1135006074090520730),(229,1085496718316118062),(230,1058445979601313907),(231,1053940179675463727),(232,1053936882281431087),(233,93469629595694),(234,131956831281199),(235,16711598166),(237,9298276037809067155484),(238,64987621918987124745617555),(239,8188272750),(240,132505580740743),(241,97318255845422),(242,1116992773346951200),(243,97318121644078),(246,1116979579208007713),(248,16175136944),(249,129207784521867),(250,3357555136988910428182),(251,131957099716655),(252,810742502202261660),(253,846776797584769139),(256,7718420571),(257,8670987631523972481070),(259,16174940336),(261,132507057627334),(262,129205233991726),(263,138549136687249),(264,129204562903086),(265,4888506426395509272677749470003226),(266,139104060088490),(267,1134975284072947737),(268,8389509211),(270,103915459821614),(272,8670789457197181001843),(276,9150404802556759113758),(279,1049465718582886446),(280,3800421123141765816351),(282,8892380109248801128494),(287,819748601005752435),(289,132506923581613),(290,1139510772894089331),(294,2039965),(296,9298217453630516314158),(297,1040428282355720238),(300,12148097178),(301,16979845277),(302,94018043166766),(303,14429708334),(304,86871620321313),(305,1302667),(306,819754100241612915),(309,100617327558790),(311,1135007165279764512),(312,132506923172013),(313,1499271),(314,139103657762927),(315,37783433413509930248003671),(316,2072817),(320,1080950780175179806),(325,1040424983082360878),(326,138549069201438),(328,942190),(329,9335137998007966294048),(330,64684246482180132349141018),(331,86869137014814),(333,13959880839),(337,131956831371311),(338,128107064934568),(339,99516339675270),(343,810744701494034478),(344,7896026217094280831007),(345,16980517037),(347,3209981193745552646175),(354,128656149405838),(356,4026925088),(363,1499250),(369,132497191215135),(384,69519064343934264601337886),(387,139102718132424),(388,1040431573171953687),(389,9150404794860983148576),(392,1085496718316093593),(395,15705333875),(397,9298244509318241820880),(399,16712081565),(401,409845160357371918),(404,8188125231),(411,211686776753012753),(412,1117019165787865203),(415,2072729),(419,15436898419),(429,16174522521),(430,66524480462880),(432,1085494515199189038),(435,1080950781652107297),(441,1499259),(444,544999332425162777),(446,1085497268072161425),(447,1085454381278830623),(448,127005002620974),(450,132506654949577),(451,138548666654744),(453,806237802928947246),(454,124807925784691),(456,2072792),(463,128658296487983),(472,463901001343385614),(481,15704416366),(485,247723820176318481),(486,128658296430639),(487,131953677164591),(490,6715330999843625779233),(492,85214298890254),(504,132501754724385),(512,594257162502757929233836335126),(519,7489927596308710514775),(520,4501419935184130924573),(521,549489738181591066),(524,1769617),(550,1859799),(555,14564294809),(556,1139543212648243404),(559,98968060395688),(562,30239724085265),(573,1135037413930401981),(584,1139547061341495411),(591,30239791243289),(600,85771570913305),(601,1761403),(611,1040418383730794526),(614,15503638614),(623,9335137963375833579550),(624,15704481907),(631,98967590625448),(640,995405479415799838),(650,9335137989766931775669),(658,1080992565644091446),(663,119309226369078),(666,1080947483117223969),(667,711631420736790558),(669,139104396075212),(678,16979796113),(680,138550679814198),(688,9298240006262598221958),(689,2072825),(696,16174489745),(697,1802393),(702,86871888756769),(710,1040431580085157911),(713,8855148803294063091727),(726,132506990280849),(733,16175038680),(735,1035908187906162790),(737,222108463186019),(738,1080944184179867760),(744,391843406298734618),(760,684627416971264024),(787,1053922586415644778),(801,1745104),(806,100615985512583),(820,1135033560404377661),(823,9298240006267967348906),(824,1085493960878817304),(829,76170812682994328076509213),(830,596756616634752614512885751836),(861,1085497818096386219),(869,999534),(914,17594266599438),(916,66524144877606),(920,544997681010171936),(924,10671562887),(929,87421510402183),(942,1139543212648317130),(945,1974488),(949,136905372278929),(953,118208171556999),(984,136351656902713),(1008,1080992564033478686),(1010,1035891143059628115),(1052,9298275992726473170974),(1057,16710942806),(1065,127007552954503),(1072,463901001410535438),(1083,129207784136843),(1086,66524144861216),(1087,1139543212648317098),(1097,86871888822305),(1104,9150287688078612226075),(1121,131951059410991),(1135,16174891206),(1139,136353804820632),(1142,1802441),(1156,6715263390866586460175),(1166,13959913611),(1181,1058472370632261837),(1202,391843406298734606),(1206,8855473083357954695207),(1207,4501523517975896342554),(1208,563016481593057309),(1221,562999986703556637),(1241,132506923581645),(1250,10671571089),(1275,128655075270710),(1307,1802385),(1318,132504708784326),(1323,1135011021960085660),(1324,1135011021960126620),(1325,98416425255046),(1390,824252750724522122),(1392,138549069307934),(1405,128658296397871),(1407,16174882969),(1415,62126165450784),(1427,100615985537171),(1433,100615985512601),(1443,824246153319178382),(1450,9298244509318241558704),(1468,136355146326136),(1469,1035926881885814886),(1471,132506721845393),(1472,391843957598109727),(1479,138553901146214),(1485,1035914785915191329),(1514,132506923409578),(1527,1117010369292337304),(1538,8634040080387332194393),(1560,594257163425198727807384281120),(1567,129206576095371),(1580,132506922918027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd7434a89710d09 0x9e170807903b6 0x5fc128835d00c9 0x48c09280df004e) (w 0x96012820d05c2 0xb84365835d0a49 0x138400b807f0216 0x96422f4025804a)) (q (w 0x1e42be4027848a 0x34091820d01be 0x2ac00d4043804a 0x6b413281e7014e) (w 0x10c0c082530356 0x5c0038003004a 0xe52003c003026e 0xd3c0428479046a))) (q (q (w 0x82c23d4017833e 0xe940f884eb08da 0xb14236802a8037 0x4341d2801b03c6) (w 0xc07a84ef030e 0x38c00380bb062e 0x13bc00b825d00fa 0x38c003800301ea)) (q (w 0x44a00bc0bb062e 0xbc1384025804e 0xd84108825908be 0x9e00b8003000e) (w 0x2d52021c0170225 0x42c12c802f045e 0xa012c361004a 0x5c012402f8a52)))) (q (q (q (w 0x1c01380430006 0xa5a003c003026e 0x17440ab40178fc2 0xc2948013002e) (w 0x2ec012c007020a 0x76c0ac8016804f 0x2c12e80ef00a2 0x9c05d83170006)) (q (w 0xe1428a400b800e 0x12441d2837102aa 0x3d4277811d022a 0x2c05d831701c6) (w 0xc6a00bc0070006 0xe9421d81a108da 0x2c05d8003002e 0x7ea005c003026e))) (q (q (w 0x3a40be85610222 0xe341cb401781de 0x51c081816b0716 0xb22013c20301fe) (w 0x2540fc8253043e 0x5c01382e1048a 0x2c00380030702 0x37c0f480728087)) (q (w 0x19bc23981d30372 0x5c0138043009f 0x2c00380030702 0x9140334025804a) (w 0x6f40be82128087 0x4140e680ef01d2 0x16202dc0030702 0xe940e5891d00da))))) (q (q (q (q (w 0xe040178bd506c2 0x16c003800b0006 0x2c01280070086 0x52c04a82ae805f) (w 0x138c48e81728087 0x25410a80ff028e 0x41412280430426 0x10e001838106c2)) (q (w 0x10c017801b0295 0x1c001800b004a 0xe54238802a8037 0x25c4305402b83a6) (w 0x17404c86330c82 0x84c15383a50056 0x1fc021801b017a 0x9400381050702))) (q (q (w 0x6e01780030016 0x5c028804f004d 0x1c00680030702 0x6c1f8801b0016) (w 0xc2958003026e 0x2e1dd8410800f 0x1e001851d000d 0x38c006c16f026d)) (q (w 0x42a00bc0070006 0x97c0e38087043a 0x4dc0018007002e 0xa2c0bd40178006) (w 0x3b4068800301c6 0xc00b800d000e 0x641514003800e 0xa8c00140078006)))) (q (q (q (w 0xc8c0648670801b 0xc26c86d10e4a 0x4a40ee85be802f 0x31c2ff8c5903c2) (w 0x127c2f082490026 0x18c3948b810196 0x5c02e81ff03fa 0x13644d986f30552)) (q (w 0x1c1a380030d96 0xc01c800300a6 0xa00dc003073e 0x25940eb40258652) (w 0x18c3b585e0804f 0x945bd80270057 0x1c00d82430006 0xe7c0018053068e))) (q (q (w 0x6e00180390006 0x9e0ac815d0ce1 0x14c00d8007004a 0xd6c048401b8006) (w 0x962a58217008a 0x178200dc0190035 0x17fc05480630ae2 0x210a017c003093e)) (q (w 0xc01781ff12ca 0xbe00686cb0c6e 0x962021c1810549 0x2dfc2d680430942) (w 0x8942f0821f0752 0x3400d802f0006 0xbc0df8258805f 0x21f4379402f8036)))))) (q (q (q (q (q (w 0x7f400b402f805e 0x34001802f0d96 0xe400183290c6e 0x64001839f0006) (w 0xda44b782e2801b 0x21840df813d095a 0xd1c00180270146 0x4c400180530182)) (q (w 0xf340068025001a 0x64415b40178006 0x4c40608003004e 0xc0128053001a) (w 0x24a00bc017001a 0x23b428a4025884e 0x6c00b8095004a 0x7ea003c007001a))) (q (q (w 0xf64003400d8cde 0x19a4000808e802f 0x7842df82a70136 0x18c2f085d10026) (w 0xd1c43b8269002e 0x41400186dd0cae 0x25c43384001800e 0x1bcc368809d0192)) (q (w 0x45bd83d90056 0xc1a382430dea 0xc1948007020a 0x60a000c00300a6) (w 0xda42098295082e 0x26402e83930d0a 0x742ea89b30752 0x1a1c345862b09b2)))) (q (q (q (w 0xd1c00180010c8a 0xc1518007020a 0xdd429d40018032 0x12dc3ae811d0aea) (w 0xc151834710fe 0xf3400c8001000e 0x174426640018006 0x127c2b88600800f)) (q (w 0x135c0fe81f7036e 0x1c9200bc0030786 0x400b801b8612 0x5e27080030092) (w 0x1a4c00184d703bd 0x1a3427080010a3a 0x3dc0014017802e 0xacc14984de804b))) (q (q (w 0x6c431d4027802e 0x2013c003004e 0x14a4000402b8a3a 0x6407b808a805f) (w 0xe942a6803e8073 0x9c01c80028087 0x6bc45040398056 0xe404e82930db2)) (q (w 0xac017801301a6 0x400b8003004e 0xe607b868e804f 0x1914315800f0005) (w 0x1632007c0270d0e 0x3c34787250086 0xac31580170006 0xc1a007c0270002))))) (q (q (q (q (w 0x1a3c25b83a906fa 0x3c4848019004a 0x5c013852f0c56 0x1b2a007c0010006) (w 0x6c0004017898e 0xc07b8702804f 0x3142e1402b8032 0x17a42e785dd04ee)) (q (w 0x4fc2948013006a 0xac00c845d000e 0x3c00d806300ba 0x428e84950006) (w 0x1e0018019006e 0x1c013805d0095 0x19042638024800f 0x18ec0038001001e))) (q (q (w 0x14042b9401b800e 0x18fc1bc85ef15fe 0xbc318851d1072 0x1c000800f0036) (w 0x6e00e85d4800f 0xc34a854b0071 0x2a00ec007001e 0x16ec3088685082e)) (q (w 0x4c34a854b00ca 0x18ac00e852f0a52 0x6000800f000e 0x14b400040078a56) (w 0x3e29080008017 0x7ca00ec0cf0001 0xcc2e2402586de 0x741e78000804f)))) (q (q (q (w 0x11642dd402b8006 0x262c33e402f84ea 0x1b443f2802f0dea 0xd1c37986c11366) (w 0x7426c800f000e 0x2e005802b0006 0x74005852b15f5 0x14a005c0010006)) (q (w 0x2c1b98003000e 0xc40bb40018002 0x134c0ae8054800f 0x400181310522) (w 0x9c1d38c3e8017 0xa4426981f706ce 0x14001800b0046 0x103c46f400b8002))) (q (q (w 0x6420b835705c6 0x1d8c003843b17de 0x141bf83a900c2 0x1e00580010182) (w 0x2e449804d0af9 0x3e31f81790bdd 0x6400382810005 0x1040078640803b)) (q (w 0xc7c1ad8261007a 0x4060801d0016 0x5c411f4001800e 0x9940c281d0800f) (w 0x1a005c1cf047e 0xfa003c0010442 0x5040a9875d0712 0x3e29480e7089a))))))) (q (q (q (q (q (q (w 0x8fa00ec2e10615 0x1b2a005c00b008e 0x5c40894027879e 0x12ec52b402b84d6) (w 0x44c0fd84a7001a 0x3c33d400d84b2 0x75437986d10c36 0x14a428f829109b2)) (q (w 0xfa007c0010006 0x861d280030042 0x1a2c2f083cb0bfd 0x7c2017c0030a3a) (w 0x7ec0068a5908ce 0x1aea006c2590226 0xe940f884eb08da 0xbc19c800d0166))) (q (q (w 0x136426980090042 0x2714001800f0522 0x72004c0070002 0xc00481c3049a) (w 0xd1a004c001138a 0x9a006c0250a56 0x3940c981c904f2 0x9ac0ce802b164e)) (q (w 0xc0048373001a 0x361e180098002 0x18042f184650d19 0x24001800d09ae) (w 0x2d1a007c001138a 0x301402f401d826a 0x1b0c37d8627074a 0x7400684d703ee)))) (q (q (q (w 0x24007852d0a42 0x2004c0010006 0xa8a006c0090ee6 0x1d0c00c829b074a) (w 0x400480030a3a 0x1b542008700801f 0xa6c00c83a501ee 0x40018743018e)) (q (w 0x3c00680130012 0x2600080090c9a 0x53406d80070015 0x24599814f023e) (w 0x73a003c0010006 0x2714000400994b6 0x93425885fe8017 0x5c408f800b0a3a))) (q (q (w 0x6fc56e81310762 0x7c1318a5b0226 0x1c0a7805d029a 0x14d2006c0030002) (w 0x1284273400f81ee 0x2fbc1ab8363149a 0x3400783a50ec6 0x296c0898171023e)) (q (w 0x1400182630032 0x1c0a6814f003e 0x22003c00b0002 0x98c0a6814f003e) (w 0x1e00180070002 0x5c40be830501fd 0x3ac068817302f6 0x26000800701da))))) (q (q (q (q (w 0xedc47386430859 0x58c2f8400b807a 0x3607680d10352 0x3440068c310345) (w 0x9cc0f2400d81da 0x20c01a80d91186 0xc2b18279001a 0x36000800701d6)) (q (w 0xc2908101005d 0x3ac006820f01b2 0x792007c001000e 0x4ec46180eb01b2) (w 0x344001856104e6 0x34000800701da 0x7dc1484019801e 0xce200cc0030032))) (q (q (w 0x214c1ca834d0046 0x3400080090106 0x2600c83a5001e 0x16fc31383110b89) (w 0x80426c84d709a6 0x2439c812b02e2 0x400380d101da 0x1e0a180018006)) (q (w 0x1a2004c00105ad 0x409b400d8002 0x3241c386ca801f 0x70c0c886688033) (w 0x33406b82e10196 0x3ac1ea401d8006 0x36200fc057015a 0x56a002c0050016)))) (q (q (q (w 0x1a3c301870112da 0x1c3d88013161e 0x3c00082d70006 0x8613c800b801a) (w 0x14dc3654023805a 0xc01d8b8e804b 0x1a52013c6cb0002 0x9c2a8402b8432)) (q (w 0x416b800f0046 0x35400c802a804f 0x416b8023004e 0x17fc06481b48033) (w 0xc00c84d90d16 0x6600082d7001e 0x2b8400080250005 0x2e6a00cc0230032))) (q (q (w 0x304001800f0462 0x6401487b10262 0x2e6a012c00105ae 0x17bc320801702c2) (w 0xa40f680250a6e 0x8c00c80c10262 0x5e00082d70006 0x2e3c1c381610111)) (q (w 0x1c001800d0026 0x8400082d7001e 0x3400e80128033 0x1c3d88021002e) (w 0x7600082d7001e 0x6400e83290bfd 0x9ba00cc00f0006 0xb5c0058019020e)))))) (q (q (q (q (w 0x542005c0210002 0x271451b83a70292 0x96c1c880d900ee 0x36200cc0170016) (w 0x5c005824d041e 0x4ec06c401d8032 0x89c05c82e10386 0x5c0058003003e)) (q (w 0x416b801d0f62 0x87c43080f0803f 0x81c02e8077024e 0x7c0258005074a) (w 0x416b81310006 0x6400780170016 0x7d42e54005803a 0x17a2005c3370bba))) (q (q (w 0x115c20c40178e62 0x4dc00283a71276 0x5c2c940198002 0xc00c872500c6) (w 0x3400980d3000e 0xd6c2b8800a802f 0x3400980d3002e 0x6a005c0050006)) (q (w 0x1a1c32280050a9a 0x36001868b09b2 0x3434a854f0315 0x2c342868b09b2) (w 0x2e0008003026e 0x173411280070451 0xc00580050a9a 0xc0058537051a)))) (q (q (q (w 0x2e00082d70002 0x400580970021 0x27dc365400b800a 0x12cc1588014801b) (w 0xc57d818b16f2 0x34003800f0016 0x3c005800315f6 0x9240078300801b)) (q (w 0x77c3158003002a 0x400185370016 0x24003800d0c7e 0x3fc07583048007) (w 0x5c40bd817d0226 0xcfc39c82630186 0xc0028001023e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h80 h95 h96 h97 h103 h109 h112 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1150 u151 151),Z2265,Z3935⟩,⟨Z343,(R u82 Z1331 82),Z2665,Z4036⟩,⟨(R Z616 u80 80),(R Z1547 u96 96),(R u123 Z2942 123),Z4163⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u63 Z3238 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1184 32),(R u112 Z2368 112),Z3958⟩,⟨(R u1 Z423 1),Z1394,Z2736,Z4060⟩,⟨(R Z666 u109 109),(R (R u32 Z1628 32) u160 160),(R u127 (R u123 Z3051 123) 127),(R Z666 u109 109)⟩,⟨Z964,(R u103 Z2043 103),Z3325,Z964⟩⟩,⟨⟨(R u65 Z225 65),(R Z1230 u96 96),Z2488,Z3980⟩,⟨(R Z509 u66 66),Z1447,Z2793,Z4118⟩,⟨(R Z747 u143 143),Z1746,(R u123 Z3105 123),(R Z747 u143 143)⟩,⟨Z1025,(R (R Z2111 u97 97) u109 109),Z3771,Z1025⟩⟩,⟨⟨Z306,Z1280,(R (R Z2616 u59 59) u179 179),Z4012⟩,⟨Z546,Z1500,Z2898,Z4144⟩,⟨Z788,(R u98 Z1838 98),(R Z3198 u190 190),Z788⟩,⟨(R u18 Z1082 18),(R (R Z2191 u59 59) u171 171),Z3912,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1155 u151 151),Z2269,Z3939⟩,⟨Z347,Z1341,Z2690,Z4043⟩,⟨Z622,(R u63 (R u32 Z1560 32) 63),Z2966,Z4167⟩,⟨(R u82 Z914 82),(R u103 Z1988 103),(R u63 Z3245 63),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1192,Z2374,Z3963⟩,⟨(R u65 Z443 65),(R u32 Z1401 32),(R Z2749 u119 119),Z4064⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3061 123) 127),(R Z694 u142 142)⟩,⟨(R u82 Z997 82),(R u103 Z2047 103),Z3495,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2525,Z3986⟩,⟨Z518,(R Z1469 u157 157),Z2802,Z4122⟩,⟨Z761,Z1781,(R Z3123 u128 128),Z761⟩,⟨Z1051,(R u98 Z2145 98),Z3895,Z1051⟩⟩,⟨⟨Z328,Z1288,Z2623,Z4018⟩,⟨Z555,(R u32 Z1504 32),(R (R Z2907 u119 119) u128 128),Z4150⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z3220,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),(R u123 Z2204 123),Z3916,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1167,(R Z2299 u173 173),Z3944⟩,⟨Z395,(R (R Z1366 u59 59) u155 155),Z2697,Z4047⟩,⟨Z634,(R u63 Z1568 63),Z3003,Z634⟩,⟨Z935,(R (R u103 Z2006 103) u111 111),(R u63 Z3266 63),Z935⟩⟩,⟨⟨Z185,Z1211,(R u63 Z2398 63),Z3970⟩,⟨(R u65 Z450 65),Z1428,Z2755,Z4093⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),Z3071,Z715⟩,⟨(R u82 Z1007 82),(R u112 Z2054 112),Z3560,(R u82 Z1007 82)⟩⟩,⟨⟨Z262,Z1248,(R u34 (R u18 Z2551 18) 34),(R Z3997 u109 109)⟩,⟨Z529,Z1479,(R u63 Z2811 63),(R Z4127 u109 109)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z1796 u97 97),(R u63 Z3128 63),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1064,(R u98 Z2158 98),Z3899,Z1064⟩⟩,⟨⟨Z332,(R u18 Z1305 18),Z2630,Z4027⟩,⟨Z565,(R u32 Z1516 32),Z2912,Z4155⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1903 u97 97) u109 109),(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),Z2233,Z3921,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1179 u95 95) u119 119),Z2335,Z3954⟩,⟨(R Z405 u80 80),Z1381,(R Z2724 u181 181),Z4054⟩,⟨Z650,(R u63 Z1573 63),Z3015,Z650⟩,⟨Z951,(R u112 (R u103 Z2039 103) 112),(R u63 (R u32 Z3273 32) 63),Z951⟩⟩,⟨⟨(R u1 Z200 1),Z1218,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3976⟩,⟨Z489,(R Z1443 u96 96),Z2782,Z4101⟩,⟨(R Z723 u80 80),(R u98 Z1739 98),(R (R Z3094 u59 59) u188 188),(R Z723 u80 80)⟩,⟨(R u82 Z1011 82),Z2064,Z3670,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1267,(R u98 (R u82 Z2586 82) 98),Z4006⟩,⟨Z542,(R (R Z1495 u95 95) u125 125),(R u63 Z2824 63),(R Z4131 u109 109)⟩,⟨(R u32 Z780 32),(R u98 Z1828 98),(R u63 Z3138 63),(R u32 Z780 32)⟩,⟨Z1072,Z2170,Z3904,Z1072⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1323 82),(R Z2643 u119 119),Z4031⟩,⟨(R Z612 u80 80),Z1535,(R (R Z2933 u59 59) u185 185),Z4159⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R u63 Z3232 63),(R u82 Z901 82)⟩,⟨Z1135,(R u112 Z2256 112),Z3929,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1151 u151 151),(R u112 Z2266 112),Z3936⟩,⟨(R u103 Z344 103),(R u82 Z1332 82),Z2678,Z4039⟩,⟨(R Z617 u80 80),(R Z1548 u96 96),(R u123 Z2953 123),Z4164⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),(R u63 Z3239 63),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1187 32),(R u112 Z2369 112),Z3959⟩,⟨(R u65 Z434 65),(R u32 Z1395 32),Z2745,Z4061⟩,⟨(R Z669 u109 109),(R (R u32 Z1629 32) u160 160),(R u127 (R u123 Z3055 123) 127),(R Z669 u109 109)⟩,⟨Z966,(R u103 Z2044 103),Z3328,Z966⟩⟩,⟨⟨(R u65 Z227 65),(R Z1232 u96 96),Z2499,Z3982⟩,⟨(R Z510 u66 66),Z1452,Z2794,Z4119⟩,⟨(R Z748 u143 143),(R u103 Z1777 103),(R u123 Z3107 123),(R Z748 u143 143)⟩,⟨Z1037,(R (R Z2112 u97 97) u109 109),Z3773,Z1037⟩⟩,⟨⟨Z308,Z1282,(R (R Z2619 u59 59) u179 179),Z4014⟩,⟨Z547,(R u32 Z1501 32),Z2901,Z4145⟩,⟨(R u32 Z789 32),(R u98 Z1839 98),(R Z3199 u190 190),(R u32 Z789 32)⟩,⟨(R u82 Z1103 82),(R (R Z2193 u59 59) u171 171),Z3913,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1156,Z2273,Z3940⟩,⟨Z353,Z1343,Z2691,Z4044⟩,⟨Z628,(R u63 (R u32 Z1562 32) 63),Z2992,Z628⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1991 103),(R u63 Z3246 63),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z172,(R u32 Z1197 32),Z2375,Z3964⟩,⟨(R u65 Z446 65),Z1404,(R (R Z2750 u119 119) u125 125),Z4081⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3062 123) 127),(R Z695 u142 142)⟩,⟨(R u82 Z998 82),(R u112 Z2051 112),Z3496,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R Z2537 u97 97),Z3991⟩,⟨Z519,(R Z1470 u157 157),Z2804,Z4123⟩,⟨(R (R Z772 u80 80) u111 111),(R u103 Z1789 103),(R u63 Z3125 63),(R (R Z772 u80 80) u111 111)⟩,⟨Z1053,(R u98 Z2148 98),Z3896,Z1053⟩⟩,⟨⟨Z329,(R u18 Z1290 18),Z2624,Z4020⟩,⟨Z556,Z1510,(R (R Z2909 u119 119) u128 128),Z4152⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1875 u39 39),Z3221,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1114 82),(R u123 Z2212 123),Z3917,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R Z2300 u173 173),Z3945⟩,⟨(R Z401 u80 80),(R (R Z1367 u59 59) u155 155),Z2699,Z4048⟩,⟨Z645,(R u63 Z1569 63),Z3004,Z645⟩,⟨Z948,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 (R u32 Z3268 32) 63),Z948⟩⟩,⟨⟨(R Z190 u66 66),Z1212,(R u63 Z2401 63),(R Z3971 u109 109)⟩,⟨Z455,Z1436,Z2767,Z4095⟩,⟨(R Z719 u80 80),(R u98 Z1735 98),Z3085,(R Z719 u80 80)⟩,⟨(R u82 Z1008 82),(R u112 Z2055 112),Z3613,(R u82 Z1008 82)⟩⟩,⟨⟨Z275,Z1251,(R u34 (R u18 Z2561 18) 34),(R Z3998 u109 109)⟩,⟨Z531,Z1481,(R u63 Z2815 63),(R Z4128 u109 109)⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,(R u63 Z3135 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1065,(R u98 Z2160 98),Z3900,Z1065⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1316 82),(R u123 Z2635 123),Z4028⟩,⟨(R Z588 u140 140),Z1532,Z2919,Z4156⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,(R u112 Z2250 112),Z3922,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1180 u95 95) u119 119),Z2337,Z3955⟩,⟨Z406,(R u123 Z1382 123),(R Z2726 u181 181),(R Z4055 u109 109)⟩,⟨Z652,(R u32 Z1620 32),(R u127 (R u123 Z3045 123) 127),Z652⟩,⟨Z960,(R u103 Z2040 103),Z3317,Z960⟩⟩,⟨⟨(R u1 Z205 1),Z1224,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3977⟩,⟨Z497,Z1444,Z2783,(R Z4114 u109 109)⟩,⟨Z724,(R u98 Z1740 98),(R (R Z3096 u59 59) u188 188),Z724⟩,⟨(R u82 Z1012 82),Z2076,Z3697,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1268,(R u98 (R u82 Z2587 82) 98),Z4008⟩,⟨Z543,(R (R Z1496 u95 95) u125 125),Z2859,(R Z4132 u109 109)⟩,⟨Z782,(R u98 Z1829 98),(R u63 Z3139 63),Z782⟩,⟨Z1074,Z2175,Z3907,Z1074⟩⟩,⟨⟨Z340,(R u82 Z1325 82),Z2647,Z4032⟩,⟨(R Z613 u80 80),Z1536,(R (R Z2934 u59 59) u185 185),Z4160⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R u63 Z3234 63),(R u82 Z902 82)⟩,⟨Z1136,Z2259,(R Z3930 u109 109),Z1136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1153 u151 151),(R u112 Z2267 112),Z3937⟩,⟨(R u103 Z345 103),(R u82 Z1334 82),Z2679,(R Z4040 u109 109)⟩,⟨Z618,(R Z1552 u96 96),(R Z2963 u125 125),Z4165⟩,⟨(R u82 Z910 82),Z1955,(R u63 Z3240 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1190 32),(R u112 Z2370 112),Z3960⟩,⟨(R u65 Z437 65),(R u32 Z1399 32),(R (R Z2747 u119 119) u125 125),Z4062⟩,⟨(R Z670 u109 109),(R (R u32 Z1630 32) u160 160),(R u127 (R u123 Z3056 123) 127),(R Z670 u109 109)⟩,⟨Z967,(R u112 (R u103 Z2045 103) 112),Z3488,Z967⟩⟩,⟨⟨(R u65 Z231 65),(R Z1233 u96 96),Z2511,Z3983⟩,⟨(R Z511 u66 66),Z1453,Z2799,Z4120⟩,⟨(R Z749 u143 143),(R u103 Z1778 103),Z3111,(R Z749 u143 143)⟩,⟨Z1038,(R (R Z2115 u97 97) u109 109),Z3823,Z1038⟩⟩,⟨⟨Z314,Z1285,(R (R Z2620 u59 59) u179 179),Z4016⟩,⟨Z550,(R u32 Z1502 32),Z2904,Z4146⟩,⟨(R u32 Z791 32),(R u98 Z1840 98),(R Z3200 u190 190),(R u32 Z791 32)⟩,⟨(R u82 Z1107 82),(R (R Z2195 u59 59) u171 171),Z3914,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1158,Z2295,Z3942⟩,⟨Z386,(R (R Z1363 u59 59) u155 155),Z2692,Z4045⟩,⟨Z631,(R u63 (R u32 Z1563 32) 63),Z2997,Z631⟩,⟨Z917,(R u103 Z1997 103),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z917⟩⟩,⟨⟨Z175,(R u32 Z1200 32),(R Z2380 u109 109),Z3965⟩,⟨(R u65 Z447 65),(R u32 Z1413 32),(R (R Z2752 u119 119) u125 125),(R Z4083 u109 109)⟩,⟨Z704,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3063 123) 127),Z704⟩,⟨(R u82 Z999 82),(R u112 Z2052 112),Z3525,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1239,(R Z2538 u97 97),Z3995⟩,⟨Z522,(R Z1471 u157 157),Z2805,(R Z4125 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u103 Z1790 103),(R u63 Z3126 63),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1058,(R u98 Z2154 98),Z3897,Z1058⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1297 18),(R u123 Z2628 123),Z4023⟩,⟨Z557,(R u32 Z1512 32),(R (R Z2910 u119 119) u128 128),Z4153⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1881 103),Z3223,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z3918,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1177 u95 95) u119 119),(R Z2302 u173 173),Z3950⟩,⟨(R Z403 u80 80),(R u123 Z1371 123),Z2700,Z4049⟩,⟨Z646,(R u63 Z1571 63),Z3010,Z646⟩,⟨Z949,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u63 Z3269 63),Z949⟩⟩,⟨⟨(R Z191 u66 66),Z1214,(R u112 Z2472 112),Z3974⟩,⟨Z459,Z1440,Z2768,Z4097⟩,⟨(R Z720 u80 80),(R u98 Z1736 98),(R (R Z3092 u59 59) u188 188),(R Z720 u80 80)⟩,⟨(R u82 Z1009 82),Z2056,Z3632,(R u82 Z1009 82)⟩⟩,⟨⟨Z282,Z1260,(R u98 (R u82 Z2577 82) 98),Z4004⟩,⟨Z539,Z1490,(R u63 Z2817 63),(R Z4129 u109 109)⟩,⟨Z778,(R u98 Z1826 98),(R u63 Z3136 63),Z778⟩,⟨Z1069,(R u98 Z2161 98),Z3901,Z1069⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2636,Z4029⟩,⟨(R Z590 u140 140),Z1533,Z2922,Z4157⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1130,(R u112 Z2254 112),Z3923,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1181 u95 95) u119 119),Z2339,Z3956⟩,⟨(R u1 Z417 1),(R u123 Z1387 123),Z2732,Z4058⟩,⟨Z656,(R u32 Z1623 32),(R u127 (R u123 Z3049 123) 127),Z656⟩,⟨Z961,(R u103 Z2041 103),Z3318,Z961⟩⟩,⟨⟨(R u1 Z207 1),Z1227,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3978⟩,⟨Z498,(R Z1445 u96 96),Z2787,Z4116⟩,⟨Z726,(R u98 Z1742 98),(R u123 Z3099 123),Z726⟩,⟨Z1021,Z2088,Z3756,Z1021⟩⟩,⟨⟨Z300,Z1273,Z2594,Z4009⟩,⟨Z544,(R (R Z1497 u95 95) u125 125),Z2863,Z4141⟩,⟨(R u32 Z783 32),(R u98 Z1836 98),(R u63 Z3140 63),(R u32 Z783 32)⟩,⟨Z1076,Z2179,(R Z3908 u109 109),Z1076⟩⟩,⟨⟨(R u103 Z341 103),(R u82 Z1328 82),Z2652,Z4033⟩,⟨(R Z614 u80 80),Z1545,(R (R Z2935 u59 59) u185 185),Z4161⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R u63 Z3235 63),(R u82 Z903 82)⟩,⟨Z1139,(R u112 Z2261 112),Z3933,Z1139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1154 u151 151),(R u112 Z2268 112),Z3938⟩,⟨(R u103 Z346 103),Z1337,Z2680,Z4042⟩,⟨Z621,(R u63 (R u32 Z1557 32) 63),Z2965,Z4166⟩,⟨(R u82 Z912 82),(R u103 Z1985 103),(R u63 Z3244 63),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1191 32),(R u112 Z2371 112),Z3962⟩,⟨(R u65 Z440 65),(R u32 Z1400 32),(R (R Z2748 u119 119) u125 125),Z4063⟩,⟨Z671,(R (R u32 Z1631 32) u160 160),(R u127 (R u123 Z3057 123) 127),Z671⟩,⟨(R u18 Z972 18),(R u112 (R u103 Z2046 103) 112),Z3493,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1234 u96 96),Z2513,Z3984⟩,⟨Z512,Z1457,Z2801,Z4121⟩,⟨(R Z750 u143 143),(R u103 Z1779 103),Z3113,(R Z750 u143 143)⟩,⟨Z1046,Z2117,Z3866,Z1046⟩⟩,⟨⟨Z317,Z1286,(R u123 Z2622 123),Z4017⟩,⟨Z551,(R u32 Z1503 32),(R (R Z2906 u119 119) u128 128),Z4148⟩,⟨(R u32 Z794 32),(R u98 Z1841 98),(R Z3201 u190 190),(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),(R (R Z2196 u59 59) u171 171),Z3915,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1161,(R Z2297 u173 173),Z3943⟩,⟨Z392,(R (R Z1364 u59 59) u155 155),Z2695,Z4046⟩,⟨Z633,(R u63 Z1566 63),Z2998,Z633⟩,⟨Z922,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3265 63),Z922⟩⟩,⟨⟨Z184,(R u32 Z1202 32),(R u63 Z2394 63),Z3967⟩,⟨(R u65 Z449 65),Z1423,Z2753,Z4091⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),(R u123 Z3068 123),Z706⟩,⟨(R u82 Z1000 82),Z2053,Z3559,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1247,(R Z2539 u97 97),Z3996⟩,⟨Z524,Z1478,(R u63 Z2808 63),(R Z4126 u109 109)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u103 Z1791 103),(R u63 Z3127 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1063,(R u98 Z2157 98),Z3898,Z1063⟩⟩,⟨⟨Z331,(R u18 Z1299 18),(R u123 Z2629 123),(R Z4024 u109 109)⟩,⟨Z562,(R u32 Z1513 32),(R Z2911 u128 128),Z4154⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1894 103),(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2223,Z3919,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1178 u119 119),Z2329,(R Z3951 u109 109)⟩,⟨(R Z404 u80 80),(R u123 Z1376 123),(R Z2722 u181 181),Z4051⟩,⟨Z647,(R u63 Z1572 63),Z3013,Z647⟩,⟨Z950,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u63 (R u32 Z3271 32) 63),Z950⟩⟩,⟨⟨Z194,Z1215,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3975⟩,⟨Z486,(R Z1442 u96 96),Z2781,Z4099⟩,⟨(R Z721 u80 80),(R u98 Z1737 98),(R (R Z3093 u59 59) u188 188),(R Z721 u80 80)⟩,⟨(R u82 Z1010 82),(R u112 Z2057 112),Z3641,(R u82 Z1010 82)⟩⟩,⟨⟨Z288,Z1262,(R u98 (R u82 Z2583 82) 98),Z4005⟩,⟨Z541,(R Z1494 u95 95),(R u63 Z2821 63),(R Z4130 u109 109)⟩,⟨Z779,(R u98 Z1827 98),(R u63 Z3137 63),Z779⟩,⟨Z1070,(R u98 Z2163 98),Z3902,Z1070⟩⟩,⟨⟨(R u103 Z335 103),(R u82 Z1322 82),(R u123 Z2640 123),Z4030⟩,⟨Z600,Z1534,Z2930,Z4158⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R Z3229 u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1132,(R u112 Z2255 112),Z3924,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1182,(R u112 Z2367 112),Z3957⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),Z2733,Z4059⟩,⟨Z658,(R (R u32 Z1627 32) u160 160),(R u127 (R u123 Z3050 123) 127),Z658⟩,⟨Z962,(R u112 (R u103 Z2042 103) 112),Z3324,Z962⟩⟩,⟨⟨(R u1 Z211 1),(R Z1229 u96 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3979⟩,⟨Z501,(R Z1446 u96 96),Z2788,Z4117⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3100 123),Z735⟩,⟨Z1023,Z2094,Z3765,Z1023⟩⟩,⟨⟨Z302,Z1274,(R (R Z2615 u59 59) u179 179),Z4010⟩,⟨Z545,(R (R Z1499 u95 95) u125 125),Z2897,Z4142⟩,⟨(R u32 Z785 32),(R u98 Z1837 98),Z3177,(R u32 Z785 32)⟩,⟨(R u18 Z1081 18),Z2183,Z3911,(R u18 Z1081 18)⟩⟩,⟨⟨(R u103 Z342 103),(R u82 Z1329 82),Z2664,Z4034⟩,⟨Z615,Z1546,(R (R Z2938 u59 59) u185 185),Z4162⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R u63 Z3236 63),(R u82 Z906 82)⟩,⟨Z1148,(R u112 Z2262 112),Z3934,Z1148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
