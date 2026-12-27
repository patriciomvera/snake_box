import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 1679437) (lf 139104127393965)) (node (node (lf 113811198713999) (lf 14631067738) (lf 113811198713999) (lf 113811198713999)) (lf 6863008549520194945170) (lf 7852433491) (lf 136905641238745)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 51133398278219) (lf 3408159)) (node (node (lf 123708011454617) (lf 138554706460786) (lf 123708011454617) (lf 123708011454617)) (lf 11806492703664571285536) (lf 123709823844512) (lf 3539291))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 15906480269) (lf 1657395038864932912)) (node (node (lf 1543675923) (lf 12483674170) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 48934106587207) (lf 14020102025498824769596)) (node (node (lf 1269787) (lf 1876174) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 1810525) (lf 3244337)) (node (lf 1417379) (lf 1679561) (lf 2007269) (lf 3359083))) (node (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 123709085573265) (lf 133605831098546)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 101717107859607) (lf 66526426882133) (lf 1056889)) (node (node (lf 981886983751221386) (lf 14630559834) (lf 981886983751221386) (lf 981886983751221386)) (lf 102816283967642) (lf 123709890978005) (lf 3326269)) (node (lf 100616656707719) (lf 1035945575865450695) (lf 8121032777) (lf 3473779))) (node (node (node (lf 10403045515) (lf 16241279004) (lf 10403045515) (lf 10403045515)) (lf 63225878454323) (lf 102158438020455122562727954) (lf 139104664576181)) (node (node (lf 5838659591) (lf 119859250413626) (lf 5838659591) (lf 5838659591)) (lf 66524816023605) (lf 136904298930391) (lf 3514795)) (node (node (lf 4362346525) (lf 15704342629) (lf 4362346525) (lf 4362346525)) (lf 95507501207548606221221916) (lf 778331) (lf 3342663)) (node (lf 15637749927) (lf 15638012041) (lf 1630362445917274154) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 6241787981) (lf 1925327)) (node (node (lf 927837190414786698) (lf 1876131) (lf 927837190414786698) (lf 927837190414786698)) (lf 1482805) (lf 7852499029) (lf 136905574121688)) (node (node (lf 119307817394327) (lf 138551351017536) (lf 119307817394327) (lf 119307817394327)) (lf 106115288604825) (lf 12765570287955624935450) (lf 3522847)) (node (lf 123158188531864) (lf 106115557105825) (lf 63229100089443) (lf 3318163))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 14027448519) (lf 63228563054643)) (node (node (lf 3422773267) (lf 14362722390) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 12617996333166656798742) (lf 139104597410012)) (node (node (lf 50029725442059) (lf 16644685944) (lf 50029725442059) (lf 50029725442059)) (lf 1414163272303001642) (lf 53332555816989) (lf 3359031)) (node (lf 1876137) (lf 1876181) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 900812294652502150) (lf 12214255644) (lf 900812294652502150) (lf 900812294652502150)) (lf 11215908654132547092496) (lf 1008921229322190992) (lf 66528306159669)) (node (node (lf 10182981059645284720658) (lf 123157516910646) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101167352135830) (lf 66526426882121) (lf 1056833)) (node (node (lf 85837127663781805736280076) (lf 133055537627226) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026781) (lf 139103053766861) (lf 3440961)) (node (lf 127005875298439) (lf 5973286983) (lf 136904835670185) (lf 3309941))) (node (node (node (lf 13624369291) (lf 1425571) (lf 13624369291) (lf 13624369291)) (lf 63225878437907) (lf 133605361361107) (lf 9298276040563618513076)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 136903762043033) (lf 3244303)) (node (node (lf 6509830169) (lf 16643981413) (lf 6509830169) (lf 6509830169)) (lf 139100906021045) (lf 53332555735073) (lf 3277139)) (node (lf 12416524425) (lf 58829979607051) (lf 1062978719843958954) (lf 3473789)))) (node (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 14027432139) (lf 1695919)) (node (node (lf 114908697059465) (lf 15704809578) (lf 114908697059465) (lf 114908697059465)) (lf 4094107701) (lf 14832804051) (lf 1121530463204868280)) (node (node (lf 119309428072601) (lf 15435874371) (lf 119309428072601) (lf 119309428072601)) (lf 7084382990303170461848) (lf 121510733373595) (lf 3260709)) (node (lf 417827) (lf 106115490054304) (lf 1089999767986790562) (lf 3490145))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 1712209) (lf 1666395090623021106)) (node (node (lf 10134659219) (lf 1876142) (lf 10134659219) (lf 10134659219)) (lf 31339772796951) (lf 118761685926086) (lf 1139544861982818492)) (node (node (lf 6107127819) (lf 14362124374) (lf 6107127819) (lf 6107127819)) (lf 103916399648939) (lf 53332555767837) (lf 3211577)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 128108608643271) (lf 3408241))) (node (node (node (lf 2885804043) (lf 1687580) (lf 2885804043) (lf 2885804043)) (lf 97318524493969) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 47830433718291) (lf 128655075131446) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558581) (lf 66526963769417) (lf 3227907)) (node (node (lf 10551960966120767406094) (lf 15369764960) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 68723570860077) (lf 1135030266232520916) (lf 3547567)) (node (lf 1384489) (lf 14564270279) (lf 1117020815994978472) (lf 3408249))) (node (node (node (lf 112161729912970) (lf 12483584058) (lf 112161729912970) (lf 112161729912970)) (lf 100617462112403) (lf 133605092909203) (lf 2039929)) (node (node (lf 118209782145171) (lf 138550948364346) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 136904298930377) (lf 3178773)) (node (node (lf 35736342732825) (lf 128658296356966) (lf 35736342732825) (lf 35736342732825)) (lf 864795044787683500) (lf 106390194929471084095471648) (lf 3424599)) (node (lf 1400875) (lf 120410282221707) (lf 7315742765) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 133050571571216) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 15906513101) (lf 7315529777)) (node (node (lf 7674638256168252850316) (lf 16644333688) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 16443482325) (lf 68727329235005)) (node (node (lf 7969822190145161576596) (lf 14362984534) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405433495704) (lf 120960977617050) (lf 3309863)) (node (lf 1466531) (lf 614467) (lf 958565) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 5436416017) (lf 134156727894194)) (node (node (lf 12013723795) (lf 16644423800) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 118761685827734) (lf 8658067577)) (node (node (lf 102264984453258) (lf 133055269191766) (lf 102264984453258) (lf 102264984453258)) (lf 846779546229620890) (lf 68725718556701) (lf 3391803)) (node (lf 10846928731713944436742) (lf 118210990497927) (lf 1908841) (lf 3506545))) (node (node (node (lf 5033517067) (lf 827420) (lf 5033517067) (lf 5033517067)) (lf 797232803100295312) (lf 63227757748243) (lf 139104933028083)) (node (node (lf 47832447000599) (lf 105565599039546) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 123709622509781) (lf 3326211)) (node (node (lf 1288081172219478030) (lf 136354475212896) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 35738221912093) (lf 6510338139) (lf 3260741)) (node (lf 7046897705) (lf 15638077641) (lf 59930564976683) (lf 3506553))) (node (node (node (lf 96216999387275) (lf 1687587) (lf 96216999387275) (lf 96216999387275)) (lf 102816619585683) (lf 1089988771796639890) (lf 13872528070710125199448)) (node (node (lf 963870386017198226) (lf 119859653066816) (lf 963870386017198226) (lf 963870386017198226)) (lf 106115288719513) (lf 8265118743802991411352) (lf 3391773)) (node (node (lf 53328528744465) (lf 133056611369066) (lf 53328528744465) (lf 53328528744465)) (lf 35738222010417) (lf 123709890896033) (lf 3359067)) (node (lf 10994736873683535806474) (lf 1053962173398221003) (lf 7315497005) (lf 3506559))))) (node (node (node (node (node (lf 1138823) (lf 11678122000) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 5436448843) (lf 1135037413930598604)) (node (node (lf 113811198697611) (lf 15033172003) (lf 113811198697611) (lf 113811198697611)) (lf 8929061901273753084066) (lf 6241853525) (lf 136905641238713)) (node (node (lf 84628054252200188107210760) (lf 128655746220096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288703129) (lf 51133398278171) (lf 3440927)) (node (node (lf 123708011454609) (lf 138555109113976) (lf 123708011454609) (lf 123708011454609)) (lf 11806492703664302850080) (lf 123709823778976) (lf 3178845))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 8707854109071898132620) (lf 1657395038596497456)) (node (node (lf 1812127763) (lf 12886327360) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 48934106488855) (lf 14020102025498287898684)) (node (node (lf 3959660571) (lf 15436726374) (lf 3959660571) (lf 3959660571)) (lf 33539064422427) (lf 53332555817045) (lf 3162419)) (node (lf 1482915) (lf 1745097) (lf 57731273482311) (lf 3391851))) (node (node (node (lf 110512261243017) (lf 286748) (lf 110512261243017) (lf 110512261243017)) (lf 4362477609) (lf 123709085556881) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 13825916982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 53332287348809) (lf 8658034785)) (node (node (lf 51131384569869) (lf 15369715802) (lf 51131384569869) (lf 51131384569869)) (lf 1548349) (lf 123709890977997) (lf 3350935)) (node (lf 127005875314855) (lf 1035941177416278150) (lf 8121032745) (lf 3539315))) (node (node (node (lf 11476787339) (lf 16643981340) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 120410953392339) (lf 139104933028053)) (node (node (lf 5838921751) (lf 123157785346106) (lf 5838921751) (lf 5838921751)) (lf 66524279119897) (lf 123709622509721) (lf 3547567)) (node (node (lf 6509830173) (lf 15705350250) (lf 6509830173) (lf 6509830173)) (lf 106115557187765) (lf 778327) (lf 3162443)) (node (lf 12416589993) (lf 8560262142083443769480) (lf 1630361895557480490) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 13825605648) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 7315529805) (lf 1925295)) (node (node (lf 927837190414786694) (lf 15435874339) (lf 927837190414786694) (lf 927837190414786694)) (lf 3825639475) (lf 6241820693) (lf 136905574121656)) (node (node (lf 101715094462601) (lf 1687619) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184553) (lf 12765570287405265141786) (lf 3178789)) (node (lf 1335331) (lf 106115288670369) (lf 106993846205060452603936802) (lf 3375457))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 14027448463) (lf 1666395641519816786)) (node (node (lf 5570256915) (lf 14631157850) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 12617996332616565440534) (lf 139104597409980)) (node (node (lf 50031738724379) (lf 16913121404) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001626) (lf 68725718605909) (lf 3424567)) (node (lf 1482925) (lf 125358554317000) (lf 1612345848116068390) (lf 3244397))) (node (node (node (lf 1138699) (lf 12482723868) (lf 1138699) (lf 1138699)) (lf 106114751783085) (lf 1008921229322158224) (lf 68727329415253)) (node (node (lf 116560313360530) (lf 12214640694) (lf 116560313360530) (lf 116560313360530)) (lf 101167352037526) (lf 66526426882073) (lf 8657838145)) (node (node (lf 2214813719) (lf 136354072559706) (lf 2214813719) (lf 2214813719)) (lf 68723839311931) (lf 139103322218709) (lf 3473729)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 1117020816129425608) (lf 3342709))) (node (node (node (lf 13624500363) (lf 12214255651) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 120410819158163) (lf 9150688575524852891828)) (node (node (lf 100615582834823) (lf 128655343566906) (lf 100615582834823) (lf 100615582834823)) (lf 94298575369917379513745432) (lf 136904298930389) (lf 3326223)) (node (node (lf 4362346513) (lf 16644874360) (lf 4362346513) (lf 4362346513)) (lf 139100906021037) (lf 53332287299617) (lf 3342675)) (node (lf 15637881001) (lf 12175256454401242972170) (lf 1941613) (lf 3506557)))) (node (node (node (node (lf 2617319431) (lf 15369109520) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 14832738507) (lf 128658297176238)) (node (node (lf 114910844559497) (lf 16241279011) (lf 114910844559497) (lf 114910844559497)) (lf 3825639445) (lf 16443416787) (lf 2072701)) (node (node (lf 119309428007049) (lf 16241279043) (lf 119309428007049) (lf 119309428007049)) (lf 9150449853405433594024) (lf 120410684874907) (lf 3309861)) (node (lf 811043) (lf 106115489988768) (lf 827491) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452199) (lf 6510223437) (lf 134706483716307)) (node (node (lf 10403094675) (lf 15436464230) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 972895731106496662) (lf 1139544861982818492)) (node (node (lf 6107389979) (lf 15369683030) (lf 6107389979) (lf 6107389979)) (lf 103916399648923) (lf 68725987057741) (lf 3277113)) (node (lf 1368103) (lf 12027664485213765386246) (lf 15504007367) (lf 3441009))) (node (node (node (lf 5033287691) (lf 14362001436) (lf 5033287691) (lf 5033287691)) (lf 106114751783057) (lf 63228026200147) (lf 112434528969722038816768052)) (node (node (lf 1677910023) (lf 133053121708086) (lf 1677910023) (lf 1677910023)) (lf 31339772813337) (lf 66526963769369) (lf 3260675)) (node (node (lf 1288081172622163990) (lf 126458870415456) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 68723570860061) (lf 1135030266232520908) (lf 3178821)) (node (lf 3288670247) (lf 15638012103) (lf 1925227) (lf 3424633))) (node (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 133605361344659) (lf 66528306077785)) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 123709622395033) (lf 3162391)) (node (node (lf 53328528777241) (lf 133056342933606) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913260) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 58827831877675) (lf 129207314800843) (lf 68726792478765) (lf 3408255)))) (node (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 14027432077) (lf 7047094321)) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 14832803989) (lf 68726792364093)) (node (node (lf 7969822186296669536392) (lf 14631419994) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405299277976) (lf 120960977551514) (lf 3162411)) (node (lf 1859747) (lf 680003) (lf 1876195) (lf 3408231))) (node (node (node (lf 110510650499207) (lf 128653061865496) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605713) (lf 6510223377) (lf 134156727763122)) (node (node (lf 14161207443) (lf 16912859260) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 118211594469526) (lf 1056893)) (node (node (lf 119857170497674) (lf 136353804124246) (lf 119857170497674) (lf 119857170497674)) (lf 103366643826858) (lf 68725718491165) (lf 3440955)) (node (lf 10847144904496058220550) (lf 127008023109831) (lf 8121032807) (lf 3359091))) (node (node (node (lf 9597722763) (lf 1875996) (lf 9597722763) (lf 9597722763)) (lf 1466419) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 3691175955) (lf 12482797626) (lf 3691175955) (lf 3691175955)) (lf 66524816023607) (lf 136903762043093) (lf 3350935)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 6510338135) (lf 3293509)) (node (lf 11879653543) (lf 14027399305) (lf 58830516477995) (lf 3539321))) (node (node (node (lf 113809185431691) (lf 1687715) (lf 113809185431691) (lf 113809185431691)) (lf 133603213631667) (lf 1089990970819895442) (lf 13872528070710125199416)) (node (node (lf 963870386017198214) (lf 123158187999296) (lf 963870386017198214) (lf 963870386017198214)) (lf 136902151184567) (lf 9150562459341049888920) (lf 3490077)) (node (node (lf 53330676293657) (lf 136355146301546) (lf 53330676293657) (lf 53330676293657)) (lf 35738221944865) (lf 123709622460577) (lf 3391835)) (node (lf 102816082665643) (lf 981897982156300426) (lf 110016824868412175078228012) (lf 3539327))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 6241755211) (lf 1067481769849749676)) (node (node (lf 783705509597364358) (lf 15033720928) (lf 783705509597364358) (lf 783705509597364358)) (lf 8929043885775664726162) (lf 7852466261) (lf 136905641107641)) (node (node (lf 88520954929289) (lf 133053792796736) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184565) (lf 12765570287955625001034) (lf 3473695)) (node (lf 105563922038928) (lf 106115557171377) (lf 123709555343520) (lf 3244381))) (node (node (node (lf 13355786375) (lf 11678187544) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 114912858300615) (lf 1990771)) (node (node (lf 3422740499) (lf 1425475) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 12617996333166656897094) (lf 139104664527037)) (node (node (lf 6107144219) (lf 15705161834) (lf 6107144219) (lf 6107144219)) (lf 32439015923739) (lf 53332555817037) (lf 3277107)) (node (lf 1417385) (lf 1876169) (lf 56631493189671) (lf 3441003))) (node (node (node (lf 756688309946753158) (lf 1335324) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288670225) (lf 123709085524113) (lf 68727597867123)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 828762948696850582) (lf 66526963769431) (lf 8658034753)) (node (node (lf 85835946946058649289785356) (lf 126458467762266) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026805) (lf 139103322218715) (lf 3375425)) (node (lf 100617059360903) (lf 1646665) (lf 136904835915977) (lf 3178869))) (node (node (node (lf 13624270987) (lf 16912449564) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 133605092925651) (lf 139104933028021)) (node (node (lf 84023517546404981246148614) (lf 12483076154) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524816023593) (lf 136903762043081) (lf 3383707)) (node (node (lf 2214797329) (lf 16241279077) (lf 2214797329) (lf 2214797329)) (lf 106115557187757) (lf 1843297) (lf 3342667)) (node (lf 11879653513) (lf 1663051) (lf 130307900137643) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 5436448781) (lf 1892559)) (node (node (lf 44533509398543) (lf 15436374118) (lf 44533509398543) (lf 44533509398543)) (lf 4094074931) (lf 7852433429) (lf 136905573990584)) (node (node (lf 119309428007063) (lf 14362001475) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184537) (lf 121510733439179) (lf 3195173)) (node (lf 319523) (lf 869298094524989600) (lf 1053968771944571042) (lf 3408225))) (node (node (node (lf 11208417415) (lf 13825671192) (lf 11208417415) (lf 11208417415)) (lf 11879702699) (lf 13893198023) (lf 1666395641519816754)) (node (node (lf 5570453523) (lf 15033811040) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 119311441748167) (lf 139104597278908)) (node (node (lf 3959644179) (lf 119861129461846) (lf 3959644179) (lf 3959644179)) (lf 1414163272302936090) (lf 68725718605853) (lf 3506487)) (node (lf 1876141) (lf 1630279) (lf 1612345298024710182) (lf 3285391))) (node (node (node (lf 1006739467) (lf 12885426204) (lf 1006739467) (lf 1006739467)) (lf 97318524526737) (lf 1728595) (lf 68727329415221)) (node (node (lf 1237015) (lf 15369420854) (lf 1237015) (lf 1237015)) (lf 100617260679318) (lf 66526963769429) (lf 3162371)) (node (node (lf 1812127759) (lf 138553095848026) (lf 1812127759) (lf 1812127759)) (lf 33539064504349) (lf 139103322218701) (lf 3506497)) (node (lf 8486285992611741450374) (lf 5973352521) (lf 1117020816129425576) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 12215148598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 9298262528114529304756)) (node (node (lf 118207768879239) (lf 133053390143546) (lf 118207768879239) (lf 118207768879239)) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3457297)) (node (node (lf 6509830161) (lf 16912449637) (lf 6509830161) (lf 6509830161)) (lf 139101174472885) (lf 106390194929471084095537232) (lf 3359063)) (node (lf 15637749897) (lf 120410416455883) (lf 8389501035) (lf 3539325)))) (node (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 15906480331) (lf 7315726417)) (node (node (lf 6493974569610265067656) (lf 16241680498) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 14832836821) (lf 68727329366109)) (node (node (lf 6789122479188201341064) (lf 16643981379) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594008) (lf 120960977617098) (lf 3326245)) (node (lf 1368227) (lf 106115221553312) (lf 860261) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 10201374744) (lf 22541666230281) (lf 22541666230281)) (lf 11745452175) (lf 5436448785) (lf 134706483585203)) (node (node (lf 12013707411) (lf 15704899690) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 118761685926038) (lf 1056863)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 53332555702301) (lf 3326265)) (node (lf 56628540153895) (lf 118211393167559) (lf 15504007335) (lf 3457393))) (node (node (node (lf 2885902347) (lf 14630469660) (lf 2885902347) (lf 2885902347)) (lf 106114751766673) (lf 63228026216531) (lf 112434676543674628493180980)) (node (node (lf 3691192343) (lf 136351656640566) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 66526426767385) (lf 3285391)) (node (node (lf 1288081172622163982) (lf 128657893703776) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 35738221977629) (lf 1135028616763703500) (lf 3195205)) (node (lf 3825541159) (lf 13490512009) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 1140973579) (lf 12886237248) (lf 1140973579) (lf 1140973579)) (lf 102816485367955) (lf 1089990970954121427) (lf 66528305946681)) (node (node (lf 819738705199775878) (lf 13825998912) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297269) (lf 136904298930329) (lf 3522841)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 1135012671898681516) (lf 123709890961617) (lf 3539287)) (node (lf 58827831861259) (lf 120410416439435) (lf 8389501005) (lf 3441023)))) (node (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 15906611405) (lf 1657395038865129552)) (node (node (lf 7674638256168252833928) (lf 16912769148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 16443416725) (lf 14020102025498824900700)) (node (node (lf 7969822190145161576584) (lf 15034073184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 990912328639266970) (lf 3244331)) (node (lf 10773348927599370633250) (lf 811075) (lf 1908965) (lf 3424615))) (node (node (node (lf 92919001325703) (lf 133051108442136) (lf 92919001325703) (lf 92919001325703)) (lf 4362477613) (lf 123709085573325) (lf 1099011914909499570)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 101717107957927) (lf 1777753) (lf 8658067553)) (node (node (lf 119859250946194) (lf 138552827412566) (lf 119859250946194) (lf 119859250946194)) (lf 103366643826842) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 100617059377319) (lf 118211393151111) (lf 7047274569) (lf 3391859))) (node (node (node (lf 10403029131) (lf 15435874332) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 136905641320629)) (node (node (lf 5838659603) (lf 13825949754) (lf 5838659603) (lf 5838659603)) (lf 66524279136297) (lf 119311441764505) (lf 3449251)) (node (node (lf 2214830105) (lf 15435874405) (lf 2214830105) (lf 2214830105)) (lf 68723839311901) (lf 794719) (lf 3342661)) (node (lf 12416524455) (lf 15638143177) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 96216999387271) (lf 14362632278) (lf 96216999387271) (lf 96216999387271)) (lf 133602945163411) (lf 5973385299) (lf 13872528070710125068344)) (node (node (lf 1253401) (lf 12885729344) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 9150593986187708924056) (lf 3522845)) (node (node (lf 106113677861009) (lf 138554169589866) (lf 106113677861009) (lf 106113677861009)) (lf 11806492703664571351088) (lf 123709823844560) (lf 3440987)) (node (lf 96218878664843) (lf 1053955576194228362) (lf 139104127639757) (lf 83572547584016))))) (node (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 7315497035) (lf 1925351)) (node (node (lf 927820697673220230) (lf 1335397) (lf 927820697673220230) (lf 927820697673220230)) (lf 8929061900174174208146) (lf 5973385237) (lf 136904835801273)) (node (node (lf 101715631349911) (lf 136352327729216) (lf 101715631349911) (lf 101715631349911)) (lf 136901614280857) (lf 12765570287955625000986) (lf 3490079)) (node (lf 123156108083344) (lf 106115557171361) (lf 1859683) (lf 3342685))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 14027448523) (lf 64329148424243)) (node (node (lf 5570224147) (lf 1687726) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 12617996333166656897046) (lf 139104664395965)) (node (node (lf 50029725442067) (lf 16242032754) (lf 50029725442067) (lf 50029725442067)) (lf 11584825526706189451290) (lf 68725987057755) (lf 3309875)) (node (lf 1482921) (lf 1745101) (lf 1612345848116297798) (lf 3457387))) (node (node (node (lf 900812294115631238) (lf 1425436) (lf 900812294115631238) (lf 900812294115631238)) (lf 4362477585) (lf 941365585509941392) (lf 66528306159701)) (node (node (lf 15944596496403) (lf 119858981978166) (lf 15944596496403) (lf 15944596496403)) (lf 101167352135846) (lf 53332287348761) (lf 1056865)) (node (node (lf 85837127663781805736280084) (lf 128657491050586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 139103053766869) (lf 3408193)) (node (lf 127005875364007) (lf 5436416071) (lf 136904835915945) (lf 3277173))) (node (node (node (lf 11476885643) (lf 1425443) (lf 11476885643) (lf 11476885643)) (lf 63225610002451) (lf 118211795902611) (lf 139104664330421)) (node (node (lf 100615582834835) (lf 15369453626) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 119311441666201) (lf 3162383)) (node (node (lf 4362346521) (lf 16242221170) (lf 4362346521) (lf 4362346521)) (lf 139101174472891) (lf 53332555800657) (lf 3162451)) (node (lf 15637815465) (lf 58829979623499) (lf 15772442795) (lf 3441021)))) (node (node (node (node (lf 89070240874630) (lf 119856431841296) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 7315628109) (lf 1892527)) (node (node (lf 82208726765350394861289480) (lf 15704342563) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7852171315) (lf 14564368595) (lf 136904768684216)) (node (node (lf 119309428007061) (lf 15033172035) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 121510733439131) (lf 3227941)) (node (lf 352291) (lf 106115490054320) (lf 1089997568963535010) (lf 3440993))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 936862535504150670) (lf 1666395641519685682)) (node (node (lf 82814444134824463330082835) (lf 1425509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 119311441748119) (lf 139104060407996)) (node (node (lf 3959644171) (lf 123159664394326) (lf 3959644171) (lf 3959644171)) (lf 1414162721943142426) (lf 68725987057749) (lf 3522871)) (node (lf 1876149) (lf 56630687899719) (lf 15638257891) (lf 3375473))) (node (node (node (lf 1812062219) (lf 548892) (lf 1812062219) (lf 1812062219)) (lf 106114751783081) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 1677910035) (lf 126456051843126) (lf 1677910035) (lf 1677910035)) (lf 1515577) (lf 66526426865689) (lf 3187075)) (node (node (lf 1288047087359016974) (lf 15033213024) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 33539064438813) (lf 1008927827197329612) (lf 3522881)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 1049465172316979368) (lf 3375481))) (node (node (node (lf 95117487743115) (lf 12482723875) (lf 95117487743115) (lf 95117487743115)) (lf 102816619602099) (lf 120410953375891) (lf 9298276040562678857908)) (node (node (lf 118209782161559) (lf 136351925076026) (lf 118209782161559) (lf 118209782161559)) (lf 94300641436780481642561560) (lf 136903762026649) (lf 3424531)) (node (node (lf 6510092321) (lf 16913309820) (lf 6510092321) (lf 6510092321)) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3408215)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 7315742797) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 128652524994576) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 14832771277) (lf 7315726385)) (node (node (lf 7674638247921714299016) (lf 16643981347) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 16443449557) (lf 68727329366077)) (node (node (lf 7969714099905612644488) (lf 16912449603) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150418326558640242840) (lf 990912328639266970) (lf 3211559)) (node (lf 1400995) (lf 581699) (lf 893029) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 15369175064) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 6510223433) (lf 134156727894226)) (node (node (lf 10403111059) (lf 16241770610) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828630) (lf 972895731106496662) (lf 25636634718)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 102816351084699) (lf 68725987057693) (lf 3359035)) (node (lf 56628540137479) (lf 127008023060679) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 5033385995) (lf 15033171996) (lf 5033385995) (lf 5033385995)) (lf 106114751733905) (lf 50033618214931) (lf 112434676557187076642734132)) (node (node (lf 5838675991) (lf 138550679928886) (lf 5838675991) (lf 5838675991)) (lf 35737953558569) (lf 103972048106303450790821912) (lf 3293443)) (node (node (lf 1288081172622131214) (lf 133055940280416) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 68723839311925) (lf 1135030266232471756) (lf 3227973)) (node (lf 3825606697) (lf 14564335817) (lf 59930565173291) (lf 3473785))) (node (node (node (lf 1215980696489771014) (lf 1335363) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 133603213615283) (lf 981902380739747986) (lf 66527500640313)) (node (node (lf 963853893275631750) (lf 117660629778496) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288719529) (lf 136903761928345) (lf 3375389)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 123709890961569) (lf 3211609)) (node (lf 10994520700901422022666) (lf 129207314768011) (lf 8389500973) (lf 3473791)))) (node (node (node (node (lf 9597689991) (lf 10200776728) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 14832738445) (lf 1657395038865129520)) (node (node (lf 1204243) (lf 12215238710) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 1761367) (lf 14020102025498824900668)) (node (node (lf 7969822190145161560200) (lf 1687653) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 120410617757850) (lf 3309867)) (node (lf 1384611) (lf 11953940565911115726914) (lf 1941733) (lf 3457383))) (node (node (node (lf 110511187370119) (lf 136349643374616) (lf 110511187370119) (lf 110511187370119)) (lf 3288702993) (lf 123709085573321) (lf 1099011914909499570)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 101717107957911) (lf 53332287348821) (lf 8658067521)) (node (node (lf 119859250946186) (lf 123159932829786) (lf 119859250946186) (lf 119859250946186)) (lf 103366643761306) (lf 105181121531399715324264476) (lf 3522875)) (node (lf 96218610196615) (lf 127008023044231) (lf 7047274537) (lf 3424627))) (node (node (node (lf 11476770955) (lf 15704342556) (lf 11476770955) (lf 11476770955)) (lf 63225610018867) (lf 102158438002440724053245970) (lf 139104664576213)) (node (node (lf 3691175943) (lf 117660227125306) (lf 3691175943) (lf 3691175943)) (lf 66524279136281) (lf 123709622509769) (lf 3482023)) (node (node (lf 2214830097) (lf 15436914790) (lf 2214830097) (lf 2214830097)) (lf 68723570810909) (lf 6376087639) (lf 3211591)) (node (lf 11342766217) (lf 14564270217) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 113809185431687) (lf 14630469667) (lf 113809185431687) (lf 113809185431687)) (lf 133603213598867) (lf 6241820755) (lf 13872528070709319761976)) (node (node (lf 48929945346069) (lf 15369502784) (lf 48929945346069) (lf 48929945346069)) (lf 136901614297257) (lf 1794139) (lf 3359007)) (node (node (lf 123705863905425) (lf 136355683172466) (lf 123705863905425) (lf 123705863905425)) (lf 11806492703664571351072) (lf 1013430876934635680) (lf 3490139)) (node (lf 102815948431499) (lf 1053962173263995018) (lf 139104127639725) (lf 9663905808))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228a4c2c46d0961 0x169a4c3c803048e 0x16a24c4c397073a 0xeaa4c5c18d0326) (w 0x261c311498d87ae 0x1e663f88798931f 0x256237fc7f10dfd 0x20e24c8c9530b76)) (q (w 0x1fc43a2499389a6 0x265e0998152932b 0x252c477855902de 0x266e03180849333) (w 0x254a3a7c6e30e9d 0x1d324c9c9751326 0x1d3638383830dc2 0x1f4a4cec1210679))) (q (q (w 0x26863a4899f8faa 0x268e3e987d50f65 0x238a4d2c2470705 0x139c1d549a78266) (w 0x26a62dd88b289cf 0x1e3a4d5c6ff0f9d 0x19e24d6c7d30faa 0x4cc47449af8b76)) (q (w 0x1bfc3c549b1928a 0x1b943f786b69367 0x26de3f887ee936b 0x15cc4dcc6b70f16) (w 0x1cde3f887369377 0x1c4a4dec43b1029 0x26fe0ce875b0f12 0x1b7c3cf49c1873e)))) (q (q (q (w 0xb224e2c5ad1387 0x26dc3e749c783ba 0x26bc4e4c6b7136f 0x27361f985149397) (w 0x26324e7c2cf0591 0x1fc43d749d18822 0x2756371870893a7 0x1c3c3d5c7cd0f55)) (q (w 0x1d5a4ebc19d0bf6 0x17ee1cf85fb0f56 0xcfa3d5c27b0591 0x1fe435b49d98242) (w 0x1adc37187fa93b7 0xd2442a47098e12 0x33416449dd86fe 0x27860d982cc93bf))) (q (q (w 0x5524f1c0ed0971 0x16ec4c749e58266 0x5bc0b58810931f 0x15cc33b862293cf) (w 0x1d143c587af0706 0x20341dd881493d3 0x66413f800e93d7 0x1c2c3ee872293db)) (q (w 0xad2135c19d04d6 0xd2c1be472385b6 0x27c6152866e93df 0x12e24f9c0230091) (w 0x187a4fac3cf07ae 0x17b42dd867f1346 0xd0c4ce49f78d72 0x27e614c8280933b))))) (q (q (q (q (w 0x27ee10e821f0d55 0x27424fec7370e89 0x14642c08583091e 0x13a434749ff8a36) (w 0x280e32c863a9403 0x3a502c3030361 0x1b943f04a0790fa 0x28263c987908dcb)) (q (w 0x25ac18684f50d21 0x1caa348c59d0b42 0x26cc2b846dd8dba 0x1f8c3f287468e57) (w 0x1fc43bc47478702 0x1ce63f287389417 0x1b2c47c4a0d8e02 0x22040074a0f927e))) (q (q (w 0x284650587e09103 0x3a509c89d001d 0x2214007487590ea 0x21c6438800e942b) (w 0x152c50bc43f0755 0x28662c085850a9a 0x1ada50bc543142d 0x152c1d547f58fea)) (q (w 0x88c1c94a1b8a9a 0x281250ec36f0d5e 0xfb428d4a058612 0x13742734a1f8a92) (w 0x16841b886aa89cf 0x28860d681af0b3e 0x4f609f80090279 0x4fe47a86111145)))) (q (q (q (w 0x24f2511c43d0755 0x158c48c4a258ac6 0x2226444800e944f 0x19f2394c7f10e51) (w 0x96c19549a19342 0x28ae370872c9453 0x28b62cf85a10d51 0x1db23b8c7d50ee1)) (q (w 0x28be3e7876d8fe2 0x3a518c6dd0e05 0x92c1c9486d90da 0x15241d54a3386de) (w 0x231426288d4946b 0x1f943f14a379192 0x1b8637087069473 0x2562383c4e90d19))) (q (q (w 0x28ee46488fb05b6 0x67439887df0e19 0xd8c12781b0947b 0x237c499887d1152) (w 0x22745024a3f8442 0x29061b2836712de 0x22ec521c24b0361 0x1c92522c96f113a)) (q (w 0x1b56388826d0daa 0x1c96522824f1175 0x21f6499887d0361 0xcea522c753073d) (w 0x1aaa523c1970332 0x2814524c59f0b42 0x22740d84a05948e 0xc24502889d92de)))))) (q (q (q (q (q (w 0xdbc1c94a058606 0x67436d8714948f 0xe7c14989be8db7 0x1c561fa851a8527) (w 0x290a4dfc6590d19 0x168431c4a43849e 0x29361b3833c9497 0xb32527c46f0969)) (q (w 0x18e2528c1950332 0x1f943bd4a538cb2 0x1a223b7c76f14ab 0x1b244834a578cb2) (w 0x1b1c4ac4a598d82 0x1b0c4834a5b8d82 0x1b144ac4a5d91f6 0x291a52eca5d0d96))) (q (q (w 0x256c45681b11486 0x6c2442c88512a2 0x1a3434782a903ce 0x6641634a478442) (w 0x1a445238a5f832a 0xe441ca867109ea 0x32a523c2f90302 0x22a2530c2a70936)) (q (w 0x158c4994a638ac6 0x8bc14d82c694cb 0x2982521ca5f1486 0x15844964a5f8162) (w 0xfd428a4a618ac6 0x25cc22a894494cf 0xd2c1a4886494d3 0xe044ca87ee94d7)))) (q (q (q (w 0x29be1ae8a6d8d6e 0x29c6474834910b9 0x29ce423835d1175 0x24ea53ac5bb0b55) (w 0x28f41764a778ac6 0x21a400742ed92d2 0x2946528800e94f3 0x255243dc87b001d)) (q (w 0xa740654a7b8b12 0x215c092893e853b 0x166c2d0863694fb 0x7360ca81cc94ff) (w 0x2a06474812310b9 0x55a3fcc7930ff1 0x9bc19d4a838e12 0x16843454a8586c6))) (q (q (w 0x1b7c3da4a878b3a 0x22a426288b89513 0x256c296893e9517 0x1fc43d04a8d90ae) (w 0xc52548c7cf151f 0xc5a18ac319034e 0x1efa18cc1a50356 0x2a4e39d87bf8faa)) (q (w 0x17e02f80630129 0x1eea3d0c9d30f41 0x1e842ef49d38fe2 0x147c20983fc952b) (w 0x1b8c3e14a978a32 0x2a6e4e987ae9533 0x1a84372c6e50f75 0x2a7615083728f77))))) (q (q (q (q (w 0x2a7e14c82a10679 0x1b32550ca390fa1 0x43858aa38fba 0x134c33e4aa5833a) (w 0x2aa63f287bc954f 0x1e6a555c9d30f9d 0x11a3dec7bd0fca 0xb6c48143df87be)) (q (w 0x96c1624aad92f6 0x1b3c3668000955f 0x1b3e51c87b08d9b 0x20fa558c6450c5d) (w 0x228a559c2d905b6 0x1cfa55ac89f05b6 0xb7c55346e38dc6 0x66c2cd858e8e7f))) (q (q (w 0x2a9e29b869c8b1f 0x1d2a55bc5bb0cfd 0x157448e46df8dbe 0x2aee32186a89573) (w 0x1ab236fc6df0f69 0x188a55ec6430686 0x28d255fc5bb0876 0x2b0628a8a358a8e)) (q (w 0x2b0e09a846f0a3d 0x22b2562c4970cd5 0x17ac55d4ac78aba 0x4d428c4abb8c56) (w 0x2b2e1da8a349593 0x1edc3d34acd8a2a 0x1aa4154866a8f4f 0x9941954acf8d5e)))) (q (q (q (w 0x1e8e3f287a295a3 0x11e2569c6430d55 0x12643574ad58926 0x1d9e3ee876695af) (w 0x1f743b14ad98ea6 0x1d8e1cf83eb0ea6 0x285a56dc6451255 0x16042c28a178a82)) (q (w 0x269635a89a495bb 0x2ada56fc3670d59 0x17b43514ab78d6a 0x2b8e16f890695c3) (w 0x12d41da84d90755 0xf441e14ae58976 0x12e2573c4bb096a 0x147a574c4df076a))) (q (q (w 0x17b43104aeb88da 0x1e763ea879c95db 0xeaa4e3c9c70399 0x150c28a4aef8a86) (w 0x2bce1a9884c95e3 0x2bd601680310975 0x18c257bc4950755 0x12e254cc72f1532)) (q (w 0x109c2be4af98062 0x136426f83aa95f7 0x2bfe1de84ba95fb 0x12e420883cf0755) (w 0x13c41d54b018afa 0x2c1612d82cc9607 0x18ba583c4130a31 0x2c26322867d1556))))))) (q (q (q (q (q (q (w 0x1a2434782a50cd9 0x2c362a08aee9617 0x2c3e48085891205 0x9941a987bb0c5d) (w 0x109425847bb8d6a 0xfb457e857d084b 0x2aee55d85dc9623 0x173a589c2990621)) (q (w 0x2c56344868d03d6 0x61258bc1e70d1d 0x10fc5114b1981da 0x2c6e4e382cc9447) (w 0x12c2411c823001d 0xe4a58ec5850852 0x96458fc3950542 0x1d4a590c1a70356))) (q (q (w 0x1d4e1cf80011546 0x2a8e307860b0b19 0x97612e82631549 0x98e35382a90cdd) (w 0x2c8414d8aa30c71 0x12d424885809643 0x67e0cf800e9647 0x2c9634485a11615)) (q (w 0xb32593c5870c71 0x105c2c04b2984f6 0xe9c27d8b2b8b0a 0x18143544b2d8742) (w 0xd02597c3ab092e 0xd9419f4b3184f6 0xe5411083909667 0x160c1eb8580966b)))) (q (q (q (w 0x2ce61a186ae966f 0x22aa59dc4970d51 0x1a2259ec8a90abe 0x166c2c64b3f8b92) (w 0x6a402083aa8b1b 0x15441d385528083 0x154e21d85728aa3 0x12d23dcc7930f71)) (q (w 0x139c4f14b4188da 0x2d0e24c863693c7 0x1ab25a2c4690a32 0x7ac3464b478a8a) (w 0xf4425a4b498d12 0x1b540ce4b4b8976 0x54c4d9856e8dab 0x2bac28a81210a42))) (q (q (w 0x2c1c28f4b4d88da 0x2f41998138960f 0x158c06b8152969f 0x2d4e13d864096a3) (w 0x160a5aac7e50e01 0x19f25abc1830886 0x19144dbc6b7136e 0x2d6e4dc856e96b3)) (q (w 0x40a5aeca550fe5 0x12d201ac03505d2 0x1a41fe410389c2 0x55a5afc5190a2a) (w 0xdfa5b0c2b71462 0x19aa5b1c6bf06ba 0xdfa5b2c29f0c6a 0x17724d0c6c51342))))) (q (q (q (q (w 0x2d543bd4b678bda 0x4cc284899716ab 0x115c227875296d3 0x1fde3fb86b688af) (w 0x1e7e3cf8b6b8f6e 0x2db627984ed0755 0xcea581c4eb1605 0x54a5b7c29f0552)) (q (w 0x57c40f4b718246 0x7c0244b738ffa 0x2702024c09d0132 0x1e4204cc45104be) (w 0x9ec31c47918f72 0x16f421b861c8f73 0xadc515877296eb 0x28c651882b69457))) (q (q (w 0x1dca5bbc1691049 0x12a43fcc6b70ff2 0x2dee3f986b696f3 0x211a5bec53716b5) (w 0x149c5ad4b7f8a52 0x1f8c3f287f29703 0x1a745c1c6b70fc7 0x1d763ae839e970b)) (q (w 0x1e7e2dd879f0b4d 0x2c525c3c4310af9 0x1e4c3b94b8989d6 0x1adc3f186a28ee7) (w 0x2de60718b788fc7 0x15f42c0817f088d 0x2e360bf85849717 0x1fea5c7c609114d)))) (q (q (q (w 0x1adc1978b918dc6 0x26bc4d1861c9727 0x1e543a78b62972b 0x1cbe3a8872e8f2b) (w 0x2e5e35b82b70ff6 0x12d25ccc353108d 0x2d6a5cdc4b1005e 0x22c458a4b9d82f6)) (q (w 0x2e861a9832a973f 0x25a5d1c1810721 0x1f543be4ba58072 0xcec45047d38fa6) (w 0x2e6c1e184b0974f 0x2eae25e84b09753 0x2c525d6c2ff0d1d 0x13842be4baf89c2))) (q (q (w 0xb2401681cc9763 0x124c58a4bb3858e 0x1ed65b587b4976b 0x38c0a94b6b8c3a) (w 0x107420c857c976f 0xeac5818bb49773 0x2eee4e4867e976b 0xb2a5dec5bb0b4d)) (q (w 0x1dc42534bbf83c6 0x2f0e17b82c69783 0x2f1632e82730c71 0x1a723abc757073d) (w 0x16e430e4bc78d9e 0xb7c0c088249793 0xdfa55ac89f156a 0x19643544bcb94e6)))))) (q (q (q (q (q (w 0x3c0748b76979b 0x58c423486990d2 0x1fc43c58571179f 0x2f325e8c6b70fde) (w 0x1b1c45d88ad1436 0x211a5e9c8b10d76 0xfbc5784bd58a5a 0x2f5e0f085ce95e3)) (q (w 0x4cc2844bd98d1e 0x1d6e3ad839e97b7 0x18dc320829f0cdd 0x17ee10b85fa97bb) (w 0x20925efc4e11751 0x12f426984b501d2 0x2f8e092884697c3 0x228a56ccad9073d))) (q (q (w 0x1e4c3bf4be58702 0x2f9e09b851e8eff 0x1de25c8cb910d6d 0x38c15b4779932a) (w 0x1e7e3cf88b2932b 0x263a5f4c9cb1165 0x20943f881810f5e 0x2fa435b84cb0fde)) (q (w 0x13645d447ef9166 0x1e563ca856e8fe3 0x22ca5c8cb910655 0x152c3544beb977a) (w 0x2fbe35488ba97db 0x141a5f8c343071d 0x4ac5aec6b716ba 0x2fd650d86a897e7)))) (q (q (q (w 0x141a1ddc3bb0961 0x1f943bd8bf7824a 0x16a23bdc6b70fe6 0x12f45f447f38366) (w 0x211c290877a97f3 0x2fee5f488b88ef7 0x2ff6164802d058d 0x2f4c5ffc6c11171)) (q (w 0x300617d868c97a7 0x263e2188441131d 0xa724f9c1df13e5 0x66c2c640b5816a) (w 0xa1e0cc8286853b 0x19aa0e5c1950395 0x1684336458d8b42 0x16460cd85908cd7))) (q (q (w 0x822142c1990509 0x6540e74209832e 0x19a62d08668839f 0xa02141c1990505) (w 0x16844f842818332 0x19be2d0866e8cdb 0x1732302c59f0c09 0x16742e545cd8b3a)) (q (w 0x173e2ce85ce8b97 0x180a2e8c59d0ba1 0x6644fc46038b3e 0x27e61bb898693e3) (w 0x2a8a562c5a11589 0x16845b24aa38336 0x98e24c826296cb 0x26ba0fcc18f03f1))))) (q (q (q (q (w 0x166432a49af8d82 0xe661cc83ea8cab 0x194a1f5c5990cad 0x64413646538b32) (w 0x6e60c681b884db 0x1172230c39b08c1 0xe6c22f445d8736 0x7de0c781f688bf)) (q (w 0xeca0ddc18d0375 0x64c2c543b3872e 0x195e361873e8b17 0x281239fc561132d) (w 0x1b1c2a949979482 0x9ae0c8826a8aa7 0x2e02176c89705d9 0xe6c22b4a058ab2))) (q (q (w 0x290635f8a6e88af 0x2c824f4c6c513d1 0xe6c04c4a6f8346 0x2c860b2873e8133) (w 0x236bc6d70001 0x1b4400046d98db2 0x636980008da3 0x672057c6ef015d)) (q (w 0x1c340ce46d38e16 0x1c2e387819c8ddf 0x672386c7110339 0x1d541cf419d8e26) (w 0xe7e3ac839e8e1f 0x1be235bc7fb0d6d 0x1f5405746f98fca 0x1bb63db86ec815f)))) (q (q (q (w 0x1bd237dc7930df5 0x1d4437e46f58ea2 0x1b9e3ee86e68dfb 0x1c6a379c7dd0de5) (w 0x1f7c37747118fba 0x1c3e3ef870e8ddf 0x1c2a368c7cd0da1 0x1f343ab470b8f9a)) (q (w 0x63d680008e27 0xe7a386c7ad0e19 0x1e2436b439f8f5a 0x1c6e3c4875a8daf) (w 0x1cd2375c7430dd5 0x1d0c3a047358e86 0x1b663a186d88e83 0x3a0cac195001d))) (q (q (w 0x66c00741a38346 0x62e0c5800e8337 0x3a0cbc197001d 0x68400741998332) (w 0x1d0e43b800e8343 0x3a3a8c887001d 0x22540074755911a 0x1d66422800e8eaf)) (q (w 0x3a3adc899001d 0x200400747899122 0x1e00381b0801f 0x6c2005c00b0361) (w 0xe742c5400d801a 0x166c2c841b18b26 0x16462cd8aa28b17 0x98a3c9c49316c9)))))))) (q (q (q (q (q (q (q (w 0x106430242638b42 0x1ede35f89ee8f5b 0x290a3e6c563176d 0x15845b447d5870a) (w 0x1f7e35e8a048fbb 0x29ba3f2c56316f1 0x64404c47fb8552 0x1324260871a8133)) (q (w 0x184c22087ee9003 0x2cf4422c6b90862 0x10a45d448779152 0x22ec45c88770962) (w 0x196c24c857d0b02 0x18dc32184970cbe 0x22ea43bcb8f053a 0x18742f585ed17ea))) (q (q (w 0x2e3c45a88b10b76 0x2a245da88b9110f 0x22c41d584930fee 0x2ed445c488d9166) (w 0x15f4218888d0d82 0x1244232848f167a 0x21de45883ab10ee 0x2e82446c7390655)) (q (w 0xde433d48918256 0x1f3c30f869f112b 0x2dec4da8a891472 0x125c57d48998fee) (w 0x150431b851516be 0x22c41d5887708d2 0x18da43bcb8f053a 0x18e24f7cb8f053a)))) (q (q (q (w 0x1c0cc4a058182 0x281423b4a438016 0x221a537c637140b 0x224442348878862) (w 0x2e5a551cb7b0e72 0x2d9616f8afb81aa 0x227a5b4c5611155 0x2d9612d827b16ca)) (q (w 0x15345fa84190b05 0x2d944508aa31176 0x2cac271882516d2 0x11dc12d88ab1162) (w 0x15f25b2c3a70182 0x1fdc54488870ef6 0x2bea3bdc44d0ac2 0x229a57dc89f156a))) (q (q (w 0x142c03983e5085e 0xdfa5bcc13302aa 0x2de44504b818692 0x1b843bf8afb04f6) (w 0x15840ad825b13b6 0x12b4271857b104a 0x30423b8b650ef6 0xe9c5c7829d0c72)) (q (w 0x113445988ab10ee 0x4ac423477b93de 0x2d8a57dc5210a0e 0x1dec45c4b6585ce) (w 0x2de652a8b7a8ef7 0x129c06c8b1b113d 0x2ec06089db0ee6 0x2cf423b8825000a))))) (q (q (q (q (w 0x12f427084f51152 0x1dec4f7844d173e 0x22e23bdc877074e 0x27be3bd86c1173e) (w 0x22e44f784e11409 0xa743bd86370d82 0x1dee5c78877074e 0x27be2be843d114d)) (q (w 0xe9c4588bdd0a9a 0x2e7e1e689c0940b 0x2e3c43b829d1409 0x2e8621e8612940b) (w 0x12f4455856117d1 0x281445c8643176f 0x15844da4a058ef6 0x300e4558bf58fc2))) (q (q (w 0x300c602c5ed0d39 0x22ec32188b50a42 0x2e3c3bd8a050cb2 0x17724f7c87713de) (w 0x115c0ce83e90be6 0x6dc2d283af0e36 0x12a422781d505a6 0x3642538b970576)) (q (w 0x1dcc397827b113e 0x276c35b88a10f46 0x2cf44128aa316f6 0x12f427084f51152) (w 0x22bc320825b13de 0x22cc14e8867114a 0x22d445588770802 0x281432c88bb171e)))) (q (q (q (w 0x2e6435042d38ef6 0x19c10449ef8a42 0xcf419d81ab140b 0x2a8e50d82630cde) (w 0x2c6e00280bb1635 0xcf45ccc0670275 0x301e4da87449807 0x27ba551c8b11545)) (q (w 0x22ec55188a117ea 0x22ac1d388b11436 0x2a8e31a8643171e 0x2a8c5facba10af9) (w 0x21dc3bd82d3171e 0x1a844ce85069547 0x26d45bd87e114aa 0x148445d844d1156))) (q (q (w 0x2bea4cec8ab0ac2 0x27bc3f08a0b0ac2 0x1134455899d1142 0x1ed4310499d9176) (w 0x19644ce8bf48f6b 0x190c5c788771546 0x26763bd82d30c6a 0x190c4ce8bb71171)) (q (w 0x2c6c44f49ef8ef6 0x276c3b984a701b2 0x22a459e8477104a 0x12f44f784e109ea) (w 0xb4c2268635133a 0xb4e3bd8877074e 0x19644cec6bb1175 0x1b5c39349ef97fe)))))) (q (q (q (q (q (w 0x1dec4f782d28e4f 0x276c3708b5085a7 0x27be1f688a68ef7 0x129a551c5430a2a) (w 0x2ad425e80e31456 0x227c5d085830afa 0x150c5c7825b04f6 0x11b4454844d10ee)) (q (w 0x129a515c8b905a6 0x2ad4071867d145e 0x44408482c9113e 0x160c2be84bd09f6) (w 0x28ac31c86431742 0x11342a183a7053a 0x21dc551846d1152 0x298c45c82d3171e))) (q (q (w 0xb4c43b8aa308da 0x28be091832a9457 0x228c4238ab58692 0x160c2be84fb0302) (w 0xa7431c888704b6 0x1ebc45c8543074e 0x22845bd8739136a 0x21dc551846d1456)) (q (w 0x221e45982d3171e 0x15f421884430fdd 0x221c3218bf91656 0x2a8c23688a90a86) (w 0x298c45c887705a6 0xb4c43b8aa308da 0x221e2a18bf48fdf 0x227c06c87f9094d)))) (q (q (q (w 0x35c25340d984f6 0x298c3fcc7f91457 0x221c25e84f5104a 0x113423688a90fde) (w 0x21dc1698b8f1546 0x2f4a443cbff0fdf 0x10545e94aa38832 0x27bc28d4afb8a2a)) (q (w 0x56c2a18b510242 0x27542a18aa30b06 0x2bec2268a2b0eea 0x12f427a88a9104a) (w 0x221c551857d1762 0xb4c2a187ef0d6a 0x223438042d390ee 0x21de09287cc8fdf))) (q (q (w 0x1902443c4911685 0x229a446c6390926 0x1e9c5b349ef8c1a 0x28745974aa38fee) (w 0x2a8e55188b495f7 0x2d0e3f08bd50d39 0x1812169c9ef05a5 0x2ede3568ba1844e)) (q (w 0x261c3104bd397da 0x1b6a5eac4310882 0x2ec23b4bed86b6 0x1b3e367869e97eb) (w 0x1daa5fccc070705 0x1c53c4c098db2 0x18ea605c00b001a 0xb945524c0d889a))))) (q (q (q (q (w 0x1d406e835506b2 0x54c1c08383002a 0x26d4370874502aa 0x54a1acc9f913b6) (w 0xb7c4db47098e12 0x211c0928b50981f 0x30460ad8181104a 0x1f8a593c25b164d)) (q (w 0x2f02609c8b50bda 0x1aba5e0c7030996 0xb3c5f84c1586ce 0x1ed62f687b497e3) (w 0x29e260bc9f914d9 0x209260cc0f101e6 0x104428a4c1b96a2 0x150c5d8846d183b))) (q (q (w 0x308623884ba983f 0x47a611c3bf0975 0x1a72049c3950126 0x16242f6862b0dca) (w 0xb3c0494c258c8a 0x1f3c265867b104a 0x182422389b517d2 0x309445a88b30b76)) (q (w 0x24e459864508aa 0x24c4548b1d1751 0x124424d84950a42 0x1504455854b1176) (w 0xb4c45b88b10756 0x2c7459e40938af2 0x124424a8093114e 0x15e445883ab0a82)))) (q (q (q (w 0x2a244c788a68127 0x228c53986a10fd2 0x22dc32285210126 0xeac2a588bb05a6) (w 0xe4a049c8b31162 0x22e24c7c2390686 0x1f4c4d740938126 0x1f4e22a84cb0a0e)) (q (w 0x2fac34e8a390f35 0x182445a85890bda 0x22a45d484b1075a 0x60441281250fa6) (w 0x211c24884950a42 0x22dc32285411156 0xeac2a588bb05a6 0x1a823cdc8b31162))) (q (q (w 0x1e6c4518a731706 0x191424a85210b0a 0x152c45d82d3116e 0x2f2a3cdc8b10756) (w 0x15843cd47d38e9e 0x22c41d585411156 0x2cf63a7837e8f37 0x27bc45c80930f35)) (q (w 0x1e6e16783908127 0xeac24c84951629 0x1dea049c0931162 0x24a5e5c825024a) (w 0x301c1bf409393de 0x2d445aa850697d7 0x56c0c08825024a 0x22443138506980f))))))) (q (q (q (q (q (q (w 0x5fc5e54c258d42 0x1ab25e5c15b088e 0x12d41a18a730926 0x1c243a280cd06fe) (w 0x209409289b505ce 0x211c0c1817f1146 0x15f445883ab088e 0x309e049858102b6)) (q (w 0x14b41ae87470d41 0x2d9441247478c8a 0x261c3f6817f0e9e 0x14b41ae87470d42) (w 0x1d1e0ad86451146 0x22ea5b2c0930b01 0x1d1c60b85eb1672 0x110460888a317aa))) (q (q (w 0x56c04988471796 0x276c37089b50f5e 0x12e25e5c2d3116e 0x54c2148c29819a) (w 0x15f40ad8847024a 0x15f45e588a9184e 0x2d944ed86e10126 0x35c5e04bcb9172)) (q (w 0x60441284551822 0x309e2f5861c9783 0x129c615c25b13bd 0x1dcc167889f0c5e) (w 0x276c5ac8c0f1552 0x1872607c64516f6 0x2bec2f586071352 0x303c3d788bb0d52)))) (q (q (q (w 0xeac24b84bd136a 0xb9c5ac49a99162 0x2f544534afb9146 0x1aa42f589b50f5e) (w 0x10c44d48afb1176 0x125c25e80930b06 0x22a422a84ed104a 0x22dc45883ab09b2)) (q (w 0x26a65e588b905a6 0xb9c356834317d5 0x2f043a388a31176 0x20944d4884702b6) (w 0x136427684971152 0x24c45883ab1796 0x1d1e16988b71172 0x19f24d4c6430c55))) (q (q (w 0x1d3c3e7837f157a 0x14523b6c7750eda 0x18344224afb884e 0x2d9a422c6450c12) (w 0x19142c489af1522 0x2f062318ba89523 0x22bc28c812106b1 0x2f2e4018867114a)) (q (w 0xe043a58a8917a9 0x2d1c35483430bd6 0x2f2c24988451176 0x228c4c38447108e) (w 0x132c412818102fe 0x22dc04988b10756 0x29e25e5c15b05a6 0x2f5625a8b9b016e))))) (q (q (q (q (w 0x303e28a851900d2 0x22c41d58c2d88c6 0x1db43e94c2f8126 0x146422684a70eea) (w 0x35c173877b0242 0x60c0bf88a3104a 0x22a45e5815b088e 0x24c2c0857d185e)) (q (w 0x228c1ac88468edb 0x219c45288af0302 0x275460d880302b6 0x56c28c81210d6e) (w 0x182430243598882 0x22ec5a386a9044e 0x1db41ac8493108a 0x16042be8c2f1152))) (q (q (w 0x22dc04988b10756 0x1d1c45588b905a6 0x1db61a48bea86b3 0x1104401816516a1) (w 0x229c35b89d50b06 0x1dea3bac5190242 0x1464090877502b6 0x123c27688a9104a)) (q (w 0x1d1c455835909b2 0xd6604988b10756 0x2da428a8427114d 0x17ac5f747478afa) (w 0x1d1c2318a628eeb 0x1364531474796d2 0x22c41d583590e8e 0x17d44e043598126)))) (q (q (q (w 0x13ac5b247478bee 0x1dee45883ab06b2 0x13ac3e9c4470af9 0x2d965db86a8908b) (w 0x2fbe45d8bcb8cc6 0x18342138bb50a29 0x17fc1508c0a9837 0x2d2434686a90d5a)) (q (w 0x2d0a617c8b10cc6 0x18345c48643136a 0x22ac30488b50bda 0x22c41d58359114e) (w 0x24c453860917de 0x2d0e45883ab06b2 0x27545a881210a31 0x181c35b8825176a))) (q (q (w 0x22a43bd815b1716 0xd642758b43185a 0x2e2645883ab0126 0x228c30e8b630ee9) (w 0x56c4228183108e 0xb3c049857d0862 0x13ac34485b90d1a 0x1ebc45883ab06b2)) (q (w 0x2d7c24989b50e8a 0x24c5a1877b1712 0x15f23bac8b10756 0x1dee1d584eb1836) (w 0x22c40498b430eea 0xf9428a477586b2 0x113425a4845889a 0x2d8e1a58a6c9687)))))) (q (q (q (q (q (w 0x2e26296812b1849 0x2e2e1c186df0c45 0x2da4458877b114d 0x24e04983590eea) (w 0xd66092852d0a0d 0x16323bac0c11635 0x96c19e477b8552 0x1efc3be4b1b8242)) (q (w 0x2fbe1d684ba976b 0x1aba60dc02b0975 0x302a3bdc6a90ef6 0x2b6422f4c0b9162) (w 0x1406280862a88bf 0x1d8256ccb7f1159 0x125459d4b7f8db2 0x5ec1bf4b3b8ef6))) (q (q (w 0x188c0eb867a984b 0x2ec23d4c2d8b86 0x302a618c4b90962 0x228a619c3090606) (w 0x5bc4514c358706 0x19fc14a8654986f 0x197c23286369873 0x30e661c86789877)) (q (w 0x18e261ec0ef0971 0x10541fe4c3f8cc2 0xdb412b8c0a9883 0x200c50e8391072a) (w 0x56c0bb81751146 0x1c4c3c2853c9887 0x129c22686368e27 0x18ac056845c8f0b)))) (q (q (q (w 0x14dc4234c458c5a 0x228c6198824988f 0x30ce0bb81731886 0x21a643480ed16ed) (w 0x54a5bbc0f31845 0x103c2fd4c43819a 0x17ee2dd861d0c46 0x31262d383ad0971)) (q (w 0x103e20784050bb9 0x12c2607c46d181d 0x2b46044c4b876e 0x6dc315862d188a) (w 0x169c2d6804b0ce6 0x3bc1d68a79113e 0x2f8425a84b11736 0x131425e8867114a))) (q (q (w 0x2b62698825099a 0x46a5f0c6451809 0xd9c19f4c09816a 0x313e154866e989b) (w 0xa12628c3bf0971 0xd0419f8c538536 0x315e1dc84b898ab 0x1aba62cc3b90755)) (q (w 0x1cac0a94c5b8666 0x317612d82b68e57 0x29e262fc7450705 0x11e2630c0ed01d2) (w 0x2bc4631c51b017e 0xfbe1d3854307de 0x146431d81211451 0x90c17287b69453))))) (q (q (q (q (w 0x31962f688b48f6f 0xe4408e8a5f023d 0x319e2fa861c94bf 0x31a61d183cf1861) (w 0x31ae1d183b71861 0x18ba636c0cd1685 0xe9c3bd4c6f889a 0xff428d4c718832)) (q (w 0x11e400480bf18e7 0x9ec1634c7596be 0x33416787aa98ef 0x21dc0a98383113e) (w 0x32a3d5c12502c2 0x2c608e811f0162 0xdfa63cc36b1815 0x36255ec9b7157a))) (q (q (w 0x1c740fc40d9889a 0x26e42b84c7b8e16 0x31fe1868a5e98fb 0x2aea640c2fb071d) (w 0x146428d844d07ca 0xb2c14c82869577 0x28744514c83859a 0x209250ecc3302ee)) (q (w 0x1a3c619c8a3061a 0x321e1678382990b 0xeaa644c44d0a29 0x314226dc4e509b6) (w 0x13bc1d54c8b81e6 0xc341ca4c8d89ee 0x324624c8b0a991f 0x263624a84171319)))) (q (q (q (w 0x1452649c66b0d19 0xc343474c6398c6 0x325e1a5837e992b 0x72a64cc34b0701) (w 0x16dc01681dd0582 0xbd434542c18972 0x1b5c38c4c9b8cca 0x17fc1b586ae993b)) (q (w 0x19941b486ac993f 0xcfc05e82849943 0x181c2c74ca38676 0xe8c1ec8b0a8b1f) (w 0x1b4c38881f6994b 0x1fd43df862a8e23 0x32a6154866a994f 0x2eb2655c1210e11))) (q (q (w 0xe9c0494bad8b8e 0x104c5d84cad8746 0x69c3354caf8822 0x11543fc4cb18b9e) (w 0x138427a88a9104a 0x9ec100833a8ff3 0x32d623986409967 0x1aaa65bc2270d59)) (q (w 0x5dc4514cb98bd6 0xa84605884706de 0x32f606a81529977 0x32fe20e84150a29) (w 0x15ca660c5491799 0x32fc26d417b82f6 0x131c0bd4cc388da 0xc0417d88251146))))))))) (q (q (q (q (q (q (q (q (w 0x331613d833c82f7 0x13a441281690fbd 0x211c0b98b5a998f 0x136c6618cc09993) (w 0xafc5cb889e9983 0x30da661c25b019a 0x32ec65c4ccb861a 0x1e2c3d785710c3a)) (q (w 0x31e61508c789973 0xe3a666c5550af9 0xd4c5c44ccf86ca 0x27342478c629713) (w 0x334e0f385ce99a3 0x1dfc253814b0a0d 0x1f7c4ed814b8ee6 0x331a66ac8a908aa))) (q (q (w 0x331e25e8cd5097a 0x177c32580590ec5 0x10cc55187638d3a 0x22cc2c485ed086e) (w 0x1f843d1856d0c1a 0x331c4da8b7b0f16 0x12f445388a5115e 0x22ec5c788b5116e)) (q (w 0x33244124cc7915a 0x12f44568cd589d2 0x276c0a58b5a99af 0x335c454814b88aa) (w 0x335e25e88b7115a 0x335266cc07302a9 0xfb46314cd5897a 0x13bc51a83ab19b7)))) (q (q (q (w 0x12f466444ef89ee 0x22ac66a84ef104a 0x22b445388b119ae 0x16242d344ef998e) (w 0x74c4e044f7875a 0x83c325864d198f 0x187c5ba861d0806 0x2a8c2d485df0d3a)) (q (w 0x22cc60985890bda 0x1e8c304860d116a 0x2dec3d787e10f3a 0x229445789b50fea) (w 0x16e445b88a710ce 0x18246324cd59176 0x229c4da87e10d3a 0x335434486431176))) (q (q (w 0xe8c3318b1498cb 0x33240b78c8499ab 0x6dc44f4c8596b6 0x228c1f482fb0db2) (w 0x186c30a83830bba 0x321426b81690ae2 0x116c3ae870f0eee 0x1a3c31582cf08a6)) (q (w 0x16e42de84010c86 0x169c2d683ab162a 0x335461883ad076a 0x183445a88b30b12) (w 0x1e743df87a30c12 0x1fd45bd87450f16 0x229445788b1136a 0x13fc33888a710ce))))) (q (q (q (q (w 0x114e632849f116e 0x114a26bcc95186d 0x135a229c8ad09de 0x1ec53c44d78b72) (w 0xec42d3477780fe 0x2a434486cd0b72 0x162431586310c86 0x18c414783ea94f3)) (q (w 0x29e45224c378c56 0x183445a88b307ce 0x141428380570c12 0x12fc3bf879d0f7e) (w 0x52c4ed87f50986 0x229c43388a5115e 0x1a320a5c8b708aa 0x29e631586431996))) (q (q (w 0x30d6167830d1869 0x22a2632c5ff0d55 0x13bc45684530296 0x114e5e583aa8297) (w 0x1b625e5c3d90d11 0x18c444f804b04ce 0x113407788690ec2 0x7425884b90766)) (q (w 0x169c2d483ad0792 0x99e4548867114a 0x15b40b4882509ae 0x17b43b147618ae2) (w 0x1f8445288af1546 0x22d45bd87a3136a 0xfd44348b5a8ec7 0x1ddc387842f090a)))) (q (q (q (w 0x1134237875f0c56 0x7425884b90766 0x22bc2d385a9075a 0x1e7445488a7114a) (w 0x12c2434c7f50f7e 0xf94315844d159a 0x185434485dd0c86 0x1d8c45d88690b72)) (q (w 0x10cc21b843b1006 0x1efc3d187610862 0x1fd45bd878b0f3a 0x182445a8589136a) (w 0x22ac45388b11152 0x32ec5f24761916e 0x1aac18686190686 0x17ac3a2868d1972))) (q (q (w 0x2b362018bc890d3 0x2dd432187630d12 0x162455185ed0d3a 0x22cc4da87e10f5e) (w 0x128c5414be5916a 0x1cc423816316b6 0x32161d688a7085e 0x209465d84c716b5)) (q (w 0x26d434688690d56 0x6d404c48698bd6 0x18b412d82c7113e 0x21a432186830c56) (w 0xeac2f785f10b92 0x32141f283ed0bba 0x169c2d483af0366 0x229c45788b10b72)))))) (q (q (q (q (q (w 0x1fd43df879d0b12 0x21a645b8b7b0f46 0x186c26383831865 0x1e2c3a2857116b6) (w 0x30ca664c2cf136a 0x211c664816902ee 0x1fd43ce8c850b4e 0x7d465d8ba69867)) (q (w 0xec425086cd16b6 0x2e9e0f88867114a 0x185404c817b113d 0x29145d385a70b7e) (w 0x17bc2f883c503d2 0x17742f183ab07c6 0x30cc1f283ed085a 0x18b4228845904b6))) (q (q (w 0x1a2434786430c56 0x2f9445d8cd510d2 0x162445288af1162 0x1efc3ce89b50f16) (w 0x22d45bd87a30fea 0x22ac45987610c12 0x169a04cc8b7114e 0x209453c84a109ae)) (q (w 0x10c42b8856d02d2 0x1e2c3ce87bf0132 0x22d42c489b50fea 0x27bc45987610c12) (w 0x22dc45688a70296 0xed4618409989de 0x1914350414b8746 0x10b64d6856e82f7)))) (q (q (q (w 0x1c3c00e875f0765 0x10dc21986470b52 0x22bc3cf8be90b76 0x1fd43ce88b3114a) (w 0x26d43c585890ada 0x135e24f88b91166 0x99c25c8be31885 0x16243cf85bb075a)) (q (w 0x1efc3ce89db0dc2 0x127c45b88b30fea 0x134c41284bd1156 0x13be45b88b909ae) (w 0xecc3af84330e1d 0x16a4133801d0ae2 0x113431586730b4e 0x133426980ad104a))) (q (q (w 0x13fc26b84bd09a2 0x162445288af09de 0x1efc3ce89b50f16 0x22dc45c88b30fea) (w 0x8342ef40ad893e 0x7540ce85f10c3e 0x192433f85a90e36 0x16ec21b84330c8e)) (q (w 0x219c45288af17d2 0x26d43e787af0b12 0x2dec3d187f50f3a 0x2a2c2b682679166) (w 0x22e44da878b015a 0x1d7a056c8b7116a 0x27bc05644d78e1e 0x26604c88ad171e))))) (q (q (q (q (w 0x1b6a056c3a30a9d 0x55a277c23d0486 0xa2c135476181c6 0x1c6c3e4865290d3) (w 0x26e45e7856e935b 0x104c57b4a79915a 0x14345db8bcc974f 0x2d325dbc65907da)) (q (w 0x306441283f502d2 0x2d3606688a701de 0x1e125e7c64314dd 0x2fa44ed86430ee6) (w 0x2d0e5a185068f0b 0x26b614b84851359 0x2f9623880f10969 0x1a7260cc65b0c6d))) (q (q (w 0x1c324d6c6a3135a 0x18843e385bf0426 0xa5c21986530c3a 0x2dd434e89ad090a) (w 0x26d460987af0fc2 0x22cc5c788b50bda 0x229445788bb13de 0x26431288ad10ce)) (q (w 0x14144554c3394f2 0x1ddc21783e5176e 0x32e43bf843b1006 0x196445389b513b6) (w 0x18dc31c80c1089a 0x2c5414e83d307b2 0x2d242dc8b8f13de 0x30cc32c868d0d12)))) (q (q (q (w 0x26445688b11172 0x55a5dbca79097a 0x16ac1d9801b0032 0x1c3c0ce875f03a6) (w 0x10cc10986510e36 0x187430f869d0ad6 0x1ebc3f086e10f3a 0x26d44ed87f51826)) (q (w 0x22ec5c788b50bda 0x134443388a5115e 0x22cc2dd84cd098a 0x2edc4568a7913de) (w 0x55c0db80768e1f 0xeb444f804b0b56 0x12c406680ef18c2 0x2f8c283475f896a))) (q (q (w 0x1d74375875f089a 0x2f442b5843b0866 0x22cc2dd88a5115e 0x1dfc37084d1099a) (w 0x20943fa879d13b6 0x12f43388a8b09a6 0x2b2c607456b93de 0x22aa375c8b1130a)) (q (w 0x2a2c38786eb0ad6 0x29e425e8bb70ce2 0x26604c88ad114e 0xa022b5c2bf0c79) (w 0x9fc1a046eb8536 0x1d7e38d87c88e1f 0x2644568c471175 0x2b2e247847a94f3))))))) (q (q (q (q (q (q (w 0x2b664558ad90131 0x33625dbc7cf0cf1 0x7d44504bd18242 0x228c22c83670db2) (w 0x190c00e8381188a 0x1aa42d385a90686 0x17ac30c86150d5e 0xf943b385e30bba)) (q (w 0x11fc28a875d148a 0x219c45288af089a 0x162420784ff0a42 0x12243af8c3688b3) (w 0x99c21b84590c56 0x2aa43ce8573081e 0x1fd43a2878b0f46 0x22d42c489b516f6))) (q (q (w 0x22b445288af0c12 0x2b6453c86930132 0x22dc4f788b3114e 0x11665338bd484cf) (w 0xed43cf8b151171 0x18ac2178643075a 0x22c422c844d0a26 0x30d43474513914e)) (q (w 0x12842d385b90c2e 0x1f241f28c370bba 0x335438d882518c6 0x2a2c26284c3098e) (w 0x229445788b11152 0x22dc2c484bd0d26 0x10645d044a19166 0x190c3e4c6ad0d52)))) (q (q (q (w 0x1164289844d0c56 0x103c55d8bd10942 0x1b843d18aa90f3a 0x276c5bd87f50e8a) (w 0x182445a8589136a 0x22cc13384bd0906 0x229c45b8ad913de 0x29e404c8521115a)) (q (w 0x190c32c8bfa84cf 0x120e17086da88b3 0xe0a250c3a70c09 0x1d142b9867f0c36) (w 0x1fd44da8a09133e 0x26ac32b451393b6 0x3345a6889f02a6 0x13f432183b50976))) (q (q (w 0x183414e8c3b0c6e 0xfb409084e7104a 0x145428c89cd1172 0x303c23684bd1982) (w 0x26429088ad1162 0x229c56c8a7904ce 0x31e411383708ae7 0x20943568307061a)) (q (w 0x19645e68b490d1a 0x22a425e8a8b098e 0xccc5c888a08c37 0x96c3028a1f0242) (w 0x1ab431c8343044e 0xa7422c88a70d52 0x27bc30d8b8f0caf 0x29e41338ad90ae6))))) (q (q (q (q (w 0x99e04c8521115a 0x12922b9c455094d 0x56c50e461b88aa 0x14841338a79108e) (w 0x2fa204cc8ad0132 0x11c425842678c8a 0x3443a949ab876a 0x129c00d83af0c96)) (q (w 0x209422a861b0c56 0x12f427084f51152 0x6e43388a5115e 0x83c32583c7198d) (w 0x169c2d4861f052e 0x16e4609869d0c3a 0x6c2be8b250a42 0x2a241f483e70bbe))) (q (q (w 0x1e743df87a31472 0x2dec3fb8aa30ee6 0x22dc2c489db0fea 0x288c43388a5115e) (w 0x22cc4588099195a 0x182445a85ed0c1a 0x333200dc8bb114e 0x6c16983a109e2)) (q (w 0x22c404c8cad1446 0x2a8a00dc8ab114e 0x16243228be10a02 0x28e43fa87bf1156) (w 0x22cc00d88b916f6 0x229c30488b50c1a 0x2f3c5f440d19176 0xa7465684bd09be)))) (q (q (q (w 0x22e445386090c1a 0x34445b82d30036 0xb4c1d08ccd0132 0x32b451180d1116e) (w 0x6e45388b10132 0x2c0c270854318c5 0x34413388b881a3 0x26465688b1097a)) (q (w 0x162455183e50036 0x22d430688b3116e 0x99e45388bb0c12 0xf145928acd0ec5) (w 0x150c5f080931172 0x2a24133857d0a42 0x2dec3fb8aa31472 0x32b451188b70b12))) (q (q (w 0x183445988b10132 0x229c30488b50bda 0x99e00d84ff1176 0x22a441280d70f09) (w 0x13c426f84f31172 0x1824306829d097a 0x26413382d3114e 0x11b41da84b0875f)) (q (w 0x2f2421a89ac8a03 0x229445786710d12 0x1d8e34e8643078a 0x3643b184cb1171) (w 0x18dc31c88251006 0x228432181810306 0x29cc1a9869d1146 0x1fdc6098a391512)))))) (q (q (q (q (q (w 0x211c28088a916f6 0xebc2c2857d0a42 0x6c133862505a6 0x183445a829d0bda) (w 0x32b451188bb0c12 0x6e45888a70132 0x36625e87f90131 0x2f8c0aa8073085d)) (q (w 0x160c567815b082a 0x32b451180931436 0x26400d88b1114e 0xb1a133c6b713aa) (w 0xb7c318889f04b6 0x13cc454882508aa 0x6cc167826709be 0x1e7c2d4867f075a))) (q (q (w 0x1efc4cf85890b76 0x1fd445a88b30f3a 0x36445c86090c1a 0x22ac45b8099114e) (w 0x11545fb40d9897a 0x52c4ed88a90efe 0x22dc50d85211156 0x288c06c857d108e)) (q (w 0x26445388b1195a 0x116453740d98036 0x137c304860d053a 0x6c65688a7097a) (w 0x99e04c80d905a6 0x18e41678cc315d1 0x32b432c868d14de 0x26406c82d30036)))) (q (q (q (w 0x1824306829d04ce 0x11345fb43af914e 0x22823b1c3b50962 0x305c4c383490f56) (w 0x228c265882502fe 0x22a45378c1108b2 0x1d3c4ea877f0ec6 0xebc45c86b713b6)) (q (w 0x211c304860d053a 0x16142be815b0a42 0x229c6568a2304ce 0xb4c00d88ab1162) (w 0x2d1a06cc09901b2 0x18140d582270b1a 0x99e2a28b030ef6 0x10bc35b89d517a1))) (q (q (w 0x287c6318515095a 0x56c2be826707da 0x3642a286090b06 0x22c46568a230036) (w 0x195a133c8a70132 0x182425e82670c1a 0x6c06c85450afa 0x229c04c8cad1446)) (q (w 0x1994346401b9162 0x36622a8c068133 0x16142c184f11435 0xebe36488a284cf) (w 0x6a22cc6e30659 0x36442346578d8e 0x1e164ce801a81b3 0x304438187711455))))) (q (q (q (q (w 0x22dc2c18455075e 0x286c21e88a9104a 0x2c0c27084f505a6 0x22ac00d88b109e2) (w 0x1e1432b88ad114e 0x1e7e00d8bff097a 0x22dc0a580d91151 0x229c3cf8a191156)) (q (w 0x22c43c28a1b0a42 0x1d8a06cc657115a 0x354537815316aa 0xbec2e2889f053a) (w 0x196434686090d12 0x604412812501b2 0x229c50c815b1156 0x22c450d854b0a42))) (q (q (w 0x22b43cf857d108e 0x6c1d787850cae 0x114a06cc01b17fe 0x15e436088b90c12) (w 0x286406c843d087e 0x195c45687850f3e 0x36600d88b1114e 0x13ac2a282d319b5)) (q (w 0x22b42788b0309c2 0x22c435d88bb0d8e 0x52e45380d90036 0x2ffa1d7c43d1605) (w 0x26720a5c01b0296 0x1b1c456857d0a8a 0x22ec61784528caf 0x288c21f85410d76)))) (q (q (q (w 0x1b1c4568657087a 0x52c4538bff1162 0x1aaa00dc01b01b2 0x125c33540d98446) (w 0x1d1a32bc68b0297 0x141a3b1c6510c9e 0x28ec33d47858256 0xb405d81948f3f)) (q (w 0x1fe629488488f57 0xa4a401c203067d 0x75c10a840d090e 0x12e210ac149028e) (w 0x14dc3ca429389c6 0x1e5617388d4890f 0x65a433c2050681 0xd4c35148a380ce))) (q (q (w 0x17042e18746930f 0x1b7e36f8aec933b 0x27be096812f0db1 0x2876170835706fd) (w 0x28ae19f829b0681 0x2334006800b10d9 0x123c31b4a73800e 0xfcc6684a79892e)) (q (w 0x2a8e24a8aee9517 0x2aee28d80bf0a29 0xcea566c48f17e9 0x1d7c61c4acf84ee) (w 0x29ce4668a728ebf 0xe5256cc4410b05 0xe42577c2570612 0x9fc19e4b4d8606)))))))) (q (q (q (q (q (q (q (w 0x2f2636589da9743 0x2740f683e10091 0x2f3e4cf89ae8093 0x2f4643689ed1969) (w 0x2f5613b865d0c71 0xcea5f1c02b0971 0x5525f4c33f017a 0x2b1a5fac1250ac2)) (q (w 0x1fc2174ac78c22 0x28d428c407f877a 0x2fee648868897ef 0x2ffe5858cb11629) (w 0xa1254dca9b0c39 0x1eac25c4c07853e 0x1ef431647ab8962 0x2ae65638ab88f7b))) (q (q (w 0x2aae4d78aab0c55 0x2b1e1d584950a31 0x884607c29b06e9 0x304e16183409823) (w 0x66260bcacb0971 0xa7c1404c2f8172 0x1902619c6410c6e 0xa7c3204c3588da)) (q (w 0x190261bc46d0c6e 0x30e62368c370502 0x2b1a61dc20318a9 0x12ec25a8b0707a2) (w 0x91c36f8c98958f 0x311e1fe85168dbf 0xef457f848f0971 0x31e61db83aa98c3)))) (q (q (q (w 0x69c0ee82870591 0x153a642cc83039a 0x324635686ab083a 0x18ba64cc5890c55) (w 0x2a1c4b54cad84ca 0xe5c26b83b29963 0x135e554862e872f 0x257a15ac2650569)) (q (w 0x164c5524cb98c1a 0xf4c25c4cbb873a 0xe1c1884cc387ba 0x331e3468b490542) (w 0x320a664c6a71951 0x19ea665cc850052 0x196431b4ccd8c8a 0x3366218862099af))) (q (q (w 0x2f9c23c84910a35 0x2a86550869e99bb 0x1aba66fc49108f1 0xebc1334ce18c02) (w 0x16041d7858299c7 0x6cc5824ce59572 0x339e2f6869e960b 0x18b2674c5891291)) (q (w 0x19643dc4ceb8b12 0x33be199851a99db 0x33c655c84e1144d 0x2022679c0e3094d) (w 0x146a67ac8fb02da 0x182c4534cf78a86 0x2374091885099f3 0x33f629b856e99f7))))) (q (q (q (q (w 0x1c7a5b0c0e316c1 0x241267fc1f70dae 0x1d5a680c81904a6 0x340e4b3800b000e) (w 0x3416127824b000d 0x341e127824b1485 0x239c005800710e1 0x8dc30781ce9a13)) (q (w 0x342e3088b5e839f 0x65a684c00d1a11 0x11ea686c33f0406 0xb32687c50f0922) (w 0x19b2688c1c501d6 0x12ca336c639111a 0x10b433e4d1388de 0x3456150833a885b))) (q (q (w 0x11da68bc36b1945 0x2b5c2c64d198922 0x346e20e860495af 0x27ec68ec6ad0d56) (w 0x348610f86049a3f 0x162a65bccb70d51 0x3452691c5b70c0e 0x18444614d158532)) (q (w 0x78c0ee82369a4b 0x19a656b86689a4f 0x2b5e293852910c9 0x207a694c5910c71) (w 0x20c2695c86309a6 0x2b9a696c94b09a6 0x2b9a697c60f0c22 0x349c0e74d3188e2)))) (q (q (q (w 0x34d60e282cc9a67 0x34de182830b000d 0xcf2233c4670755 0x253269cca9f050a) (w 0x34ee56b88550a6e 0x25e269ecadb124d 0x191440c4d3f8c8a 0x2cac2aa4d41903a)) (q (w 0x19643554d438b02 0x351e2c488ce9a8b 0x25404d841b00e1 0x35261b183908837) (w 0x1ab435582051a35 0x352e1b4833a9a37 0x1552606c6431819 0x2a326a6c3a10746))) (q (q (w 0x353459b4a8d9a76 0x354618583949a9f 0x354e25a8b9b01e9 0x6fc6aac07d046d) (w 0x11141d54d5784a2 0x28d42a74d598886 0x356e24c84171436 0x1a2c34683dd17ad)) (q (w 0x125c1d18bd89abb 0x2e7a5eccd5d0cd6 0x84c0eb82910812 0x187c34f869d0c3a) (w 0xe842254b9f8d76 0x16ec30f44498892 0x357e1b3838e8897 0x1aba6b0c4bb144d)))))) (q (q (q (q (q (w 0x4e26adc6ab1ab6 0xda43554d6380d2 0x1b2c5ce4d658cca 0x357a5cec5651572) (w 0x141e14d678616 0x2daa6b4c47b1862 0x17425b5c6bb0bda 0x7ae34381eb07ba)) (q (w 0xb1a2e8c5c50755 0x27143fb468785f6 0x132c41449c58b12 0x132c4134d6b91de) (w 0x132c3ad4d6d91aa 0x1f541c84d6f9046 0x35ce17d868e9ae3 0x35d626284cb1065))) (q (q (w 0x35d441f84c712b1 0x24bc269882e9aef 0x93c17b83949af3 0xe8c1d384469af7) (w 0x35dc6bc893a9afb 0x35fe14f82c69aef 0x2ea26c0c6e50d3d 0x16a26c1c4b107a6)) (q (w 0xe3a3e0c7c11386 0xa1a6c2c24b06de 0x361e16582c70172 0x1aca6c4c22f058d) (w 0x362e1d3854b0c0a 0x32f26c6c3db008d 0xc345d14cbd82ba 0x12c41e9868e9b1f)))) (q (q (q (w 0x148428c8a8c9b23 0x95412b8a729b27 0x365e57e85849b2b 0x31412d86430559) (w 0x28e40a3832b0d42 0x3161a986f90e72 0x1eb2156c4df1545 0x12bc56646f98446)) (q (w 0x2a8e24c8cc88f5b 0x2f5a566c0bf1a1d 0x2043bb4bd78b3a 0x279e4f38cf48eef) (w 0x35e2664c17d15dd 0x15845ed4cf59aea 0x2bb635d8aec97b7 0x5ea521c00d1485))) (q (q (w 0x1aec570417b8d72 0x33ce2b18cf29a1f 0x34d22b9c55f0ae5 0x15841ac4d3581e6) (w 0x31a61eb8c6886b3 0x6a4f2c56113c9 0x1ae450e4d759572 0x1d862b18760943b)) (q (w 0x32ea5e4c55d1791 0x1b2c6124cbb8326 0x13962728d90984b 0x117a5eeca7f17b9) (w 0xea466a445f8736 0x1b7e36486de99ab 0x357267fc18f19fd 0x182c6854d5d950e))))) (q (q (q (q (w 0x272e36089ca9a17 0x2d623fdc1af0ff5 0x1b046164b598d72 0x1d1e2cb8746985b) (w 0x1d8a4cec5951339 0x13ac06847638b2e 0x226635c889881a3 0x22604480030115)) (q (w 0x22e07c800501f5 0x186a07cc6c716e9 0x1b045f040fb8abe 0x186e0048c3a8abf) (w 0x17ea5b1c6bf16c5 0xd2453645fb8d82 0x1b44374807696eb 0x30ee18c8cce97c3))) (q (q (w 0x35e64ad816310c9 0x18e2684c8e71a11 0x306a6c8c88d0cde 0x7146414c1b804e) (w 0xc00281389b33 0x367629085189b37 0x15ba6cfc5890b51 0x1f663ec85371412)) (q (w 0x3686178836d071d 0x30026d1c2f1071d 0xbc46054da59606 0x140e64da785ee) (w 0xf0c25c4da9850e 0x36b601382ca9b57 0x36be3c68a391a1d 0xb2c6d8c1c71ab9)))) (q (q (q (w 0x25dc2dd89829b67 0xe9c24887d29b6b 0x1c5c0dc47d38746 0x36e62da86389b6f) (w 0x5ea5e3cbc70c3d 0x9cc6c44dbb86a6 0x25cc2dd897e9b13 0x25c42dd897a9b7b)) (q (w 0x2c00687549b7f 0x3706127824b1a0a 0x370e4af890105e2 0x1c005800d0eb5) (w 0xbc417d8dc592d6 0x24a26e3c1e30496 0x191449e4dc98c22 0x124c25a4dcb9272))) (q (q (w 0x373e05b813a9b9b 0x28461ac8a110d41 0xcf26e8c1bd0589 0x281419e4dd3816e) (w 0x28161b181ab150a 0x19b26eac0ef0591 0x11543154dd784f6 0x376e2a286ae9bb3)) (q (w 0x25ba6eec4390e8d 0x377e4b589670c8a 0x1d6c50986451a05 0x377c003800b001a) (w 0x8dc15e833a9bc3 0x2c006819a9bc7 0x290a6f2c59b000e 0x340ca4de784de))))))) (q (q (q (q (q (q (w 0x2a146f5c00b1bd3 0x92c6674ded8466 0x37c6249866a9bdf 0x343c2c486e50c61) (w 0x37d6372862e9be7 0x37de431852d1295 0xd8c542822b071d 0x37ee10787109bf3)) (q (w 0x37f6185824f071d 0x2fa419f80690275 0x35b66b688c49bff 0x19ea700c49917fd) (w 0x11b431b4e038b76 0x381e2368b9a9c0b 0x3812704c43b0ae1 0xfdc5f34e0b8c86))) (q (q (w 0x163e2c785e89c1b 0x17a612a82571bcd 0xb22707c27b0675 0x384613d8c77005a) (w 0xb40e08de70591 0x1e463c88aec9c27 0x1aaa70ac4ef0eb9 0x2b3435646698cd2)) (q (w 0xf4457b4e178f26 0x11da57bc4b50976 0x12842c64e198a1e 0xa94250cd1d0cd2) (w 0x14462888dfe9c37 0x36b26ffc60b1a39 0xf5c3474dad8052 0x13d407b4e1d87b2)))) (q (q (q (w 0x9bc3354e1f89c2 0x1ef42d4466b84f6 0x388605b83408f7b 0x388e25082230cd1) (w 0x147a712c6ef1b6d 0x3c41644e2787ca 0x36762268d9c9c53 0x5ea715c331071d)) (q (w 0x2e0c0bd4e2d8dca 0x30343504e2f8d72 0x1dfc3f08c0d8a0e 0x35ca718c9db136a) (w 0x52c34746578cae 0x79452f4e338d16 0x7960c083950b02 0x1d1c4ce84c90cf1))) (q (q (w 0x6041ca4e358d72 0xc2c3454e378612 0x38ee13282b69c73 0x37926c0cd810c59) (w 0x38e63458e39060a 0x38f617a82ff1bc9 0x2baa71fc3690679 0x2092720c06700d6)) (q (w 0x208a412c82d0c22 0x1c41b800b001a 0x1c3c44e43906e 0x39164b1800d0016) (w 0x65a723c1fb17d1 0x21ea724c00d000e 0x2484006800b000e 0x393613882c69c97))))) (q (q (q (q (w 0x2794727c12310a9 0x1efc3814e5182aa 0x395632c868a9ca7 0xcea727c1331c9d) (w 0xd9c3554e5786ce 0x38c06a882e9cb3 0x39763618c7c9cb7 0x2c00680071429)) (q (w 0x5d40b987fc942b 0x397e36189ba82eb 0x237a730c1251095 0x2312731c82901ae) (w 0x231672d882701ae 0x396e0b281691021 0x2852007c00b001d 0x1c3aa495192a2))) (q (q (w 0x28564af800b001a 0x340a732c36d0721 0x11b45634d03801a 0xf4c1ee8984958f) (w 0xf3c1eb89849ccf 0x6641fa8d829cd3 0x261431d85b10172 0x2e9c24c88871c0e)) (q (w 0x2b1c5758e670756 0x2e9e2368519160e 0xae2735c6bb0fed 0x48c65e4e6d81c6) (w 0x16a43218b269cdf 0x1b743ce867b0e46 0x9dc61f4b27933e 0xb640b3837e9ce3)))) (q (q (q (w 0x75414a819c9ce7 0x3b40cb4e758b32 0xbd407a4e7781d2 0x39e60048003060e) (w 0x2e42656c4551959 0x2440234e7b8246 0x1674344409187b6 0xb6c5fc4e7d8b42)) (q (w 0x39fe129839297f3 0xd7429686bf1421 0x3a0613d863a9423 0x822741c0b90969) (w 0xe4a742c5910bce 0x272433d4e8784aa 0x3a26297871a9393 0x2fb2612c2e71849))) (q (q (w 0x10cc633435786ae 0x319e27787ca97db 0x3a2e299852f0eb9 0x194e14a8c670ca5) (w 0x1b6a744c5331d11 0x2f6a746c2dd05aa 0x1e9c2ef4e8f87ca 0x3a4e09786cc9d23)) (q (w 0x214a74ac4f50d19 0x3a447354e978246 0x116435b4e998bda 0x15740b78bea88b3) (w 0x289c1f98a6097d7 0x3a7622085849d37 0x3a7e320888d08ed 0x1422750c1b30575)))))) (q (q (q (q (q (w 0x30322ecc6a30bb2 0x2032606ca3914aa 0xd4c4294abf957e 0x150c66d4ea391be) (w 0x6cc11b4cdb874e 0x10ec29b8c7c9d4b 0x39aa753cab9125e 0xc143464ea99512)) (q (w 0x1aec753465d8cba 0x3aae6ac85849d4f 0x2db2756c0df0d99 0xf343a94eaf887a) (w 0x13424680a1002a 0x15bc2b886a1081a 0x5240a3815502a6 0x1bec3708a090fc2))) (q (q (w 0x14dc195873d0e6e 0x1af42ae83530246 0x28622f8506809b 0x46408a802307bd) (w 0x2462011c2a1054e 0x1b2473941158c22 0xa9e511857c8233 0xfaa1efc5290f09)) (q (w 0x122c06443eb8902 0xa6c14f86ac8193 0x160c2768d58881b 0x1964356445f8b02) (w 0x12361818ba28917 0x309a39bc6e315a1 0x1b047014ba38862 0x39ce2948c7c984f)))) (q (q (q (w 0x3a4a758c36f10f9 0x36c7564e93825a 0x33942a18b029d5b 0x1612672c1831d3a) (w 0x4544544eb39606 0x18b41f586309d6b 0x3ac61b68eb087d7 0x6740d886490c59)) (q (w 0x3041404eb78f2e 0x2b660c18ad89d73 0x2faa75dc30d1d29 0x2a44344beb8d96) (w 0x2f62434c32d0652 0xcaa75ecd5d053e 0x16243184ebf9856 0x3b0e0738a069d83))) (q (q (w 0x26fc72a83dd19a5 0x173c1ee868c99a7 0x30fa64dcc9b0cca 0x121432a4ec584e6) (w 0xb1a763c67b0cfe 0x32d2764c29b0542 0x22542254cb584fa 0x361a44ac6c50b76)) (q (w 0x124c5af4ecb837a 0x3b3e06682ca9d9b 0x117a768c4451435 0x8c162445f82fe) (w 0x2192011c29b034e 0x2122769c8610c8a 0x1c9c1364ed585b6 0xd0410e837484db))))) (q (q (q (q (w 0x37d40bd4727867a 0x9ec4ab864508aa 0x2a41364df584b6 0x9041c1426d8322) (w 0x38c51887cc9daf 0x3b661ae88509463 0x1a3a76dc2d10da5 0x3b7e1d58edd8b92)) (q (w 0x202a1f0c3e1008d 0x2a8c3464ee18876 0x2acc3ca88269dc7 0x2acc571882a8f2b) (w 0x2b8e0058e489567 0x4ea724c65914dd 0x129a772c00d0016 0x2d6c38487730a06))) (q (q (w 0x259c6814ee793b6 0x206c16d88049a07 0x1ac2f28c409dd3 0x17960ca82c680d7) (w 0x2ce059849d0195 0x12765218ae30681 0x14c629a85310eb9 0x1c2229ac2cf0d1d)) (q (w 0x96c5c84c418266 0x246c09588509dd7 0x16642ca86789ddb 0x14c4241837e8b2b) (w 0x24b407188c68907 0x3bc63708bf49ddf 0x31f452a84030a11 0x4ea779c52516f6)))) (q (q (q (w 0x38fa77ac003000a 0x21ea77bc00b1bce 0x3a77cc137026a 0x502007c007001a) (w 0x22f20a0c003000a 0x198c3464efb8266 0x17960cc85e49dfb 0xbce17982731ba9)) (q (w 0x2e42335c66b0d19 0x78c1894eff84ca 0x3c0613b833c8627 0x218a781c5ed1249) (w 0xb6c4944ed59daa 0x343ac4f059186 0x21423acc00b000e 0x5dc5ba4f0782ee))) (q (q (w 0x3044f84f098d96 0x3b7a785c6370c72 0x28f41774edf99aa 0x28f60b1884c85df) (w 0x142a786c5291099 0x2b8a1f4c13107d2 0x58c4254f0f8436 0x3c4e1b384a09e23)) (q (w 0x3c564b88e0312f5 0x3c5e4748e0311dd 0x3c661b7836d1bc9 0x5b60b1816d0ffd) (w 0x6ac78dc36d1a39 0x3c7e31984b69e3b 0x37525a6c36d1699 0x962604c0ef1812)))))))))) (q (q (q (q (q (w 0x2dc212cc1a70356 0x57c42b4f2182c6 0x3a5e74b88de9e47 0x20aa743c3651d0d) (w 0x3b9a792c16f02d2 0x2202773c4c701ae 0x2206006800b000e 0x207a793c43b1375)) (q (w 0x24a2794c16902c6 0x2202795c82d09a6 0x134c47748819286 0x3cbe5718e569e5b) (w 0x3a798ca491bce 0x5e43ff400f9026 0x260a0bac175103e 0x20a20bcc84109a6))) (q (q (w 0x33ec5a848139e5a 0x14dc4314f2d905a 0x214429b892a9e67 0x2104263893c9e6b) (w 0x3cce79989829e6f 0x15ba07fc0ff028d 0x3c0c49541479e56 0x3cee5ac8d029e73)) (q (w 0x1a8a79ecec91b0d 0x1a8279fc92b1e06 0x3d0649e893b1b96 0x31416487011885) (w 0x32c452140c58246 0x2e1430a86789887 0x294a7a1c7f5133e 0x12243af4f459486)))) (q (q (q (w 0x3d1e1b28cb28ebf 0x2f727a4c0271651 0x4cc4a64f4b94f2 0x3c846954f4d91e2) (w 0x3cc0cd4f4f9026 0x3cec6e24f5181e2 0x372c4e54f3b913a 0x3d4e49d8d77126a)) (q (w 0x36d279acf350add 0x26dc33f8ed30a6e 0x21727aac7f5133e 0x3cca7abced3135e) (w 0x28127aac56f1eaa 0xf746494a0584de 0x9bc32b85cf0746 0x26ba32bc2fb1766))) (q (q (w 0x324e40d89bd1a82 0x379c6f089cb12bd 0x15ba7acc26f1b8a 0x25e443085371b5e) (w 0x1c6f44daf9302 0x36468e4de98016 0x26fc3d6863681b3 0xdbc6324f5b8cb2)) (q (w 0x12ec1e884fc98cb 0x16ec5dd4f5d896a 0x16343008ecc9ebf 0x1632766c6ad0d5e) (w 0x65a6e6cac51b9a 0x2b8c3ba82f71c22 0x3d1c2f38ec516a6 0xcf40338a490c26))))) (q (q (q (w 0x179e1b38e0f04f6 0x37366e68af70d59 0x15b27a3c0731505 0x3d0e4ed8a091e86) (w 0x1f3c21984370ebd 0x26d472f8b5b1396 0x494470475f8b76 0xaa46404f619096)) (q (w 0x8e41c6425984b2 0x2a1c5ec8d86871b 0x11940ef8c0897b3 0x77e07784b50596) (w 0x1c341cf85f701f1 0x193c32882eb0e66 0x2fb43e789af1776 0x1cce4da87af0b76))) (q (w 0x2ece5d98da91b0d 0x320640b85ed0895 0x339a69fc5ed1a7d 0x25dc4b989710c8a) (w 0x3d8e12b87589b53 0x3d965b8873f10a9 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(13,1425502),(17,467996952189899587335354499216),(26,693282995252667918627511648273),(32,954875282531164297),(36,70427603630808318149271692),(38,2535548817783202240660741470552093),(47,6494024117452704669832),(53,130305953980587),(63,7933036814230610911367),(68,113261375783055),(69,117659959230615),(72,941344690694856838),(73,1013422079767593088),(76,1139547609419415733),(80,3858184104722370473047683692431122950143557650),(86,1008927827197264073),(87,127242468005662085500534803),(88,65289816507438526505361544),(89,134702255267989),(90,14228545685),(98,2096520526893694346477022330293790090895556637),(100,10183021592041931055122),(104,75264561522086766345658570),(108,1139544861848338609),(124,1657384043413250121),(125,12618090910408166268998),(127,5760432135305116150217077826986007),(129,1121520016703504534),(138,14362730582),(140,1441187618913443865),(158,14631256219),(159,1572928),(160,119859250946183),(163,7140022261010161634711677545709600),(165,1135041812513890484),(182,9664471073),(186,83572548182049),(188,9298275989428407902297),(189,14020088512500852293692),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194620672491619),(220,1324087979945549830),(221,1324114368224616454),(229,819750800968704134),(230,1035923583082487942),(231,55012618834602977764950150),(239,73450213503403652126417049),(242,8302007716804031750297),(245,15638143161),(251,1342104577746755594),(252,1342130966025822218),(260,1053937981860438154),(266,212523165492200682788326650029407069528578917757329434),(300,75264672044902129350328464),(302,16616688732438838669006218255830958086),(305,136355885326525),(307,9335174022963675136160),(309,282280554095039643588122443794),(310,282270278373146871828672757766),(320,837769598330101906),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(329,1013428126947156118),(334,15705358563),(339,8412728728488490205391),(342,8412728729038447386839),(346,11437499272096421175334),(352,574474002033400409435051335854),(361,133605763907758),(374,614054529363309102598229131288),(375,2434136759790973803798492227059736),(377,1094492919233421465),(393,9150449853405433594033),(394,1116998273120780440),(396,1116994424628682904),(427,123617277192009961460531234),(428,1558314196654506013),(454,869298094524858417),(459,30226318708690562383929350),(460,1486237360156401674),(463,14794739153262386675778),(471,9187505493132019638479),(473,1468220762355195910),(477,1040450275608510671),(495,104575662488404121520398365),(496,1049431081818857606),(500,12765628835850292445195),(501,921139219441970303187357696050),(503,8929282601297611768013),(518,139102986346675),(519,1630361895557636173),(525,53199082463660704275710088),(530,7969961829225159319755),(534,2596448045819348736855267885908000),(548,123159329751184),(549,13577380165530235494448),(553,76473745623141674552754376),(555,2028466291749516060052333485178886),(556,4722789854223926640666),(558,12470404365078758055954),(559,1026944424863801489),(560,12470512453668838203410),(563,8412683687543608770707),(577,1961690084333363158372223542786078648862656369849392168989),(579,2596457943597154669227092922859549),(581,1139547611231649980),(582,1013416031648391321),(590,8412557569709464420506),(592,76473708765685620539818156),(619,1878064824006098994),(621,1121521666105204940),(626,1121514518809747640),(627,1026940026482163865),(631,15089887047994768236578),(635,13208765036330985783399),(640,8966104026902922125513),(648,8154375214670621786267),(649,316949223642192429954210660384),(664,123314123386407213708361757),(666,136904768684089),(680,138553499295962),(681,12986944728738331623441),(687,14020088512500852416604),(693,73753441132041179422449815),(697,12618090910408166268950),(709,16242262243),(710,1117027414004367540),(711,1090000867967975594),(712,1859759),(714,1693423836756484184),(741,136355080093896),(742,136355080093864),(743,128108541313192),(744,9187528014429429596364),(748,517286689427102108695301729244003095109658),(754,828762946549137542),(755,626471110608374129366375260334),(756,68915893003520062491336849),(765,500916249595990120877827675837286534676546),(769,138554371817676),(770,130307833036972),(781,8929066404873044705419),(809,2434178864865468816027776591470626),(810,13724936101522781667380),(811,5111783787408283524468123253457064),(814,1121529912375124149),(820,9335169527061367193780),(821,623997043402050974995499638963),(822,9298276039463032791218),(823,1135043461982617780),(835,1121502422369714342),(840,1031448022679232632),(859,28992077918),(870,14351864145614343323654),(871,13614273655877214765116),(872,14647012050793696149510),(873,14315123789751604543522),(874,2312442300355490579888528234397714),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,3449143),(879,37782879826512643830841361),(880,3514655),(881,3547451),(882,3121523),(883,3186959),(885,851282596369686674),(886,3481873),(887,14499591230488700059682),(889,3186967),(890,3547417),(892,130307833077937),(893,3514653),(894,3547421),(895,3383583),(899,1121530462063755417),(900,576512431497625622),(901,14647165183078376472610),(902,14794739135668052885538),(903,1094477525197996179),(904,247605539200120032794440384522),(905,2515266406971510306941989988876316),(906,990912328437547147),(909,14942313105852063088706),(913,11437526296992653131814),(914,1135013221050491004),(915,9298023807094487400602),(916,3383607),(917,316941969976585266137389023254),(919,3547447),(921,95792390634994998790036855996836598040952471793451032),(922,3350841),(923,15975398314778928013338),(924,3416379),(927,1288079525166710806),(928,3350845),(929,80273610948675),(931,309517956149306867213540851746),(934,10589007594799472443424),(935,3547457),(936,80273610948709),(937,2028448957264014187361744988487686),(938,1035908187906162790),(939,1089951383434608754),(940,1026919682631073820),(941,1116972981198831736),(942,15052993570294320398402),(943,174245177351909002993616636807084042108960),(944,1288077325875019790),(945,309521584144417456451582492706),(947,3187027),(950,38689094508320406116761629),(951,2842967),(952,3449175),(953,3514711),(954,1035943925054292115),(955,113809252556943),(956,2842945),(957,9335169527061367455956),(959,3514715),(962,104575551798932480008347677),(964,1053922586415644778),(968,1589839395119824944),(969,136355885244595),(970,1116992773347090489),(972,3383655),(973,106115489857593),(974,3449191),(975,62478746394127924395127306217507848288),(976,3023211),(977,3416427),(979,3481963),(981,972895730300936330),(982,119861331779735),(986,4722929491653247500336),(987,11806479223652350386217),(988,1099011914909311159),(989,2535588437305695620888026249879581),(990,35063091988392191935791142),(991,3449203),(992,1670892643272114214),(996,1139544861848600785),(998,1288077325875019802),(1001,8302007727800960270480),(1002,8412584596255769239727),(1004,933445479859527314681725452317),(1006,3394610777814538125334),(1007,563003285842886688),(1009,4722929492203003412540),(1010,576509136654090295),(1015,1292566082363998234),(1016,69521536631065378811396296),(1017,1612380482799722594),(1018,28186771550),(1019,28455207006),(1020,819708464737247286),(1021,8965986918466921431184),(1024,122408203798455938494070850),(1025,846779546028163211),(1033,9150422813660022513722),(1041,684627416971264024),(1042,1245208),(1058,120960976576587),(1075,1058448728716075162),(1076,52174511276858908223245567086349860904),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1083,10551947485560401297437),(1085,113259496685702),(1086,963869287847886934),(1088,981883686357368922),(1090,67706967152371988312326240),(1091,133605831188693),(1092,125903880405126),(1094,133605831123122),(1096,11585118278274758623261),(1098,931042135182645055383241498685),(1100,37783396497499936804028481),(1102,1135006073687965820),(1105,94018647244934),(1122,117659959230487),(1192,1008905284121591904),(1218,1094495120471548102),(1219,114852675792881974466011165),(1220,196819561537603),(1221,196819561537571),(1222,125359158403281),(1223,106113609998385),(1224,1117019166458323040),(1225,9150621011629736509529),(1226,1396163716999209010),(1227,7121285487298574753916),(1228,708176663915671775896394014742),(1229,783720353071489158),(1230,309521583849251543470790049826),(1231,3449209),(1232,36574286084320138514333728),(1233,3088753),(1234,11806344084876599492625),(1235,1008908577555570715),(1236,1666466560019808338),(1237,8966090515553747280019),(1238,4237315833064303522959802078134545244209348674),(1239,1693419988130259032),(1240,1035947773545725979),(1241,2892063),(1242,27717009502),(1243,4722911482202540408888),(1244,23690477662),(1245,4722803383716452892704),(1246,1035907085978312785),(1247,1139547611231617208),(1248,2028448957264014187371642338213922),(1249,3481959),(1250,38689869460746878073749542),(1251,69519986937908557633470598),(1252,4722911482203211546680),(1253,544999333499224152),(1254,1058466873409683663),(1255,100617260548153),(1256,1026940026280878283),(1257,3383667),(1258,3547423),(1259,2515288693821595256373964144181282),(1260,103366643761179),(1261,28723642462),(1262,792347516322584215799657332768),(1263,101167352135703),(1264,100617260548135),(1265,8412683683694915035271),(1266,1288079525166710798),(1267,123158188392481),(1268,1020099165956288421698866642976),(1269,7637848342013284106256),(1270,1094477525801844870),(1271,15089733922307694616582),(1272,837771247731761298),(1273,109962371203209),(1274,118211527385238),(1275,37783396456964790304571440),(1276,95667175825457),(1277,139104596893867),(1278,2629947),(1279,8412728728488691105946),(1280,1121523864993988761),(1281,1139547611231568050),(1282,8633945524040772264110),(1283,963850593868234838),(1284,3514721),(1285,3383643),(1286,2580767),(1287,1008926176184377434),(1288,4612208486017445404701),(1289,1134987379708313724),(1290,1035926881885814886),(1291,8412728729038447321295),(1292,9335079445721628926112),(1293,1139536065151606984),(1294,11806479223652350337056),(1295,1139531116141191322),(1296,139103590416570),(1297,1026944424327389391),(1298,138552827412575),(1299,14362984543),(1300,777500098112323837167787278395),(1301,102816485294234),(1302,16980418780),(1303,1414163272303001629),(1304,3209985700644520198170),(1305,1139516820342284448),(1306,1139536064883155144),(1307,9150593984536427307062),(1308,3416445),(1309,9150593972441799458873),(1310,105559626350625),(1311,7896075762191498395706),(1312,4612109392529710120989),(1313,1026919683100868776),(1314,14315123807345938333762),(1315,1121520015226888345),(1316,16980418748),(1317,133606032556210),(1318,1139516821147631770),(1319,986407080079573139),(1320,824241204979908742),(1321,1139547611231699122),(1322,3416411),(1323,1139547611231748312),(1324,16644571265),(1325,16644833409),(1326,136354475802753),(1327,66801121396443998319747208),(1328,14631485535),(1329,14362722399),(1330,15369683039),(1331,990912328639307915),(1332,8929260079443331440723),(1333,138542827675707),(1334,4722789856972772868128),(1335,9003105606939157643476),(1336,1035930175722233917),(1337,819754099772031030),(1338,1612355193964904486),(1339,136353804124255),(1340,133605831155925),(1341,8634085096041432768608),(1342,123159932829723),(1343,16309330130),(1344,126456320278555),(1345,576512431497592846),(1346,869297544702107818),(1347,16711983288),(1348,3481969),(1349,73148683047312037668110543),(1350,138553499271261),(1351,3383659),(1352,37783396492995787353686090),(1353,3039547),(1354,1661887643309064234),(1355,8634062630277010899082),(1356,1400682712608161842),(1357,1670905837747241040),(1358,1135011022429954220),(1359,102816753819802),(1360,13909421561056567590972),(1361,134706416558269),(1362,2028404384168011861222355525255174),(1363,114852675792886373586575389),(1364,3416435),(1365,36574286205938221724663890),(1366,9150639008432972570679),(1367,828762947891413043),(1368,13651153631026661179442),(1369,1116998270905163831),(1370,1414166021082071069),(1371,13872496535615719538744),(1372,1835103),(1373,120960977551507),(1374,53174251825758666165099982740552876064),(1375,7464456616006681276371951503982640),(1376,9335079442422691348680),(1377,986406529451647123),(1378,1117027414004408500),(1379,8966144560948835467414),(1380,990912328639144083),(1381,1089990971155439762),(1382,133055739748507),(1383,1094478076094881962),(1384,11585073225236054728730),(1385,139104060145781),(1386,1103514963975757970),(1387,138544975421531),(1388,1013430876330533009),(1389,1135020363916157043),(1390,8412728727938734350496),(1391,1139544860908855483),(1392,14020102025498220789820),(1393,1026919682631098536),(1394,68917073721256414755258518),(1395,8486470663288824971398),(1396,1013428127551529110),(1397,1094495120404332698),(1398,1657393389530382384),(1399,869287647553724561),(1400,1058469622188753101),(1401,864759852227338299),(1402,118211594215559),(1403,8412710711340798935190),(1404,972895728220422279),(1405,990912328639324367),(1406,1026944424662982860),(1407,968389382498336903),(1408,564568668109027016408521334934),(1409,1121521666642092236),(1410,100615380688935),(1411,120410617782426),(1412,316950433453550335714759475250),(1413,76171514204269013838266580),(1414,1026944424931451080),(1415,8634112159971199967296),(1416,564568668109040527207269261515),(1417,7084382990303103352984),(1418,9187577553475574890696),(1419,1121515066820534441),(1420,7932964731344382984327),(1421,103366642786331),(1422,8302007728900404797600),(1423,106115020226720),(1424,10551947470165225160721),(1425,8302007728900605739158),(1426,9298280542513307254996),(1427,69955552220664109067963232467118645286),(1428,1094477526070509718),(1429,123709555318944),(1430,9150598488137598763160),(1431,626468390451556083745957675180),(1432,1094477526070542490),(1433,869297544030929050),(1434,106115221528736),(1435,123709823721632),(1436,139104060407869),(1437,9335169527061367455961),(1438,15975456864322930016288),(1439,1121530462131003561),(1440,1094495120471548054),(1441,856719797112517883528062132250),(1442,1094498968963555482),(1443,1139544861244612796),(1444,136905573990569),(1445,118211594494102),(1446,1139516820744831129),(1447,103915862581386),(1448,1288077324331466777),(1449,1094498968359362743),(1450,2842911),(1451,1013430876196315281),(1452,4612231017210527285304),(1453,4722803383716721393696),(1454,4722789871818260496410),(1455,8634067138824709456076),(1456,28412966746644430125793294),(1457,4612109392530448449568),(1458,1139544861848600780),(1459,1630371791766306890),(1460,14631157855),(1461,563008784273490000),(1462,1026944424662892697),(1463,134702725243050),(1464,10551960980964577091606),(1465,83572547657752),(1466,38689094508320405579890717),(1467,1040449725516931207),(1468,23287824478),(1469,27918336094),(1470,38690238350587407785787421),(1471,12064467880474358923270),(1472,96718788228419618752167965),(1473,25569525854),(1474,4722929496601989464156),(1475,123709823844433),(1476,63145348290971402350547985950191345693),(1477,38689463510759173253365792),(1478,1013428677374058641),(1479,1925294),(1480,4722789854223926706202),(1481,4722789853673566847002),(1482,316949224343231763948600229968),(1483,4722789852024635015190),(1484,119858244313234),(1485,118761685926023),(1486,436899747295928345),(1487,4237642504136466479389822913818292476390613026),(1488,1094478076094660755),(1489,1657454969027035240),(1490,62870636635062723996123271),(1491,8966167083895043580058),(1492,8486475169637500305608),(1493,118211594469465),(1494,1121523315305275561),(1495,75264635318071910108684488),(1496,1121520017039089872),(1497,599232499111769452597506064552),(1498,3039579),(1499,15200693644017212915800),(1500,130307229155533),(1501,4722911475605470642232),(1502,1612355193965133894),(1503,824256049930616982),(1504,69521315274641193637101768),(1505,869295345343209638),(1506,1121529913046130869),(1507,38690238436163498361454640),(1508,28723388481),(1509,1121530462131069129),(1510,1139547611231781084),(1511,1896081971361931352),(1512,601707171482019217629267410998),(1513,76473561155699288189870284),(1514,1121529913046163637),(1515,128108541313191),(1516,623997044361362731071933178036),(1517,1558296054712582203),(1518,9298276039463033012434),(1519,75264118786712700272099528),(1520,19948530483311984024567814),(1521,972895727079514247),(1522,1094493471136735379),(1523,986403780672577675),(1524,103366643761299),(1525,53330676514872),(1526,13577380167728990265421),(1527,118211594076231),(1528,106114683740217),(1529,38689094629935189986861085),(1530,1288079523354746894),(1531,9335079442422691332250),(1532,38690090763108074094198816),(1533,76171514204269013838307544),(1534,101167352135815),(1535,623997044361362754163825082568),(1536,1121530462130938039),(1537,8043627195683594133650),(1538,14020102025498824892508),(1539,1103514961828012178),(1540,65289927314005958895804552),(1541,98967724851368),(1542,69290938346567771454956415572857290778),(1543,1135012671898673324),(1544,1135012671898673329),(1545,6899906535768877908119),(1546,1139540462862344379),(1547,73148055835491134084399250),(1548,1121529913046376658),(1549,118211594018951),(1550,990912328639324365),(1551,9187573047126564462797),(1552,1094492920239800467),(1553,1040449725516660871),(1554,11806461196059701379097),(1555,1693419988130259000),(1556,118761685827607),(1557,101167351095319),(1558,13873608934620693921833),(1559,98416425255046),(1560,8929206035155875692742),(1561,8966135548799832473746),(1562,1094498968963571890),(1563,1094498968963571893),(1564,73450582456316567458594962),(1565,74960522101592658407694488),(1566,972895730301067417),(1567,1139544311555596466),(1568,4722789871266356789270),(1569,6789212565475876470904),(1570,916177787583101432530488442964),(1571,579422437386256546727319519370),(1572,108206830817305543899406434),(1573,1040450275608510665),(1574,1139516821147566234),(1575,1135043461982617789),(1576,1040450275608019079),(1577,1089975025887764626),(1578,8929066404872709161106),(1579,972895730502123655),(1580,8412683688093364576391),(1581,9335115471767922434203),(1582,1396214294534086678),(1583,15200693613226860347424),(1584,968391031765778567),(1585,8929215044004330766538),(1586,1139544861915488429),(1587,13761721474687680520226),(1588,1089990971021205705),(1589,8929264583050610270409),(1590,118761684885527),(1591,1666447868389384242),(1592,9335169527060293624013),(1593,70730278001249820706291850),(1594,599233709292125307270466224332),(1595,1094477526137757862),(1596,8523422700980582056135),(1597,262473513392650549699564290058),(1598,4722803383716721328160),(1599,75263786704774878870053000),(1600,7464506133608252709607241985425424),(1601,8929061901822569136274),(1602,599232499111764944048062873734),(1603,11806749443478283223072),(1604,120960977551443),(1605,1040450275608289415),(1606,1121521666105114777),(1607,1121502421899804825),(1608,9335151502766045298876),(1609,62478827583202574231211913540490895376),(1610,1121523865061171353),(1611,96718788498638895130804256),(1612,13651113095330943262802),(1613,76473745605103084304244904),(1614,10883876259756947619846),(1615,1139539913106481325),(1616,1139547609687875765),(1617,8929070911221921120426),(1618,76171514204266814009647305),(1619,4722888963654916227154),(1620,1135041812513849533),(1621,698128317295099926),(1622,111829918476942290041921591),(1623,1121520016703463627),(1624,15369437304),(1625,8966176069101918019757),(1626,1094498968963309715),(1627,139104597278893),(1628,15369625702),(1629,29922832695026112912244742),(1630,10551960978765352484889),(1631,130306826453197),(1632,76473745663674071132086487),(1633,128107534688406),(1634,1094478076094898330),(1635,75264635255000071962632344),(1636,106114214731921),(1637,599232499111764944048062873743),(1638,113643749973274493660758072),(1639,869297544769175725),(1640,599234011523580212577161568458),(1641,9335174031210347692209),(1642,1139547610359202005),(1643,1139547611231699154),(1644,1657439570428264496),(1645,8929237562002467578061),(1646,599229175598864247485581377675),(1647,1089992620221554834),(1648,1139531665762648237),(1649,76473745596118427319787680),(1650,616563056637858646062821154911),(1651,14020102025498824892476),(1652,8929205975224974860378),(1653,13651113095330943262770),(1654,9335174031210079281335),(1655,8117553791813956362419),(1656,136903761969247),(1657,1540279456911474743),(1658,1008923974476701785),(1659,1013430326440575130),(1660,1925326),(1661,13825949723),(1662,871548477895258300936769241117),(1663,19949416044135956002979846),(1664,8929021365024385925136),(1665,1089970077414260850),(1666,8412584591307564245127),(1667,68915892971992665942253714),(1668,837768498281513018),(1669,990912328639283375),(1670,6936818041062713081990),(1671,1711436585058926652),(1672,824256600088977543),(1673,8080646800015084404883),(1674,102816753819818),(1675,76473487157030168680571050),(1676,995415378779332754),(1677,76473560948512811589664939),(1678,1139544861848338604),(1679,1139544861848338603),(1680,130307833036971),(1681,1089998668676251814),(1682,12215246902),(1683,833262149740863630),(1684,134156727500975),(1685,1116976276981882908),(1686,9150566928848098377817),(1687,968389380350853254),(1688,73450730012249808406995078),(1689,55919534564749182701256838),(1690,968374537145409671),(1691,9187505475537685807239),(1692,73146948904731627220058258),(1693,138553095626845),(1694,1135040160829743221),(1695,8929278042715825545325),(1696,9298248963432396005392),(1697,9298172442927037055136),(1698,1139547611231781052),(1699,8486321992267675230262),(1700,869297544769216672),(1701,1139513522210095274),(1702,138553297944777),(1703,1135030815786868896),(1704,1121502421899878560),(1705,7969961829223346929810),(1706,6494042137350181625991),(1707,788223404620783751),(1708,1026944424327389329),(1709,9335115476167445512380),(1710,1121530463070388391),(1711,1139516821147680944),(1712,945869184734249055),(1713,111612913737874),(1714,1139547610761617589),(1715,9335174003719671251113),(1716,4908912642396202648349303235002568),(1717,9150422813659485626426),(1718,9150548930945954291766),(1719,74959009283906837427200087),(1720,68915892990009263474991264),(1721,1121523865061171383),(1722,1835182),(1723,1117015867252736089),(1724,138553498501153),(1725,869295345141883040),(1726,117112015798416),(1727,1103483076057931942),(1728,316950433269082905973854011442),(1729,8597218685024632193230),(1730,1139516820946280621),(1731,8929061902373466046630),(1732,8965946382771740352687),(1733,76473561155699287719903404),(1734,941344690761965702),(1735,1121520015226929305),(1736,9298276039463032750258),(1737,1135030265493799005),(1738,7121262966551994310710),(1739,8412728725739174199456),(1740,73146875099735434166681735),(1741,12483518599),(1742,120406858768467),(1743,13208386729564038815782),(1744,1139516820879220912),(1745,869298094457921712),(1746,75264635309063060177035447),(1747,869296445190422700),(1748,7707939644316080791568356947574844),(1749,69521204589668203077222534),(1750,101167351849095),(1751,41875590789743561918792704072608088096),(1752,9187577528183787217063),(1753,9187577528183787217046),(1754,1135043460975263849),(1755,1765440743427858438),(1756,1099011915244781735),(1757,114852565094406981989916701),(1758,1117025763930816617),(1759,1117021365884239977),(1760,69521647212432485109850214),(1761,69520060747404500412448832),(1762,1116991675178483832),(1763,7121276479000144109688),(1764,16644431992),(1765,9298249001915302977622),(1766,42041866003511565813735943893478178966),(1767,119857170538634),(1768,6789226075725204103318),(1769,846779546229465235),(1770,968375087236792473),(1771,76171477315281164759933111),(1772,13651113095330339184727),(1773,1139540463198101692),(1774,2535571096775453897606653429432337),(1775,1135043461781430389),(1776,76171477310752275358351477),(1777,465521978879489530049099808910),(1778,124806650757288),(1779,8412557571359201657000),(1780,1026919682631073959),(1781,8412526040113757872262),(1782,4624867291011779376985480034050182),(1783,869297544769167533),(1784,1135041812513841332),(1785,309519770386726142432055361586),(1786,304924075177686513457429035888806533455932),(1787,1117012562744901725),(1788,58337570707452373950128295),(1789,247606446115881701447854997514),(1790,1121502422705234089),(1791,1139544858761224364),(1792,5111783788315420777692592915284168),(1793,13872528070710125191224),(1794,1099011914909573335),(1795,1094495120471548039),(1796,106390194929471084095078417),(1797,1094498968963571829),(1798,1058466323049701515),(1799,1094478076094898346),(1800,1094477526137757831),(1801,68915671629080378624761991),(1802,2028448957264014187378789700739106),(1803,76473708765672976156090523),(1804,8154424767462272884882),(1805,626472622319213121990771024044),(1806,136903225057464),(1807,9187491977930661314694),(1808,842270998262898835),(1809,76473708765685620539818161),(1810,247604330274300416515931127814),(1811,120410617364555),(1812,968375087236792467),(1813,7121285486749288890539),(1814,13688047119174080364604),(1815,4612231017210527318076),(1816,4929066279031579845472555744329754),(1817,9298280542513306992820),(1818,511805451490984385436834557390216818393122),(1819,1013416030842986649),(1820,9187577554575019221164),(1821,11437499272096421175318),(1822,1121521114201645228),(1823,1139513522210095258),(1824,1094495120404078731),(1825,810742502202212376),(1826,1053941280395296874),(1827,846779546028318867),(1828,76473745663672971553325268),(1829,113261778665640),(1830,828762948898177171),(1831,14630215707),(1832,10552519446561636483086),(1833,3039519),(1834,1139547611231748280),(1835,1139516821147631786),(1836,1139544861982597307),(1837,123154966257689),(1838,4464548966684787605536),(1839,4464548966684519170080),(1840,102260688764955),(1841,963872585039691799),(1842,1139516820946329760),(1843,1094502817254269129),(1844,1094495120404390089),(1845,28455182430),(1846,1396163716999208998),(1847,10551960980966120595481),(1848,1139544311555645621),(1849,38689205319406831364472861),(1850,14905496164052754554914),(1851,968367938397724810),(1852,1121498024188764299),(1853,4722789854223926706205),(1854,16711983320),(1855,869298093920878737),(1856,1099011913835569335),(1857,972895731106341011),(1858,124806113878154),(1859,869297544030847121),(1860,122408351372412926619615298),(1861,123315045737123898500644930),(1862,123617129618052973334986786),(1863,1558357077675171899),(1864,1914089222441812010),(1865,14351864159359312551942),(1866,1121530462734844057),(1867,117660227125275),(1868,563008783870836778),(1869,129206979223647),(1870,1013428677307007121),(1871,8966135553199758000274),(1872,1396207697397170198),(1873,963872583227981885),(1874,792729753094307879),(1875,67707741667880016040665105),(1876,24764194910),(1877,8412728726289198088337),(1878,14351864157160289263626),(1879,8412728726838752960665),(1880,9335016377732847435862),(1881,9187505493131415617696),(1882,1753174),(1883,549957784193497929607120731413282958934050),(1884,950361788171845811),(1885,1121530462734917785),(1886,623997044361362754161677328551),(1887,94907466065759236446699543),(1888,13651108587333000773682),(1889,64684283546847403920375894),(1890,1139544311555612853),(1891,7627107077052457967525339045756980),(1892,103916131229862),(1893,73146875104243433854066857),(1894,42041866003513379386973340070493716653),(1895,101167352037399),(1896,9335079445721964486801),(1897,1135040155125456924),(1898,1116992767508553756),(1899,96718788228417968478093329),(1900,113258086801469),(1901,960671696029278924051612762146),(1902,1121515067961442473),(1903,626472923997202643147464048809),(1904,113259362132049),(1905,9187568541327712297144),(1906,8412697181297912905883),(1907,38689205319406831834234905),(1908,9150404794861318774800),(1909,6604510890821396422682),(1910,119860592336923),(1911,981902378725490711),(1912,1932094270068727822),(1913,38689205319406831163146266),(1914,14631002247),(1915,626466575550026989830371754123),(1916,986401580642427014),(1917,837769592356388891),(1918,1139547609419653304),(1919,38689869402176441069002778),(1920,1094478076094881946),(1921,128656685899885),(1922,1117005969499889721),(1923,113256207753249),(1924,3579091724402713559069),(1925,9003105606937009922230),(1926,864744461010952256),(1927,1026919682966642856),(1928,102261091418145),(1929,626472622208496606211439231148),(1930,931005871577534198519868244024),(1931,931005871429762087546587136056),(1932,1139535513248047272),(1933,9335151508261925462188),(1934,1139544861848379573),(1935,74055672591451736891768982),(1936,10551974511006724628502),(1937,123151745032209),(1938,105563317608481),(1939,4722803383716452499473),(1940,10201341985),(1941,1117005967486885977),(1942,10552465453949884489760),(1943,626466575771405937512113602728),(1944,626455997486016870419141066920),(1945,1135043453593067613),(1946,871585957584178507620251533344),(1947,9298122867041077305433),(1948,138554170261613),(1949,5111781311526360184714158991409208),(1950,8929075414271926919334),(1951,114857251076358492304146492),(1952,7707939646129764596837884078243900),(1953,316950433453554844262994772056),(1954,626472924476817994559859818664),(1955,644085121766653974),(1956,8965959893569615552647),(1957,9298276039463033053394),(1958,1135026965348057115),(1959,708176662734927020147067265046),(1960,1022435325195247754),(1961,5111781311528205093334003229638742),(1962,479159448337185395609013737603191965941792),(1963,113648325292785853818142748),(1964,343045836833087936588951521385573643960408),(1965,76473745663672971553079447),(1966,74961665925842512922214550),(1967,4722911475055714828344),(1968,119859250151451),(1969,68915892971991566094835740),(1970,10552519446561636483094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cd64da878b1e69 0x26ea7b3c5ed1709 0x14dc2af4f699dc2 0x1d6642d87589ed7) (w 0x1f3c4dd843b1925 0x3a9c49e4c93936a 0x324c262880d10a6 0x3d8a649c6710aca)) (q (w 0xe441ca836306ca 0xfd42f24f6390b6 0x3dbe21d87fe9edb 0x214a793cf271039) (w 0x3dba263c81f098e 0x3dc65ad89bb0a6e 0x19144e54f279e4e 0x1d547af875a9ee7))) (q (q (w 0x7e00f80909eeb 0x2e9a048c2ab0165 0x63473a40b38b3a 0x2e9e4af8dc08b3b) (w 0x3c821efc55907bd 0x15841f445598aba 0x370605c8dd287d3 0x2fb20f2c30903c9)) (q (w 0x1af45534bed8d76 0x112e360844a954f 0x32925e9c54b17a5 0x123c3e943a5874a) (w 0x1c460c787108fa7 0x2d82652c18f1bf5 0xa840114b618ac6 0x374e0be8f628047)))) (q (q (q (w 0x1322aec55d0e55 0x339455c404d82c6 0x9760c8825c8e57 0x3822243c6bd090d) (w 0x144419f455b8ab6 0x33965438ebc8a23 0xe925e9c65f17a5 0xbc46fc43a587ae)) (q (w 0x2fe63628bf89bf3 0x121a3dac6bb0f69 0x19466e417782ee 0x1d642f68aa6890f) (w 0x2a9e722889d1bc2 0x33764918d3d135d 0x11e424883a718e5 0xac60b4c73952e))) (q (q (w 0x87c5714c179836 0x37ee5218f2e9837 0x3992704c21b0411 0x267434f4e6585e2) (w 0x267c51c85390cf2 0x1fd45bd8e2f05c6 0x39d6322835316b2 0x194432782e91bb9)) (q (w 0x19e433f861f0c46 0x3776091885685d3 0x55413d812311c5 0x276c06686e10592) (w 0x132c4204ebd9506 0x313410f8f129e43 0x2d7a789c3670cd2 0x552213c515084e))))) (q (q (q (q (w 0x276c370815b1bba 0x145413e8d629bbb 0x2dc2797c6410a32 0x14845c34f6381ae) (w 0x369412c8bd8970f 0x2f661788d4884b3 0xfee2c7860907f5 0x112a7bbcd6b11bd)) (q (w 0x14b44254f799512 0x11545f94f7b91c2 0x2fce4a58df711de 0x371443e84cb136d) (w 0x3dd27bece431bc2 0x2fcc4c14d6f9ade 0x2d646da4bf390c6 0x5943ff4f759776))) (q (q (w 0x3e060ae88649eff 0x3cec72184cb10f9 0xd941b18dc49f07 0x160c4e88c629f0b) (w 0x3e260ae8b709f0f 0x35647c5cb6d0b09 0x3e3622f85410a86 0xb3c1788f831b89)) (q (w 0x2dcc0ae8f7e9f07 0x3dfe2f6844a96e7 0x33d667a89911775 0x14ee0ce853b0e35) (w 0x3e3e49b84cb1075 0x1c005800d1add 0x15142c14d6f90fa 0x3e4e127801a9f23)))) (q (q (q (w 0x15c43c68a391e7d 0x37d449f478d9dc2 0x1e344ac895b125e 0x5f40438487151a) (w 0x184411b8dad01ee 0xb2c13c83310666 0x35d40de8d87058e 0xe3c1a181a702b6)) (q (w 0x3da243c2f71f26 0xcc405c82371b5a 0x6c0de82c70596 0x69c2438e3706e6) (w 0xbdc7c9838f034a 0x1e36307801a890f 0x268e22589a3135d 0x2e3a550caa1135d))) (q (q (w 0x121e2438df58c16 0x1e427c9c2790331 0x25ec40d855b0876 0x1e464ac893b1306) (w 0x268a7cac22d0675 0x254c4d1c5ed0c8a 0x3e5e4ad895712aa 0x2aaa7accf591f29)) (q (w 0x1ebc7bf4aab8b12 0x26d44ad895512a6 0x94c11c815b1926 0x1e427cccd75071e) (w 0x3e647cdc9591e66 0x56c1c7823904a6 0x1e2c7aa4f999aea 0x35dc167815b136a)))))) (q (q (q (q (q (w 0x2d644ab4f5585f2 0x35dc1678f5512b6 0x1f40c34f5585f2 0x25647998b5a9f3b) (w 0xbe46bb8f551f3f 0x35d4307815b1f32 0x255c7b989529eab 0x13144714f9992b6)) (q (w 0x182c7aa4fa191be 0x2a542254f559aea 0x210454ac5890bda 0x24d27d1c839107a) (w 0x132c49e8939152a 0x3dfc5d34a959f46 0x7c454287251eff 0x3d647c78239152a))) (q (q (w 0x2a164da87af0496 0x2a565dd8f751b79 0x3d6649a84cb1071 0x132c41e86451081) (w 0x3d642dd867b1b96 0xe3c1678f75952a 0x121c4da87cf150a 0x2a167aa81810036)) (q (w 0xe3c6f78de71f29 0x1cc6f14f9592d6 0xe2c7c18a8303f6 0x24ec41f80d71f2a) (w 0x121c0ad801b150a 0x268a542cf550302 0x23c447688e90996 0x268e475882911be)))) (q (q (q (w 0x21047c1c12316a1 0x112c4e585ed1b96 0x25dc1a98da89f2b 0x3e5469f897c9f47) (w 0x3d5c7d1844b1396 0x3c86790893c9f2b 0x3e3c7ac844b0bda 0x1f3c3f086e11f2a)) (q (w 0x268c4da89db0f5e 0x3e5630888dc9347 0xb3c4da87cf1ee9 0x3dd64d18239071e) (w 0x35c7d2c1230e11 0x23bc7d4c8631f4f 0x2a147ba893b107e 0x2a167aa818102b6))) (q (q (w 0x23727aac60b0035 0x182466e4f758c12 0x21027d5c9b50f9e 0x36ee40f883d1b76) (w 0x24f442983531e81 0x15f42908dbb0996 0x1ebc3f086230862 0x3d6425e85bb136a)) (q (w 0x20fa7d5cf751f56 0x2a127d4c93b1f52 0x2542542c78d1eaa 0x3eb61b183651926) (w 0x20cc42b8e7511c5 0x243c441895b12ae 0x3eb66bb8fad1926 0x227429b84c51e85))))) (q (q (q (q (w 0x25443ac887d1bc2 0x255a7a1c36306ca 0x3e0c4784daf9b5e 0x272c6d786451082) (w 0x1f3c6bb8f531eae 0x1f846d489db0dc2 0x2e7c33d4daf936a 0x17b429c89cb1ea7)) (q (w 0x25544c88e2f0c8a 0x220c4ad895710ae 0x5f4649894f121e 0x1f3c3f08da91b5e) (w 0x243e0ad89b50f5e 0x243a4a7c6111c95 0x1f8a487c3431e86 0x17b44c189591e66))) (q (q (w 0xd0c487898312f6 0x243e30489288fc7 0x35d4307860b0fc5 0x28523f1ca85090e) (w 0x1a7c3f3899f135e 0x227472185ed0996 0xd94722887d1bc2 0x2a8244ec34306c6)) (q (w 0x23a42f68d6b0c8a 0x23ac46f88f111da 0x1cc47b182ea91bf 0x350414a823f0dde) (w 0x16547ab81d71b96 0x26d43e78a951396 0x16ec4c589db0dc2 0x2ef211fc7f50f3a)))) (q (q (q (w 0x20f45b885890946 0x24f2398c4cb103e 0x3e3c3988dcb19ce 0x1e744da87e1047e) (w 0x36a44ed86e10fea 0x268c46f89b50fc2 0x237e1a18377113a 0x35c7c28fa511dd)) (q (w 0x237c49d8863107e 0xd943058c0a91bf 0x39d441c49a386c6 0x222c488897712e6) (w 0x26d43e78f57047e 0x2a863048f2c847f 0xb8c26784d50e8d 0x20bc34f867b048a))) (q (q (w 0x26246e5893d101a 0x3d642dd8aa11316 0x1f843ce86e1047e 0x26d43fa89db0f9e) (w 0x3dd47d48fab1eea 0xd0c1bb88df1346 0x1f8c0c081830f1a 0x56c1578487150a)) (q (w 0x132c1a9881e847f 0x3cea171cea31ad6 0x93c1c882cf05e2 0x22747c244878496) (w 0x93c24387e38c16 0xbdc79d44879aee 0xe4c1ca8365059e 0x121e6bb8487163e))))))) (q (q (q (q (q (q (w 0x2e9c3f384c5179d 0x25445538dc51bc2 0x93c1b1860b147e 0xbe41ca83911bde) (w 0x183c18e8d75090e 0x3df2243cd75047e 0x92c12782cf05e2 0x3eb40ba8f9691bf)) (q (w 0x5cc3c849a39aee 0x25647998863107e 0x5d464941739346 0xe440b9890f1f32) (w 0x94c127823911be 0x1b845b841739aee 0x324c4ed885711c6 0x5b479188108f23))) (q (q (w 0x268c3c88f9a9347 0x243c4d18790947f 0xdcc01180cd147e 0x183c0b982f90722) (w 0x8e11c82530496 0x260c4bd8f3315c1 0x26d43f08a9512b2 0x183c6bb83430c16)) (q (w 0xe4c1ca82cf05f2 0x8fc6ba84870046 0x21f426589f68047 0x370c72287251c86) (w 0x182c16782f11b8e 0x93c11c83770722 0x6c12787e30496 0x112a0b9c78d047e)))) (q (q (q (w 0x182c72285ed0d9e 0x93c1a18239174e 0x3784307822106c6 0x1c9400d824f1f0a) (w 0xbe41c8822106c6 0x22720b9c23f02e6 0x369c6e2860f0c16 0xe541b282f905ee)) (q (w 0x8fc0b98b1f0726 0x121e3088cdc82e7 0xdcc367c1af0fa9 0x237c3c8c3910496) (w 0x1f5611f81730036 0x47e2c28d8d023d 0x5cc00d82f90f21 0x36ea3c8c23f0faa))) (q (q (w 0x2e0c7a08d6b0996 0x2a5425e85810a42 0x123c68547d58686 0x2cb42c08b3709f6) (w 0x182c4bd8d0f0a42 0x260c5f989b50fc2 0x8c3ea897f1276 0xe4c1a181730036)) (q (w 0x1e441ca82f9059e 0x8e00d860f047e 0x5ce6c88df918ed 0x9ec00d85911bae) (w 0x1c947b88950847f 0x6c1258253049e 0x35dc00d8d890f23 0x3e9c3ac47d58046))))) (q (q (q (q (w 0x3624684887d1c86 0x92c127838b02b6 0x1f8e011823f0036 0x254443e84c50f21) (w 0x362400d824b049e 0x8c00d838b02b6 0x3123c8c7e30302 0x3714799886304e6)) (q (w 0x1e444ac898311de 0xe2c0ad87e30302 0x8fc00d824b049e 0x1f6442540c58046) (w 0x238c47485bb0cfe 0x3123c8c15b11e2 0x1e4447740c58712 0x1f665be885c8f23))) (q (q (w 0x56c2dd8cf51b6a 0x35dc7cf8d771776 0x2e1c68747e382b6 0x12f4171889d96d6) (w 0x16ec7c78f2105c7 0x3d8c42e48df9ebe 0x243e49a88e91072 0x20fc4778f6310c5)) (q (w 0x243c46f8a3f9276 0x26d44ed87e10dc2 0xe3c16782f90fc6 0x56c11f801b0c16) (w 0x212a062c023018a 0x1f8e47888e316fa 0x1b845be8f631065 0x184479a4a8593b6)))) (q (q (q (w 0x214a542ca8510ae 0x2a16542892f16fa 0x1c6a550c75f12b5 0x2a143f14aa78872) (w 0x2345b547e382b6 0x26243f18aa0950b 0x1fd43ce815b0b76 0x35dc4da87cf0b2a)) (q (w 0x25dc3ec89528fc7 0x1f8c7cf4aa182b6 0x56c3128d771542 0xba404681568fc7) (w 0x23ac4038e6316d6 0x2a141744ae19052 0x3d8c54187ff10be 0x26d43e787af01ae))) (q (q (w 0x552542c9db0dc2 0x3a5c5b582e9011a 0x1ebc5428937101a 0x276c37089b50f9e) (w 0x2a16046844a85d3 0x48c2f68b6b02aa 0xba43fe881f1076 0x26d43e787af15c2)) (q (w 0x262c4c489db0dc2 0xba63fa879d0b76 0x21944208f6311e1 0xb8c7c747fd927a) (w 0x1ff451f85bb05d2 0x1b843f18183121e 0x182c4da89db0fc2 0x8c0ad823f0036)))))) (q (q (q (q (q (w 0x3af42f68a8485c7 0x204442b895516d6 0x2a8479385bb12b6 0xba64da87af02b6) (w 0x1f8e4298ea71019 0x37742f68a8516d5 0x1f8c262881112aa 0x1ebc0c0817d02b6)) (q (w 0x24f23fec5bb136a 0x254a408c95b098a 0x20443f187fd098a 0x5f40ad82e91f42) (w 0x3ccc68742e98302 0xba44ac898312f6 0xb8c0c089b50fc2 0x182c0628343070e))) (q (q (w 0x183c011823f0036 0x1f541ca40c58036 0x1f6467a42e3818a 0x35dc17182cf1ebe) (w 0x25da171cd771f3e 0x260c4ad82e98ebe 0x1894171891712da 0x33d2171cd770046)) (q (w 0x8e41ca8959059e 0x25544c885ed0c3e 0x1f5679489b50f5e 0x1f544ad81691081) (w 0xb8c00d80c50c16 0x92c3fd837285c7 0x3141ca839104a6 0x1f56011823f0036)))) (q (q (q (w 0x35bc4c3820b0a75 0x257c474885d0ec6 0x1944327888b1222 0x19f47af85c30b82) (w 0xb3c17882f70cfe 0x1f843e785950faa 0x14ee011823f136a 0x2cdc514848f09f5)) (q (w 0x14846fb86430b02 0x17b41a989870d3e 0x1f66477897b10c6 0x14ec16788df1eb1) (w 0x31430587d90faa 0x2dec39c89b50fc2 0xb8c011823f0036 0x1f5416788de8a77))) (q (q (w 0x182c29d898312ee 0x8fc00d89b50fc2 0x3912171c2e30046 0x1b3c1c8453b9efe) (w 0x92c1b982f9072a 0xb8c17c83950722 0x8fc00d80c50c1e 0x1fcc16340238046)) (q (w 0x1641488ca4818b 0x177c34f867b03aa 0x28e44cf85a90bba 0x1ec43d98799151e) (w 0x1624322861f0f5e 0x22dc45a85bb0bda 0x22bc45c88bb1166 0x16a400e8396847f))))) (q (q (q (q (w 0x215a367cbbd05c7 0x26444e447b182ba 0x255c4ac895b0c8a 0x19142c48d808fab) (w 0x1f8e0c383928fb3 0x14ee12782390a75 0x1fce090815b0e11 0x8ac1b183390722)) (q (w 0x9bc16482c7019a 0x37bc4da87af0a76 0x1fee7a382368457 0xb1c1658331019a) (w 0x39146f08ce68ffb 0xd0c1b187fd037a 0x8ac1ca838f02b6 0x8ae6f789b50fc2))) (q (q (w 0xe54101815b0ff5 0x341c06680f30332 0xb1c165827904de 0x36d42c485a90366) (w 0x26044b7897d12ee 0x32aa3fec7f50f3a 0xb2419c8165019a 0x94c6f38f851036)) (q (w 0xb1a0b2c96b049e 0x6f42908df719de 0xe3c1a18f851a1e 0x177c1f281f102ca) (w 0x25ec2c485ed16ce 0x8ac4bf8975107e 0x6c0118def0ffa 0x2dec3d189b50fc2)))) (q (q (q (w 0x8ae125853a82cb 0x378433d85bb1429 0x134c040882c8a77 0x378c54a87d50fc6) (w 0xbdc29d836503f6 0xbc411587cf059e 0x6c4da87af02ca 0xafc5f180868103)) (q (w 0x1844599833b00c2 0x2040c181fb06ca 0x8c11583931bc6 0xd9454a84bd0f5e) (w 0xbc417b853b03f6 0x26d43e78165059e 0xeb461440818036 0x1cc2c485a702ae))) (q (q (w 0x25f44bb8db502b6 0x92c1c98de31302 0x14ec1b281fb0102 0x6c0118a95097a) (w 0x26d43e786b713aa 0xbc416787f50f3a 0x1b42040c16505ee 0x5540ab80a301a6)) (q (w 0x1640fb80730e3a 0x2d9c2ef8de302b6 0x17b410581fb0726 0x371c6e28f850b12) (w 0x260c4ba883f12f6 0x2044bf8897122a 0x1e8c0b282f105ee 0xc7435b8b7b13aa)))))))) (q (q (q (q (q (q (q (w 0x9ec0b940818036 0x182c14e80811bae 0x16243de40818036 0x37846f3895f0b76) (w 0x6f46e28e451a06 0x9bc12d801b1bde 0x9ec07782cb0366 0x8c04082f91baa)) (q (w 0xc41498d7482cb 0x3bc16581db039a 0x6046ba417385f2 0x5943058173072a) (w 0x206011808105f2 0x5966c381db1765 0x5ce3928ea90455 0x7de4748fa310b9))) (q (q (w 0x8ae4758b7110bd 0x27540fb844b0bda 0x26d43f087af0d6e 0x191c1cb453b82b6) (w 0x17bc21c80170e3b 0x2a0c3168bbd0b52 0x20742c4844b0c46 0x25b44be89771b6a)) (q (w 0x127c066853b1302 0x1fd43ce89b50f5e 0x1c965bd8aa902b6 0x25f44bb8db51b3d) (w 0x8bc64147bd9302 0x8c12d82710e4a 0x2040b982530472 0x6cc29d87bc84e3)))) (q (q (q (w 0x9c416482c7019a 0x8e43fa879d0036 0x16244be42718102 0x6bc1388d708a77) (w 0x6c6e4801b02e6 0x3045f785aa84e3 0x361c14381b30586 0x193c1cb47258536)) (q (w 0x2dac34f8409078e 0x8ac00c85ed1a1e 0x16a42d58a830b26 0xb2416380cd0366) (w 0x275424f85bb0e4a 0x1e744da87e10d6e 0x1f846d483430fea 0x312115c343136a))) (q (q (w 0x16243fa879d0e4a 0x26044be89771b6a 0x16fc2de89c0818b 0x7cc79e81b30b52) (w 0x177c326864b081e 0x270c3d3869f0d46 0x39ac2f685890fc2 0x25d4477897b136a)) (q (w 0x25fc44b891512d2 0x56c1a180c50456 0x8c0408395071e 0x5cc00d40c584e2) (w 0xd4c769422b85e2 0x23b426987d5113a 0x1f84322883d12f2 0x1f3c33d8a95097a))))) (q (q (q (q (w 0x3347c44271936a 0x2ef41d68ed30972 0x25f442088f10b12 0x16ec33d82711302) (w 0x1adc4ea82f90046 0x1fd43ce89b50f9e 0xb3c0408a95097a 0x1f840fb40c5818a)) (q (w 0x31604080c5136a 0x3140fbcdc91171 0x190c7028f7a818b 0x922138c69f0d46) (w 0x674390871b0872 0x12f47af81d70e16 0xdcc546820b113a 0x12242dd8b6b0812))) (q (q (w 0x1a7c32885991a1e 0x9261bb85ed0686 0x18f454687ad1139 0x381412482730592) (w 0xd0c687869f0c86 0x17b42258239071e 0x2c82124c5bb0046 0x25344208439819a)) (q (w 0x30dc179881d0592 0xa740b9825304e6 0x96c73d45ab91e2 0x48c75f464d9baa) (w 0x1934420870b9f12 0x219435b86e313aa 0x23c42d5838f0686 0x20ea2d5c6b713aa)))) (q (q (q (w 0x320416489470872 0x94c1398c3705e6 0x23ac14e823902e6 0x1b8c4ea870a82e7) (w 0x1344aa464d8d6e 0x20ec6ea818104b6 0xd0c42f89610c9a 0x23ac0b98395071e)) (q (w 0x262c00d85ab0492 0x1ebc3f0879d1312 0x1adc4da87f513aa 0x20414e80230b76) (w 0x10e441c404d818a 0xbcc40a82c9128a 0x2e9c1298273186e 0x21720b9c9d50036))) (q (q (w 0x190c70289450a5a 0xe3c1a18d0f0d3e 0x1adc4da87e102e6 0x25dc47489710bda) (w 0x20414e8023009a 0x382c4a2404d818a 0xd4c4c3852d0d3e 0x8ae115804c82e7)) (q (w 0x92647188130f21 0xd64226856b0969 0x19ec3218e0511c2 0x1ebc3d98a0b133e) (w 0xb3c4fb844b097a 0x1a72139c5ed0b76 0x2a9a179c64f0a72 0xf9c2844435886a)))))) (q (q (q (q (q (w 0x38143ae88e1024a 0x19fc321869909aa 0x1ecc505899f0cf6 0x1b6c21a861d0f5e) (w 0x23942f6835f033a 0x9cc122886f11b6 0x201c42582f304e2 0x16ec16782490306)) (q (w 0x82c17c88290bda 0x92617b82f11a12 0x9241c9834304e1 0x8ac062829d0046) (w 0x926040804d0bda 0x201c12284350339 0x134c47185850306 0x10c43278651097a))) (q (q (w 0x187c30e867b0cfe 0x1fa43f38a89133e 0x3424414820b0492 0x20447288db10de) (w 0xbdc17c82f1059e 0x9162f685bb009a 0x2792124cd2b10ad 0x261c124408d811a)) (q (w 0x2343ff4271951a 0x22740c1835310aa 0x2dac2f6815b04e2 0x2a34687408d897a) (w 0x2341c985850686 0x187c33d86431c0a 0x1f3c3f084bd0862 0x3d7c5b58a8913aa)))) (q (q (q (w 0x91473586b7136a 0x31414e80230bda 0x8ac02682f9059e 0x14b407f408d8b76) (w 0x217c0998f6506a6 0x18f207fc94702b6 0x217c232889104b6 0x3fc59585810aaa)) (q (w 0x25543218e05128e 0x1f3c25e84d30cf6 0x3d7c4ea86fd0dc6 0x23ac41d86b7136a) (w 0x20414e8023011a 0x13417c82cf018a 0x1844495404d8b76 0x13407fc8bb011b))) (q (q (w 0x1f840b9885c809b 0x23a44b885ed136a 0xa74011804d12ee 0x37da026c0c50102) (w 0xd4c4c3869f1c16 0x8c4da87e110c6 0x260c4bd85ed11de 0x20414e80c5009a)) (q (w 0x39a42c240239eaa 0x3b2a026c4df1a9e 0x1d1c5cf4081834e 0x8e3c68022818b) (w 0x28ba0b9c46d0a29 0x574430422b86a6 0x2bf45914245907a 0xeaa138c4431ab2))))) (q (q (q (q (w 0x221c5ee42739896 0x202179c46d1e5e 0x385c6e6443585ee 0x180460d8e57057e) (w 0x19a471181a5199e 0x29245028f130942 0x3343f9443986ce 0x38fc1c58df9058a)) (q (w 0x93c1258de71c46 0x8c1b38a490036 0x391c7ce887a8ad7 0x151476645ab80c2) (w 0x18430885ab0276 0x3c4c60d8e471bc6 0xbe417b86691e62 0x29242b58d5f1b46))) (q (q (w 0x15ae00d802306ce 0x15ac1c98bd91c45 0x8c00d860b06ce 0x7ec5e18f308ad7) (w 0x383c14e8c3f0466 0x6c2b5860b04f6 0x15f22b5c02306ce 0x124c2a584b10852)) (q (w 0x3cba2d5cac50b1a 0x1d62326c46d0a8a 0x2dcc12a8e4302ba 0x8bc6bf8d1c8ca3) (w 0x1bf61b68699871e 0x94c1c7470b9a12 0x2044a7818706da 0x15ac00d80231b0a)))) (q (q (q (w 0x10dc39a85308e43 0x26242d481d505d6 0x3d7c4dd856f0c92 0x16242ca89af0b76) (w 0x39146e28a1512a2 0x276c50487591a06 0x1bf43fa879d133e 0x36140408377055e)) (q (w 0xbae2b5801b0046 0x21f46e284c512a1 0x131455f89348dfb 0x14c403a86d88e4b) (w 0x156c0aa80e101ba 0x206c26181230ab2 0x24544b488ef10c6 0x1566392893b112e))) (q (q (w 0x16245b884a30b4d 0x254c4aa88571322 0x1564471892f12ae 0x1bf41b6838f0472) (w 0x1c8407e817d05d6 0x276c50486e102b6 0x1fdc54487f50f3a 0x6c0118d850102)) (q (w 0xe2406c42eb8ad6 0x3d8c72145598c86 0xdb475887591a12 0x267c2ac89ae8ab7) (w 0x2042ad838f0fea 0x56c0c0890f1b0a 0xe5a2acc9db0dc2 0x2dc42678bbd01a6))))))) (q (q (q (q (q (q (w 0x24e4429882f0b12 0x3ddc7c783cd0e62 0x188c2cb840b0ab2 0x156c1c782390896) (w 0x60451f890f0b76 0x8c6c2808105d6 0x276c370815b0036 0x1fdc54487f50f3a)) (q (w 0x3d7c48740818ad6 0x56c6bb82eb947e 0xeca2acc9db0dc2 0x34c067807516fe) (w 0x2dc472884d5177a 0x20344178b470b12 0x1cc4321893910a6 0x3e3c4c4898b0cf6))) (q (q (w 0x243c17585bb1eee 0xe1c2ac8183147e 0x1e7404082cf05f2 0x276c3fa86e1133e) (w 0x182c0ad856b0046 0x56c79640818036 0x2472175c9db0dc2 0x56c175817d1ed2)) (q (w 0x24d43af892e85d7 0xbac48689311276 0xbae312815b0d26 0x1fea1d9cfa111dd) (w 0x1adc371832903e2 0xd0c06683b302b6 0x2f0c1c782cb04b6 0x361437e824f037a)))) (q (q (q (w 0x3b141758d7705f2 0x1b8479642eb853a 0x6040ad891913b6 0x204305861105d6) (w 0x206011856b0036 0x253a175c24f0729 0x6c26aca331af6 0x20601180811cca)) (q (w 0x25447af82cf1b09 0x191c367455992a6 0x39142dd89af0b12 0x27022adca151a06) (w 0x1924323888b1222 0x26dc7af85c31b7a 0x82c6c282cf1776 0x26ec20484370ab6))) (q (q (w 0x267c2ca855916b6 0x1a62105c7f50f3a 0xbc60d5836d05e2 0x15ac21a849f0416) (w 0x6c040815b1b92 0x82e00d860b0046 0x156e46e8cfb0655 0x156a323cf8910ad)) (q (w 0x2f0c1c7825b0686 0x1b8c17b824f037a 0x1d7c491455b8d6e 0x16542ad85591216) (w 0x1a4c3fa8dc9133e 0x184414e8ec50c4a 0x6c305815b0416 0x1352105c0230ad6))))) (q (q (q (q (w 0x6c10584d59cca 0x1f04318420b8046 0xb2c12d844d0366 0x3bc17c8dd5096a) (w 0x23ac41485890b76 0x31222acc8ed11d2 0x20ec5b88589019a 0x92625e8249107a)) (q (w 0x156e1d681b314e9 0x3bc17c84b90596 0x12f42dd82490d33 0x276c37084d302b6) (w 0x2852124c7f50f3a 0x12d46c287931e36 0x264c07782f91baa 0x12f426985590492))) (q (q (w 0x20430584350416 0x9262b580230036 0xeb425c80cd0c8d 0x1e7434c85a71066) (w 0x16244ed87f50dc2 0x254c4aa899112ae 0x82c25e824911c6 0x15ac00d80810c16)) (q (w 0x18c458285ac8493 0x12d425c844d075a 0x3340778f4e8ab3 0x2aa43ce85590c8f) (w 0x276c5bd87f50dc2 0x25fc4bd89590b12 0x182c2b5824912ea 0x82c25e801b0102)))) (q (q (q (w 0x1e7434c8f2a8493 0x247430884bd0fea 0x361452146cf8c22 0x264c17c8dd503be) (w 0x24a20efc4bd12be 0x3b140ef86110d9e 0x204305829d0492 0x77e10580230036)) (q (w 0x390c3fa879d0d31 0x221450a8dc509a6 0x77c7328a331af6 0x204349820b097a) (w 0x32720efc0230036 0x21c40dc80c70096 0x3cc07880350202 0x16a42ac801d019a))) (q (q (w 0x1bd43cc89d3177a 0xabc33f87db0f9e 0xd643788db0b76 0xd41678d850e15) (w 0x23ac4768589086a 0x180435940358c16 0xbc46848ac506de 0x201c01a857715fa)) (q (w 0x56c47388291096 0x182c21a81830302 0x6cc6cf40358046 0x4066c38e451a06) (w 0x29d40d98ecf1ec9 0xeb42bb8c308417 0x112c2f5820b0d66 0x36845a38d8b0472)))))) (q (q (q (q (q (w 0x190c6c2810106da 0x1b843ce8a89059e 0x1fd43fb8f5f1396 0x56c2dd803513b6) (w 0xd6011860b086a 0xd4080c6111245 0x15ac00d808103be 0x2e4201ac01b1b92)) (q (w 0x347412d83431c9e 0xb3c3218d850c72 0x24a47ca8f5f1396 0xd432686111246) (w 0x204305829d0ad6 0xd60ef80230036 0x82e2b58f950035 0x11ec53a80c113c1))) (q (q (w 0x12d425c87d3075a 0x1dea124cf65019a 0x10c46be861d0bd6 0x184412485450afa) (w 0x1fdc370879d1512 0x16ec10589db0fea 0x12f40ef818302b6 0x8c00d8081006a)) (q (w 0x1e7406685588417 0x2dec3fa87091552 0x23bc43185890246 0x404105897f12f6) (w 0x6c040860b0ad6 0x82e01a84bd02b6 0xe1c3c98d1f046d 0x6cc16582cd0716)))) (q (q (q (w 0x12d425c83ad14ea 0x3d9472880cd00e6 0x276c3fa86e10f3a 0x182c25e815b1f2a) (w 0x184449189290046 0x15ac01a820b0c9a 0x6c040860b053a 0x6c26a81df0046)) (q (w 0x38a2011c78d0046 0x74c652403584f2 0x16a42ef8059051a 0x1624548869f0c5a) (w 0x22bc11f88b50bda 0x274c54787990b76 0x26bc3e88a390f9e 0x22e445b86451166))) (q (q (w 0x2061d68bbc80b3 0x15620efc1fb15c5 0x16ec666420b8b12 0x264c0bc87cf107a) (w 0x8fe54a89b509a6 0x3c431d84971eb9 0x9262388be504fa 0x2412178c0f1149d)) (q (w 0xe1e48089091ee6 0x210441c8f731079 0x2dba1c3c38705ce 0x375c6c88c770466) (w 0x10d613d85911a52 0x135613d89c71651 0x24ac416834b1849 0x1566308813f11ba))))) (q (q (q (q (w 0xe1e2b28387047d 0x20d441d85ed173d 0x264c0bc89891316 0x19dc33a84d3099a) (w 0xe1c3d787e10f3a 0x15944da87f5047e 0x6a0bcc0231eaa 0x5e60bc823f886a)) (q (w 0x6c4da87450ab1 0x121a0bcc1790046 0xe1e00d89b50f9e 0x3d4a21ac0ef14a1) (w 0x240c2dd86450bda 0x21cc4808909120a 0x112a243c8f311fa 0x224c48989731c2a))) (q (q (w 0x19cc3228d3f17da 0x156626884cd0b32 0x16ec2b5c5ed1131 0x25e2339c935126e) (w 0x157a2b5cdbd0ad6 0xe0c78a84ef1d16 0x164c12d8dd5059e 0x18ac3178193073a)) (q (w 0x3bc25a844d0ad6 0x12f450e85590ce6 0x1ebc3a284d1098a 0x2aa44da87e10f9e) (w 0x3bc105439d96f6 0x25dc4c0881112fa 0x15943058487073a 0x1ebc26684bd0046)))) (q (q (q (w 0x2aa44da87e10f9e 0x82e3fa879d16f6 0x1ebc266816f090d 0x182c4da87e10f9e) (w 0xe1c00d80230416 0x375c2f2420b82f2 0x8fc10543878336 0xb340608c82847f)) (q (w 0x17b40eb8f78873b 0x240c3998f5f1cd6 0x23f443989011212 0x242c745448791e6) (w 0x21a40c786110db6 0x8f450e837f0b2a 0x1f3c37184370486 0x2d6c72f8b630e8a))) (q (q (w 0x189415789b50d6e 0xba22accf950696 0x5bc2ac891712da 0xabc00d860b090e) (w 0x8fc105862501fa 0x321a174c02302f2 0x6cc3ae82cb09de 0x169c53a8bed0b26)) (q (w 0x28742dd89891316 0xd2c2938d0e890f 0x1566474894512e2 0x1e742ac816f090d) (w 0x1fd43a287af0fc2 0xeb426884cd136a 0x3ad407784bd0972 0x182c09f808d098a))))))))) (q (q (q (q (q (q (q (q (w 0x3bc25a846d0036 0xba425e84c51d6a 0x8c0bc823f0416 0xcfc1b58ef682f3) (w 0x6f46938c768417 0xdac09b80611dca 0x80c707834106d2 0x7fc77b423f84f6)) (q (w 0xfd4491420b8416 0xed450f83aa85d3 0xcf413c8196890f 0x3bc7614559867e) (w 0x23d429087148ad7 0x23a462089448ce7 0x2374620891a8d33 0x19ce3398b5a8d67))) (q (q (w 0x182421784f71205 0x397c3af843111ea 0x1e742dd88fd11e6 0x17542fd44f78fea) (w 0x142c28385670c3a 0x175626884cd0b76 0x12f426284b51d69 0x2dc2b588228bf7)) (q (w 0x1bd630888f48d9f 0x1bf606682c30ff5 0x214421b84ef0a61 0x2d6c2ca88791216) (w 0x14c64da87cf1cbe 0x6cc0de8a751429 0x246425c82cb075a 0xb8429884bd098a)))) (q (q (q (w 0x184437e837f059e 0x1fd411c87450f3a 0x1bd41018a6d136a 0xd041a1836906d6) (w 0x14c60118203067e 0x10dc29186e71489 0x397c5ad855300ee 0x2022a9c9b50f16)) (q (w 0x3ad422684b90baa 0x154c25e84c50bf6 0x4cc06680151de6 0x23f44798c4113ca) (w 0x1b844da87af11b2 0x1fd43ce89db0efe 0x12e42ad8c828103 0x20ac0778ac70dcf))) (q (q (w 0x12f426284d31d6a 0x1e7404088f90ce6 0x1a4c47f89010fea 0x112a339c04b0012) (w 0x13bc36d8a6d0432 0xb9417084890eba 0x26244c58f5f1396 0x1fd43ce87af0b76)) (q (w 0x1bd64da87cf0b2a 0x27942a980150d31 0x1bd448888e9128a 0x2d6c2ca8433086e) (w 0x1b844da87cf1cbe 0x1cfc696455393b6 0x1bf606680ef1026 0xe0c14b8c671d8d))))) (q (q (q (q (w 0x1894167867b06fe 0x6cc2c98c830596 0x16ec4c58a75177a 0x13bc1a2832a8e17) (w 0x159c36689e9014a 0x3bcc2838a450eba 0x1a644f28133002a 0x24444ae88e9128a)) (q (w 0x11341d6870b1116 0x3ad437e85fb0972 0x12f426284cd09a2 0x1d1402580090aa6) (w 0x1dfc37089b50f9e 0x1e7435b86e313b6 0xba428d45538fea 0x10cc21b85210dea))) (q (q (w 0x191a174ce5f16b6 0x1c2a323c9db0dc2 0x1a4c32384b9075a 0x26d43e787450012) (w 0x3ad425e87f50f3a 0x121c4914647898a 0x3bc2fd84b908c6 0x3ad4323895f1326)) (q (w 0x154c17484bd098a 0x8c33986930aca 0xba600d81790a62 0x1d143e7879d0e15) (w 0x1bd2298c9b50fea 0x397c5ad8433086e 0x191e06687088aa7 0x182c5948ce9128d)))) (q (q (q (w 0x2ef40d985930baa 0x12e422683ad14ea 0x13143238115096a 0x1e744c48553097a) (w 0x276c3fa87af0efe 0x4fc08085bb136a 0x4843498023026e 0x3ad423686e6822b)) (q (w 0x13dc25e84c50bf6 0x1c2447c879d019a 0x2448080810fea 0xeb4298404b8096) (w 0x131475a86470972 0x12c0808553097a 0x5e43498023022a 0x1a409080090036))) (q (q (w 0x3742025c2e900c2 0xdac1bf800d059e 0x15642b58e3f0686 0x281c417893304f2) (w 0xb3c01a85e48103 0x2042ac834306fe 0x4fc2a984c509a6 0xd601189b50e8a)) (q (w 0x1d1411e84370905 0x26d45368e5f16b6 0x24d417e8dd48103 0x74404084c51326) (w 0xd0c1b58ae310ba 0x9e42ac83411c7e 0x2574480895f0eaa 0x8c01a888b1222)))))) (q (q (q (q (q (w 0x156c1ce40358aca 0x3c45f285fb0972 0x45621a88228103 0x13142698eb50102) (w 0x1e7409f8553097a 0xd4040c1010fea 0x12c00d81790046 0x68c07e831a806b)) (q (w 0x40608a85e5033e 0x131426986cf14a1 0x45643a87550aa6 0x2d6c0bccf0d11f1) (w 0x1bcc07242e98aa6 0x2fd43848a45002a 0x24b449888531de6 0x134425a89db0dc2))) (q (q (w 0x12f426284d3099a 0x1fd43ce898905d2 0x2d6a072c2af0b76 0x14a46978935098a) (w 0x4d4072894510ba 0x2fc05b809f0242 0x8c00d804b022a 0x6c0258081006a)) (q (w 0x182457340358046 0x2060b78a3c8097 0xf0a04fcf0711e9 0x5bc48040e593ea) (w 0xd40118080822b 0x3722174c8b9006b 0x385201ac2e9006a 0x2e4421b847d0516)))) (q (q (q (w 0xf7c1bf8b5b1de6 0x14a4784812b1ce6 0x1dfc4da87450692 0x123c6d542e993b6) (w 0x18c221ac47b0746 0x3b02241c1910326 0x10d457344d388aa 0x13de1728ed6886b)) (q (w 0x14c64da87451579 0x32122a9c8030ab1 0xf5408d45598eea 0x14dc42643d187a2) (w 0xb3c5f5455b9212 0x1756106826a8ad7 0x1902080c101140d 0x322a2fdc0bd017e))) (q (q (w 0x289a323cab909c2 0x298a323c6470c1a 0x2ae2339ca270c22 0x2ee46ad469995ba) (w 0x1b3e55c83ab17fe 0xb32373c0051905 0x39f436786e70666 0x118c01883b91762)) (q (w 0x12d470384b90a1e 0x2ae433980f309c2 0x1bce53086e78c8e 0x2ca423d8493175d) (w 0x39f401883b90282 0x3cc27084b50972 0x1432386e70de6 0x158c49b41419572))))) (q (q (q (q (w 0x1b9e1f68b028c8f 0x2ae417d872b04b1 0xeac6578cf684b3 0x12e473e84630772) (w 0x19cc07984e1096a 0x246a0a0c1411572 0x12e41de86f38ac2 0x50433980f309c2)) (q (w 0x375c70841419572 0x2d4c6cd8a968deb 0x3cc001846d15fe 0x332c21746fd8ce6) (w 0x1ad4049470b87da 0x10f438547159572 0xa7437e80050e2a 0x3cc1de8ab915d2))) (q (q (w 0x3162385c6110ce6 0x2bf45cd84b908c6 0x59c41647219572 0x1c2c6cc88a68e4b) (w 0x1bf433980f3000a 0x10e40c2470b853a 0x385a03fc61100fe 0x1fc3098d350666)) (q (w 0x105427185830a36 0x1dec65f8bb90832 0x15145168721074e 0x19cc07981411572) (w 0x1fe385829d0dfa 0x16635a80591175 0xc7414e86fd0282 0x12e425e807f0e16)))) (q (q (q (w 0x184433980f3077a 0x249c69e8cea8873 0x2adc3e789d3124a 0x34d4165825b059e) (w 0x3cc25e88a7038a 0x1cae49181411252 0x35645b980b5022d 0x150c1d3815b0afe)) (q (w 0x2e2c09f40b59572 0xcdc11b82390716 0x2c042be851b0862 0x16ec05a88a71656) (w 0x9416682cb059e 0x1cac25c80310056 0x248c39083a70a86 0x1fc21c89291242))) (q (q (w 0x50455c86b50e16 0xa7437e867301e6 0x16dc0f582ca8063 0x322c1df846d0b16) (w 0x3cc01881c916ee 0x182c5c780318ce6 0x1fe53080318062 0x2e6c25c846518b1)) (q (w 0xb4a05acab915fa 0x3cc55c80b50742 0x2bfc23d861100fe 0xc43798c61000a) (w 0x250a03fc07f01e6 0xc6018807f0ac2 0x1bca03fc005182d 0x30143c440b58c12))))))) (q (q (q (q (q (q (w 0xd020a0c6b51426 0x13941d541eb8406 0x150c2a08bdd077f 0xafc7b685150a8a) (w 0x32d453f80311572 0x299a21cc46d0c82 0x10e457281990a86 0x32d453f80311572)) (q (w 0x2f7221cc46d0c82 0x2d1457e85450d1e 0x2ae40598b070a32 0xbca2b0c46d14fe) (w 0x19342a18541077e 0x21ec2b080690a2a 0x2d4c21c8ae7057e 0xc455c8cb50c82))) (q (q (w 0x33e2179c46d14fe 0x14542a083ab076a 0xc45f2819b07ee 0xa745788afd130a) (w 0x11b453f8ab905e6 0x18445b442f38ce6 0xbce17983bf8de6 0xa7221cc65b175d)) (q (w 0x11c432045618c12 0x2a4449c427d84fa 0x1bce2b189348c9b 0x267c3d787e11ea5) (w 0x2d9c26787a5151e 0x17b42dd86b51522 0x184464244cf8b12 0x181409c8a1e8dfb)))) (q (q (q (w 0x68c72b85ab0d52 0x15140cb81a10332 0x16ae018887b1572 0x68c077831b0bc9) (w 0x16ac5288031033e 0xc6e018867305e6 0x138466a8a231761 0x19cc018887b0636)) (q (w 0xc6e55c8545145a 0x2aec57383ed15c9 0x28b418d80f108de 0x2ae433980310a8a) (w 0x2ba42338ae48637 0xc6e18d83be88cf 0x145423184af054d 0x11345d542a79572))) (q (q (w 0x2ef464c8679075a 0x1f9c3cc89d3133e 0x16ec2c486b50fc2 0x208c1f284ce8b57) (w 0x62c44480ef054e 0x191401887430ea2 0x16ac0a0852114a2 0xc43c48a130c8a)) (q (w 0x62e21285148283 0x2ec4212ca2308c6 0x10ba267cab909c2 0x143434381850eee) (w 0x12c40cc869901de 0xf4c574843f0f56 0x133c2a08bfb17fe 0x21ec0a0875b09c2))))) (q (q (q (q (w 0x2ae43ab87551112 0xc6c33982f30062 0x25bc548896a8283 0x119c4af896712c6) (w 0x1c52233c3e507da 0x2aec2a1870b8c22 0x12f427084df08ce 0x3c423782f115ce)) (q (w 0xbcc0188ab90282 0x5061df831b0ce6 0x12a178c60910f5 0xc417880f108de) (w 0x50405a81410ce6 0x146c09b86fc8097 0x2401883f5054e 0x2d655c8545145a))) (q (q (w 0x12bc57e8cbf1675 0x50655c8545145a 0x18140d582271d99 0x15145af84630ef6) (w 0x15f463882f19572 0xc6e55c85450282 0x612233cd730309 0x146c09b82870d0e)) (q (w 0x2ebc5eb83f10cca 0x356423383d908a6 0x33c466a8bb10b02 0x28b400480ef0636) (w 0x12c05a8ab90a8a 0x612143c2f30ce6 0x27cc00580971b42 0x15641ce81bd045e)))) (q (q (q (w 0x2ae42a285830062 0x146c271813700c2 0x18042108bb90832 0xbc43bd83a107e2) (w 0x118c55c8545145a 0x2d4018828715ce 0xc6e33982f30096 0x33c45d880e50971)) (q (w 0x151405a82870636 0x19cc17980311572 0x184445840b58096 0x146c09b86fd054e) (w 0x2433982f30062 0xf8a072c04b07ea 0xe3a022c5cd008a 0x22da0b2c37302ca))) (q (q (w 0x343c3f089d31562 0x37cc4bf42879176 0xa1e14389751306 0x25ec4be8e2d1561) (w 0xd0c12d828712f2 0xbdc0b2833f0682 0x61402281a7034a 0x2b34041806300f6)) (q (w 0xed4258842f089a 0x288c1d58afd0b0a 0x12c17980311572 0x11633980ef0a42) (w 0x25ac031c5ab0abd 0x259c4b1896f1bbe 0xbcc022816592be 0x962022c5210ce6)))))) (q (q (q (q (q (w 0x20c03d81850cae 0x1a641da85c9085e 0x39f451183ab1616 0x2d4179804509c2) (w 0x15042a1804b07ea 0x19cc0778ab901ca 0x25ac2d5869c808b 0x17b44b386b51bbe)) (q (w 0x138473e407b92de 0xeac4af896300f6 0x150c2a0804515d2 0xbcc55c80e50a42) (w 0x1452022c0b50ce6 0x12bc57e808387e2 0x162449340e59572 0x18743d78a8f16ce))) (q (q (w 0x326212cc6b50bda 0x1ebc28a89d3089a 0x191412c861d07ca 0x24942f686b50b76) (w 0x2f045ff4259924e 0x10c412c8929074a 0x248c4908ab90afa 0x19cc07282879256)) (q (w 0xbcc05a89210096 0x191455540e5808a 0x2ae425e84e11252 0x2b9c2268287054f) (w 0x24ac339803101ca 0x24941798927016a 0x18a018c0451246 0x1b9464c40638c8a)))) (q (q (q (w 0x1b2072c6b50d3a 0x1e4005806f03fa 0x369434681851cf2 0x3bc45380e50c86) (w 0x16142268acd0a1a 0xe946c18cc30b92 0xeac57e85ed17f6 0x2ae42a0804b0a86)) (q (w 0x148403189291242 0x249417989270062 0x19cc49180b51256 0x2f1a018cdf5008a) (w 0xc41df40458d6a 0x377c2f68b948063 0x16ec35a896312de 0x17743d0861c8097))) (q (q (w 0x2a6c64c406f8d6a 0x2d1a05ac6b50bda 0x2cec0d58227158a 0x2a2c30241fd8a8a) (w 0x336c2a28b3b03fa 0x105463142f39572 0xe94223431b874e 0xfc409b851a873b)) (q (w 0x2374296898687e3 0xc21fac91b10a2 0x3d4461044218c1a 0x2b22233c58b0336) (w 0x15661f8887b08de 0xc42d5c60f114d 0x20c5af40318842 0xfd678183f48107))))) (q (q (q (q (w 0x1086428822b11b9 0xfde5af83f70a29 0x138457e84191675 0x1b9601888c28d33) (w 0x1bf600480b7188d 0x2dc37e84110a2d 0x289c01884b51aa6 0x1f0c37184208a2f)) (q (w 0x60428b844d0c62 0x162446e86e504ca 0x108655c857b124a 0x24a43218445175d) (w 0x1b7c3ec8d811016 0x56c210813f0696 0x24845138ab90d6a 0x10c446e86e504ca))) (q (q (w 0x249449185890bda 0x16e40d985b68843 0xd9c70b8e568a2f 0x11fc48f83968af7) (w 0x96403182a7078e 0x248457e8401093e 0x1e642d48bbd003a 0xb7c25e8ab70f9e)) (q (w 0x289c55c84e3105a 0x24942c485bb0dca 0x166438e4259924e 0x113430e8c99078e) (w 0x5043bd8d610bd6 0xeb400e82591256 0x274c5448bbd0b52 0x2adc3e787d70f32)))) (q (q (q (w 0x1ad449285890b76 0x136425e849f124e 0xb7c4908afd0802 0x24a42be84e3105a) (w 0x1b945138ab91762 0x50667c85ab1246 0x2cec2268b091255 0x274420c82df0a2a)) (q (w 0x136457e8929105a 0x1ad425e84e109c6 0x249c4908a271572 0x30745af42598dca) (w 0xc742d58420872f 0x1dec5dc82f08843 0x2a4c56842f19572 0xd0c0908ad089b3))) (q (q (w 0xe8420886cf0a36 0x3341678e3a8dbf 0x1b7c1d589f51c3a 0x18c43e1872f0dc6) (w 0x229c30789230b12 0x1604210892b05e2 0x1b94493826504b2 0xe5c231844d124a)) (q (w 0x24840a08ab9144e 0xa9c2d5892284b3 0xa1a153c44d144e 0x249c34982a70b56) (w 0x5045138397124a 0x305458c8c50850f 0x16045138bb90ab2 0xb0470e42a79572)))))))) (q (q (q (q (q (w 0xa9c1d583b707b2 0x24846ac8a270c1e 0xf408d42a79572 0x61400380ed061e) (w 0x146c60a836b0122 0x2ee42ac86cf175e 0x16046ac83a10822 0x289c49081410d32)) (q (w 0x395a01ecca11572 0x269409f8c151a42 0x190c64c87c30e9e 0xf6470e8689059e) (w 0xa9c491803d0756 0xbc40ad8ca1050a 0xa1c49586990b02 0x249c018825911ba))) (q (q (w 0x11bc226858b124a 0xe5c2318d591016 0x2ae40a08921144e 0xfdc05b887a807b) (w 0x2e6c25a8af10a32 0x4fa0a0ca271572 0xb7c16d882d0302 0xf212cc6e51572)) (q (w 0xfb457e403d99f2 0x12e025895e850f 0x2ae426f83ed0e15 0xb0618e8138854f) (w 0x10bc308806100b2 0x2aec28a851b095a 0x2ec430684bd054e 0x61202cc03d1572)))) (q (q (q (w 0xb0445087770af6 0x10bc30880610412 0x2aec28a851b095a 0x28b40fe8583050e) (w 0x2ae42718bb100b2 0x16601e8609007a 0x146425a80b71aa5 0x1642be41fd8062)) (q (w 0x158c32640599572 0x12f4104c60d0de6 0x299466d8b0314ee 0x2ae402c8647144a) (w 0xa9e28a83e5007a 0x123c63183e50411 0x2c0c53b84bd054e 0x299455c803d19b6))) (q (q (w 0x82602c8647144a 0xa9e01e8e9b19a1 0x2c0c15382f30411 0xf402c8cdb14ca) (w 0x16655c857d1572 0x25ac304860d0095 0x2ae425e84e115fa 0x17b42c4806e8097)) (q (w 0xf457d805880df 0x257c2dd80b48413 0x259c4b58ddf12c6 0x11342318a2312de) (w 0x164218860d0412 0x133a153c03d1572 0x10f402582a71cfa 0xf402c86090862))))) (q (q (w 0x1a64212404b9572 0xf402c804b145a 0x158c6e5404b9572 0xb06306803c854f) (w 0x24e403788450169 0x16421885630b76 0x191c53b82a7144a 0xb04379406f8096)) (q (w 0xf4304804b00de 0x11ac56a8b1480df 0x288c21f82c10412 0x299401e8059075e) (w 0x1be55c806f0096 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(13,1425502),(15,114910240563337),(17,1116998822741934174),(24,1499231),(26,74961887142613322904117342),(30,1089992070801244255),(32,954875282531164297),(34,37783211994028203062296624),(36,70427603630808318149271692),(37,1089992070801317983),(38,9298253511568553222304),(44,1089992070801260639),(47,6494024117452704669832),(49,532352000289206513993977159772),(53,130305953980587),(55,1135040161770070111),(61,5111781311528168159254632003788892),(63,8929206034601757237383),(64,12885696545),(65,8634067138824709456011),(68,113261375783055),(69,117659959230615),(70,16912867452),(72,16442941589),(73,1013422079767593088),(76,1139547609419415733),(79,113262583357473),(80,3858184104722370473047683692431122950143557650),(86,1008927827197264073),(87,127242468005662085500534803),(88,65289816507438526505361544),(89,1094502817254269082),(98,284383374490713565741235274140450503101979439223078946),(100,10183021592041931055122),(104,75264561522086766345658570),(108,1139544861848338609),(114,2535588437306175303799484397092946),(124,1657384043413250121),(125,12618090910408166268998),(127,2064508),(128,74960485190070318719352918),(129,1121520016703504534),(138,1035933474257379361),(140,1441187618913443865),(143,4564077006535383658608659358941318),(158,14631256219),(159,1572928),(160,71032509456158975961186399),(163,7140022261010161634711677545709600),(165,1135041812513890484),(178,5111781311528352694316441235349596),(182,9664471073),(185,1094495670428688586),(186,83572548182049),(187,37782510954694209209565213),(188,981890278393356352),(189,14020088512500852293692),(197,66499000725604620499034319),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194620672491619),(220,1324087979945549830),(221,1324114368224616454),(229,819750800968704134),(230,1035923583082487942),(231,55012618834602977764950150),(239,8412557569709665771688),(242,1013428676367556761),(245,842270998598467723),(251,2031736),(252,1342130966025822218),(254,66499000725604620498567263),(261,76472970648196653763477643),(266,212523165492200682788326650029407069528578917757329434),(277,1414199006430904349),(287,76473524235168649802277003),(290,133051108442145),(292,74962366942651357987012755),(300,927830042045308985),(302,2028404386284037923462673126735878),(305,136355885326525),(307,9335174022963675136160),(309,282280554095039643588122443794),(310,282270278373146871828672757766),(312,68917073721255861844885649),(313,69823878770938177635631308),(318,1094498968694874259),(320,837769598330101906),(321,1089973376620331187),(322,1089971177462849682),(323,68917073739274662092333259),(329,1013428126947156118),(334,15705358563),(342,8412728729038447386839),(346,11437499272096421175334),(361,133605763907758),(369,59485062437019639940397353019881619527),(372,174241189181094296528754438424840278114333),(373,869295894897696928),(374,614054529363309102598229131288),(375,2434136759790973803798492227059736),(393,9150449853405433594033),(394,1116998273120780440),(396,1116994424628682904),(397,8929291605748087439565),(427,123617277192009961460531234),(428,1558314196654506013),(451,623996742166607659126263726214),(454,869298094524858417),(459,8634067138824709480654),(460,1486237360156401674),(462,76171514204256367978053776),(463,14794739153262386675778),(466,1135044011537080521),(471,9187505493132019638479),(473,9150593984536695742522),(477,1040450275608510671),(479,1785951),(488,7416487435122425118868),(495,12765583798204147130397),(496,1049431081818857606),(500,1558304301049856011),(501,921139219441970303187357696050),(503,8929282601297611768013),(504,990912328303599755),(506,114856586921514248614969469),(509,73148720008353628869181578),(518,139102986346675),(519,1630361895557636173),(525,53199082463660704275710088),(531,8634067138824709480652),(534,2596448045819348736855267885908000),(538,599232500292500697545736077446),(540,616567590294190183953049755848),(548,123159329751184),(549,1657391190574424112),(553,76473745623141674552754376),(555,2028466291749516060052333485178886),(556,4722789854223926640666),(558,12470404365078758055954),(559,1026944424863801489),(560,12470512453668838203410),(563,70730536237648054674604166),(577,203417369329699),(579,626466576730762747728709083290),(581,1139547611231649980),(582,1013416031648391321),(590,8412557569709464420506),(592,76473708765685620539818156),(611,963853889651286044),(617,111829881547431942942285874),(618,73450729886136376067539078),(619,1878064824006098994),(620,13688002049638943612954),(621,1121521666105204940),(626,1121514518809747640),(627,1026940026482163865),(631,15089887047994768236578),(635,96718788480624495413166097),(640,8966104026902922125513),(648,995407130697097386),(649,316949223642192429954210660384),(651,1040455772024938535),(664,5131994362031248947700329339093024),(666,136904768684089),(669,9298212923639857995875),(680,138553499295962),(681,6936818045462168944774),(685,1135012665723953216),(686,38689205310393581574504470),(687,14020088512500852416604),(688,15436898511),(693,101711335661628),(697,12618090910408166268950),(709,16242262243),(710,1117027414004367540),(711,1090000867967975594),(712,1859759),(714,1693423836756484184),(718,1819518574713471015),(725,1892558),(741,136355080093896),(742,136355080093864),(743,128108541313192),(744,9187528014429429596364),(746,2312442299146564760276648040136722),(748,517286689427102108695301729244003095109658),(754,828762946549137542),(755,626471110608374129366375260334),(756,68915893003520062491336849),(765,133605830647955),(769,138554371817676),(770,130307833036972),(781,8929066404873044705419),(808,7121253957702868205601),(809,2434178864865468816027776591470626),(810,13724936101522781667380),(811,5111783787408283524468123253457064),(814,1121529912375124149),(820,9335169527061367193780),(821,623997043402050974995499638963),(822,9298276039463032791218),(823,1135043461982617780),(825,1753183),(835,1121502422369714342),(840,1031448022679232632),(844,626470808303217832652583919825),(857,65894058065295564100337686),(859,28992077918),(870,14351864145614343323654),(872,14647012050793696149510),(873,14315123789751604543522),(874,2312442300355490579888528234397714),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,3449143),(880,3514655),(881,3547451),(882,13825204278),(883,75264044999738604926918859),(885,851282596369686674),(886,3481873),(887,14499591230488700059682),(890,76171477315281164759916679),(892,130307833077937),(893,3514653),(895,3383583),(899,1121530462063755417),(900,576512431497625622),(902,14794739135668052885538),(903,1094477525197996179),(904,30225285546889652440727562),(905,2515266406971510306941989988876316),(909,14942313105852063088706),(913,11437526296992653131814),(914,113259898740769),(915,9298023807094487400602),(916,3383607),(919,3547447),(923,15975398314778928013338),(924,3416379),(927,1288079525166710806),(928,3350845),(934,10589007594799472443424),(935,3547457),(937,2028448957264014187361744988487686),(939,1089951383434608754),(940,98967590600732),(942,15052993570294320398402),(943,174245177351909002993616636807084042108960),(944,1288077325875019790),(945,309521584144417456451582492706),(947,3187027),(950,38689094508320406116761629),(951,2842967),(952,3449175),(953,3514711),(956,2842945),(957,9335169527061367455956),(959,3514715),(962,104575551798932480008347677),(966,1892446),(969,136355885244595),(970,1116992773347090489),(972,3383655),(973,106115489857593),(974,3449191),(975,62478746394127924395127306217507848288),(977,3416427),(979,3481963),(982,119861331779735),(984,123151745032217),(986,563008783602286640),(987,11806479223652350386217),(988,1099011914909311159),(989,2535588437305695620888026249879581),(991,3449203),(996,1139544861848600785),(998,1288077325875019802),(1001,1013427028308377744),(1006,3394610777814538125334),(1007,563003285842886688),(1010,576509136654090295),(1015,1292566082363998234),(1016,69521536631065378811396296),(1018,28186771550),(1019,28455207006),(1020,819708464737247286),(1024,122408203798455938494070850),(1032,9298167937122211668057),(1042,1245208),(1075,1058448728716075162),(1078,819735405792378934),(1082,864771402066083904),(1083,10551947485560401297437),(1085,113259496685702),(1088,981883686357368922),(1091,133605831188693),(1094,133605831123122),(1098,931042135182645055383241498685),(1100,37783396497499936804028481),(1105,94018647244934),(1122,117659959230487),(1191,98967791960232),(1192,1008905284121591904),(1218,1094495120471548102),(1219,114852675792881974466011165),(1221,196819561537571),(1222,125359158403281),(1223,106113609998385),(1224,1117019166458323040),(1226,1396163716999209010),(1227,7121285487298574753916),(1228,708176663915671775896394014742),(1229,783720353071489158),(1230,309521583849251543470790049826),(1231,3449209),(1232,36574286084320138514333728),(1233,15033565217),(1235,1008908577555570715),(1236,1666466560019808338),(1237,8966090515553747280019),(1238,4237315833064303522959802078134545244209348674),(1239,1693419988130259032),(1240,1035947773545725979),(1241,2892063),(1242,27717009502),(1243,4722911482202540408888),(1244,23690477662),(1245,4722803383716452892704),(1246,1035907085978312785),(1247,1139547611231617208),(1248,2028448957264014187371642338213922),(1249,3481959),(1250,38689869460746878073749542),(1253,544999333499224152),(1254,1058466873409683663),(1255,100617260548153),(1258,3547423),(1259,2515288693821595256373964144181282),(1260,103366643761179),(1261,28723642462),(1262,792347516322584215799657332768),(1263,101167352135703),(1265,8412683683694915035271),(1266,1288079525166710798),(1267,123158188392481),(1268,1020099165956288421698866642976),(1269,7637848342013284106256),(1270,1094477525801844870),(1271,15089733922307694616582),(1272,837771247731761298),(1274,118211527385238),(1276,95667175825457),(1277,139104596893867),(1278,2629947),(1279,8412728728488691105946),(1280,1121523864993988761),(1281,1139547611231568050),(1283,963850593868234838),(1284,3514721),(1285,3383643),(1286,2580767),(1287,1008926176184377434),(1288,4612208486017445404701),(1291,8412728729038447321295),(1292,9335079445721628926112),(1293,1139536065151606984),(1294,11806479223652350337056),(1295,1139531116141191322),(1296,139103590416570),(1297,1026944424327389391),(1299,14362984543),(1300,777500098112323837167787278395),(1301,102816485294234),(1302,16980418780),(1304,3209985700644520198170),(1305,1139516820342284448),(1306,1139536064883155144),(1307,9150593984536427307062),(1308,3416445),(1309,9150593972441799458873),(1312,4612109392529710120989),(1313,1026919683100868776),(1314,14315123807345938333762),(1315,1121520015226888345),(1316,16980418748),(1317,133606032556210),(1318,1139516821147631770),(1321,1139547611231699122),(1322,3416411),(1323,1139547611231748312),(1324,16644571265),(1325,16644833409),(1326,136354475802753),(1327,66801121396443998319747208),(1330,15369683039),(1331,990912328639307915),(1332,8929260079443331440723),(1333,138542827675707),(1334,4722789856972772868128),(1335,9003105606939157643476),(1336,1035930175722233917),(1337,819754099772031030),(1338,1612355193964904486),(1340,133605831155925),(1341,8634085096041432768608),(1342,123159932829723),(1343,16309330130),(1344,126456320278555),(1345,576512431497592846),(1347,16711983288),(1348,3481969),(1350,138553499271261),(1354,5111781311528204660937307819016248),(1355,8634062630277010899082),(1356,1400682712608161842),(1358,1135011022429954220),(1359,102816753819802),(1361,134706416558269),(1362,2028404384168011861222355525255174),(1364,3416435),(1366,9150639008432972570679),(1367,828762947891413043),(1368,13651153631026661179442),(1369,1116998270905163831),(1370,1414166021082071069),(1372,1835103),(1376,9335079442422691348680),(1377,986406529451647123),(1378,1117027414004408500),(1379,8966144560948835467414),(1381,1089990971155439762),(1382,133055739748507),(1383,1094478076094881962),(1384,11585073225236054728730),(1385,139104060145781),(1386,1103514963975757970),(1387,138544975421531),(1388,1013430876330533009),(1389,1135020363916157043),(1391,1139544860908855483),(1393,1026919682631098536),(1395,8486470663288824971398),(1396,1013428127551529110),(1397,1094495120404332698),(1398,1657393389530382384),(1399,869287647553724561),(1400,1058469622188753101),(1401,864759852227338299),(1402,118211594215559),(1403,8412710711340798935190),(1404,972895728220422279),(1405,990912328639324367),(1406,1026944424662982860),(1407,968389382498336903),(1408,564568668109027016408521334934),(1409,1121521666642092236),(1411,120410617782426),(1413,76171514204269013838266580),(1414,1026944424931451080),(1415,8634112159971199967296),(1416,564568668109040527207269261515),(1417,7084382990303103352984),(1418,9187577553475574890696),(1419,1121515066820534441),(1421,103366642786331),(1422,8302007728900404797600),(1423,106115020226720),(1426,9298280542513307254996),(1427,69955552220664109067963232467118645286),(1428,1094477526070509718),(1429,123709555318944),(1430,9150598488137598763160),(1431,626468390451556083745957675180),(1432,1094477526070542490),(1433,869297544030929050),(1434,106115221528736),(1435,123709823721632),(1436,139104060407869),(1437,9335169527061367455961),(1438,15975456864322930016288),(1439,1121530462131003561),(1440,1094495120471548054),(1441,856719797112517883528062132250),(1442,1094498968963555482),(1443,1139544861244612796),(1444,136905573990569),(1445,118211594494102),(1446,1139516820744831129),(1447,103915862581386),(1448,1288077324331466777),(1449,1094498968359362743),(1450,2842911),(1451,1013430876196315281),(1452,4612231017210527285304),(1453,4722803383716721393696),(1454,4722789871818260496410),(1455,8634067138824709456076),(1456,3209985700644520198158),(1457,4612109392530448449568),(1458,1139544861848600780),(1459,1630371791766306890),(1462,1026944424662892697),(1463,134702725243050),(1464,10551960980964577091606),(1465,10201727009),(1466,38689094508320405579890717),(1468,23287824478),(1469,27918336094),(1470,38690238350587407785787421),(1472,96718788228419618752167965),(1473,25569525854),(1474,4722929496601989464156),(1476,63145348290971402350547985950191345693),(1478,1013428677374058641),(1480,4722789854223926706202),(1481,4722789853673566847002),(1483,4722789852024635015190),(1484,119858244313234),(1485,118761685926023),(1486,436899747295928345),(1488,1094478076094660755),(1489,1657454969027035240),(1490,62870636635062723996123271),(1492,8486475169637500305608),(1494,1121523315305275561),(1495,75264635318071910108684488),(1496,1121520017039089872),(1498,3039579),(1499,15200693644017212915800),(1500,130307229155533),(1501,4722911475605470642232),(1502,1612355193965133894),(1503,824256049930616982),(1506,1121529913046130869),(1508,28723388481),(1509,1121530462131069129),(1510,1139547611231781084),(1511,1896081971361931352),(1512,601707171482019217629267410998),(1513,9335147004664445837516),(1514,1121529913046163637),(1517,1558296054712582203),(1518,9298276039463033012434),(1519,75264118786712700272099528),(1520,19948530483311984024567814),(1523,986403780672577675),(1524,103366643761299),(1525,53330676514872),(1526,1657393389329195085),(1528,106114683740217),(1530,1288079523354746894),(1531,9335079442422691332250),(1532,4464535439940503601184),(1533,76171514204269013838307544),(1534,101167352135815),(1535,623997044361362754163825082568),(1536,1121530462130938039),(1537,8043627195683594133650),(1539,1103514961828012178),(1540,65289927314005958895804552),(1542,69290938346567771454956415572857290778),(1543,1135012671898673324),(1544,1135012671898673329),(1545,6899906535768877908119),(1546,1139540462862344379),(1548,1121529913046376658),(1549,1067478468093370536),(1551,9187573047126564462797),(1553,1040449725516660871),(1555,1693419988130259000),(1557,101167351095319),(1558,13873608934620693921833),(1559,98416425255046),(1560,8929206035155875692742),(1561,8966135548799832473746),(1562,1094498968963571890),(1563,1094498968963571893),(1564,73450582456316567458594962),(1565,74960522101592658407694488),(1566,972895730301067417),(1568,4722789871266356789270),(1569,6789212565475876470904),(1570,916177787583101432530488442964),(1574,1139516821147566234),(1575,1135043461982617789),(1577,1089975025887764626),(1578,8929066404872709161106),(1579,972895730502123655),(1581,9335115471767922434203),(1582,1396214294534086678),(1583,15200693613226860347424),(1585,8929215044004330766538),(1586,1139544861915488429),(1588,1089990971021205705),(1589,8929264583050610270409),(1590,118761684885527),(1591,1666447868389384242),(1593,599233709255209296722970951818),(1594,599233709292125307270466224332),(1596,8523422700980582056135),(1597,262473513392650549699564290058),(1598,4722803383716721328160),(1599,75263786704774878870053000),(1604,120960977551443),(1605,1040450275608289415),(1606,1121521666105114777),(1607,1121502421899804825),(1608,9335151502766045298876),(1610,1121523865061171353),(1611,96718788498638895130804256),(1613,76473745605103084304244904),(1615,1139539913106481325),(1617,8929070911221921120426),(1619,4722888963654916227154),(1620,1135041812513849533),(1622,111829918476942290041921591),(1624,15369437304),(1625,8966176069101918019757),(1626,1094498968963309715),(1627,139104597278893),(1628,15369625702),(1629,29922832695026112912244742),(1630,10551960978765352484889),(1631,130306826453197),(1632,76473745663674071132086487),(1633,128107534688406),(1634,1094478076094898330),(1635,75264635255000071962632344),(1636,106114214731921),(1639,869297544769175725),(1641,9335174031210347692209),(1642,1139547610359202005),(1643,1139547611231699154),(1644,1657439570428264496),(1647,1089992620221554834),(1648,1139531665762648237),(1649,76473745596118427319787680),(1650,76171514204267911373545639),(1653,13651113095330943262770),(1654,9335174031210079281335),(1657,1540279456911474743),(1660,1925326),(1661,13825949723),(1662,871548477895258300936769241117),(1663,19949416044135956002979846),(1664,8929021365024385925136),(1665,1089970077414260850),(1666,8412584591307564245127),(1667,68915892971992665942253714),(1668,837768498281513018),(1669,990912328639283375),(1670,6936818041062713081990),(1671,1711436585058926652),(1672,824256600088977543),(1673,8080646800015084404883),(1674,102816753819818),(1675,76473487157030168680571050),(1676,995415378779332754),(1677,76473560948512811589664939),(1678,1139544861848338604),(1679,1139544861848338603),(1680,130307833036971),(1681,1089998668676251814),(1682,12215246902),(1683,833262149740863630),(1684,134156727500975),(1687,968389380350853254),(1688,73450730012249808406995078),(1689,55919534564749182701256838),(1690,968374537145409671),(1691,9187505475537685807239),(1692,73146948904731627220058258),(1693,138553095626845),(1694,1135040160829743221),(1695,8929278042715825545325),(1696,9298248963432396005392),(1697,9298172442927037055136),(1698,1139547611231781052),(1699,8486321992267675230262),(1700,869297544769216672),(1701,1139513522210095274),(1702,138553297944777),(1704,1121502421899878560),(1705,7969961829223346929810),(1706,6494042137350181625991),(1707,788223404620783751),(1708,1026944424327389329),(1710,1121530463070388391),(1711,1139516821147680944),(1713,111612913737874),(1714,1139547610761617589),(1715,9335174003719671251113),(1716,4908912642396202648349303235002568),(1718,9150548930945954291766),(1721,1121523865061171383),(1722,1835182),(1723,1117015867252736089),(1724,138553498501153),(1725,869295345141883040),(1726,117112015798416),(1727,1103483076057931942),(1729,8597218685024632193230),(1730,1139516820946280621),(1731,8929061902373466046630),(1735,1121520015226929305),(1736,9298276039463032750258),(1737,1135030265493799005),(1738,7121262966551994310710),(1739,8412728725739174199456),(1740,73146875099735434166681735),(1741,12483518599),(1742,120406858768467),(1743,13208386729564038815782),(1745,869298094457921712),(1749,69521204589668203077222534),(1750,101167351849095),(1752,9187577528183787217063),(1753,9187577528183787217046),(1754,1135043460975263849),(1755,1765440743427858438),(1756,1099011915244781735),(1759,1117021365884239977),(1760,103366643605651),(1762,1116991675178483832),(1767,119857170538634),(1769,7121285486747543805980),(1770,968375087236792473),(1772,13651113095330339184727),(1773,1139540463198101692),(1778,124806650757288),(1779,8412557571359201657000),(1780,1026919682631073959),(1781,8412526040113757872262),(1782,4624867291011779376985480034050182),(1783,869297544769167533),(1784,1135041812513841332),(1786,235),(1789,76472970675220451356410024),(1790,1121502422705234089),(1791,1139544858761224364),(1792,5111783788315420777692592915284168),(1793,13872528070710125191224),(1794,1099011914909573335),(1795,1094495120471548039),(1796,1053939631262097546),(1798,1058466323049701515),(1799,1094478076094898346),(1800,1094477526137757831),(1801,68915671629080378624761991),(1804,8154424767462272884882),(1805,626472622319213121990771024044),(1806,136903225057464),(1807,9187491977930661314694),(1808,842270998262898835),(1809,76473708765685620539818161),(1810,247604330274300416515931127814),(1811,120410617364555),(1813,7121285486749288890539),(1815,4612231017210527318076),(1816,4929066279031579845472555744329754),(1817,9298280542513306992820),(1818,511805451490984385436834557390216818393122),(1819,1013416030842986649),(1820,9187577554575019221164),(1821,11437499272096421175318),(1822,1121521114201645228),(1823,1139513522210095258),(1824,1094495120404078731),(1825,810742502202212376),(1826,1053941280395296874),(1827,846779546028318867),(1828,76473745663672971553325268),(1829,113261778665640),(1830,828762948898177171),(1831,14630215707),(1832,10552519446561636483086),(1833,3039519),(1834,1139547611231748280),(1835,1139516821147631786),(1836,1139544861982597307),(1837,123154966257689),(1838,4464548966684787605536),(1839,4464548966684519170080),(1840,102260688764955),(1843,1094502817254269129),(1844,1094495120404390089),(1845,28455182430),(1846,1396163716999208998),(1847,10551960980966120595481),(1848,1139544311555645621),(1851,968367938397724810),(1854,16711983320),(1855,869298093920878737),(1856,1099011913835569335),(1857,972895731106341011),(1858,124806113878154),(1859,869297544030847121),(1860,122408351372412926619615298),(1861,123315045737123898500644930),(1862,123617129618052973334986786),(1863,1558357077675171899),(1864,1914089222441812010),(1865,14351864159359312551942),(1866,1121530462734844057),(1868,563008783870836778),(1870,1013428677307007121),(1871,8966135553199758000274),(1872,1396207697397170198),(1874,792729753094307879),(1877,8412728726289198088337),(1878,14351864157160289263626),(1879,8412728726838752960665),(1881,9187505493131415617696),(1882,1753174),(1883,549957784193497929607120731413282958934050),(1884,950361788171845811),(1885,1121530462734917785),(1890,1139544311555612853),(1892,103916131229862),(1895,101167352037399),(1896,9335079445721964486801),(1897,1135040155125456924),(1898,1116992767508553756),(1900,113258086801469),(1901,960671696029278924051612762146),(1902,1121515067961442473),(1903,626472923997202643147464048809),(1904,113259362132049),(1905,9187568541327712297144),(1906,8412697181297912905883),(1907,38689205319406831834234905),(1908,9150404794861318774800),(1909,6604510890821396422682),(1910,119860592336923),(1911,981902378725490711),(1912,1932094270068727822),(1913,38689205319406831163146266),(1914,14631002247),(1916,986401580642427014),(1917,837769592356388891),(1918,1139547609419653304),(1919,38689869402176441069002778),(1920,1094478076094881946),(1921,128656685899885),(1922,1117005969499889721),(1925,9003105606937009922230),(1927,1026919682966642856),(1928,102261091418145),(1931,931005871429762087546587136056),(1932,1139535513248047272),(1934,1139544861848379573),(1935,74055672591451736891768982),(1938,105563317608481),(1940,10201341985),(1947,9298122867041077305433),(1948,138554170261613),(1950,8929075414271926919334),(1951,114857251076358492304146492),(1954,626472924476817994559859818664),(1956,8965959893569615552647),(1957,9298276039463033053394),(1958,1135026965348057115),(1960,1022435325195247754),(1962,1925214),(1964,8486466127797655748697),(1965,76473745663672971553079447),(1967,4722911475055714828344),(1968,119859250151451),(1970,10552519446561636483094),(1971,4722929496601922355292),(1973,114852565094406982996860957),(1975,79171347423260),(1984,138546786869273),(1985,10551929455767185498137),(1987,4908907692751813283123541860581536),(1989,8412728721890614706329),(1990,8412728727934975811729),(1992,1139534415481405600),(1993,842273747645841542),(1994,12483682362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f45b2849315f5 0x299403780591446 0x182401e8ab90096 0x308a01ec3bf007a) (w 0x2f415b887b019a 0x19f4321863b04b6 0x1ea43d2872f133e 0x20b416f84bd0d6a)) (q (w 0x2d9c3728ab909c6 0x146428a806907ca 0x21ea025c03d08da 0x381c0fe84b501d2) (w 0x2f742c3829d0096 0x24a44958b5f074e 0x146428a8069124a 0x15f2025c03d08da))) (q (q (w 0x29fc55c804b050e 0x12e01e846d0a2a 0x12c1cb82870315 0x2ae42368a7f0a2a) (w 0x229a025c673007a 0x2d3c61a80598b22 0x12c5af8cbf0d5e 0x11b428c851500d2)) (q (w 0x11b428a8b11007a 0x2ae4025803d145a 0x62c1cb404b8ce6 0x11b4037c4e11762) (w 0x12c01e86731572 0x2bc457e81408097 0x2ae42368a7f139a 0x289a01ec04b007a)))) (q (q (q (w 0xefc025803d0c12 0x17b40728922807b 0x1a3c22686430b8a 0x96449484e50d1a) (w 0xf42908ab90b0a 0x12e167892b124e 0x267c15c85170cf5 0x3343f687e70e5e)) (q (w 0x1ad41db84b90abe 0x2494372803d0a42 0x18a05ac92b0c8a 0x2ae42a2892b0a42) (w 0x2d44928923007a 0x2bf42a083ab0a8a 0x2ae401e85431242 0x99454c8e3a81d3))) (q (q (w 0x41c6638d3911ba 0x162407286430d1a 0x1134237850f019a 0x360c66185ed1246) (w 0x3a44948b0b0b8a 0x249c29080310b0a 0x12c2c5892b0dca 0x2bf42a083ab124a)) (q (w 0x2ae42a285431242 0x2bf2025ccf9007a 0x138c41282df119a 0x2342072c0311572) (w 0x235c46988cf00c6 0x3d40c0813f05b6 0x11bc286842f004e 0xeac1da8ae90962))))) (q (q (q (q (w 0x1614306860902ca 0x1514290803101ca 0x2ae401e85410a86 0xeaa072c6710096) (w 0x3a627084df12d6 0x23aa0a0c031113d 0x17b44bc885f0f76 0x32a419f88bb008a)) (q (w 0x50445c868d0c86 0x4fc1f189f90b72 0x5fc0c081051336 0x1844217802701ea) (w 0x1134237850d0a1e 0xed457486090962 0x14840188cb10756 0x3a42c2804b0a8a))) (q (q (w 0x2ae401e85430a82 0x39616780e5008b 0x1514290816515f9 0x2ae4270803d0a86) (w 0x3a6025860d0c12 0x23c20a0ce7d02c9 0x3b4c30f81231a7e 0x2a241a0867b029e)) (q (w 0x1d2c14286ff133e 0xe0c0d387450e92 0x27e433885b90b9a 0x266c09f804507c6) (w 0x5fc0c08107020a 0x10bc039802701ea 0x11bc286850f0c22 0xed457484b1019a)))) (q (q (q (w 0x183430481410756 0x151429080310d6a 0x56c07285410a86 0xf402580e90b0a) (w 0x41c6a940459572 0x30d45ee80b909ca 0x13457e8af70062 0x15042a183ab0a8a)) (q (w 0x2ae401e846d14fe 0xeaa018c04500b2 0x11b453f8afd0a02 0x15042a180450062) (w 0x4fa018cab9007a 0xb7c16d882514be 0xf6c2ba8579059e 0x2ae42a085430756))) (q (q (w 0x249c2c580b4808b 0x33e4492404b8c0e 0x12c4918063009b 0x14841d28929008a) (w 0x24ac37289270aea 0x15042a183ab0a8a 0xc44908ab9007a 0x182403d8e44808b)) (q (w 0x6a40d68e7d1972 0x15142908a17035e 0xf40228ab90aea 0x29fc1d540458062) (w 0xc4022846d1cd2 0x2ae401e85410a86 0x2c52018c3bf0ce6 0x26fc6a6403d9c02)))))) (q (q (q (q (q (w 0x11a45af4045820e 0x132c416404b874e 0x1ee1ae8d0e80c7 0x18e205acc791309) (w 0x3963468b491626 0x3a624884990c79 0x124424c83bb175d 0x12c2082c4e11cfa)) (q (w 0x10441fe4141879e 0xe4c18c8a9c829f 0xa8c0654165872a 0x22fa0c5c117023a) (w 0x104c1fc41fd9566 0x96668789468413 0xae01580270971 0xa1e0b581610ffd))) (q (q (w 0x1aec5c186bb07e9 0xc435942a38062 0xc40998506854f 0xbc639f8b550583) (w 0x20ca179cb790581 0x24720bac1751cb6 0x5bc47c4397813e 0xf8e4c78d0e877f)) (q (w 0x20aa1f6c16110a9 0x207a1fac84d02ba 0x1b1c5ad43f782ce 0xf8c57643f98062) (w 0x104e3bc838287c7 0x10860188eeb1c61 0x24fa212c03116c5 0xc43c643bf877e)))) (q (q (q (w 0x9ce53f8272887b 0x1082151c31d0545 0x1612210c3530256 0x11c414044ad888a) (w 0xc47aa82a2899f 0xb740da82b88547 0x145e044806c8a1b 0x2c522acc3011ba9)) (q (w 0xc44da455f9cfa 0x105c20f80488ac7 0x1a242d886368093 0x18e418284ce8aeb) (w 0x15e6600868d0c6e 0x15ee1858b171aa1 0x24aa2bac5750961 0x1b044c142a38546))) (q (q (w 0x17360188c7c8b17 0xa021fbc16107ed 0x93c6a842818046 0xbae18482ea8c1b) (w 0x2dec0668a551685 0xc7448d8eed054e 0xb9c3b642a78062 0x23d44948851105a)) (q (w 0x12b45b9463d8062 0x2e3231ec63d02b6 0x5ac4054647888a 0x191c153864d91ea) (w 0x288450d85210c7a 0x24a2153c2a3063a 0x278a31ec8f50d8a 0x296415346738772))))) (q (q (q (q (w 0x246c1ef8850854f 0xe5c17443df923a 0x242c43c88f510a2 0xc452e891d123e) (w 0x23ec0b0885685d3 0xba448d40818102 0x2e432042a7854e 0x2b2174c4b51866)) (q (w 0xb8436940ad8742 0x1ad60798c568d67 0x11431c82bf01c9 0xf64661829d04ce) (w 0x39f44df8a1b0b8a 0x682022c6590d12 0x322c30780490a2e 0x12620f81890622))) (q (q (w 0xbc45078e4f0ab9 0x42c083809d1dc2 0x294c2d884b9019a 0x27ec024830113e2) (w 0x107c15083710442 0x12442a78c91082e 0x2d242ba844d08e2 0x1a244df891d0412)) (q (w 0x11409e85210cb2 0x157c18e82a3054e 0xa9c02280ad0cb2 0xa9c02280810546) (w 0xa02024cdf50546 0x25ac360863908e2 0x286c0d7859b14fe 0x1b0449440e58062)))) (q (q (q (w 0x34a426786368313 0x6c104c60f053a 0xa060188f1d063a 0x8a153c2730539) (w 0xa8c14083118312 0xf7a140c0310092 0x2ea21b8c03116f2 0xdc2267c0310f1a)) (q (w 0x286c52d84cf089a 0xdc614085a10546 0xbca153c2a705d1 0x11340c4891b0062) (w 0xc441d0831d054e 0x197c024852106e2 0xa0601882a30502 0x153407285a10755))) (q (q (w 0x60c25640e58a96 0xc47aa8280854f 0x28cc66487588503 0x4cc19542e9969a) (w 0xeac24884b085e7 0xa7420e85c50b62 0x379478c8c651a8a 0x1a245a48579060a)) (q (w 0xa0432c89bf1cfa 0x126151831d0092 0x20b2140c4df1435 0x2472188c8f5173a) (w 0xa8c02489210502 0xc404f8b5a86e3 0x14841b884bd14b2 0x137c07243718092))))))) (q (q (q (q (q (q (w 0xdc4024831d123a 0x58c42840e58546 0xc42b28a5b16b6 0x39402484bd0a42) (w 0xdc6270891c81cb 0xc4363809f0add 0x18dc22683de895b 0x282c00d860f053a)) (q (w 0xdc425e84ad0f16 0x12407284e10cb2 0x12601885210546 0xbec14e8f5b1b65) (w 0x196478e82090c1e 0xdc62e38e388413 0x82400d43df853a 0x394151831d0092))) (q (q (w 0x95c6a840498062 0xc47aa804881cb 0x82630782d28093 0xfd2151cd4d0aa2) (w 0x49442843f587ee 0x12b676c892a87ef 0xb4a267c4910fe1 0x58448442d38c16)) (q (w 0xd6442844df90ca 0xc45bd8a5506b3 0x157635d858a8a2f 0x2f7422685171255) (w 0x1574151829d099e 0xa8e48d85511a9a 0xa8c2a88d4d05a5 0x133e5fa88508547)))) (q (q (q (w 0x145a2aec6bb0d39 0x2e1228bc92b0d76 0x25344a385ed0d76 0x2f7c321844d0a2e) (w 0x353429082090abe 0xc42a882a309c2 0x8266a6855105a6 0x290a151c0310035)) (q (w 0x354a169c27703f6 0xb4c19e45179d06 0x3cc59442d3867e 0x3c0c2ef41c98392) (w 0xb1a2a8c92b124a 0x70e13d8e3d0386 0x2ea22bcc2db164d 0x256a24ac491092a))) (q (q (w 0x23722c5c6c70d76 0xf9c3a945b18092 0x141c2828129024e 0x190c2428637089a) (w 0x16ec2bc867b036e 0x10f414e89231ebe 0x1fd45bd899f14aa 0x3c144618a1b078a)) (q (w 0x24a442889250c7a 0x21e4490891b11ea 0x824290891f1216 0xc45fc41278062) (w 0xf9e28b86408253 0x133452a80db0141 0x2dec3848ef3079a 0x4940188e5d16b6))))) (q (q (q (q (w 0x247c48d892910a2 0x2474461809f123a 0x18942908a5d093e 0x27e0188f55024e) (w 0x2562050c9b9028d 0xc4050412782de 0x80c77a81968143 0x11c431a8e57067a)) (q (w 0x4441c9414786ce 0x13f413f8d071abe 0x32440a38ba90c82 0x183c2c884951ce2) (w 0x27c1b38a491436 0x30ea088c2090b62 0x14161b38d1d01b2 0x44601881110035))) (q (q (w 0x3d431a8ef50679 0x16da2bcc3670a0a 0x72c06c83d90c66 0x19cc0f283930b0a) (w 0x12e423885790302 0xe8c1db860f04e6 0xd9c52483a115fa 0xd9c6018e568397)) (q (w 0x14140a383e684e7 0x28cc77282d2828f 0x184c0a3818103ca 0x2bf40e5829d1ce2) (w 0x292408883a1015a 0x82404f85b106ce 0x4460188b5c813f 0x27e0188f55013d)))) (q (q (q (w 0x2472022c4e10089 0x157c25e84e90622 0x2b432c85210c1e 0x6c104809f008a) (w 0x37947a2401b8062 0xc47aa801a808b 0x3bd407a8cc28037 0x12442ba41479436)) (q (w 0x51c0568c910abe 0xc3460d8c4d17d2 0x26fc3448b49060a 0x3964524841d09b6) (w 0x19642d8801b06ce 0x228a00dc209013e 0xa046628e0f0d6a 0x1ee42d082631436))) (q (q (w 0x82402c809f84fa 0x383a02cc5b10036 0x404033ccc500ce 0x184c3dc8d3504c6) (w 0x9ec24f85ab053a 0x2b9a056c01b0b62 0x39c13e84670b66 0x14004824908e2)) (q (w 0x33e400d8059015a 0x2b61b58cb280b3 0xc447786c10045 0x12600d80590092) (w 0xa742d98f511e3d 0x347c52d809f0502 0x19c13d8e570046 0x1241b38a490036)))))) (q (q (q (q (q (w 0x27e018820900b2 0x395c10286070bcd 0x164024809f04f6 0x3792024c01b0412) (w 0x19c1b4836b0386 0x11c467681c90336 0xb2202cc6591d02 0x2b471e89bf0f5a)) (q (w 0x9ec7408059053a 0x1242d8865919da 0x35a200dc2090036 0x12600d8ba9092a) (w 0x10b202ccd3d1251 0x3c40cb409f8062 0x54a056c2cd1a6a 0xc40ab40e78062))) (q (q (w 0x40601884a481e3 0x5520a3c0310add 0xc40a841538062 0x556018815882a3) (w 0x141a0abc0310a11 0xc42b841598062 0x726018856c8387 0x12aa0e5c0310951)) (q (w 0xc425342098062 0x9f6018850a8493 0x2a0a140c03113d1 0xc452043118062) (w 0xf9e0188b5a876f 0x2dc2216c03116b1 0xc45cb44678062 0x129e01889b6894b)))) (q (q (q (w 0x1ada254c0311131 0xc43fa44ab8062 0x14260188b7a8a0f 0x1fda285c03113b5) (w 0xc45c9456d8062 0x15c601887088adf 0x26ea2bac0311711 0xc43c245798062)) (q (w 0x16c601889c48b57 0x2dd22d9c031194d 0xc44e545e78062 0x18ce0188cbc8c0f) (w 0x394231ec0311709 0xc4717465f8062 0x1a760188b908ce7 0x397a35bc0311cdd))) (q (q (w 0xc472e46cf8062 0x1b960188e6a8dbf 0x1762379c0311d31 0xc43da45d98062) (w 0x1c260188a6c8dfb 0x5da385c0311819 0xc477941778062 0x116601884588e2b)) (q (w 0x3bfa38ec0311dcd 0xc43af47218062 0x1cc60188a948e57 0x3d9a399c0311ebd) (w 0xc47b247358062 0x1d1e0188cfc8e87 0x2df23a8c0311775 0xc401147558062))))) (q (q (q (q (w 0xd601880348047 0x3102289c0310a25 0xc4298475b8062 0x14c6778850a8063) (w 0x2d22024cb0d0091 0x2d84461475f8cb6 0xd4c474476d9232 0x11541ac477590ba)) (q (w 0x1dde48c892b1236 0x39823bccee30af9 0x12723c2c0e70e7e 0xc14651449d9dca) (w 0x77a3c4cd5f06ce 0x359c3c483051492 0x173a0efcd5f06ce 0x9c03f47898c1e))) (q (q (w 0x1e362a28c6880ff 0x288a3c8cd01116d 0x1a32082c43f020a 0x8da21fc2f51afe) (w 0x1e8610181371826 0x173a3d2c5211a1d 0x48c0a947a99986 0x11fc05587528f57)) (q (w 0x142c50481c88157 0x340a23fc6c3098a 0x21823d6c3090606 0x263404e47b382c6) (w 0x275425547b5822e 0x22da3ddc1550f73 0x1e423dec3930496 0xe543c8c86102be)))) (q (q (q (w 0x21823e0c37702b6 0x1eb412a881902be 0x1ed422f4255848a 0x894430815f1032) (w 0x43c08982550726 0x1ecc4ab815b12ce 0x1f4612287c10f5a 0x1d5c3bf8e8f00d9)) (q (w 0x30c285801f006e 0x12444a4813d022e 0x11146ac8b0d0936 0xa0c430815f1032) (w 0xd94112821d11da 0x1ef4290815b12ce 0x1b043e885810b0a 0xc3418187ad12fe))) (q (q (w 0x56c3e082f90612 0x7e12287b312ae 0x206404a80730f75 0x23b4430812302be) (w 0x9541c98365044a 0x1eb4085897f0d82 0x334122815b061a 0xddc3c8401f803e)) (q (w 0x7e0ad801f072a 0x218201bc4f3054d 0x7e00f890502c2 0x1b6a036ca390a11) (w 0x14442c740c38426 0x4f62b988f88217 0x31ca122c2791c41 0x2a5a12ac279066e)))))))) (q (q (q (q (q (q (q (w 0x1e9217cc1350176 0x9e40ca449b8686 0x65616582c9038a 0x73a288c6451211) (w 0x163e6078c11034a 0x1d5e7ad8cc1137d 0x3ea3c8c4550221 0x49442640fb8ee6)) (q (w 0x1eb622a827c8f4b 0x32b23d9c7710491 0x16244bd44d989b2 0x1f0630882a28f7b) (w 0xc1e187830715c5 0xcfa187cd151945 0x1e540fe47d186d6 0x1e562a28c7483fb))) (q (q (w 0x23d22d7c5af0539 0x1362364c7c10d92 0x32c08b47d58256 0x1f5e6c18688822f) (w 0x56223acd6908e9 0x96c090862f176a 0x1f6e2b18c5e8fb3 0x1ab23f1c45502b1)) (q (w 0x1e1447047e7946a 0x1efc28347438e86 0x3c1447a47e98c5a 0x132c06b82488fe3) (w 0x108629684208fe7 0x1c2a3fac6bb1255 0x59c5a8470b8a5a 0x1fee3b982088fef)))) (q (q (q (w 0x3382036c06d0d3d 0x58442847fd86d6 0x1422401c34306fe 0x203622a84d789ae) (w 0x1d12409cb3d0955 0x4842b848198ac6 0xe8c1eb81169047 0xf5e3d3856c822f)) (q (w 0x1b23afca790ebd 0x3472036c5ed0d76 0xa12415c3430c86 0x10ec0e1482f8182) (w 0x13ce2798646907b 0x3a1a323c45f1436 0x1b52422c99702fa 0x198c51146d5851a))) (q (q (w 0xeaa429c57d0d5a 0x60c5ab804b166e 0x199468e404b95b2 0x17ac44a48698356) (w 0x2dbc35548718c86 0x17ec70c487d86d2 0x11da442c33d0c82 0x11de248850f017e)) (q (w 0x32b2444c5270b99 0x38c6798e3b0cea 0x1efc3b887810e5e 0x160233ac4550efa) (w 0x277447c477d961a 0x14c3a947818d92 0x16ac5ed80a708fa 0x54c00a877f0e2a))))) (q (q (q (q (w 0x48c2b8850b0dc2 0x1c562e683e7079a 0x2a923a9c4030731 0xcb4028801503e6) (w 0x142c370857102a6 0x3c3a448c5090e72 0x78e1c9839103c6 0x224e35e85370b99)) (q (w 0x1aca44cc6450c79 0xe041bf823b0482 0x14546b185188477 0x2ec427080488a2b) (w 0x22760b08b808d67 0xb0c6178061046d 0x1b2428448a181d6 0x229e03983109147))) (q (q (w 0x178a1f6c3ed11f1 0x58448143d787ae 0xb6c46c48af90be 0x2f6c42548b191de) (w 0xfb43c048b390aa 0x4940ab478191c2 0x1d3c52a87811166 0x218a3c0c4ab0a12)) (q (w 0x23ea459c90702c2 0x9942b748b59e4a 0x48c50681549173 0x11f4230422b8456) (w 0x672104c1cb0412 0xd143694461868a 0x11f60a68ead0656 0x15c42528e931db5)))) (q (q (q (w 0x12ac371825d08fa 0x1c212ec3770d92 0x11f604d809d00b6 0x46a0fcc71f03f1) (w 0x91c66c403f807e 0xe4414c81e28e3f 0x22ee4d980e68533 0x234e2708e9501ed)) (q (w 0x236e35d89e70621 0x236c46fc07910f5 0x9c03980cd11a6 0x234c46f818691b7) (w 0x52c46d8d7b0212 0x38cc0f082cb004e 0x29f477081c2830f 0x1fac4ea8a0902a2))) (q (q (w 0x15f46c986a10fda 0x1e430886bb1afa 0x19428e834300e6 0x2242158bb082a3) (w 0x9c0c0818301ee 0x54404641c39aea 0x37c41998c2f0386 0x357c1c7803d17fe)) (q (w 0x15ec0f385c902b6 0x9bc13c827b175a 0xafc5438027019a 0xf660086431ae6) (w 0xeec07b8d8f1ae9 0x1846268df10cae 0x86c2f480850112 0x290c6678def06ca)))))) (q (q (q (q (q (w 0x9e413d8c01007a 0xafc543802704de 0x2140308b32807b 0x333c6f7821b0bd2) (w 0x2a1c013826f1486 0x1846264089857e 0x359c2f4899b010a 0x52c4698d74810b)) (q (w 0xafc543826f010a 0x9e4013803d0112 0x18440c3408584f6 0x2141278d5f011a) (w 0x9e413d803d0112 0x154a01ec2bf04de 0xf40308027181e 0xf743354027834a))) (q (q (w 0x9ec71985cf0746 0x183c15f806184de 0x16243f44027804e 0x248c2698918810b) (w 0x22648d8927124a 0x22d20a5c5e90729 0x52c792883302ce 0x254a0a5c15b02ea)) (q (w 0x123c346415194f6 0x9220bacdf108f2 0x141c3b883e71b3a 0x184412a8236830f) (w 0x9e413d860b1a0e 0xb0c5438d7504de 0x3e4c07982bf1b5a 0x18444118c728387)))) (q (q (q (w 0x9e413d8a870296 0x1b2407980eb019a 0x3e4c0e182a30c16 0x1efc04441c3857e) (w 0x182c308860f0a0e 0x3cc12d86c90546 0x70e13d81c31f26 0x7866838e2b046d)) (q (w 0x70c12aca870546 0xafc1618f931b5a 0x9520e1c27904de 0x9e413782bf1b5a) (w 0x22212ac2c31f26 0xa8c308860f152e 0x228c55485710242 0x33412d83f50d92))) (q (q (w 0x3cc0ba825501d6 0xafc13d82791f26 0x338c50c417584de 0x288c1d78cd48777) (w 0x15142a683fe875f 0x241409e88f687cf 0x290c0f782390e12 0x1dc41a1836b0d02)) (q (w 0x105428386af0d52 0x15f425e8b030dce 0x56c1d7842f07ce 0x1b2454386130776) (w 0x286c3fe8452827b 0x348c2e385c5000e 0xeee2a687fc875f 0x7bc2b8822d13b1))))) (q (q (q (q (w 0x2ee4133868102b6 0x153468e86af0832 0x1e9447c43e78776 0x8e42b8870907ff) (w 0xccc11b8a9707ea 0x290c1f383430662 0x1b241d384790776 0x7ec09d833e87cf)) (q (w 0x38742e48779000e 0x1a3c66a83ab0f2a 0x4f430883e71606 0x9e413d8175075e) (w 0x36b416180cd04de 0xbc01080f301d6 0x95415f81c3150e 0x3da010cdf51f26))) (q (q (w 0x251a09ec4db191a 0x217a0bac94919d6 0x5d4092886119d6 0x217409289448387) (w 0x228c2b88aa90386 0x11540ba41c38d92 0x12bc59f41758c5e 0x2f9c1058a350d4e)) (q (w 0x154c03280270a36 0x95601081370006 0x1a2c09e8aa307e1 0x88452181e70d1e) (w 0x4dc2a982550f42 0xc137827904f6 0x95615f8a870042 0x1b241a1870911e9)))) (q (q (q (w 0x9bc15f8a8703c2 0x80c11b823904f2 0x70a1d7c2c30042 0x79c34583e78c86) (w 0xf9e1f380d88857 0x8dc1d7842b00c2 0x9e412d81e10c1e 0x2a1c16180cd04de)) (q (w 0x9540108203057e 0x1b24188442b84f6 0x3342158073007a 0x182c15f8a870296) (w 0x9e4010800301ee 0x10ae249847a8297 0x1a3c215860f1b05 0x9540a584e10d1a))) (q (q (w 0xc07b82bf04f6 0x3de15182790042 0xf452381e11ae9 0x2a1c161826f04f2) (w 0xf9a01ec0f7057e 0x154c09b88a10c1e 0xc066827b04b6 0x84305820301ee)) (q (w 0x1820a5c03d0546 0x9c307823703ce 0xafc137827b1c66 0x9e01082030586) (w 0xa8c01380810295 0x16c2114061807a 0x2a8c35283af00ca 0x1a3c3458449027a))))))) (q (q (q (q (q (q (w 0x9e413d81e704a2 0x2a1c199820b0006 0x1840408021057e 0x16e01e82a3004e) (w 0x20402d88a7046d 0x80c36482c3019a 0x16e01e82a30042 0x182c5fb815b0385)) (q (w 0x82c2c0860f0b92 0x33412d83331546 0xa8c0138a870042 0x3a5456a8643007a) (w 0x1a3c13d827901de 0xafc07b805b09ea 0x79c0ad811e807b 0x191c45080910296))) (q (q (w 0x13d4347803d0aa6 0x80c013805b1d2a 0x8400180f70546 0x42a010c2bf150e) (w 0x7fc1144027840e 0x16e2758efc807b 0x82030cee11239 0x1b0c04f40218f82)) (q (w 0x3de3dc89e4813f 0x2b8a085ce7d1d55 0x1a3a08fc1dd153e 0xe5209ec30109ea) (w 0x18720a5c18304a6 0x227a0e1c3c70796 0x6f46f341e19a4a 0x7fe16582c91bde)))) (q (q (q (w 0x81e495806d1249 0xe3c1a1860b0c22 0xa7c621824b1b0a 0xb246d981bd0c86) (w 0x8c17d86710596 0x8dc039822a8417 0x8a6066825b0586 0x1a1c6d8864300d9)) (q (w 0x87430589250452 0xe3c49588510686 0x8c17d824b1b0a 0x368a114c8dd0416) (w 0x36c472582a9045e 0x8a401182fb037a 0x1a2c1ee87888457 0x93c683843f053e))) (q (q (w 0x1a1c05c82fb150e 0x1ecc283422f8046 0x246425e8637089a 0xdcc3ab89bf0cb2) (w 0x3b2479e860b053a 0x8ac117860f071e 0x8c17d8a870452 0x82e308820b019a)) (q (w 0xa8a114c65901b1 0x6f4151420b8416 0x8be3608dc48457 0xb2a128c2530545) (w 0x287a12ac2f70456 0x13e41d58e1f1b36 0xa747ad87570ebe 0xf742e381a90c12))))) (q (q (q (q (w 0x79c4df83950212 0x1fbc23341099caa 0x42446e885119f6 0xe541c7815b0686) (w 0x96c05c8e5503ce 0x33411586871b0e 0x42617b81a704aa 0xdcc0f3cdfd0545)) (q (w 0x42608481a7034a 0x42412ac7c10311 0xd3417941098416 0xa7e554873907d6) (w 0x3c7215fc2550415 0x361472582c38cca 0xa8c305861105f6 0x1fd2084c2bf0212))) (q (q (w 0x82c08482bf8f82 0x15c4615869c8213 0x6f40e28dec8417 0x37bc0ff8021058e) (w 0x6220dec2fb150e 0x6f401181898c22 0x8416540238212 0x8e01182a28213)) (q (w 0x3702014c0291e91 0x26820dec245043a 0x379452541ff8996 0x9ec598821d023e) (w 0x65a08fc2a103ba 0x2d4a179ce0f1b82 0x91405d81bd1d0a 0x47c66241bd8012)))) (q (q (q (w 0x47e13d82c9059a 0x17ec2c885b509a9 0x140de82cd023e 0x164415141bd84f6) (w 0x246c508892a848b 0x37ac77c885106d6 0x714308813f1c1e 0x168415282a30466)) (q (w 0x2d4c31c844d0c86 0xb2408f81dd048a 0xb2613d8023059a 0x200c77c82cf1c21) (w 0x1bfc38587451236 0x24ac0b080e70e02 0xd0c36488f510a2 0xdac13d87270242))) (q (q (w 0x3343e080230356 0x34a46dc81cc859b 0x7360d382a91d92 0x65c17bc2030545) (w 0xdce3e0887a85f7 0x18e42d0823f0545 0xb340118375048a 0xdcc164827b039a)) (q (w 0x7fc49441cd837a 0x246432182ff02ce 0x34a409f8e4b105a 0xb3c15082a30c22) (w 0x73470880eb01e6 0x9ec0118343059a 0x59c2b841cd8592 0x1b24308813f105a)))))) (q (q (q (q (q (w 0x331409080cd0046 0x73403382f301d6 0x1d343fb41cd8592 0x7360e682a283ff) (w 0x23dc48284d311f1 0x241211fc9031202 0x1b244818901010a 0x2c0c4298794810b)) (q (w 0x6ac68b42c98a8a 0xbce6908605059b 0xdce1d186630fcd 0xb1a1d7c4c5028d) (w 0x118c5fb41098212 0xbf416243cb8746 0x42217ec0eb0382 0x3e1a0e0c1c105fe))) (q (q (w 0x16047c884970d32 0xf9e2cf8c1a87bb 0xa1c426815f1011 0x10be1d38bd28847) (w 0x1d1a21fc15d1f05 0x1afc64b44498d7a 0x125e363883c88f3 0xd21b9c3a906e5)) (q (w 0x107418d44af8d86 0x20e53380828637 0xbe226ac65107e9 0x1b1427b40098012) (w 0xf2e1d483ca85f3 0x10e227bce7d17f5 0xe8c24a44398746 0x13e60c78c7a892b)))) (q (q (q (w 0x180a08bc3db022d 0x5a438e42f385e6 0x15ee3fa8f3e8a3b 0x1d522cfc6bb0e69) (w 0xe6c05545b58d7a 0x3a607488848157 0x144a1cdce7d17fd 0x1b0439845138d96)) (q (w 0x173e36487808b93 0xe02018c6c50061 0x12ba1c0c3770d92 0x1b0439944af8ce2) (w 0xea61d484388bd3 0x326a21cc6b91131 0x19c42e4460385ea 0xc2418180068b93))) (q (q (w 0x171e2e3829c8ca3 0xa8a32bc2eb0545 0x4dc0f54665849e 0x13c00b826c83d7) (w 0x1f34736899506aa 0x2754397837f0ec2 0x29246fd43558e9e 0x92c151466b86ce)) (q (w 0x3cdc44984c68d03 0x5d453444c78af2 0x20ca0bac4d71552 0x231a343cf290f62) (w 0x23ba345c83101aa 0x129a34cc82905ce 0x4cc46e46a185be 0x3d840a946a59236))))) (q (q (q (q (w 0x9fc320465f8cbe 0x76c5df447188e2 0x1ae6092884883b7 0x1e7a136c28b04d9) (w 0x1aee52d89591322 0x22f2093c127120d 0x14a438a46c39162 0x122c1138bcc8d8b)) (q (w 0x1b2e16d8478844f 0x91c38446e79296 0x1c56293892a8e17 0x29ac425835d11e1) (w 0x1c5638a891a86bb 0x147a38ecf390c3d 0x233a398c51b19be 0x1ad40d0473381c6))) (q (q (w 0x10e02180b08d6b 0x230a058cc8d1929 0x83427c473599e6 0xca6195832900aa) (w 0xfd210ac3cd0429 0x2c342c144f986ce 0xc0474a474789e6 0x96c31f89668e9b)) (q (w 0x44434e8721089a 0x29cc360834311ce 0x8c3488e7f0cd6 0x4940b0883711fe) (w 0x6b442d894302ba 0x6bc2cd81a90b42 0x1c22cdc5450a42 0x7a404d809d00f2)))) (q (q (q (w 0xdb43238e431ab2 0x39fc129814b1466 0xfd204dc54d0a96 0x166c0ae809b0c8e) (w 0x123204dc61110a2 0x57c3ac409d86da 0xbac04e800f0b37 0x26c5b984231466)) (q (w 0x2db40218a1a8137 0x152c0d381a90612 0x26c15140438a9a 0x88411186ae8137) (w 0x152c0d685d08b43 0x16ca2e8c5a10a9a 0x1b2231fc45515a6 0x88c31f86918d02))) (q (q (w 0x1f04491463f8442 0x18fe2e8863f0b12 0x484095833f11d5 0x1d5434887908eab) (w 0x88410d863f10be 0x179a31fc5a10a42 0x20c46c788f907da 0x42221fc855087e)) (q (w 0x23843558ca30d06 0x270c2d481b3087e 0x1a44255856d13aa 0x16e410d81ab0472) (w 0x162411082231a8a 0x18fc4a385d1128a 0x249a21fc5a10a8a 0x88c6a285b98f82))))))))) (q (q (q (q (q (q (q (q (w 0x3ad221fc43f0442 0x286c1e9843f1862 0x88c6a2854b035a 0x37d42d085450442) (w 0x1b242f38904887f 0x7c45b82390496 0x8841118d4510c2 0x179e0b887da8ba3)) (q (w 0x2414364801f0fb5 0xb3200fc68f059e 0x1744476801f0046 0x88c6a2821b0472) (w 0xdf200fc43f0442 0x8e434782cf1032 0x1b2409f8349087e 0x115413284d686fb))) (q (q (w 0x15141be88551092 0x88c35586430b42 0xbc21bec6c90442 0x115440f84d501ae) (w 0x14840d281ab10aa 0xdf409e85a10a8a 0x4ac3c840d7887e 0x179c47c44d58a42)) (q (w 0xb3c06b84d51062 0x1b241be813d0d1e 0x7c21f82390d02 0x7fa06bc5a10a8a) (w 0x5c409088f90d92 0x238441888f9067e 0x16842a2821b0472 0xb3c011813d0442)))) (q (q (q (w 0x237209ec43f0d1e 0x48419f81718f82 0x115401186c90222 0x1684290821b027a) (w 0x11543ec413d8442 0x212c42a833f0676 0x1514290821b027a 0x88c2d086ab0c86)) (q (w 0xb34425413d8442 0x584209815883ff 0x86c1664159824a 0xdf611082231a8a) (w 0x23620acc52102b1 0xdf411c81590d02 0x88c6a281ff08aa 0x4f4110821b0b42))) (q (q (w 0x56621f85350d22 0x4f40ac82cd11c1 0x351410d801f01ae 0x16842a282210446) (w 0x1f6c47a401f9d6a 0x16140ad838b0d92 0x286c1e782cf076a 0x10fc00f8c310d1e)) (q (w 0x88c0d682391a8a 0x16842a2854b0442 0x494099884a803f 0x4f647f8a1a81af) (w 0x3d820acc85b1435 0x57c42f41ff9c9e 0x10423e421b902e 0x171450d404184ae))))) (q (q (q (q (w 0xdf632c8b4884af 0xe2e428834911e9 0x15c41dac0e31185 0x38ec5f88ad08827) (w 0x1c0c36e87010e72 0x11f677d88c6887f 0x2d9226ac37d0089 0x14d61d083a30b1a)) (q (w 0x246448d880d124d 0x96c36487c10b43 0x190c21581030046 0xcec0108be9196e) (w 0x17161b586af043e 0xb242298b030d69 0x6b433185c5026e 0x2fa464f8cb70776))) (q (q (w 0xdac357821f067e 0x327c1dd84268593 0x1abc10f833b0f26 0xb24562857d06d6) (w 0x24a213c1ab196e 0x18442d045c58d92 0xeec01186c90b8a 0x87c19d825b0c86)) (q (w 0xdac3578c9f0a6a 0x109c0d58cb70592 0xf0c3078092884f 0x109c5cd84b10852) (w 0x1e4c56285350afa 0x8c36481ab0592 0xcec64f8cb70776 0x24e1b586af043e)))) (q (q (q (w 0x17fc100802707f5 0x24c2a2836b0776 0x2c0c00f803c804f 0xdac1dd81ad00ba) (w 0x391c0fd833f0276 0xdac0d586690c26 0x1f0401380930a8a 0x24640668af6803f)) (q (w 0x23d40b087910ae2 0x484428891b124e 0x87c5f4833f08f6 0x8c36481ad003e) (w 0x152c290836b0776 0x7e3e080930a8a 0x135a013cafd18d5 0xdac22a87911636))) (q (q (w 0x190c01186c90a42 0x7c30788a90126 0x4843c888a8807b 0xdac01e89fb067e) (w 0x1b2400f860f0a42 0x183c45b80930046 0x183c2a288ab003e 0x286a01ec093003e)) (q (w 0x6b400f803d004e 0x7e04985450776 0x87c35785450275 0x383c0338cc5037a) (w 0x169a00fc36b003e 0x8c426402785c6 0xf616f82e71092 0x16aa02ec72511e9)))))) (q (q (q (q (q (w 0x19e22a85730ede 0x207a049c0051a61 0x9dc0f1403d807a 0x3522100c33d067e) (w 0x102c2ee42c9860a 0x7542d442e38806 0xa8402243bb83b2 0x122c4df837d1cfa)) (q (w 0x119426e84b487f7 0x109e785868c8807 0x10a6475858911d1 0x153a26ecd4711a1) (w 0x1ab431b84910a1e 0x153e26285788a6b 0x3ad45188a370af1 0x235451b86068b43))) (q (q (w 0x3ad42d089bd1462 0x28c446445a194b6 0x27c419f81210b42 0x168675a82cf04b6) (w 0x2c322d4c9ed10cd 0x89c1fd45ab89e6 0xfee1b18f00844f 0xf822e2c363159d)) (q (w 0x19d416041ed83da 0x14dc03d42c188aa 0x25946ec893087c3 0x14de2cc85931282) (w 0x36620bac1750a11 0x2ec08f45d1800a 0x9ec5a98e9f017e 0x23fc0b0885a8177)))) (q (q (q (w 0x56c2c28271023f 0x2041fa84e30846 0x9c601183f501de 0x217a2f3c4f30ef9) (w 0x3a7442845ff9bea 0xddc040828702b6 0x19a63e088508c7f 0x31233acf4b1735)) (q (w 0x31617082e50cee 0x1e2c0e486150871 0xd4442541c98ac6 0xa4442686db1ba6) (w 0x3dbc30a869f06ae 0x764167884310b2 0x188414880c28cef 0xa2c75b40c38d3e))) (q (q (w 0x30c2f685f7133a 0x17047458e890cee 0x2164303867903b2 0x14bc322884f1086) (w 0x1f843e787af007a 0x1b0428387bf0ac6 0x8c746884883b3 0x30c42685f70b83)) (q (w 0x159c74580c5185a 0x1f3c3f081d909a2 0x210c42c85630f5e 0x14bc32286c1109e) (w 0xd442e0884c8187 0x210c42c884b06ba 0x10b443141d98d26 0xadc053845c86a3))))) (q (q (q (q (w 0x8c14688491562 0xd5c109884d0db6 0x31140d8806d0dfa 0x12ac283872f0f7e) (w 0x1f3c33d8e030b86 0x29143cb87670ac6 0x13442b38e8b1d12 0x14cc0618351098a)) (q (w 0x210c42c8ad70a5e 0x191434986c1109e 0x3ada061c85710c6 0x380c2e1899d051a) (w 0x17dc32286c10cf6 0x76418e83608363 0x1d040d880c50522 0x17dc2fa875d0e36))) (q (q (w 0x10e43d787e10f7e 0x21642b185070ce6 0x167c360884f1086 0x13442b187cf0c8a) (w 0x215c43186c1099a 0x7245db40c58186 0x215c06180c50ac6 0x30e43186450d82)) (q (w 0x218c322859f0bfd 0x2254307885c818b 0x91c42387090d36 0x5fc0c087ff109a) (w 0x158c3e787af02b6 0x1c7c3ff417f8d82 0x1a6c42d845f0b06 0x1b042b187af0a42)))) (q (q (q (w 0x14ac4ce41b182fe 0x19e41f782e110aa 0x12f45b684e3085a 0x1b434f885f0b02) (w 0x213c421885b0362 0x1f843e785210c4a 0x3140bf86c10ac6 0x6c643186450186)) (q (w 0x217c29583ef10a9 0x213c42185ed133a 0x18841a1838c8393 0xb3c16a81c90d3e) (w 0x138c218842d0cf2 0x16042c184bd16da 0x1ebc290862510b6 0x1b042b187e10f9e))) (q (q (w 0x8c424864502fe 0x31406181b1109a 0x183c42340c390c6 0x30c01e8e0310ba) (w 0x191436085630f9e 0x128c53a403d90c6 0xb7428681b50ea2 0x1b04255872f0b76)) (q (w 0x160c75785808187 0x232c4608890818b 0xa2c0c780a50562 0x116434e85710482) (w 0x1afc1a584251026 0x3814131833e82ff 0x6c623685191866 0x6d640b82471205))))))) (q (q (q (q (q (q (w 0x2ea20e4c4e10b09 0x35439f41418282 0x90635e888883b3 0x177a145c12310c5) (w 0x2c0a146c18f0326 0x792148c58116ae 0xd0c3cd435189ea 0xe3620589d686c3)) (q (w 0x3542b88321056d 0x312216c4ab0e5e 0x7c16640c58302 0x7c411b443983f6) (w 0x1b414a88128947 0x12ba1abc4ef06ae 0x14be30782cb038a 0xf3426682971381))) (q (q (w 0xdfc3a8867b0426 0x158c3a28507133e 0x7140e384ae879b 0x204c19084a4838f) (w 0x14ce1bb86c90ae2 0xcfa2b3c1811f15 0xf940f8851b0936 0x126e2f68b670bbe)) (q (w 0x28a2282c0230a09 0x17fe32185c188da 0x16e22e0c5c10b71 0xd4c33945ff8bfe) (w 0x19de322806c8c43 0x95e113825714ad 0xcfa341ce691619 0x3d477a865d07ce)))) (q (q (q (w 0x35141be89ab15d2 0x15141b380230036 0x1a0e341801a86fb 0x105c1ce878d088d) (w 0x109c632829c873b 0x8c12b865909aa 0x149452242578cba 0x30d42dc44178a46)) (q (w 0x148e70d8d1c884f 0x8d419d825b0ed9 0x1496308815b00e6 0xcc30283a10781) (w 0x17ec074819f182a 0x39c43358367066e 0x1b047018f5881d3 0x1dcc3e781cb1252))) (q (q (w 0x230c4ca872d0e52 0xeb401188c51d6a 0x293412d89ed0066 0x8c167808b01d2) (w 0x19643218693132e 0x19ac0f481dd1a3a 0x80c1b3838f1ce2 0x19ac0ee8525046e)) (q (w 0x182c1c9838f059e 0x1644738861106ce 0x335a074c0230c1e 0x2b7a0cfc48b08ee) (w 0x16820eec4770c6a 0x21140ee86370c86 0xcec0cf83190302 0x3a40fd8e471666))))) (q (q (q (q (w 0x1a4c011860f0b22 0xd9c1c9815b071e 0x17143308d1a81d3 0x3a4127824b0cd6) (w 0xd9c6ff40e986ce 0x67c1168b6e833f 0x148a0cfc24f0cd6 0xe3c0ef830f040a)) (q (w 0x3a41b38023033e 0x67c0fd82cc833f 0x3a6151802301d2 0x20ca0cfc6c71191) (w 0xdf450d41dd8d8e 0x21a42708ca3044e 0x8c1b380e91b1e 0x14d42d78a568407))) (q (q (w 0x3514245841d09b6 0x21a45248ca30cb2 0x296c1b380e9189a 0xc3e36480230b16) (w 0x46c1e88025008d 0x1b1c4aa40478966 0xdf606a88248237 0x15dc1f3820304ad)) (q (w 0x80e185848b1a8a 0x95e72a85c719ad 0x37921e0c5450a31 0x196466b829d06e2) (w 0xdbc37582830182 0x8c52d858b06ce 0x16e2141c29b0d92 0x10fc07343718c82)))) (q (q (q (w 0x107636388e287cf 0xdc2259c6c710ad 0x149622685870c52 0xdbc29ac6c712a1) (w 0x162c3648d510726 0x168636389528b17 0x354099843f03b1 0x3b4414845af8d92)) (q (w 0x1122e3c18304ce 0xf7e529865907be 0x8ba314c6611e39 0x8be364836f06da) (w 0x164c3168e530d6d 0x331a320c2650b32 0x1b2401185770d4e 0x31c22d80ae8aef))) (q (q (w 0x2be09180cf04d2 0x31e1a682610655 0x1b2418583050a69 0x2a1c26d8ede8657) (w 0x12c44f5880a869b 0x3ad4226808f09c2 0x9f400b80130286 0x176c65d87dd0f5a)) (q (w 0x1b6c3e5829f0b12 0x29543388641015e 0xd3c06387050dda 0xcbc0fa818f15a2) (w 0x75409287010e72 0x1c0c36e82bb1c76 0x99427f831d0e86 0x4c41a82ee8027)))))) (q (q (q (q (q (w 0xaec1a7818f03aa 0x2b4419780c71c76 0x1c0438187390dba 0x19c436483770e86) (w 0xc745b9812509fe 0x19ac684401384ca 0x37f4349801310d2 0x16e4129824b0472)) (q (w 0x9546c7837d0452 0x1d62009c6c90546 0xa8c12a8dfd10d2 0xa8c12580130d92) (w 0x21a453940138d92 0x9541258dfd0046 0x3912047c6c90546 0x37f4047801310d2))) (q (q (w 0x95436482a30496 0x37f443485348027 0x95400982a30496 0x77c20e40138d92) (w 0x67c15186250b5e 0x280a047c6c90046 0x1c0c22686dd18ba 0xc3c20e81d905e2)) (q (w 0x196424589fb0a42 0x77406a808f0b72 0x37f40118535033e 0xe3c1868305059e) (w 0x4c1c9815b04aa 0x80a047c6c90546 0x1b2412a83051492 0x1e1421f8f94815f)))) (q (q (q (w 0x16e40ad830d06fa 0xe3c05781df01ae 0xe4c04782550046 0x349436482a30026) (w 0x4e36482a30046 0x20c40ff843f0d6d 0x231c42a868b11c2 0x8da047c6c90046)) (q (w 0x11bc07a802b005a 0xeac63a8d0b13ea 0x1a14300821f0afa 0x15145a383730d5e) (w 0x2bc0ef85b9011e 0x4c0118a330496 0x1f0452482551b1e 0x146a015c6c90546))) (q (q (w 0x3d463985451602 0x220433186850272 0x3474005800d008a 0x1f040158d370cd6) (w 0x363c0098dfd0046 0xa8c12a82c31492 0x2aa4637402b8d92 0x16e438083c104ca)) (q (w 0x220435b86430272 0x3474005800d008a 0x390c53987591a12 0xb0c0158d850cd6) (w 0x4c6fe80231492 0x1b2415182551b1e 0x196412d8d288027 0x10fc36e85b9056e))))) (q (q (q (q (w 0x107435b81230e06 0x77406a82cf0496 0xb0c29a8d85061a 0x4c0cf82a31bfa) (w 0xae364802304aa 0x11615181fb061d 0x14d4022802b0965 0xa8c6fe80130586)) (q (w 0x262009c6c904aa 0x182c009402b89b6 0x1f5475a40138546 0x190c1ee84e11102) (w 0x111c50d86a91656 0x99c2dc8e1d0df2 0x183c3088a8719a6 0xe1411787590a6a))) (q (q (w 0xa8c12782530712 0x4c1b6836f0686 0xa8a022cdf50d92 0x4c1b7836d129e) (w 0x136404740998d92 0x4c1b383431c9e 0x1b22047c0450d92 0x2be0ad804507ce)) (q (w 0xd9c01188c519f6 0x354400983510c22 0x1b2404c82a3008a 0x48439b40d78b72) (w 0x1044317851b0f86 0x1bc5d8834d089a 0xc2c6fa834301ae 0x4c1a885770c1e)))) (q (q (q (w 0xa8c02280991aa2 0x16e413286430d92 0x387423a406f8cb2 0x3ad42708bb10282) (w 0x19642dc806f011e 0x15dc308860f0c86 0x1146a8801306a2 0x264185805b0546)) (q (w 0x393c057405b8d92 0x37d45b285b90636 0x231400985770d52 0x354402d8b4909c2) (w 0x2641a88023008a 0x304375405b8d92 0xc2c02d825707be 0xdbc01180990352))) (q (q (w 0x1b24009836706da 0x16e15181891bea 0x1c1c0ee406f94b6 0x190c3e686b71d6a) (w 0x99439d87bf0c5a 0x46c30785a10b12 0x16e4568873d0dc2 0x37d414181a907be)) (q (w 0xa8c2c5815b0686 0x1bc29a832b0966 0x4c1b6836f00b6 0x12cc09180450d92) (w 0xa8c0118d2500b6 0x4c1b381710d92 0x16e2009c2bf0d92 0x24c2dc40458e1e)))))))) (q (q (q (q (q (q (q (w 0x242433b890280b7 0x23e27a85e680df 0x108c08f815b1f19 0x266040809387ea) (w 0x242404c842111f1 0xfd4211811f0c8e 0x266009884d0102 0x38d42bf84311859)) (q (w 0x1a7c290853916da 0x1bc322817b07de 0xfb475a808f120e 0x98445f857504e2) (w 0x1ebc3f0873914aa 0x142434e8721133e 0x56c2dc85070ac6 0xd4c09188f310e6))) (q (q (w 0x108c08f86471212 0x4c426808107ea 0x3a7447a408f8132 0x20421183f509ea) (w 0x58431f409982b6 0x2041fa84f50132 0x23d4256857a8133 0x37d400985630fc2)) (q (w 0xfd4323845f0a42 0x2042118e9d023e 0x58433440af82b6 0x240c30488f481af) (w 0x14c22b40f59a1e 0x1f943dd81c30032 0x1a5c74088bf01c6 0x113447e88730c86)))) (q (q (q (w 0x267433c411b8026 0x3d41af811b0c7a 0x1ebc3f08a5502ae 0x158c284844f133e) (w 0x14b446c81110a0e 0x21cc479808f024a 0x1d1c1f680d7109a 0x2db46ac84df0802)) (q (w 0x138c75a88b30c8e 0x56c05784bd09da 0x2041fa8423023e 0x323a04cc0130132) (w 0x23c46c40af84a6 0x35e009850a811f 0x4c22a86450b65 0x46e5de88e881eb))) (q (q (w 0x75c13282d10651 0x3a42fe802a823f 0xc140d782c31aca 0x4e623685b88057) (w 0x16e20a1c2770b71 0x18dc2dc417b8c72 0x67e31d85b88313 0x16e20d4c6250b19)) (q (w 0x4c1c141d993da 0x77e312828483bb 0x51a101c62508f5 0x19642dc41478026) (w 0x8a6009867c843f 0x19e2117c0130cfd 0x4c33d424b8026 0x95623285b8849f))))) (q (q (q (q (w 0x16e212bc4690b71 0x18d42dc427188e6 0x9f6009861c84ef 0x187a141c0130d45) (w 0x4c34f42858026 0x9ee13d85b8853f 0x16e215fc65b0b71 0x4c1bf427f84fe)) (q (w 0xbbe00986228587 0x16e2178c0130621 0x1894562430595d6 0xc3e3128b248617) (w 0x16e2188cb450b71 0x4c252432997ba 0xcbe59485b88657 0x16e21a6c42f0b71))) (q (q (w 0x18943bd434f983e 0xd7e3128c3086a3 0x129a1b9c0130ac5 0x4c25543778026) (w 0xe0e009850686ff 0x15b21c2c0130a11 0x4c2b743898026 0xf9e44385b887bf)) (q (w 0x15c21f6c88d0b71 0x4c4d643ef8026 0x10864c285b8883b 0x16e2217c62518e9) (w 0x1894631443f9982 0xe9631283a4889f 0x16e222bc62518d1 0x189459d445b94de)))) (q (q (q (w 0x11a653c85b888cb 0x342236c5010b71 0x30e42dc40d18c4a 0x11ee61b85b888e7) (w 0x15e2252cced0b71 0x18941cd44a78026 0x12ae5ea85b88737 0x16e2256c6250c35)) (q (w 0x189427b44b197a2 0x13663128acc8967 0x16e2276c0130b61 0x4c2d944f79742) (w 0x141e33685b88a03 0x16e2284ca530b71 0x18946a0450b9a52 0x14e66c885b88a6b))) (q (q (w 0x16e22b1ce070b71 0x4c2e6456d9c0a 0x15c670785b88adf 0x388a250c6250941) (w 0x4c31e45758c4a 0x15e672085b88aef 0x16e22bfc0130d39 0x2b1c2dc40b38166)) (q (w 0x163673385b88b17 0x1c222d0c0130bb1 0x122c2dc45af8026 0x16c676285b88917) (w 0x16e22d9cbc50b71 0x189467245cd9d3e 0x165600985948bb3 0x147222cc01308b1)))))) (q (q (q (q (q (w 0x4c78b451d8026 0x179e00987208bb7 0x17222fec0130e55 0x4c3a845c98c4a) (w 0x186e00989868c03 0xd21d4c3a90b71 0x32d42dc40358026 0x187e009875a8c3b)) (q (w 0x1fa18dc6250635 0x189421a407f8c4a 0x188e37a85b8886b 0x16e21c3c3870b71) (w 0x6c2dc45fb8bf6 0x5ce0b985b88037 0x314a169c2d30b71 0x2d42dc462f8c4a))) (q (q (w 0x4460098110816b 0x1e4202cc62500b1 0x2cc42dc46358026 0x18e63128c728c6f) (w 0x328a31dc6250f29 0x4c3ed463d8c4a 0x11d631284748c7f 0x16e2320ce490b71)) (q (w 0x1894603465999ae 0x1976009889c8cb7 0x22e2025c04b0b71 0x4c44846618026) (w 0x8ee009823a8cc7 0xf5a298c0130a61 0x33142dc43d78026 0x19e600986c48cdb)))) (q (q (q (w 0x61a1d7c013075d 0x189417941878026 0x19ee00987ba85e7 0x8fa0e6c1cd0b71) (w 0x4c1aa423f8c4a 0x82e009820a86ab 0x212044c6250111 0x4c0e140858c4a)) (q (w 0x131e00984c68387 0x2b2a33ec62518a9 0x18941ee467f8c4a 0x6f60de85b887bb) (w 0x16e226bc01309ad 0x189421540298052 0xb3631282cc8857 0x1cc2346cc190b71))) (q (q (w 0x4c20946918c4a 0x28600980a08827 0x16e226ac4d50b71 0x4c38542018402) (w 0x1a6e00988128d2f 0x3da34ec0130d41 0x11c42dc40f78026 0x1a7e009871c88e3)) (q (w 0x16e2350c0131745 0x17142dc43fb87f6 0x189400981748b8b 0x14de312853682eb) (w 0x16e22e8c6250ba1 0x16a42dc4227844e 0x1a8e5a085b88b53 0x20ba201c4030b71))))) (q (q (q (q (w 0x19d42dc46ab8c4a 0x2ee05d85b88ceb 0x10b20d8c1b10b71 0x189421c442d8026) (w 0xd5e00983568873 0x153a1e6c0130799 0x1a0c2dc40138026 0xe76312839c8a9f)) (q (w 0x16e2291c6250a45 0x2642dc46258c52 0x16e677488088133 0xe022d5c5ab08bd) (w 0x1b4c1a38327041a 0x1d3c16b82d10562 0x1f4c10143278dc6 0xe601c81ee8c53))) (q (q (w 0x1f820f7c4f71a19 0x4e454b468386e6 0x1ade322824e8d6b 0xcb235ec2d90d35) (w 0x4ac29683530b42 0xcb62378a968257 0xd4e1c485891d21 0xdf2237c923124a)) (q (w 0x16ec6cf452d8302 0x180e0d386028b43 0x230a35fc16310bd 0x191c40246c18c12) (w 0x1b1e3b883828d8b 0x19dc46b46c98ae6 0x54c02987ac8dd7 0xf1c20b86cd0262)))) (q (q (q (w 0x37407086cf07f2 0x35c3bf86e10d92 0x209c0ae8848882f 0x57c36288c88d9f) (w 0x212436788cd02c6 0x232422f88048d8b 0x5740b1815f104e 0x2322367c849119a)) (q (w 0x230a376c84902c6 0x16140af88050882 0x1bd6424815b0dda 0x57c402814b113d) (w 0x1ed237cc6ed1092 0x43408781131b2a 0x2db420f86f90606 0x57c41388050dea))) (q (q (w 0x233436786ed02ba 0x22fa086c84902b6 0x436424810d02c2 0x218a087c4c50bd1) (w 0x44e42a884b0582 0x57441480671061 0xa9c13384bd0226 0xdf45b9815b088a)) (q (w 0x3ad434380230d8a 0x148450d83f501d2 0x216a033c6870a8a 0x365a089c83702ba) (w 0x153408980671ab2 0x56c5b986870a96 0x268c0ad809a80cf 0x179c1a18a488137))))))) (q (q (q (q (w 0x250c3358d09024a 0x10c32381af035a 0x8c362815b0a8a 0x13cc0ac8161027a) (w 0x2542021c09b00ce 0x39fc51982eb06da 0x44e0ad8163115a 0x56c08982e90545)) (q (w 0x26c03380430102 0x17ec05c858a80cf 0x382204dc473084e 0x357c19f8d070af2) (w 0x232404f82cf03fa 0x2bf446a82630652 0x43425e84e709b6 0x9fc2b6864308f6))) (q (q (w 0xc44466809b084e 0x14642908b07053a 0x11b4461409f8272 0xc4458383ab013e) (w 0x27e466829d0272 0x150c65f8c5b160d 0x4e42708afd0652 0x1c0a089c469084e)) (q (w 0x16dc46780e7179e 0x196446a84fd0b1a 0x12f40668643021a 0x15b4210811308d2) (w 0x12c4076802d0242 0x233404d8519026e 0x1122016c1390976 0x48401688d71176)))) (q (q (q (w 0x33408685191092 0x232425e81390976 0x233404d84210226 0x21b4706809e805b) (w 0x2c1c26d8563016a 0x26c213827f0272 0x2bfc46140b5919a 0x1bfc08680e7019a)) (q (w 0x158c25e81470f16 0x2d409081370962 0x26c09c810d0652 0x3b61f38521119a) (w 0x267c2db89af119d 0x1e3c2c683b911aa 0x3b40a38a350cb2 0x2bd425e81131192))) (q (q (w 0x43409b84b10ac6 0x190c466809b0272 0x27a076c5210ada 0x2bd401785b70d82) (w 0x4e4466858b0166 0x21b42bc81b0805f 0x109c13f80b5005e 0x3b41f388cd0136)) (w 0x5f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,8634062628076712550547),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(9,544988887064903712),(13,995415378846400626),(15,1139534413333717165),(16,1121499123834839191),(17,1581239),(19,7261360160768999016161786257309768),(20,842273745229897842),(21,1139547607875936437),(22,559615396757712975927547150390),(23,68312463255513656101584950),(24,76472675203001665288863776),(26,1117019163707097185),(27,1013420430030217361),(28,70124486732194071538966663),(30,136347831394332),(31,65289410679054060817121415),(32,524949448326762068645235654801),(33,1139534415614861345),(34,842266599142613106),(35,4381532852081048213366829793575056),(36,569521335145023207765188395208),(37,579424855459301748012544565362),(38,1687658),(44,1135043459364593779),(45,8486470661086043594866),(46,113262583808033),(47,6494024117452704669832),(48,123159127916625),(49,927825094242934871),(51,139103052914721),(53,130305953980587),(54,68727262240828),(55,76170960576705790703304764),(61,14020088504802727174173),(63,981902925864427635),(64,15033958433),(65,1053963273782313099),(66,70730646814484620961644594),(68,916146359718113035518802288690),(69,117659959230615),(70,16912867452),(71,105565599039521),(72,16442941589),(73,123709756538913),(76,12885835809),(77,68917110632761708053446770),(78,1139534413736353945),(80,9150512885652569948192),(85,2028471242300489109506482273075206),(86,64986515114354248252702858),(87,9187347839653445312657),(88,9187523509178924015769),(93,8338910223695779127410),(97,13208413748961638539305),(98,8412728728487886069913),(99,11585073224685896048666),(100,10183021592041931055122),(104,75264044999738604926877811),(107,428),(108,1139544861848338609),(114,1121502421430042769),(115,157232310468630),(116,139102583791803),(120,157232310435854),(122,4612231017210795745367),(123,50031738748942),(124,1657384043413250121),(125,15827824379233628250182),(127,2064508),(128,1540279456911474758),(129,1121520016703504534),(130,75264044999739704304345295),(132,1121499123901980838),(133,9187491977384999256209),(134,12214255649),(135,544992186270933048),(136,50583642456090),(138,1035933474257379361),(139,63173790476717909743943826),(140,1441187618913443865),(141,108207347195519275251580986),(143,52174531574135881825911143057186021425),(147,1117015865776078881),(148,544971292731113504),(149,940939013525403961419945697309),(156,120410953375858),(159,1572928),(160,8486475169637500330190),(161,102816485367922),(165,1013416031379906705),(167,1053957225595887754),(168,8634112177563386011744),(169,157232310468622),(170,157231907782670),(171,1558296054712582170),(178,623996740321928747607938826392),(182,9664471073),(184,1523770),(185,990912328974811250),(186,70730646931578211273465906),(187,4612122915974116999197),(188,981890278393356352),(189,134155586650226),(191,450647957179637375412354629649),(195,66194370657973198062354454),(196,134155586912370),(197,65289816399337291370348680),(202,6899911046515867697290),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,134154512908402),(208,95117554827398),(209,99515601338502),(212,1117027411990839411),(218,1053947875585507377),(220,1324087979945549830),(221,1324114368224616454),(222,102816619323506),(224,1121499123834757255),(225,202317387866183),(227,824254950284402785),(228,1121520016703488160),(229,1540279456911376406),(230,12550856818),(231,55012618834602977764950150),(236,842271545871089778),(237,100617193595030),(238,1441187618644951072),(239,819754100241612915),(240,1490998),(241,8412584595705812050080),(242,1013428676367556761),(243,136902151209129),(245,986391134678147211),(246,128102769434758),(247,6936818041062712983666),(251,2031736),(252,1819512526527094794),(254,1116998272919207993),(255,14631256091),(256,68915893008025859866706034),(257,981901281160478835),(259,1135035762783191100),(260,846853145309220564801958363154),(261,6789226010846232313882),(266,25942769225122153660669548427196984680334556897306),(269,128652524994593),(271,139104933027954),(275,1139547609688113266),(276,1693419988130136120),(277,12282306727),(279,1693419987324829752),(285,7870367244415686452791706793541649),(287,7505070978810781986962331767668786),(288,563003285842821152),(290,227),(292,1540279456911474710),(293,1693419988130267224),(295,1693419988130267192),(296,12953460881),(298,118211795902578),(299,120410819158130),(300,114856586921469712085499964),(302,1115127105272572548936901141727482351823437830),(305,136355885326525),(309,282280554095039643588122443794),(310,282270278373169389826809610246),(312,120410684416114),(313,9335034392131222782098),(315,134704335839346),(317,102816619585650),(318,202317388120144),(319,102816350888050),(320,124523823969265791388745760),(321,1711436585126035516),(322,202317388120112),(323,9664208929),(325,136347495391259),(326,199018853261347),(328,75264044999739153071734929),(329,1013428126947156118),(332,8412584595705744941216),(334,15705358563),(335,1711436585663037500),(337,174),(339,1013428676904624273),(342,8412728729038447386839),(346,11437499272096421175334),(351,136905641074802),(353,1441187618913452064),(356,1121502422638174368),(358,9334894774494520754291),(361,68915708536074926610923634),(369,1630361895557537869),(373,869290946692645017),(374,614054529363309102598229131288),(375,202317119488048),(376,2147663886),(377,8744810645413869043827),(379,12550758539),(380,11806461178465904492561),(381,102815814008966),(382,824256599686324359),(386,986406529451376754),(387,9187505471138766872729),(389,1117027412326383731),(391,9298280537014675341427),(393,9150449853405433594033),(394,1116998273120780440),(396,1116994424628682904),(397,1067473522573025395),(403,589433529093262897542433812401564720250903),(404,9298276030116244635762),(405,30790016974870),(406,70730241089747271422206090),(407,842273746773524594),(422,1139539363686424690),(423,9187491979034468393074),(424,9335169523761758765171),(425,517973337956999210),(426,71946777681974904421364665488796549149),(427,8295815045245809864730139389345824),(428,1558358729157206098),(430,138550947881021),(431,8043753311868605218931),(432,106113609998393),(440,124258908258418),(441,413),(443,66528238829624),(446,10200997911),(447,432),(448,1441187618913386528),(449,420),(450,416),(451,623996740100554288130782445682),(452,424),(453,113262583062587),(454,2515288693821595278891962281033762),(459,123159128309793),(460,1486237360156401674),(461,76171514150217021142925427),(462,616562149795901969203138265203),(463,14794739153262386675778),(466,1135044009322422387),(468,9187514500331140194418),(471,12987052816778924843040),(473,9150593984536695742522),(474,113261912186903),(475,562985690770702365),(477,1612345298024603689),(479,1008926176184057889),(480,1139534415481421978),(485,1139531116678127770),(486,11053765907194342212206368626506904425254982271008),(488,7416487435122425118868),(491,58830449360938),(494,626471714997582543624598716531),(495,32438948806682),(496,14020088504803062718493),(497,940945658153457411926331719760),(499,124259646742642),(500,1558304301049856011),(501,921139219441970303187357696050),(502,124259109585010),(503,2147696662),(504,990912328303599755),(506,12886147105),(507,13825171483),(508,53332488683552),(509,869297544567668850),(511,119859652853787),(513,968391028141899890),(518,139102986346675),(519,1630361895557636173),(521,927841584635183130),(523,164715775270654772721044123433514182131744),(525,53199082463660704275710088),(526,517249969341432039186687935647780430217282),(528,986407080079966322),(529,12886081569),(530,562985691509030944),(531,1017933926738837618),(532,8634112156672665083962),(533,1103501769634365555),(534,2250768520160596983833),(535,579422437386274564424498511987),(538,569518312461471699435135221875),(540,9335065914029274144883),(542,231),(543,76473745596115128784969842),(549,1657391190574424112),(551,8117553798412569755763),(553,76473745623141674552754376),(555,981902930294153331),(556,32989308600346),(557,9003029041347177382002),(558,12470404365078758055954),(559,1026944424863801489),(560,1000285777286429109445917474850),(562,9335169523761758806131),(563,1288061931168702486),(566,8080646800015688802418),(567,8634112167667781435434),(568,1017931725836279922),(570,569518312498392242719450267763),(571,121510397894811),(572,11806479192865622130720),(573,1017933926738862194),(574,981886985562406939),(575,544988887400505424),(577,203417369329699),(579,626466576730762747728709083290),(581,1139547609687883890),(582,1013416031648391321),(586,1035949424760234190),(587,1585320401322639377),(589,940943845724080294949532033122),(590,8412697185146740506792),(592,76473708729631534216478835),(593,792729752825872427),(594,9335174021861613166706),(595,53332220182560),(596,4612231017761222754369),(597,1121520564580032626),(598,6899902034917157068915),(599,1035928528602734689),(600,559615093345517799776568885302),(601,9298280537015010918515),(611,9298122867039265226784),(615,1288142749232791566),(617,111829881547431942942285874),(618,76473745596113477034147954),(619,63779392602162),(620,121510196109427),(621,1121521666105204940),(622,8634112154473641828406),(623,138551351017505),(626,1121514518809747640),(627,1026940026482163865),(630,517972787932479526),(631,15089887047994768236578),(633,123708548259985),(635,846779544618819698),(636,1139514622124163105),(640,63779392733266),(642,76473708774692820130160792),(643,9298276030114432434290),(644,1139547610090455154),(645,134152365400178),(646,11437526317883373985814),(648,9298023770806375309376),(649,4464548963384440586272),(650,990912328639135890),(651,7969961829223347151000),(654,53332421566489),(657,76473708729631534552023155),(658,97863179329587),(662,1013416029835419671),(663,6789226074074258546785),(664,50029926785038),(665,2398342472750273396758),(666,9297807598024261525520),(667,1666451723256750181),(668,9298276030114096889970),(669,9298212923639857995875),(679,68917073748280761432785010),(680,13356577745128498413610),(681,6936818045462168944774),(684,1121514516997619865),(685,1135012665723953216),(686,1711436585663037532),(687,1121530463070650568),(688,15436898511),(689,986407080079450226),(691,8412728721890614976665),(693,101711335661628),(694,1099002568590942322),(695,53332488618016),(696,846779546565165170),(697,12618090910408166268950),(698,76473708729631534216519795),(699,68727262249052),(701,14020660531782042222652),(703,32989308665882),(709,8412701704137785655410),(711,5111642646223766930734879345852550),(712,1859759),(714,206716307021912),(717,810742502201237521),(718,1819518574713471015),(719,68727262240860),(720,13208413755560050876454),(724,71031291772857637833588850),(725,1026944424796692625),(727,35738154827808),(728,1139534962821079154),(729,1121520564311597170),(730,563003285641101341),(732,9150449851753615007760),(736,777500097263769103972054827067),(738,869297544567799922),(739,9335174022963675013265),(740,9298194907592080949304),(741,136355080093896),(742,8338910223695174844530),(743,8043645209526575644728),(744,6863013050369096867955),(746,2312442299146564760276648040136722),(748,76171514150199426742018163),(749,113648177664765879021682744),(754,828762946549137542),(755,517946946456313882),(756,66527366414392),(765,124255217016946),(766,2515318406800500533305395351404576),(767,777492843671939859775008243771),(768,66527433523256),(769,1139547610358931637),(770,130307833036972),(771,66528238952536),(774,1121502421832769696),(781,14020088505352482938909),(782,1017933924591100018),(783,50031738748950),(784,4612231017210392829981),(785,76171477238698530349047922),(786,1139539361538678898),(788,68010121084111809313636467),(791,851280397144834163),(793,1288059731944095769),(794,517964540790104090),(795,842273747041992818),(796,579422134970316159343226077299),(797,5132029053672416166341365542256755),(798,6936818044912748806259),(799,35737886392352),(800,76473745587107379573063794),(803,1139536065151049873),(806,113262583742497),(808,8412584594056007590023),(809,2434178864865468816027776591470626),(810,13724936101522781667380),(811,106114214789273),(812,1139547610090717298),(813,1103481976277581939),(814,1441187618846343197),(815,1288149352677900302),(816,517946396431958042),(817,145657469730896578290034604044681839067154),(818,12953460905),(820,28),(821,9334921798841533825192),(822,846779546565034098),(823,1135043461982617780),(825,563016481593065532),(826,76171477238713925323776114),(827,563016481593188412),(828,247617327665806401165731299357),(829,1745010702),(830,6899902032168378056819),(831,981904029939548275),(832,12953460909),(833,381),(835,15033630753),(837,981884784526180375),(838,1121520566325100658),(840,8080637785666051260531),(843,35738154696721),(844,9150422813657874776121),(845,35738154893344),(846,544999332492271641),(847,13577938674013013082160),(848,202326046023784),(849,986407080079573106),(850,119860593377307),(853,950359589014364275),(857,616563661211475943816483684552),(858,70730241089747271422132338),(859,13872514559911175979064),(860,100061665476635),(861,931005871429933259521228963936),(862,292766964819165209),(863,128649974784033),(865,9150449853955188408377),(867,343),(868,517963990832963606),(869,96718677800160054364004384),(870,14351864145614343323654),(872,14647012050793696149510),(873,14315123789751604543522),(874,2312442301262406305528384630046738),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,3449143),(879,544988887400448032),(880,3514655),(881,3547451),(882,3473533),(883,6490985157319089344654892337651744),(885,76169041795563252294844470),(887,14499591230488700059682),(889,68726658187306),(893,3514653),(894,68726658039856),(902,14794739135668052885538),(904,30225285546889652440727562),(905,2515266406971510306941989988876316),(906,1135026966690013277),(909,14942313105852063088706),(913,11437526296992653131814),(915,9298023807094487400602),(919,3547447),(921,1035927976699158551),(922,12618500788002036047954),(924,3416379),(929,1288149352677900310),(934,1121530462734835865),(935,3547457),(937,1486237360491945994),(940,98967590600732),(942,15052993570294320398402),(944,1288077325875019790),(945,309521584144417456451582492706),(952,3449175),(953,3514711),(954,1035930177266040893),(955,12766281925974237495411),(959,3514715),(962,1288131754116513814),(969,136355885244595),(972,3383655),(974,3449191),(977,3416427),(978,105559223697435),(979,3481963),(980,1049465171444301974),(981,1288061931168702478),(982,12765664862997775466522),(987,11806479223652350386217),(990,9150638968851158327395),(991,3449203),(992,207),(996,1139544861848600785),(998,1288077325875019802),(1000,1139513521673158810),(1003,75264635318065312367788238),(1007,563003285842886688),(1009,12765664863547799822362),(1016,1117005970171936825),(1017,1540297598853333017),(1019,1288077326546059289),(1020,819708464737247286),(1021,1932092074401251350),(1024,122408203798455938494070850),(1032,9298167937122211668057),(1042,1245208),(1045,1139539360128868413),(1076,1139547610627408053),(1080,931042139757982528364947710013),(1082,864771402066083904),(1083,10551947485560401297437),(1086,1139540460647653546),(1097,563003285104230429),(1105,3408064),(1111,128655746220065),(1122,117659959230487),(1192,1008905284121591904),(1221,196819561537571),(1226,1396163716999209010),(1228,708176663915671775896394014742),(1231,3449209),(1233,15033565217),(1235,1008908577555570715),(1236,1666466560019808338),(1240,1035947773545725979),(1249,3481959),(1255,100617260548153),(1258,3547423),(1263,101167352135703),(1271,15089733922307694616582),(1274,118211527385238),(1278,2629947),(1279,8412728728488691105946),(1280,1121523864993988761),(1283,963850593868234838),(1291,8412728729038447321295),(1293,1139536065151606984),(1294,11806479223652350337056),(1297,1026944424327389391),(1301,102816485294234),(1305,1139516820342284448),(1306,1139536064883155144),(1308,3416445),(1309,9150593972441799458873),(1313,1026919683100868776),(1314,14315123807345938333762),(1318,1139516821147631770),(1322,3416411),(1327,66801121396443998319747208),(1336,1035930175722233917),(1338,1612355193964904486),(1344,126456320278555),(1348,3481969),(1350,138553499271261),(1355,8634062630277010899082),(1358,1135011022429954220),(1364,3416435),(1366,9150639008432972570679),(1367,828762947891413043),(1368,13651153631026661179442),(1370,1414166021082071069),(1376,9335079442422691348680),(1377,986406529451647123),(1384,11585073225236054728730),(1389,1135020363916157043),(1391,1139544860908855483),(1393,1026919682631098536),(1399,869287647553724561),(1401,864759852227338299),(1403,8412710711340798935190),(1404,972895728220422279),(1406,1026944424662982860),(1409,1121521666642092236),(1411,120410617782426),(1414,1026944424931451080),(1415,8634112159971199967296),(1422,8302007728900404797600),(1423,106115020226720),(1429,123709555318944),(1430,9150598488137598763160),(1431,626468390451556083745957675180),(1433,869297544030929050),(1434,106115221528736),(1435,123709823721632),(1436,139104060407869),(1439,1121530462131003561),(1443,1139544861244612796),(1445,118211594494102),(1447,103915862581386),(1451,1013430876196315281),(1455,8634067138824709456076),(1458,1139544861848600780),(1462,1026944424662892697),(1465,10201727009),(1484,119858244313234),(1485,118761685926023),(1490,62870636635062723996123271),(1492,8486475169637500305608),(1495,75264635318071910108684488),(1496,1121520017039089872),(1500,130307229155533),(1502,1612355193965133894),(1508,28723388481),(1509,1121530462131069129),(1519,75264118786712700272099528),(1520,19948530483311984024567814),(1524,103366643761299),(1525,53330676514872),(1526,1657393389329195085),(1530,1288079523354746894),(1531,9335079442422691332250),(1534,101167352135815),(1540,65289927314005958895804552),(1544,1135012671898673329),(1555,1693419988130259000),(1558,13873608934620693921833),(1566,972895730301067417),(1574,1139516821147566234),(1575,1135043461982617789),(1590,118761684885527),(1599,75263786704774878870053000),(1604,120960977551443),(1610,1121523865061171353),(1631,130306826453197),(1636,106114214731921),(1642,1139547610359202005),(1653,13651113095330943262770),(1661,13825949723),(1663,19949416044135956002979846),(1666,8412584591307564245127),(1667,68915892971992665942253714),(1671,1711436585058926652),(1672,824256600088977543),(1673,8080646800015084404883),(1676,995415378779332754),(1678,1139544861848338604),(1679,1139544861848338603),(1680,130307833036971),(1683,833262149740863630),(1687,968389380350853254),(1689,55919534564749182701256838),(1690,968374537145409671),(1693,138553095626845),(1697,9298172442927037055136),(1701,1139513522210095274),(1702,138553297944777),(1706,6494042137350181625991),(1707,788223404620783751),(1708,1026944424327389329),(1710,1121530463070388391),(1711,1139516821147680944),(1714,1139547610761617589),(1718,9150548930945954291766),(1723,1117015867252736089),(1724,138553498501153),(1726,117112015798416),(1739,8412728725739174199456),(1741,12483518599),(1749,69521204589668203077222534),(1750,101167351849095),(1754,1135043460975263849),(1755,1765440743427858438),(1759,1117021365884239977),(1762,1116991675178483832),(1767,119857170538634),(1770,968375087236792473),(1773,1139540463198101692),(1779,8412557571359201657000),(1780,1026919682631073959),(1786,235),(1790,1121502422705234089),(1798,1058466323049701515),(1801,68915671629080378624761991),(1806,136903225057464),(1810,247604330274300416515931127814),(1811,120410617364555),(1818,511805451490984385436834557390216818393122),(1819,1013416030842986649),(1821,11437499272096421175318),(1823,1139513522210095258),(1825,810742502202212376),(1827,846779546028318867),(1829,113261778665640),(1830,828762948898177171),(1835,1139516821147631786),(1846,1396163716999208998),(1851,968367938397724810),(1855,869298093920878737),(1859,869297544030847121),(1861,123315045737123898500644930),(1865,14351864159359312551942),(1870,1013428677307007121),(1872,1396207697397170198),(1874,792729753094307879),(1878,14351864157160289263626),(1881,9187505493131415617696),(1882,1753174),(1884,950361788171845811),(1885,1121530462734917785),(1895,101167352037399),(1898,1116992767508553756),(1902,1121515067961442473),(1906,8412697181297912905883),(1911,981902378725490711),(1914,14631002247),(1921,128656685899885),(1928,102261091418145),(1940,10201341985),(1948,138554170261613),(1958,1135026965348057115),(1973,114852565094406982996860957),(1984,138546786869273),(1992,1139534415481405600),(1993,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc25883bd1185 0x26c0178519005a 0x227a016c139119a 0x1402016c02d0b22) (w 0xc2a017c4510912 0xb6c161409f8d0a 0x2d603789068167 0x3b61ae8af31211)) (q (w 0xd4a089c6831a1d 0x1844490413d8bda 0xb3c10541478546 0xb6c262851282b3) (w 0x6be07985d0835b 0x2dca0d8c1470c8d 0x82e0a384230ace 0x260a133c7fb01ad))) (q (q (w 0xd7446c42c19022 0x89404b40ed81da 0x16142488a22844b 0x3160a38181018a) (w 0xa8a163c2cf058d 0x80c00d42e9846e 0xc460a383aa8617 0x139a1aec1471435)) (q (w 0x51c4ff436d828e 0xef60a38a348757 0x2cba20fc1471445 0x51c57e4449828e) (w 0x11a60a38bae88a3 0x2db2239c1471605 0x51c00644b1828e 0x2e0a3800a801b)))) (q (q (q (w 0x136a003c147000d 0x51c22944db828e 0x10fe0a3843e88a7 0x290a068c14701a1) (w 0x51c56044e7828e 0x152e0a38bf689fb 0x34122b3c1471a0d 0x51c6ac4579828e)) (q (w 0x16460a38a168b1b 0x384a2dbc1471bcd 0x51c57b4647828e 0x162e0a3858a8d07) (w 0x3b9222fc14708bd 0x51c57146c1828e 0x121e0a384868d8b 0x2c32169c14705a5))) (q (q (w 0x51c18346cf828e 0x12760a3849c860f 0x365a024c1470091 0x51c02546ed828e) (w 0x78e0a381e28097 0x37a2359c1470d65 0x51c1ee46f5828e 0x19460a3865087bb)) (q (w 0x1352058c1470161 0x51c10044d5828e 0xa660a382988403 0x171a148c1470521) (w 0x51c2d545c7828e 0x1be60a38eb28b57 0x153a082c1470209 0x51c04d454f828e))))) (q (q (q (q (w 0x51e0a382ac8137 0xab647181230bcd 0x194a37fc6111239 0x44c34d85af0912) (w 0x191c084465380da 0x2292323c1ab05ea 0x114a380c90b0c22 0x70436244538a8e)) (q (w 0x155c5af45478c8e 0x1c162c68bb08e07 0x24620e0c1c1000d 0x3552383c82d0fee) (w 0x5ac31f424d849a 0x113425b416b848e 0x12de2d38631075a 0x125623184950a31))) (q (q (w 0xc12206c40d03bd 0x13c136430587e6 0x1f343b082bb1cda 0x9b638089d50e5e) (w 0x7021f9c60d0545 0x1ac1a841c18c8e 0x191e2dd822e8c1b 0x352a057c17d015d)) (q (w 0x16a003c0070b6e 0x2f405b84270ac2 0x16740db86d680b7 0x1c0407189950576) (w 0x1bb42a68582816f 0x163420f8446817b 0x16145958e1d057e 0x60427a830d1d76)))) (q (q (q (w 0xafe380880082fb 0x220fc7010da1 0x1c0436b40018e02 0x158638086d88a9b) (w 0xe7a368c7010e25 0x1c0438d439f8e02 0x1b663808a448daf 0x1b32384c7010eb9)) (q (w 0x1c0420e46cd8e02 0x1c2e3808762883b 0x33fa387c70113dd 0x1c0471a47138e02) (w 0x1c763808e8a8e37 0x3a4a38fc7011d59 0x1c042fe47218e02 0x198e38086628bfb))) (q (q (w 0x19e212ec70104b9 0x1c045f046798e02 0xd5638083548e4b 0xf3210ac7010429) (w 0x1c0420b43cd8e02 0x7be0f782a2882f 0x346204fc2a5013d 0x58c33c430b8616)) (q (w 0x1060d280408cf3 0x7720b2c02302c9 0x48c22c41a5859e 0x23ac365897a8e03) (w 0x1b2e4be88d11206 0x82a394c67312f5 0x14622c8c5910a86 0x1b3436c472b8272)))))) (q (q (q (q (q (w 0x1cb6238809a8db3 0x9f203ec07d0545 0x10c41cf870d0bf2 0xa3c32a85850f8e) (w 0x210461380c30302 0x13043d787cf1386 0xcac25e84cb0992 0x36d42f483730712)) (q (w 0x235c4bb889b12da 0x81415140c38ce2 0x7160e282a28303 0x2ae1e384090155) (w 0xb6c1148627056d 0x15fc15883ee840b 0x24a416f882c8453 0xac60ad8b1e851f))) (q (q (w 0x3e1818309001d 0xe7e56889fd0165 0x2fac2d786fb0429 0x4945e483f90ade) (w 0x13260298724842b 0x14a4092849702ae 0x132e43c8851099e 0x20fa267c1e30c79)) (q (w 0x142c151416982d2 0x179c1b0832a8a17 0x39fc151436184ca 0x189e37f82a28bf3) (w 0x150c00d84e10079 0x1bb42c1858510ca 0x183c0244655817a 0x13841488e9d054e)))) (q (q (q (w 0x502376c25302ca 0x110c2c6845104aa 0x183c3088655007a 0x3a1c0ae875901ca) (w 0xa844128f810dda 0x3960a5815b1cfe 0x1114228835d0b01 0x56c07280bd0886)) (q (w 0xa8c79486ff16e6 0xf601e886481cb 0x14d42cf86090435 0xf40af881b103a) (w 0x2cac6a68447020a 0x160402185210b0a 0x4160ad80e509c6 0x201c1a1848d099d))) (q (q (w 0x206c40e86210ce6 0x576011815b02be 0x4142c8839d007a 0x160402185210b0a) (w 0x10e0ad80e509c6 0x16042a780c51639 0x39402184e30b0a 0x10f4024404382b6)) (q (w 0x138c2c08e9d0093 0x3940218037806e 0x1e4151404382b6 0x56c57780e480f3) (w 0x41605782a2818b 0xe763ac816312a1 0xe72221c15b0bf1 0x2552062c043018a))))) (q (q (q (q (w 0xab442b44518d7e 0x58c082803c855b 0x110c062836f01ca 0x4340628365055a) (w 0x110c1a180430046 0x4160218626818b 0x1b8c29085ff1519 0x11441bf811300da)) (q (w 0x10c1b78d791bea 0xe72156cf110686 0x56c08282ad0cae 0x314221804301ca) (w 0x416664839c818b 0x10c07280c506ca 0x268c12882b10886 0x15e415140438086))) (q (q (w 0x12e401281ec818b 0x66429c4025823a 0x161404040e58336 0x254a08ec04302b6) (w 0x138c0404115822a 0x10c1fa811d0086 0x66e0218080823b 0x80a0f6c1611095)) (q (w 0x3f41fa4203817e 0x111402442ad8086 0x2094271811d0882 0x209422f819b055a) (w 0x10c211819b055a 0x1260d884228087 0xa0a08ec4ad0545 0xa140ce85690426)))) (q (q (q (w 0x2fb438586d704fa 0x1a5413e419b8c9e 0x92c0cd843708fe 0x1ebc3e782dd05aa) (w 0xe141b986011472 0x1f04492419b898a 0xfbc63681108427 0x7e62a681f88223)) (q (w 0x92e00b801909d9 0x15602a805707ad 0xa8a02bc2650575 0xb4c15141fb83f6) (w 0xab61a586bc8507 0x252a158c25b0a49 0x5a44ac42d38ae6 0x231c35c83ee82d3))) (q (q (w 0x1dc4102824885ab 0x3ea102c99f0dba 0x2aa07dcbc9082e 0xfe4253891f10f2) (w 0xfbc178804f0032 0x13e06b87730492 0x72a055c2570d19 0x35c3b9891d009e)) (q (w 0x72e364891a809f 0x6ee0dd854d0e31 0x47a124c9a7127d 0x814169411f86f2) (w 0x38c02b42058ee2 0xb4e262892880af 0x5d6321825b02e9 0x13a1b7c437094d))))))) (q (q (q (q (q (q (w 0x47c23c439d876a 0x1ce41b98745084a 0x1f34461411f870a 0x105e26285fc876b) (w 0x233c46585fd11a9 0x110e1a586528883 0x16ba0cdc5bb0335 0x91c2dc44798472)) (q (w 0x24a223fc3810586 0x16544b4448d875e 0x133e0d88806895b 0xd1c0e981f504b9) (w 0x4a433082b501be 0x1fc430f80f7073e 0x1a9449489251186 0x23d448f887911ba))) (q (q (w 0x118207bc37f0e5e 0x153411d82f9068e 0xdf43c2423b8d9a 0x10ec14042f98362) (w 0x6c44054281848e 0x10ee0d887fe873f 0x1972230c2610e35 0x1d1409183490452)) (q (w 0x4840c344ed86e6 0x1f247c8452587de 0x3ad21eec54507ba 0x1f3429086430b82) (w 0x3b4091861b00da 0x24242f688d9109a 0x6be0d784ae8a6b 0xd2438045698546)))) (q (q (q (w 0x3de07b891a8ae7 0xd22bccea50545 0x235415180cd0ba2 0x164606b86e11332) (w 0x131448d887901f5 0xe0c3df8eb50a6e 0x10f415785910ad2 0x189c3e08df501ee)) (q (w 0x6bc6cd863881ef 0xc00289290546 0x3dc21e8df5006a 0x84c2c484b681ef) (w 0x144c75a80cd097a 0x99416d81ad056e 0x24a449185bb1186 0x1e7436e80f711ba))) (q (q (w 0x10f46fa83830f7e 0x8e425140f78f82 0x3de07b8626835b 0x6be0f985f30bbd) (w 0x48409983c11295 0x113413482610cc6 0x225c4b485010c5a 0x177a130c3830f7e)) (q (w 0x153210bc1f3042e 0x54c1eb801500a6 0x9a4190831f07de 0x1b6c0ce87cb07d6) (w 0x35c3708345068e 0x198a18fc3830f7e 0x1f2c1f582690516 0x16bc130829509de))))) (q (q (q (q (w 0x225c4b483bb063e 0xe0c3df879d1306 0x90c18f42618b12 0x1624130869b0c7e) (w 0x25d44778df512f6 0x3dc21e8969112e 0xa561be8e3a84c3 0x112c17782190719)) (q (w 0x16ec17082e506f2 0x33c26485ce8433 0x197c290882901a6 0x2d1c35681b10e86) (w 0x176c0b58643100e 0x1f3c3d783430432 0x3dc06b86e106e6 0x23a4130886f11ca))) (q (q (w 0x133a067c5d3087a 0x1a6c2d78699048e 0x112c2f88e2481a7 0xb6c17082e506f2) (w 0x21bc47283730f5e 0xbe40dc421981a6 0x1bbc5a3871711c2 0x90c3218649100e)) (q (w 0x18fc2ed816b047a 0x168408d801d0432 0xd0c06788eb0852 0x239443788e901a6) (w 0xdcc3e7826101ee 0xe0c3ce80d70dc2 0x5ac21d40cf887a 0x866123843a8373)))) (q (q (q (w 0x14400a826903f1 0x1eac55a818f041a 0x35c370857308ce 0x36da0fcc37f0dc6) (w 0x1bbc5de82ef803a 0x21642c485a105f3 0x1e74538885f1086 0xd2417282db0706)) (q (w 0x169a18fc347068a 0x16842c486ef05de 0x210c42c85bb0486 0x1b7414a8a7110be) (w 0xd141a483830f3a 0xa5618f863f068e 0xa52177c4bd0bd1 0x6e61a4831f0372))) (q (q (w 0x16242d0821705f1 0x20ec41a88211072 0x6cc2d0895c842f 0x9a415182370cc6) (w 0x7e40c781f100e6 0x48c2b987ab156a 0x1e7406b86e10432 0xb841bf86e30706)) (q (w 0x16bc11c869b05ca 0xb8417382e5042e 0x6e434d85af0166 0x98407b80cf1bea) (w 0xe0c3ce83730e8a 0x33e21e88a30f46 0x16bc07bc1f90079 0x33c47885d301da)))))) (q (q (q (q (q (w 0xb6c1728e248373 0xd1400e889b12da 0x9f20fcc8f1068e 0x1c2210bc2e30bde) (w 0x309c27784850792 0xd140fc863f0b92 0x25b447883730f9e 0x16245de85a11136)) (q (w 0xe0c3ce897712fa 0xb9411e8e2483f3 0x1a6c2d780b305c2 0x2ef400e821703f2) (w 0x6e44be85890b42 0x25dc4b6889b1b6a 0x1ebc3ce87a3019e 0xdcc1c188a30e8a))) (q (q (w 0x15f2067c261087a 0x190c25e86a90d42 0x267c5448c27045e 0x16ec16187490e96) (w 0x7e62718eb48373 0x1c242de81c30b4d 0x1b41ab840f0c96 0x25ec2f685890226)) (q (w 0x270c3d381d71bea 0x1b94212869b1512 0x225c4ba88ef0696 0x6cc55741c392d2) (w 0xeb42268a751562 0x3ad40778c3d096a 0x17d42fb819d057e 0xb3c361869905ca)))) (q (q (q (w 0x1efc12784a9143a 0x12f43a287cf0f3a 0x181c1b983830b76 0x1914472886f11d2) (w 0x109434980f6845f 0xdcc3f0829f0bda 0x70c117834b0c8a 0x33e09f80cf087a)) (q (w 0xd0c35788710d59 0xf2c24388dc81ef 0x17f425e83b30842 0x23c447788e50aca) (w 0x1abc4388b468387 0x238c2a280d30686 0xdcc3d787cf0386 0x10f447788f111d2))) (q (q (w 0xf0442b40d3819e 0x212407185328387 0x11b4428422f9daa 0x152c29083f9097a) (w 0x110211bc1390e56 0xddc16782a30a5e 0x4041e386d10912 0x3340718519089a)) (q (w 0x12b40c385210812 0x3ad42628013075e 0x1e2c09184ff046e 0x35c3b983730f9e) (w 0x7fc09080d30516 0xe2a009c43d019e 0x86415185af0c22 0x1fcc0918857103e))))) (q (q (q (q (w 0x113406781391d6a 0x1dcc09081230386 0x34c145801301ae 0x48c43281ff0242) (w 0x4e09081ff01a6 0x2d92069c0f3095d 0x1c7c1934101882a 0xfbc1bf816b00ea)) (q (w 0x20e40d8881482d7 0x1d411d41c392a6 0x18fc0d683de80eb 0x71c69a82cf04b6) (w 0x6e20d6c4af0a5e 0x248c48e80f702b2 0x3340a98073035a 0xfbc3d787cf0dc2))) (q (q (w 0x6c151837301ae 0x4c0b881f7087a 0xb3c01841ad819e 0x1314246852f0a42) (w 0xe7a018c3730f16 0x247c43c870700ea 0xc61518031123a 0x33407080dd02a6)) (q (w 0x35c1f787450dc2 0x7dc0d68eb506e6 0x248a0d6c01302e2 0x6c46180b301ee) (w 0xdcc3e787af0e8a 0x3dc1da8eb481ef 0x10f40d680d70dc2 0x1f0400981f7019e)))) (q (q (q (w 0x3540b581c281ef 0xfbc4ae888b119e 0x5ae06b86e102a6 0x3fa0d6c1b103f9) (w 0x13b443240f781ee 0x2ce42bf41b991ae 0xff42138cbf04b6 0x1a41de8df5053a)) (q (w 0x162c09c8b4b09fa 0x1a63e083ef019a 0xdcc3a280311251 0x1b840a98015019a) (w 0x1a475a80dd01ae 0x5c407f87c107de 0x3dc00980cf087a 0x3ad417786a28063))) (q (q (w 0x23a445e86c301c6 0x334067843d11de 0x2354276886280d3 0x16c1de851481ff) (w 0x16e09c858b1696 0x1d446481b11009 0x374465886b082e 0x3ad446287cd0e66)) (q (w 0x3dc03480ff00b6 0x3341b98745019e 0x35c3708153002a 0x4c21e803107de) (w 0x4c0dc88f08027 0x8a434d40138062 0x56434d403191aa 0x5c41a581ff00b7)))))))) (q (q (q (q (q (q (q (w 0x12f408840698026 0x1b9a03ac5270fbe 0x1c9206ec47d0266 0x6440528051002a) (w 0xfbc2bf845902a6 0x5c41a580dd02fe 0x1d1436580d70dc2 0x37d4009869306e6)) (q (w 0x165c14f406980d2 0x48c33440dd8b32 0x37413540f782e2 0x1f8417080a5041a) (w 0xfbc2bf845903ae 0x7dc21283730d36 0x5c407b834b055e 0x155a07bc013019e))) (q (q (w 0x1e6408d40ff8d26 0x108405983ad0e8a 0x125407f814701da 0x2c1c2c3829d060a) (w 0x10f409c809b0e56 0x33c03480130d26 0x48407b88bd11de 0x2a428686d481ff)) (q (w 0x1a6c19586dd06b6 0x3fc75a80e30706 0x21bc47280cf0026 0x22f421e88e911de) (w 0xfbc054c0f70d86 0x238c0bb884a81ff 0x1a8c41484bd09c6 0x33c07f80cd01aa)))) (q (q (q (w 0x1b0c45e80690026 0x38c1f740ff81ee 0x22f405480ff1d6a 0x13b476a40a981ee) (w 0xb61a5869b005a 0xb475a8123045d 0x4c03480f70152 0x2942ea402d819e)) (q (w 0x15fc22c83ef05c2 0x37401680310452 0xdcc34d81d70fc2 0x3dc054834b084a) (w 0x4e09f80cf0026 0x1b3412580e102a9 0xbc134853f0f06 0x54426983e901ea))) (q (q (w 0x10141cb860912aa 0x1b843bf87bf0f5a 0x58406b83830c6a 0x49c471843d022a) (w 0x3ad422a816f1106 0xefc12480130086 0x1182016c01302de 0x14ac2dd84a90f6e)) (q (w 0x18d456d892b1562 0x248c43c81b108aa 0x17432688dd1236 0xb475a81ff1252) (w 0x1efc1b987cf0e8a 0x10f400980430706 0x102413e402d8f82 0xb404c402f8bde))))) (q (q (q (q (w 0x204009402d8026 0xb601680130126 0x4e016808f0025 0xb616b824303b9) (w 0x237467d838b00b5 0x87c21f87d68063 0x47c4be405b8272 0x11344d4405d92c2)) (q (w 0x23e5d4855f00d3 0x11345b28cbf0d51 0x2a631686310c86 0x230c46e84ed10a1) (w 0x1bcc44d40318062 0x33e0c78193111e 0x1d0a06ec6970e49 0x1552070c5810a5a))) (q (q (w 0x12d42c08b2b0922 0x6ea07ac0cd0a5a 0x1b3a07bc1d5031a 0x3fe0c18581054e) (w 0x456492812b10a1 0xaea08dc4c50a49 0x99471d812d01ee 0x18e031892881ef)) (q (w 0x3d607a84e306f9 0x28e452a87390229 0x47e2748c94822b 0x56c1ca82531345) (w 0xa4427886ce824f 0x2cdc223415181fe 0x57c42541598b06 0x5be01181e082bf)))) (q (q (q (w 0x2bc27480251401 0x10f45404025861a 0x18b4240845c815f 0x2bc2c481778c62) (w 0x38c06f870f0ed6 0x4b409983830f7e 0xd4a0bfc0cf04ca 0x18b42ce85f103e6)) (q (w 0x5c2a680f70b12 0x5fc1788e3b0576 0xe0c3df86dd019e 0x5fe132812d025e) (w 0x14842b784330839 0x17842c983e50a36 0x1e8c1b987e10de6 0x1b20c1c5ed070a))) (q (q (w 0xc9419181f3016e 0x4bc1c186dd0306 0x61c261811b025a 0x33c046812101c6) (w 0x3ad405786ff0426 0xa74011817f0136 0x10f40b782a30426 0xc8c3a985e080db)) (q (w 0x1d9438e82590ade 0xe143d183730fc2 0x1d0a046c5ed1282 0x3e4046870f01be) (w 0x26c47a6887f0bda 0x84c099812f00da 0xdcc3d782a30dfe 0x10f40b780d70dc2)))))) (q (q (q (q (q (w 0x25d43d4811e80db 0x16243ba8976811b 0x7d4000876902ee 0x179c1328661031e) (w 0x1efc01184ff0136 0x25da08fceb50706 0x1da0bfc94500ea 0x1584374871d092e)) (q (w 0x1442f04077883e 0x3e44a0807700a6 0x1ebc3c585ed00ea 0x54c1c287a306e6) (w 0x21920c1c0d70dc2 0x60c4a6896d0cf2 0x36c37f8213019e 0x47c0bf83ef01be))) (q (q (w 0xfbc75a80db01be 0x84c14e806d0f9a 0x35c37082a30dfe 0x9a036c43d02de) (w 0x7cc2058615016e 0x14842f185dd0ade 0x146442183c507ca 0x1664240854b0a3e)) (q (w 0x1624318862d089a 0x1efc3ce86dd04ca 0x2de1c287a30706 0x14f420785a3005d) (w 0x1dac3c384970412 0x1ebc3c5870f0e4a 0x1e8c06b877306e6 0x4b40978123070a)))) (q (q (q (w 0xac4133402f8266 0x6dc1d882bb0b5a 0x47e1c1879d0dba 0x61c08f84bf005d) (w 0x26c75a80e30ec2 0x35c3708023016e 0x210c096812f0d26 0xa7405781210246)) (q (w 0x232017c1ff087a 0xa12046c9751bfa 0xb742e182b503a6 0x23442e80c70da6) (w 0x164c2c485d71072 0x1b34000876902ee 0xd0c107818f03ea 0x26c2f382650cc2))) (q (q (w 0xdcc3d7802309fe 0x1b8c1c187bf0dba 0x246a000ceb506fe 0x1b841b9878b0996) (w 0x430880d70efe 0x33406d80df01aa 0x1b401787cd07de 0xa740b780d70dc2)) (q (w 0xa8c37f8213087a 0x178c20383988003 0x1dac10485a50bbe 0x2bc0db870f0eca) (w 0x39b471d8191064a 0x4b409382cf132a 0xa8c1098133025e 0x1dcc0868eb501c6))))) (q (q (q (q (w 0x1e8c1c186dd01ae 0x8c0008043070a 0x1b60718360805f 0x236093830d0d0d) (w 0xb3c4ca825b0a0e 0x4340218eb5024e 0xe0c36e829d0046 0x8c086802f00da)) (q (w 0x40ad80431d6a 0x371204dc43d0546 0xb3c087816905d6 0x18945198127011a) (w 0xbc42e806d0136 0x10c75a810d02c6 0xa8c37f800102b6 0x29d2000c43d0046))) (q (q (w 0x37c0db82f10032 0x2017c3830f3a 0x13441b740018c16 0x600082a280db) (w 0x26e021819b1d69 0xa8c308800111b9 0xf3c689818a8003 0x2cac6be844707b6)) (q (w 0x3ad42d584e30b0a 0x4071837d0a5a 0x3408b40af819a 0x191a05bc09d06ba) (w 0x248c494828f00c6 0xc0c2cd800e80c7 0xf6c5b98a5f05d6 0x16142c08b2b088e)))) (q (q (q (w 0x57c403400f82b6 0x5441298164818f 0x33ec1f7410f8b56 0x2bc46141178f82) (w 0x2be3e08023022e 0x2cb42a28b370891 0x5440a5810f0632 0x401185ab01fe)) (q (w 0x10f46fa87c10c26 0x3fe057804302b6 0x12f42088c890e69 0x8c2c0858302b2) (w 0x260c71d80c2821f 0x2cd41f180b1059e 0x82c007843107b2 0x150c36785450962))) (q (q (w 0x86c5b9810f0a42 0x43446e80e301fe 0x2bc0ad80431d6a 0x1ebc3f087c10c26) (w 0xdfc1b987730e5e 0x8c6fa800101ae 0x38c0fc400f887a 0xdc75a40af86fa)) (q (w 0x41f7837d01c6 0x8c461800f03fe 0x28cc05b40378f82 0x2cac1758d7d0aaa) (w 0x2bc15180e10b0a 0xfbc37080cd06fa 0x7fc3e0800101ae 0x8c4618037001e))))))) (q (q (q (q (q (q (w 0x14b41f740378f82 0x8c01b88c30002 0xde00781ff0f82 0x2a7415c821d1d49) (w 0x52c73f8253059e 0xdfc397815b0546 0x3ad4071867b00e6 0x8c086804303fe)) (q (w 0x17c20d40af8002 0xa8418b81e91a4e 0x52c73f82531466 0x2bc2e381b10546) (w 0x38c33d807302b6 0x10c00781ff1d6a 0x40118037021a 0x2745198e4a80bf))) (q (q (w 0x454495409d85d6 0x31c151809d1236 0x56c1c2805f16e6 0x46fa87c1006e) (w 0x1c542464001801e 0x24a456d8cea801f 0x8c415140379246 0x142475c865880bf)) (q (w 0x113471383d6813b 0x2be1c187bf0c62 0xa8a058c1bf0545 0x8cc15140b7846a) (w 0x31e11682a28187 0xa8a070c5670545 0x73c15140ff9a5e 0x45e69982a2822b)))) (q (q (q (w 0xa8a08fcd570545 0x349c15141239a22 0x4b669a82a2824f 0xa8a099ce470545) (w 0x2b415141598aa6 0x57e0ca82a2815b 0xa8a0b2c58f0545 0x52c151416983d6)) (q (w 0x5be2d482a28297 0xa8a0bbc4390545 0x941514187849a 0x23604682a2804b) (w 0x2620c5c0431d69 0x19e0ad858100ce 0x6462cc85930c59 0x64e03384f507e9))) (q (q (w 0x23620cac58d0845 0x4620cdc00103da 0x1d1442082d9085a 0x4009411986e6) (w 0x6de1d184528027 0x9742c481af07d5 0x4bc07b82d10f8a 0x1d843e689950e42)) (q (w 0xdfc39789d501c6 0x9940c883850f46 0xc207bc3830f7e 0x43e088f50002) (w 0x4be00080810063 0x5aa0c8c4ed10bd 0xabc0c885891502 0x37d40008b0f0aca))))) (q (q (q (q (w 0xe0c3df85450152 0x5c4132812f1bea 0x46415688248153 0x5ae2c489228233) (w 0x1d8402b801701ed 0x46427a87d71d6a 0xdcc3a280cf005a 0x11341bf872f13aa)) (q (w 0x5ac31686430c62 0xe0c3df88f500ba 0x4009867104ca 0x2a40b8812f1bea) (w 0x13843eb40178f82 0x15e1328088805b 0x4c01683830f7e 0x18c4316844d0c86))) (q (q (w 0x1efc132819102d6 0x5c43e088f50706 0x46fa812f002e 0x4ba016c19b002f) (w 0x17600080170126 0xe0c3df87c100ad 0x5c02e8043005a 0x21a200bc43d1bea)) (q (w 0xabc284809d0536 0x4c12280171bea 0x19c40768652805b 0x5c472886f0026) (w 0xb44788df511d6 0x15e0cd800111b2 0x213429a812b11f1 0x24244818057002e)))) (q (q (q (w 0x1b8c4ea83730fc2 0x37d406b877f06fe 0x110a02ec02d0002 0x219442f88591086) (w 0x17402b801709da 0x37d401680130ce2 0x5e00080170132 0xb648385110109)) (q (w 0x12a202bc3a7036d 0x16ec02c892b1e06 0x5040348b6480b3 0x23c1d0857d074a) (w 0x1761c187bf09c2 0x1a61d4801b0e09 0x2ec2042c34d0c81 0x23e27081390282))) (q (q (w 0x27607581c50595 0x1d3422f84990215 0x409783f509ea 0xc4086801302b6) (w 0x42114013802e 0x24aa000c0130062 0x4e48e88510b6a 0x357a00bc31d0001)) (q (w 0xd9c0fd8523018e 0x196c68e40318002 0xb3472b8be90153 0x33e00083670062) (w 0x3ae1a187f10d35 0x1624057825b067a 0xfa057c9230002 0x15240508e7706da)))))) (q (q (q (q (q (w 0x11341a884fd0a42 0xf5c31585eb07ca 0xe0c3df858906a6 0x199c048892303e2) (w 0x347425081970c86 0x2bc19a81350a46 0x2ca01fc00103e2 0x23244ac86bb1056)) (q (w 0xe72048c7cf0e8a 0x24401f8eb505a6 0x1f04492837311ea 0xbdc0fd8df5019e) (w 0x37d406780810002 0x90c1708e24807f 0xd0c2d7869b0166 0x165c2f8887d0c7a))) (q (q (w 0x41b987450bd6 0x247c3f883cc815f 0x2bc13e844b0486 0x2ef44c58217003a) (w 0xdcc3d785bb0b42 0x16241c487a71386 0xdcc04881f71246 0x20449288f5059a)) (q (w 0x33c01f87c10002 0x4f44c1403f9bea 0x2ab435b409192ea 0x23444bd897d1b7e) (w 0x1542057c3730f9e 0x248c1c487a70b12 0x7c407bc21301db 0x2ba08cc7c10217)))) (q (q (q (w 0x154389412b81da 0x1cc0a982f10146 0x7411c820d05d2 0x16845de869f0366) (w 0xdcc3d785890b76 0xe244e1837f13aa 0x760768923002e 0xf40b180559252)) (q (w 0x46410986270f82 0x235a01fcdf5007e 0x1be33b806f0166 0xac1b381e70cd5) (w 0x4f4491402b8002 0xac0f880a39256 0xfc6fa821303f6 0xaa076c0010f82))) (q (q (w 0x2a5a08cc001059a 0x28ac1a0811d0d56 0x36c03b412f8002 0x1de00a88c3123e) (w 0x3e421b889310b9 0x63c02885ed00ee 0xdcc3d7878b0146 0x4840a983ef1256)) (q (w 0x1f040768119025e 0x27541098627011a 0x1de01f8df506fe 0x2076c26f0001) (w 0x50c000411984ea 0x5c61b180008287 0x20c8c3690001 0x76400041818302))))) (q (q (q (q (w 0x4de09b8000832f 0x209ac1350001 0xccc000419b866e 0x6de19d8000835f) (w 0x20dcc33f0001 0xd0400041bb867a 0x70e19c8000837f 0x20e3c27b0001)) (q (w 0xbdc00041cf83f6 0x7561b3800083a7 0x20ecc3650001 0x9e400041eb84fe) (w 0x7ce198800083db 0x20fac36b0001 0x2ccc00041f9866a 0x7f6197800083f7))) (q (q (w 0x2022c0450001 0x2fa400041ff894a 0x82e25580008413 0x208ec11d0001) (w 0x5c3894217989a 0x8766af80008437 0x2114c4f70001 0x16dc000422d9aca)) (q (w 0x8c67068000845f 0x2119c0170e21 0x38fc00042358ae2 0x4ce0998000846f) (w 0x211dce570001 0xe1c00042438c46 0x5660ac80008493 0x2125c3f10001)))) (q (q (q (w 0x9cc000424d8a0a 0x966141800084a7 0x212ec7270001 0x57c00042618c6e) (w 0x99624e800082bf 0x2134c63d0001 0x24000426b95be 0x9be33680008013)) (q (w 0x2139c2f30001 0x5a400041cd839a 0x9d600b835482d3 0x2084c1090001) (w 0x19f400040218042 0xa6014800084f3 0x213dc2cd0001 0x804000401f803e))) (q (q (w 0x9f627c80008403 0x213fc4710001 0x1714000428387f6 0xa2e5268000850b) (w 0x20b7c16f0001 0x3a400040bb8176 0x5de0bb800081d3 0x2147c49b0001)) (q (w 0x28ac00042918592 0xa6e17d8000852b 0x20f7c1ef0001 0x151c000429f9f26) (w 0x7060e080008547 0x9b2153cac30001 0x1f440004017802e 0x1e003800084db))))))))) (q (q (q (q (q (q (q (q (w 0x132000c1bd0001 0x136c59f404d8f82 0x6ec2a483bd0d4e 0x136434141bd8a36) (w 0xfbc35780cd0a92 0x77c0de812103f2 0x18fa0dec22d054e 0x21e430c819d05a2)) (q (w 0x15bc36b88f51186 0xe7429084c3097e 0x7440de8eb5089e 0x17c41f2822d0d8a) (w 0xf5c2f585970bde 0x248c0f8858906a6 0x15c02681cf00ee 0x24743e0803f1bea))) (q (q (w 0x7c402680a30f82 0x13603b80810f82 0x67645f86971009 0xd0c47a887901b9) (w 0x17ac029822d04d2 0x542c4835307ae 0x36c1bf89d502a6 0x248c097812107de)) (q (w 0x16bc47a40dd83c2 0x18c20dec20d041e 0x36c05280a709ba 0x1440de821a814b) (w 0x5410980dd014f 0x2941bf89d502a6 0x1f04097812107de 0x3761c187bf0102)))) (q (q (q (w 0x28a0dec0510435 0x5406e8925014e 0x2941bf89d502a6 0x1efc097812107de) (w 0x1dc02687c10706 0x1dc0408df5007e 0x9d42b68eb4807f 0x28ec35d88570c86)) (q (w 0xdc2026c8c911f6 0x1de14d819704e2 0x28e213819b0d69 0x134053c11b1251) (w 0xdfc46187cf01c6 0x29a026ceb506e6 0x3ad4461891d01c6 0x1f0414e81d30146))) (q (q (w 0x3472053cdf5007e 0x37610f850903e6 0x249414785a51245 0x99c4958019002e) (w 0x1d840908a97089a 0xdcc3f080e30f9a 0xe243d3837f13aa 0x74c0518eb51186)) (q (w 0x29c14e81cf01ba 0x5e01f8df50f82 0x1cb423d867501c9 0x38410e40198272) (w 0x24a461382cf0fe2 0x29e3e780a39246 0x16c072c64306e6 0x1cb4213856d08f6))))) (q (q (q (q (w 0x11dc136405b853a 0x1cd425e822709aa 0x82c32c8773089a 0x3ad4074804d01ae) (w 0xfc6fa829d00b6 0x146a026c0170f82 0x143c245405b8202 0x1cc2bc4101835e)) (q (w 0x19bc1f380828237 0x11ec2b681390032 0x4e458387028033 0x158c25e80128107) (w 0x2ac0418137032e 0x37d414e84270032 0x20e02687c1007e 0x189c26280e3009d))) (q (q (w 0x13e75a88c303ee 0x38c3b0811b0575 0x230c08dc72f13aa 0x22fa0e8c25b01c2) (w 0x232c46b88d10ca6 0x744608811b10d6 0x6fc022834304b6 0x3ad20e8c6710372)) (q (w 0x87609081df8826 0x82c1bf8eb503a2 0x1f040268083009e 0xfc6fa829d002e) (w 0x210c42c809a802f 0x58c6bc886310ba 0x264021862701d2 0x13600b810d007e)))) (q (q (q (w 0x5c026808d0131 0x5ac3184017807e 0x2a5c096844d04b6 0xd400281d30c72) (w 0xb1201fc3830f7e 0x3341f7404d8a46 0x66c0fc804d009f 0x73c492803f0242)) (q (w 0x2492041c035038a 0x3dac048403f807e 0xf400989250582 0x20c01f819b025a) (w 0xd40f883730fc2 0x37d43e0891d039a 0x184253403f802e 0x4b417e811f1aee))) (q (q (w 0x7d40034083806a 0x24941f082c0800f 0x1c05a803d0026 0x6dc09683430106) (w 0xd41b987e10046 0xb3c34d8b0e8107 0x34c22682cb0c62 0x6e431c8a970686)) (q (w 0xe0c3df802303ee 0x58e2ba82e8823f 0xdfc4ea807302a5 0x8e40ee802c82d7) (w 0x1d140b582e902c6 0xedc16041d186e6 0xf4009802d01e6 0xba40b182cb0472)))))) (q (q (q (q (q (w 0x6bc0e882cf1b5a 0x96c076811f0242 0xc00281c50106 0x73448e8023006a) (w 0x37d400b803f0f82 0xbfc11581088027 0x39341548d5c807f 0x4d40ac86c505ea)) (q (w 0xfc0e782a30536 0x1792041c0170026 0x3ce01188750ad6 0x1c0c38061098d) (w 0x7040e2812d0246 0x4d41a1803f01e6 0x1f040db81bf02d2 0x3ce00b80130106))) (q (q (w 0xb3c084c5d90211 0x9b41a188f50d36 0x8bc3e080230372 0x1abc2ad411f807e) (w 0x148411c822303ba 0x1840b5856f05d2 0x57c0e28187059e 0x48409b81af053e)) (q (w 0x8c1b98745023e 0x8bc01080830f82 0x5c009803f01e6 0xba2079c7c1123a) (w 0x68411081c50052 0x16cc0b483750053 0x71c0ff861d046a 0xa74009808301e6)))) (q (q (q (w 0x20400b80231bea 0x23ea009c0170046 0x1cd200bca3b0d36 0x25d2041ceb505a6) (w 0x14ec4bb40f38f7a 0x6da08fc0f30c8a 0x46425041638686 0xa6a0b5c1f30233)) (q (w 0x23d208cc1cf0232 0x4640dd40eb81d6 0x1f046fa80cf01d6 0x46400280a88233) (w 0x33c07581bb039e 0x33c1cb87c11bea 0x3aa08cc7c11bea 0x33c08c81b90102))) (q (q (w 0x1b12075c7c11bea 0x235a08cc3030612 0xda0c3c8cf027a 0x72a01bc3830f7e) (w 0x20c26284551dde 0x3da041c0430316 0x7760f887c11bea 0x37d400e41ff81d6)) (q (w 0x84c313808303ee 0x7dc6fa80d70ee6 0xd0c0dc401d8f82 0x72037c06f0107) (w 0x7600980eb03fe 0xfbc02980db0e49 0x1e9424b8bf502ae 0x24040bc884d005e))))) (q (q (q (q (w 0x275445f88f910e6 0x1dfc1b9878b06fe 0x1fe410a402f81ae 0x21ac46588c71092) (w 0x1d3c1a1802f0166 0x190c053402f86fe 0x8a40728d1c80a7 0x6040ea828b0506)) (q (w 0x14c68f40e5839e 0x8a412c81bb034e 0xdcc0728181005e 0x24a43e0801d0026) (w 0x7407283970f82 0x14e3e0891d0f82 0x85c040802f03ed 0x5c02981b90026))) (q (q (w 0x85c0dc83430102 0x34ec050401780a6 0x14e40f9838f0ca2 0xa740e78283018a) (w 0x313c28540538302 0x100436c40e583e6 0x246c188892507d2 0x33406d84b90772)) (q (w 0xcac0c684bd099a 0x1cbc16d87230a26 0x4406b877f06fe 0x230c494806d123e) (w 0x23d407281bb04b6 0x19d4226825500a6 0x3c75a827f0536 0xdcc3c5829d003a)))) (q (q (q (w 0x1f0400980170302 0x434031818a8023 0xa0c32b86c480a7 0x56c0298397039e) (w 0x741b987cf0022 0x332403040118f82 0x34ec13280a10ade 0x1f0400b801303f6)) (q (w 0x1a6a00bc011052a 0x5c00ec8f505b6 0xd0c0fb87c11186 0x1a1a00bc0110372) (w 0xa540fd816d020a 0x1f040088017072e 0x1682008c7c1123a 0x3ad401b817f0566))) (q (q (w 0x244461800f07de 0x4409080310426 0xe244e183730f16 0x6040f887c10026) (w 0x190c29086b0802f 0x185c30c824f0dbe 0xb6c2f583730f9e 0x230c49480318252)) (q (w 0x5c095846f11ea 0x440f8818103f2 0x33c02a40178f82 0x1f046fa80170426) (w 0x82405481b6806f 0x24a413d802f00a7 0x4c3e08df5002e 0x83c1c04017806e))))))) (q (q (q (q (q (q (w 0x144052821b041a 0x23d41f7815301be 0xdc00b88c30256 0x1d3c4ea87bf1bea) (w 0x44090837f0706 0x29c11d40178f82 0x9fc31280111732 0x190c6fa8373053a)) (q (w 0x4c074801b04d6 0x178200bc7c1002e 0xc406d828d0992 0xdcc14083890f4e) (w 0x8f40de4031802a 0x5409480db0062 0x27541f781531186 0x249401788f506fe))) (q (q (w 0x37d43e080171252 0x5e00980110242 0x16ec4c581831255 0x37c06d83891386) (w 0x60c4c1402f87de 0x37c06d802f112e 0x3ad40bf892507de 0x1e2c00b88c3001e)) (q (w 0x4840098df506e6 0x246a007c7c10022 0x26c491401188aa 0x1e9c49585ed051a) (w 0x24a426284ad0712 0xdcc3e78df508a2 0x4341cb80e90316 0x189c3e0800f0086)))) (q (q (q (w 0xbc4071819c801f 0x85c0e7802a802f 0xc61fb891a805f 0x13a4088852910a1) (w 0x3544614037905a 0xc4073891b006e 0xed201bc37f13aa 0x275401b8eb50062)) (q (w 0x4c00787c106fe 0x12d466a82028063 0x8cc2df8026806f 0x162410782970c96) (w 0x3ce4492857b0aee 0x37d448f84331246 0xe244e183730fc2 0x9e09885270482))) (q (q (w 0x3c018808d0101 0x19fc25d400f8c4e 0x3ea018c0d30972 0xc447a891905a6) (w 0x162443c8bbd075a 0x247c1c489c30046 0x24a44918035000a 0x8c1cb89251236)) (q (w 0x1f046fa800f0026 0x3c0e687c1123a 0xd0c09081c28063 0x1474721403583e2) (w 0x281c0d181a10602 0xda02ac03f0bca 0xa6a030c3ef019a 0x6fa031c1cf0546))))) (q (q (q (q (w 0x33401083ef0242 0xdc04f80d880db 0x1c0af826d05d2 0xc0e081c500fe) (w 0xfc031806d086a 0x7d409940079bea 0x180c0038037801a 0x96c0444007807e)) (q (w 0x2c0fa81b70103 0x23d2046c3830f7e 0xc0413681210e0e 0x23402a815f0382) (w 0x1b41bf89d50046 0x37d401f803700c6 0x1e00386031236 0x3dc03a80f9004d))) (q (q (w 0x1ebc24f892b1e72 0x9e491891b06e6 0x96c2bd80350fc5 0x2464044871501ee) (w 0x246c3f0877f0f7e 0xdcc06b8383004e 0x37d43e08013000e 0xe5c48e800f0062)) (q (w 0x73400780230f82 0x73c06e4007801e 0x604196829a801f 0x9e6fa812e8027) (w 0xd42018c11d0026 0x3dc2a2863b1772 0x11ac3b98735097a 0xa6c54b80d7089a)))) (q (q (q (w 0x3ad408e81f10302 0x9c00387c10062 0x183428d40278f82 0x118c07b80318a8a) (w 0x7c40c08a970c72 0x1f04013800504f2 0x1462013c007023a 0x5ba01ac54104ae)) (q (w 0x2e6c194829d0462 0x4e439583c1028e 0x1da01bc007006a 0x1e4c5b2405583a6) (w 0x1d62a283c10496 0x1dcc08d8d6d0e69 0x38dc75a80d706fe 0x384005c00b00ef))) (q (q (w 0xa5401b87c103f6 0x1140cc844d04b6 0x37d414e8055037e 0x1d40b28007004e) (w 0x1540df80450332 0x9c0f78df5053a 0x7ec005408d800e 0x1cc02f8079002e)) (q (w 0xdc75a844d011a 0xa540f783430f82 0x6fc022819904b6 0x9c6fa829d00aa) (w 0x1d46278189000e 0x15402281bf0332 0xa74003803503de 0x1cd2005c0271bea)))))) (q (q (q (q (q (w 0x15f406b84bd0ee6 0x151428d83fd0822 0x15f200bca97089a 0x99a02fc51b029e) (w 0x23140f48033075a 0x3ad471b838f0116 0x265416d88f48067 0x3ad41bf872f1186)) (q (w 0x96c01980759252 0x31c06182590376 0xd400b80e5016e 0x113401b8eb5000e) (w 0x37d40058003152e 0x1aa200bc0270f82 0x139a019c54500b6 0xa540fd80c500ee))) (q (q (w 0x96c03a81bf04b6 0x2a5c2268017037e 0xdc6fa800b0006 0x2e00380270f82) (w 0xb0a00bc1f30941 0x23d402dc47f035a 0x1d140dd828b0686 0xa6c0b5807786e6)) (q (w 0x22e0e780071bea 0x1403b862f0151 0x1c6fa87c10116 0x14c43454077839e) (w 0x22e06b86e101e2 0x25144a6813d128d 0x2461be8848811b 0x37d43e080770215)))) (q (q (q (w 0x3c4045809080ef 0xaea045c0d70dc2 0x6fc12d88c30a5a 0x45c17483950366) (w 0x32048c37f0e5e 0x1a043328279052a 0x332404540918122 0x9e414a8087001a)) (q (w 0x24403981fb023a 0x21c0028278810f 0x1c03b80878f82 0x1d1402d408b8016) (w 0x24647a805b86e6 0x1dc0dc809b8686 0x27e3e0808b000e 0x22c04f806f015d))) (q (q (w 0x7dc6fa83730e8a 0x190c051406f80ee 0xa2c12687c104fe 0xdcc3e7829d01d2) (w 0x1b143328e370302 0x1de00381cf0506 0xb3c461852d0655 0x96c0f98299071e)) (q (w 0x199403b87c10a72 0x1bc00382830d8a 0x1de0c0829d039e 0x23e445f88771099) (w 0xd0c13f8eb500b6 0x35c37081ef0536 0x27e0a182368117 0x2f418a80390309))))) (q (q (q (q (w 0xe8420c84e30b96 0x26c3578d211772 0x96c03a40398036 0x1f0401c80758b9a) (w 0x1dc04580b1000a 0x1c0058181053a 0x73c037809f0d8a 0xfb40724039818e)) (q (w 0x74c0f781970117 0x286627817a813f 0x1dfc48d83591255 0x27c33a844d01ae) (w 0x60414e80390f82 0x1d2051c00b00de 0x28c0028181053a 0x1dc14e806f013e))) (q (q (w 0x60400587c10072 0x1d8435c8eee8073 0x1b8475a82f102a6 0x85c048407581ae) (w 0xb7c19540778686 0x38dc41288c301ea 0x96c14a81fb04ca 0x2cc47a409f837e)) (q (w 0x3ad404f801c8147 0xd0c461837f0236 0x27e0df825b0372 0x230c04f80e10039) (w 0x1f0414a8045000e 0x1dc0df81b90686 0x6e40fb800b000e 0x2e03780390f82)))) (q (q (q (w 0x3ca00ec18711a1 0x138c31588250d3a 0x2ee422684bd03c2 0x190c139831b197e) (w 0x1efc2a28d1d0d5e 0x1c01cc0f70706 0x2c0fc81cf03e2 0x10aa037c1810f82)) (q (w 0x69c0234077817e 0x12840d882ab00ee 0x11e2718d1d0a46 0x138c2798ef51b55) (w 0x3ad402380f680ef 0x33406b86e1076a 0x4841f788c306fa 0x73c0fc87c100de))) (q (q (w 0x2c00381f10302 0x16e02d88be808f 0xd0c00387c10121 0x1514206823b036e) (w 0x2c0238135000e 0x7940b88e4a80df 0xd0c49480b3016a 0xdf475a84e30123)) (q (w 0x1bac468409f8f9a 0x2be417440a791aa 0x3ad427181a10442 0x29c3e6837d013e) (w 0x3340a980730686 0x51431980c8813f 0x83c10880a70292 0x144366821b0de2)))))))) (q (q (q (q (q (q (w 0x6ac1448039031e 0x29400a809f04d2 0x484003815307de 0x1bdc3a28135026e) (w 0x1efc06b86e106e6 0x11c6fa87c10706 0x56005806f007a 0xd0c0ea80a300b5)) (q (w 0x24a41b98745000e 0x11c003817700a6 0x2d201cc7c11bea 0xd0c04880b303b2) (w 0x18a425a40519252 0x138c03b80510412 0xfbc75a80cd06fa 0x48400383b51186))) (q (q (w 0xdcc3a280470016 0x1f046fa80d70dc2 0x2d7a00ac039002a 0x15143578173082a) (w 0x4e42138019169e 0x37d414e821d026e 0x1c00580150f82 0x74c13f813a8033)) (q (w 0x6400a829d03be 0x2c09087c11bea 0x3bd413b80fe8073 0x146129826b008f) (w 0x1ab202dc09b036d 0x14402d81af008e 0xfbc066827f0036 0x2840db40478242)))) (q (q (q (w 0xf44189811680a3 0x50c77a80cb0786 0xdf4149840300a2 0x1cc02388c301ea) (w 0x1c1f78153019a 0x2c09080d70dc2 0x9fc3e080190072 0x77c00a8df5053a)) (q (w 0x2e00581210f82 0x4640f4809516e5 0x1c41ca8b1f001a 0x150c05b80c70c72) (w 0x4bc1d5811d039e 0x3a43bb804302b6 0x1dfc0058043000e 0x366fa87c101ae))) (q (q (w 0x560ad81950b09 0x81425e806701ed 0x62c00388f501c6 0x1f041c1800b021a) (w 0x66013800d1bea 0x5dc029804904f9 0x346fa800b000e 0x248a00cc01903e2)) (q (w 0x64013c8f500b2 0x340fb87c11bea 0x7e40638392801b 0xa8409383168033) (w 0xe60a585f90b56 0x2dcc0ae8521021d 0x1dcc01e80190072 0x38c33d807301ae))))) (q (q (q (q (w 0x3a40ad810d0316 0x1f04003800b0086 0x1c6a006c00d0242 0x10c42ae8c2d04be) (w 0x16143228ab10a42 0x12f4260892b0b02 0x24a400881cb0906 0x1c07480e3001a)) (q (w 0x4340c5804302b6 0x1f843e787af0016 0x1f041c187bf06e6 0x12f40338026801b) (w 0x24c00889290e6a 0x1c06b8773001a 0x37d43e0800b0316 0x10c07480e4801b))) (q (q (w 0x102008c15b0402 0x139c32b8b730b1a 0xeac2a18011037e 0x8040ec8283006a) (w 0x22c0df401182b6 0xe54167832b04b6 0x44132866501c6 0xa0c10080e903b2)) (q (w 0x62c021815b000e 0x2c0868099053a 0x67a008c00d1bea 0x17e423b8263035e) (w 0x11dc19440198096 0x35c3b9810f0a82 0x3a43e0829d0316 0x10c6fa800d0032)))) (q (q (q (w 0x44005800702b6 0xe44152817a8033 0x56c0cd81f903c6 0x94477a8116804f) (w 0x1a0408a40358296 0x3bd45b9865704ca 0x1cc0138285006a 0x35c37080e302aa)) (q (w 0x62c0ad80070032 0x37d414e800b021a 0x2640088121001a 0x1b12005c00b001a) (w 0x360e7829107e6 0x73c3e0802b01ed 0x466fa800b03e2 0x37d400887c1025d))) (q (q (w 0x217409e885e8023 0x14b41f7812510ca 0x34015808d003a 0x2c00381f1039e) (w 0x1c6fa8011010e 0x5ec32182068023 0x1b140f3834303e6 0x37d43e08283039e)) (q (w 0x3a841744019848a 0x1cbc17880731186 0x13945ef401d86fe 0xdf400e40278272) (w 0x6fc12d80e11186 0xbc0be8019008a 0x2c00882830f82 0x14b40124011800e)))))) (q (q (q (q (w 0xfbc0ef80cd06fa 0x48400387c11186 0x1962008c00b0022 0x158a00cc5090202) (w 0x1cd475a401d89c2 0x3da012c4bd09c2 0x17c09781f10a8a 0x1dcc54b844d004a)) (q (w 0x1f046fa811d01ae 0x2ee2015c0070016 0xbe139806b01a2 0x7e40178ddb01ed) (w 0xac3e08df503e2 0x6d2017c0070016 0x2c3c49183810b12 0x8745d8805d0b1a))) (q (q (w 0x151402b837f0e9e 0x37d40bb80530686 0x2c008802b0f82 0xe6a017c02f000e) (w 0x143c2318bb1074a 0xfbc27080cd096a 0x1f04017812103be 0xae015800b000e)) (q (w 0xbe22b84750281 0x1c418380970309 0xe841e983d50d1e 0xd7c01786b30392) (w 0x138466a80b7018e 0x5d468e403582ee 0x21dc40740398376 0x20b410c82470362)))) (q (q (w 0xe41a186bd0b5e 0x230c47a80351d6a 0x37d406b86e10016 0x5dc3e0802b0022) (w 0xb5201ac11d000e 0x1d411c814d0236 0x3ad411f85af03be 0x2e406083430206)) (w 0x9e40df81b904b6 0xdfc003800b006a 0x446fa88a31552 0x1ac7c10056))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12282126450),(3,1884384),(4,1053962723153600659),(5,16644882614),(6,136902151069856),(7,9335174026262276825202),(8,126456790695968),(9,66196621651688184240750726),(10,1013428677642813473),(11,626472621913105498954620297331),(12,9335174021863760420978),(13,995415378846400626),(14,9187491979034467819634),(15,139103321907373),(16,136901480046743),(17,1581239),(18,103372345069028728789975122),(19,616563661100768457776327753842),(20,57128497264338410023239794),(21,1035948323033210912),(22,623996741834759925529190072370),(23,569518312498405754068289568883),(24,5132063715993516147978562578890867),(25,9335151508264073257114),(26,9335088429277222166560),(27,9150621008885185724530),(30,138555109040156),(31,16711606441),(33,1761313),(34,93468824330354),(38,42041865983692434746237959704195285107),(39,10133700634),(40,76171477238712273909137522),(42,1017933923785687154),(47,579423948580465091055545696394),(48,42041886256207586244924183872834633754),(49,136901479981202),(52,616563661100763954176700063858),(53,130305953980587),(54,1121496923938938912),(58,981902378725015566),(60,9731956875),(61,14020088504802727174173),(62,9731956871),(63,981902925864427635),(64,916146359718113035518802813043),(65,11409768509),(66,626472924144767593486627815538),(68,916146359718113035518802288690),(69,76171477238699629525426290),(71,616563661100772963575582539890),(73,123709756538913),(76,12885835809),(78,101167351931015),(85,1121520566727778418),(86,7932924208294927843466),(90,76171477274730071583096892),(93,1017933376915955826),(97,1400999),(99,1450155),(107,428),(112,869293696142942354),(116,16980295873),(118,12282405043),(120,157232310435854),(123,9298212981920081272874),(132,76171514150199427010551923),(137,68726658138172),(141,130872713992857323024302112),(143,76171477274750962438660195),(145,100617260572807),(150,118209782366343),(154,14698111123),(155,14698111115),(156,120410953375858),(159,1572928),(160,8486475169637500330190),(168,9187491979032991629457),(169,157232310468622),(172,103366375194758),(177,11946770493),(178,623979815212862174161636802694),(180,14698299531),(190,1121520015226642546),(197,704545),(200,16980091061),(201,1139547610023460897),(203,98415552807026),(205,12013887643),(206,7084369458605513424928),(210,1441253589946597408),(212,1117027411990839411),(215,12685041819),(216,139103321661585),(219,12617924778),(220,12617859226),(221,12617924762),(223,11946770586),(225,103366039781530),(226,12282290311),(227,12282388594),(229,8043708220888427716630),(231,1417387),(232,22655884878908906167765614239523564069641888464922),(233,1400971),(237,100617193595030),(238,138553901539443),(239,963883582169022490),(245,12013690994),(246,12282388627),(247,103364428873842),(249,12685041835),(251,2031736),(252,12684976283),(253,106114483306650),(254,100616455241842),(261,136904365744242),(271,139104933027954),(274,62871116281949231200190600),(275,1139547609688113266),(277,12282306727),(279,100617327837352),(282,103366375325810),(283,139100369076378),(287,7505070978810781986962331767668786),(289,9298276030114297864306),(290,227),(292,76171477045021203363840114),(302,1135012671294685338),(304,100616723710066),(306,119858848432296),(311,103366375194738),(315,134704335839346),(318,139100905734177),(323,9664208929),(328,136902151151776),(329,1013428126947156118),(330,12148097178),(333,11476811910),(334,15705358563),(335,100617327558790),(353,1441187618913452064),(355,100617260679225),(362,981884777949036566),(372,96768433111182),(374,614054529363309102598229131288),(387,1121498023584948377),(389,8154442781860782784658),(391,9298280537014675341427),(422,1139539363686424690),(423,9187491979034468393074),(431,8043753311868605218931),(440,124258908258418),(441,413),(447,432),(449,420),(480,1139534415481421978),(494,9335106467319594090611),(497,940945658153457411926331719760),(499,124259646742642),(502,124259109585010),(503,2147696662),(505,136902151053472),(506,12886147105),(511,119859652853787),(531,1017933926738837618),(535,579422437386274564424498511987),(538,569518312461471699435135221875),(542,231),(555,981902930294153331),(557,9003029041347177382002),(562,9335169523761758806131),(564,9187577553475373555912),(569,136904298930380),(572,97311141625888),(586,8486488680436583743642),(592,76473708729631534216478835),(601,9298280537015010918515),(619,63779392602162),(623,138551351017505),(644,1139547610090455154),(651,7969961829223347151000),(679,8302030246898474532978),(684,1121514516997619865),(709,986406526230118514),(710,123709286916241),(719,68727262240860),(725,123709756219537),(727,35738154827808),(728,1139534962821079154),(748,76171514150199426742018163),(754,828762946549137542),(765,124255217016946),(769,1139547610358931637),(770,130307833036972),(794,517964540790104090),(796,579422134970316159343226077299),(812,1139547610090717298),(827,563016481593188412),(840,8080637785666051260531),(845,35738154893344),(857,75264118786712700137881800),(864,981883686357368987),(866,98967590625448),(867,343),(871,123709890977992),(880,3514655),(890,98967590600871),(892,1121520016233693344),(894,68726658039856),(916,74962034455346687356141628),(919,3547447),(935,3547457),(953,3514711),(955,12766281925974237495411),(959,3514715),(969,136355885244595),(980,1049465171444301974),(991,3449203),(992,207),(1042,1245208),(1083,10551947485560401297437),(1111,128655746220065),(1122,117659959230487),(1255,100617260548153),(1258,3547423),(1263,101167352135703),(1274,118211527385238),(1355,8634062630277010899082),(1411,120410617782426),(1429,123709555318944),(1451,1013430876196315281),(1465,10201727009),(1490,62870636635062723996123271),(1496,1121520017039089872),(1500,130307229155533),(1509,1121530462131069129),(1534,101167352135815),(1540,65289927314005958895804552),(1544,1135012671898673329),(1599,75263786704774878870053000),(1697,9298172442927037055136),(1767,119857170538634),(1770,968375087236792473),(1773,1139540463198101692),(1786,235),(1882,1753174),(1895,101167352037399),(1902,1121515067961442473),(1914,14631002247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x504017849308d1 0xd7a017c4e108ae 0x2ec41d184b307a6 0xbe270802f0d66) (w 0x96c1a184790235 0x7c41bf81bf0372 0x3ad447a88c301ee 0x2c3e08035005e)) (q (w 0xac0088df5000e 0x4842708060806b 0x2c00387c103be 0xe601a81210056) (w 0xe43e0802f03bd 0x2c00380350242 0x64019402b8056 0x661228df5043e))) (q (q (w 0x153c37c81070a2d 0x4e42c58427004e 0x9e04784e1069e 0x5a422382771795) (w 0x146428d805f0822 0x7ba017cdf50f82 0xc0e9806502ca 0x1a2413b851f152e)) (q (w 0xbc367825d07b2 0x82c6fa87c10b1a 0xe00c82450156 0x31c36280711749) (w 0x9140e781d300aa 0x304401d8224805f 0xbc0dc816506ea 0x1f40cb402f84ba)))) (q (q (q (w 0xbe12e802f00f2 0x73c1838edd0d89 0xdfc08d819c806b 0x6e4608834304b6) (w 0x9740178185006a 0x15f42c285430d9e 0x6410580110006 0x1f0412280271d6a)) (q (w 0xe003800b0056 0x2c1c22686c70049 0x2c3e0800308e6 0x23c0ef4003800e) (w 0x65c00e81de8033 0x48400c850f06e2 0xc09b82450f82 0xe003800b0056))) (q (q (w 0xd3411380450615 0x37d43e0800f0cb2 0x2f2c234400f848a 0x6413b825c8033) (w 0x6600d8bb10282 0x1b8448d887710a1 0x77c0a682d501ae 0x3c00c8eb500ea)) (q (w 0x1f04122820b0006 0x1c00580110056 0x167c16c883a801f 0x246c12d8503056e) (w 0x24ac1b881df05aa 0x1dcc3978025089a 0x35c1bf864311ea 0x13d4042845b118a))))) (q (q (q (q (w 0xf0a00cc4e109d6 0x2ec425c89f51dea 0x77c1f7801b019a 0xc00c800f0242) (w 0xac3e08df5048a 0xe003800b0022 0x111400a8c7f16e5 0x1604367854107b6)) (q (w 0x2dca007c15b0b0a 0x11cc36783f516ae 0x3e00784f109ea 0xfcc00681fb04c9) (w 0xdec089400d8522 0x23d445784df0dfa 0xf8c4a340118326 0x3409086351256))) (q (q (w 0x62c021801101d2 0x160429085850862 0xdcc3f087af02b6 0x3c3e08df5001b) (w 0x46003800b0006 0x13d446287c10395 0x2c008800f097a 0xc021818b000e)) (q (w 0x5440be8b728023 0x155200ac15b0132 0x56c2c08b2b07ce 0x91400a8043010a) (w 0xe5200cc0071bea 0xdc40f583f501c2 0x9422d844d0d0a 0x1dcc00c84eb09ea)))) (q (q (q (w 0x914105801501ae 0x56c02180110f82 0xe003800b0006 0xb3c1738dd51049) (w 0x70c1a180b50d36 0xaf42ec400b8046 0x18c408f84d68023 0x2a5c096844d04b6)) (q (w 0x1c0e980130062 0xdc1c187bf092a 0xf5460440138006 0x3bc27182930786) (w 0xb3c1738825013a 0x96c019802d0d36 0xa540df83430352 0x125400981f70372))) (q (q (w 0x8c0038043006e 0x48c27d40138006 0xe840f98055002b 0xff424786af08ca) (w 0x151428d805f00d6 0x4c14e8003000e 0x205a00cc1d3152e 0x16ac176881d0cee)) (q (w 0x13ec02f401b81fa 0x1ec394401d8d9e 0xe8421785211256 0xf4144801b003a) (w 0x91c162822b0d8a 0x16bc16781d7047a 0x1f8415780070d36 0xa7c0e7801306e6)))))) (q (q (q (q (q (w 0x2a5c14d846b0012 0x5641a180b503a6 0x15400c80030046 0x8c0038093053a) (w 0x266fa87c10006 0x2400286390485 0xa7400181d30032 0x166fa87c10026)) (q (w 0x261e087930065 0x6c42086771075 0xb9c170823d048e 0x24c34d85af05ca) (w 0x6fc1a18009016a 0x1413081f70372 0x37d401182af000e 0x5c0e340058006))) (q (q (w 0xb1c34d400981da 0x9f40d882868027 0x8ac47a8013002f 0x6ec11b83430d8a) (w 0xc01180070012 0x260e78df50f82 0x22c137401983ba 0xa740018019038e)) (q (w 0xffa004c0091bea 0x1cc17482390b5e 0x3341a180f107de 0x6e02180230033) (w 0x10d40ed807f05d1 0xb2a00dc22b0036 0x8c34d82cf0032 0x661a1837f13aa)))) (q (q (q (w 0x6400bc017000d 0x8bc115801b047e 0x6e40df825b03da 0x140118007003e) (w 0xe0c3df837f13aa 0x1f04001800904c2 0x3bc21a40199bea 0xb3c1738825013a)) (q (w 0x76041869a8037 0x10c00581ed0036 0x8c13088f503ee 0x2c04081be8017) (w 0x9841c187bf0032 0x37d43e080050012 0x180c07b40058006 0x73c03186c50002))) (q (q (w 0xc01f8df503e2 0x12543d4830e8003 0x44174400989c2 0x24348863900ca) (w 0x84117801f0442 0xfc0dc81bf03da 0x8bc0df400984c2 0x13d440f400b803e)) (q (w 0x1c006816702c2 0xb3c00e400d9bea 0x23d400681bf0212 0x413080090016) (w 0x8c0038005007e 0x166fa87c10006 0xe841d380151771 0x376c14d8605025a))))) (q (q (q (q (w 0x73c6fa8003026a 0x1c00281f90336 0x373c061804c8013 0x37d4001819b03a6) (w 0x2400281f9039e 0x2ec06180ac8017 0xa7400180090016 0x140cd81d31bea)) (q (w 0x2e11c81a48013 0x922008c00903b9 0x2400882430bf6 0x74c6fa829d0006) (w 0x2ff42f24009800a 0xd0c47a82c3059e 0x1d3c0048023036e 0x4dc09a800306fe))) (q (q (w 0x6bc2504011800a 0x1f04008401581da 0x7c00a83dd02b6 0xc6fa8005000e) (w 0x8c00988f48023 0x4c00b88f48027 0x44360822b0f82 0x540db83430322)) (q (w 0x37d400480050046 0x460038003003e 0x1bd2009c04f03f9 0x16c404c80130456) (w 0x8c003801f0022 0xc0028121053a 0x277c1f740119bea 0xdfc3a782c3059e)))) (q (q (q (w 0x24002812102c6 0xc01187c111ea 0x4c0b0803c8027 0x4401187c111ea) (w 0x3b3c1f740138006 0x7140e882cf002b 0x2c17440178046 0x1cc1bf874f002a)) (q (w 0x2e06b86e102a6 0xa7c09b84350eed 0x4841f780cd002e 0x3b406b877f0012) (w 0x1f0400281af03da 0x37d4008801304b6 0x24c04440158006 0x96c3e080150086))) (q (q (w 0x1c1c187bf0026 0x4e6fa80030046 0x4c0e383ed00a1 0x37d414e80030022) (w 0x1f0400040098012 0x1b44e740018012 0x8c1a188f50d36 0x1f0400180090002)) (q (w 0x23d2008c001036e 0x443e0800f001a 0x240018023000e 0x4e01482348023) (w 0x156403481851a85 0x4c0b480bb09c2 0xfb42fd87c106ea 0x4411a820b0a12))))))) (q (q (w 0x146fa829d0046 0x40018009000e 0x3c005813e8023 0x1400081210046) (w 0x8bc00f8109057a 0x1c00481c7007e 0x2a007c0110006 0xaf400788f5001a)) (q (w 0x8bc3e0801f0212 0x8c0008011038e 0xfc00380050242 0x21e80030012) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h39 h56 h59 h61 h78 h79 h95 h97 h119 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z1905,Z2799⟩,⟨⟨Z336,Z3998,Z336,Z336⟩,Z1282,(R u34 Z2125 34),Z3111⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,Z1430,Z2281,Z3462⟩,⟨⟨Z822,Z4166,Z822,Z822⟩,(R Z1630 u31 31),(R (R Z2484 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨(R u1 Z408 1),(R Z4018 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1325 82),Z2172,(R Z3200 u61 61)⟩,⟨⟨Z618,(R Z4107 u39 39),Z618,Z618⟩,Z1453,Z2329,Z3547⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3801⟩⟩,⟨⟨⟨Z186,Z3939,Z186,Z186⟩,Z1199,Z2046,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1375,Z2226,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R Z670 u79 79),Z4125,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1499 u95 95) u125 125),Z2356,Z3604⟩,⟨Z951,(R Z1793 u97 97),(R u56 Z2664 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3958 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1242,Z2089,Z2998⟩,⟨⟨(R u15 Z530 15),Z4055,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1407,Z2255,Z3337⟩,⟨⟨(R u15 Z780 15),Z4143,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1521,(R u63 (R u15 Z2398 15) 63),Z3651⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,(R u34 Z1916 34),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z350 u79 79),Z4004,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1288,(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z598,Z4078,Z598,Z598⟩,Z1437,(R Z2300 u61 61),Z3467⟩,⟨(R (R Z826 u78 78) u79 79),Z1646,Z2499,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,(R u119 Z1990 119),Z2932⟩,⟨⟨(R u1 Z423 1),(R Z4023 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z627,(R Z4112 u39 39),Z627,Z627⟩,(R (R Z1469 u31 31) u61 61),Z2333,Z3572⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3944 u78 78),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1203 u23 23),(R Z2061 u120 120),Z2969⟩,⟨⟨(R Z483 u2 2),Z4041,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1390 u95 95) u123 123),Z2231,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z695,Z4130,Z695,Z695⟩,Z1503,Z2363,Z3616⟩,⟨Z963,(R u34 Z1801 34),Z2693,Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3982 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1254,Z2096,Z3013⟩,⟨⟨Z542,Z4059,Z542,Z542⟩,Z1414,Z2259,Z3385⟩,⟨⟨(R u15 Z784 15),Z4149,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1533,Z2450,Z3703⟩,⟨(R u82 Z1010 82),Z1872,(R Z2751 u125 125),Z3877⟩⟩⟩,⟨⟨⟨⟨Z88,Z3909,Z88,Z88⟩,(R u18 Z1082 18),(R u98 Z1932 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z386,Z4008,Z386,Z386⟩,(R u18 Z1299 18),(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨⟨Z610,Z4091,Z610,Z610⟩,Z1441,Z2311,Z3493⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1655 u95 95) u128 128),(R Z2539 u97 97),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1165 119),Z2011,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),(R Z4027 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,(R (R Z2217 u111 111) u123 123),(R Z3228 u125 125)⟩,⟨⟨(R u15 Z633 15),Z4116,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1478,Z2342,Z3582⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,Z2623,Z3827⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3949 u39 39) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1214,Z2067,Z2978⟩,⟨⟨Z516,Z4045,Z516,Z516⟩,Z1395,Z2240,Z3321⟩,⟨⟨(R u15 Z746 15),Z4134,(R u15 Z746 15),(R u15 Z746 15)⟩,Z1509,(R Z2378 u78 78),Z3620⟩,⟨Z970,(R u98 Z1827 98),(R Z2699 u120 120),Z3859⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z3986,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1264,Z2106,Z3071⟩,⟨⟨Z554,Z4064,Z554,Z554⟩,Z1421,Z2266,Z3412⟩,⟨⟨Z789,Z4153,Z789,Z789⟩,(R Z1547 u78 78),Z2459,Z3719⟩,⟨Z1023,Z1887,(R u56 Z2757 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3915,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R u56 Z2875 56)⟩,⟨⟨Z403,Z4014,Z403,Z403⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3196⟩,⟨⟨Z614,(R Z4103 u39 39),Z614,Z614⟩,Z1445,(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3784⟩⟩,⟨⟨⟨Z173,Z3934,Z173,Z173⟩,Z1182,(R u56 Z2030 56),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4032 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z4121,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,(R Z1494 u95 95),Z2348,Z3591⟩,⟨(R Z938 u23 23),Z1781,Z2647,Z3831⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3953 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1231 u120 120),Z2080,Z2992⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,Z1400,Z2250,Z3327⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4139,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1514,(R u63 Z2385 63),Z3637⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),Z2710,Z3863⟩⟩,⟨⟨⟨Z329,(R Z3993 u39 39),Z329,Z329⟩,Z1273,(R Z2114 u97 97),(R Z3092 u59 59)⟩,⟨⟨(R Z561 u79 79),Z4069,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1426,Z2271,Z3452⟩,⟨⟨Z795,Z4159,Z795,Z795⟩,Z1617,Z2476,Z3733⟩,⟨(R Z1046 u23 23),(R Z1899 u97 97),(R u56 Z2769 56),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3900 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u34 Z1906 34),(R Z2800 u120 120)⟩,⟨⟨Z342,Z3999,Z342,Z342⟩,Z1283,(R u34 Z2128 34),Z3112⟩,⟨⟨Z590,Z4074,Z590,Z590⟩,Z1432,Z2283,Z3463⟩,⟨⟨Z823,Z4167,Z823,Z823⟩,(R Z1631 u31 31),(R (R Z2485 u111 111) u128 128),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z1955,(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨(R u1 Z417 1),(R Z4019 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2179,(R Z3201 u61 61)⟩,⟨⟨(R u15 Z621 15),(R Z4108 u39 39),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1455,Z2330,Z3553⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2597,Z3803⟩⟩,⟨⟨⟨Z187,(R Z3941 u78 78),Z187,Z187⟩,(R u56 Z1200 56),Z2052,Z2965⟩,⟨⟨Z455,(R Z4038 u39 39),Z455,Z455⟩,Z1381,Z2228,(R u63 Z3270 63)⟩,⟨⟨Z691,Z4126,Z691,Z691⟩,Z1500,Z2357,Z3613⟩,⟨Z952,(R Z1795 u97 97),(R u56 Z2665 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3959 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,Z2091,Z3003⟩,⟨⟨(R u15 Z531 15),Z4056,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1410,Z2256,Z3339⟩,⟨⟨(R u15 Z781 15),Z4144,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1527,(R u63 (R u15 Z2401 15) 63),Z3661⟩,⟨(R u82 Z1007 82),Z1850,(R (R Z2726 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3906 u39 39),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R u34 Z1917 34),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z351 u79 79),Z4005,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u18 Z1290 18),(R u34 Z2135 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z599,(R Z4079 u39 39),Z599,Z599⟩,Z1438,(R Z2302 u61 61),Z3488⟩,⟨Z830,Z1649,Z2511,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,(R u119 Z1994 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),(R Z4024 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),(R Z2196 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z628,(R Z4113 u39 39),Z628,Z628⟩,(R (R Z1470 u31 31) u61 61),Z2335,Z3575⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z194,(R Z3945 u78 78),Z194,Z194⟩,Z1210,(R Z2062 u120 120),Z2971⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4042,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,(R (R Z1392 u95 95) u123 123),Z2233,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z725 15),Z4131,(R u15 Z725 15),(R u15 Z725 15)⟩,Z1504,Z2367,Z3617⟩,⟨Z964,(R u34 Z1802 34),(R Z2694 u120 120),Z3849⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3983,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,Z2097,Z3015⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,Z1415,Z2261,Z3390⟩,⟨⟨(R u15 Z785 15),Z4150,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1535,Z2453,Z3706⟩,⟨(R u82 Z1011 82),(R Z1874 u39 39),Z2753,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),(R u98 Z1936 98),(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z398,Z4011,Z398,Z398⟩,(R u18 Z1302 18),(R u98 Z2151 98),Z3177⟩,⟨⟨Z611,Z4097,Z611,Z611⟩,Z1442,Z2320,Z3495⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,(R u119 Z1168 119),(R u56 Z2025 56),Z2946⟩,⟨⟨(R u65 Z437 65),(R Z4028 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1355,(R Z2218 u111 111),(R Z3229 u128 128)⟩,⟨⟨(R u15 Z634 15),Z4117,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1479,Z2343,Z3585⟩,⟨Z917,(R Z1768 u39 39),(R u119 Z2632 119),Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3950 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1216,Z2070,Z2989⟩,⟨⟨(R u15 Z517 15),Z4047,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1397,Z2242,Z3323⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4135,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,Z1510,(R Z2379 u78 78),Z3632⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2700,Z3860⟩⟩,⟨⟨⟨Z300,Z3987,Z300,Z300⟩,Z1265,Z2109,Z3085⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,Z1423,Z2267,Z3422⟩,⟨⟨Z790,Z4155,Z790,Z790⟩,(R Z1551 u78 78),Z2460,Z3722⟩,⟨Z1032,Z1892,Z2762,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u98 Z1944 98),(R u56 Z2878 56)⟩,⟨⟨Z404,Z4015,Z404,Z404⟩,(R u82 Z1319 82),(R u98 Z2161 98),Z3197⟩,⟨⟨Z615,(R Z4104 u39 39),Z615,Z615⟩,Z1446,(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3786⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,Z1196,(R u56 Z2031 56),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),(R Z4033 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R (R Z666 u78 78) u79 79),Z4122,(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2349,Z3593⟩,⟨(R Z940 u23 23),Z1789,(R u56 Z2652 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3954 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1235,Z2083,Z2994⟩,⟨⟨(R u15 Z524 15),Z4051,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1401,Z2252,Z3328⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,Z1515,(R u63 Z2388 63),Z3639⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),Z2719,Z3864⟩⟩,⟨⟨⟨Z330,(R Z3994 u39 39),Z330,Z330⟩,Z1274,(R Z2115 u97 97),(R Z3093 u59 59)⟩,⟨⟨(R Z563 u79 79),Z4070,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1427,Z2273,Z3456⟩,⟨⟨Z796,Z4160,Z796,Z796⟩,Z1620,Z2479,Z3735⟩,⟨Z1051,(R Z1900 u97 97),Z2778,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u34 Z1910 34),(R Z2802 u120 120)⟩,⟨⟨(R Z347 u79 79),Z4000,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1285,(R u34 Z2131 34),Z3113⟩,⟨⟨Z596,Z4076,Z596,Z596⟩,Z1433,(R Z2297 u61 61),Z3464⟩,⟨(R (R Z824 u78 78) u79 79),Z1643,(R (R Z2486 u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3922 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),Z1985,Z2912⟩,⟨⟨(R u1 Z420 1),(R Z4020 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R Z2191 u59 59),Z3221⟩,⟨⟨(R u15 Z622 15),(R Z4109 u39 39),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1464,Z2331,Z3559⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2610,Z3805⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3942 u78 78),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u56 Z1201 56),Z2055,Z2966⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,(R Z1388 u95 95),Z2229,(R u63 Z3271 63)⟩,⟨⟨Z692,Z4127,Z692,Z692⟩,Z1501,Z2358,Z3614⟩,⟨Z960,Z1799,Z2681,Z3842⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3960 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,Z2093,Z3004⟩,⟨⟨Z536,Z4057,Z536,Z536⟩,Z1412,Z2257,Z3341⟩,⟨⟨(R u15 Z782 15),Z4147,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1528,Z2435,Z3670⟩,⟨(R u82 Z1008 82),Z1852,Z2736,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R u34 Z1918 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z363,Z4006,Z363,Z363⟩,(R u18 Z1293 18),(R u34 Z2137 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z601,Z4081,Z601,Z601⟩,Z1439,Z2307,Z3489⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1653 u95 95),(R Z2537 u97 97),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3928 u39 39),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1159 119),(R u119 Z1996 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),(R Z4025 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,Z2198,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z630 15),Z4114,(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R Z1471 u31 31) u61 61),Z2339,Z3578⟩,⟨(R u82 Z912 82),Z1746,(R (R Z2620 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3946 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1211,Z2064,Z2972⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R (R Z1393 u95 95) u123 123),Z2235,Z3317⟩,⟨⟨(R u15 Z735 15),Z4132,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1506,Z2369,Z3618⟩,⟨Z966,(R u34 Z1810 34),(R Z2695 u120 120),Z3854⟩⟩,⟨⟨⟨Z244,Z3984,Z244,Z244⟩,Z1260,Z2102,Z3016⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,Z1418,Z2262,Z3395⟩,⟨⟨(R u15 Z786 15),Z4151,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1539,Z2456,Z3716⟩,⟨(R u82 Z1012 82),Z1880,(R u56 Z2755 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3912,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),(R u98 Z1937 98),(R u56 Z2871 56)⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,(R u18 Z1303 18),(R u98 Z2154 98),Z3194⟩,⟨⟨Z612,Z4099,Z612,Z612⟩,Z1443,(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R u119 Z1171 119),(R u56 Z2027 56),Z2948⟩,⟨⟨(R u65 Z440 65),(R Z4029 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,Z1481,Z2344,Z3587⟩,⟨Z926,Z1777,(R u119 Z2633 119),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3951 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1222,Z2076,Z2990⟩,⟨⟨(R u15 Z518 15),Z4048,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1398,Z2243,Z3324⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4136,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,Z1512,(R Z2380 u78 78),Z3633⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2706,Z3861⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3988,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1267,(R Z2111 u97 97),Z3087⟩,⟨⟨(R Z559 u79 79),(R Z4067 u39 39),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1424,Z2268,Z3439⟩,⟨⟨Z792,Z4156,Z792,Z792⟩,(R Z1552 u78 78),Z2472,Z3724⟩,⟨Z1043,Z1893,(R u56 Z2767 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R u56 (R Z2880 u55 55) 56)⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,(R u82 Z1322 82),(R u98 Z2163 98),(R Z3198 u61 61)⟩,⟨⟨Z616,(R Z4105 u39 39),Z616,Z616⟩,Z1447,(R Z2327 u125 125),Z3521⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3787⟩⟩,⟨⟨⟨Z175,Z3937,Z175,Z175⟩,(R u56 Z1197 56),Z2039,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1369,Z2223,(R u63 Z3267 63)⟩,⟨⟨(R (R Z667 u78 78) u79 79),Z4123,(R (R Z667 u78 78) u79 79),(R (R Z667 u78 78) u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2354,Z3595⟩,⟨Z948,Z1790,(R u56 Z2653 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3955 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,Z2086,Z2995⟩,⟨⟨(R u15 Z525 15),(R Z4053 u39 39),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1403,Z2253,Z3333⟩,⟨⟨(R u15 Z778 15),Z4141,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1516,(R u63 (R u15 Z2392 15) 63),Z3641⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z332,Z3996,Z332,Z332⟩,Z1277,(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,Z1428,Z2275,Z3458⟩,⟨⟨Z820,Z4161,Z820,Z820⟩,(R Z1628 u31 31),(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨Z1052,(R Z1901 u97 97),Z2787,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,(R u34 Z1911 34),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R Z348 u79 79),Z4003,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1286,(R u34 Z2132 34),Z3117⟩,⟨⟨Z597,Z4077,Z597,Z597⟩,Z1436,(R Z2299 u61 61),Z3465⟩,⟨(R (R Z825 u78 78) u79 79),Z1644,Z2488,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R u119 Z1987 119),Z2922⟩,⟨⟨(R u1 Z421 1),(R (R Z4022 u23 23) u39 39),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R Z2193 u59 59),Z3222⟩,⟨⟨Z625,(R Z4111 u39 39),Z625,Z625⟩,(R Z1468 u31 31),Z2332,Z3560⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3943 u23 23) u78 78),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u56 Z1202 56),(R Z2060 u120 120),Z2968⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,(R (R Z1389 u95 95) u123 123),Z2230,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z694,Z4128,Z694,Z694⟩,Z1502,Z2361,Z3615⟩,⟨Z961,(R u34 Z1800 34),Z2682,Z3847⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3981 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1251,Z2094,Z3010⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,Z1413,Z2258,Z3382⟩,⟨⟨(R u15 Z783 15),Z4148,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1530,Z2446,Z3697⟩,⟨(R u82 Z1009 82),Z1860,(R u119 Z2739 119),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3908,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z374,Z4007,Z374,Z374⟩,(R u18 Z1297 18),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z607,Z4085,Z607,Z607⟩,Z1440,Z2309,Z3491⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1654 u95 95) u128 128),(R Z2538 u97 97),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1162 119),(R Z2006 u111 111),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z429,(R Z4026 u23 23),Z429,Z429⟩,Z1341,Z2200,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z632 15),Z4115,(R u15 Z632 15),(R u15 Z632 15)⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3579⟩,⟨(R u82 Z914 82),Z1754,(R u119 Z2621 119),Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3947 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1213,Z2065,Z2977⟩,⟨⟨(R u15 Z513 15),Z4044,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1394,Z2239,Z3318⟩,⟨⟨(R (R u15 Z745 15) u31 31),Z4133,(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,Z1508,(R Z2377 u78 78),Z3619⟩,⟨Z967,(R u98 Z1826 98),(R Z2696 u120 120),Z3858⟩⟩,⟨⟨⟨Z276,Z3985,Z276,Z276⟩,Z1262,Z2103,Z3017⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,Z1420,Z2265,Z3405⟩,⟨⟨(R u15 Z787 15),Z4152,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1541,Z2458,Z3718⟩,⟨Z1021,Z1886,(R u56 Z2756 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3913,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),(R u98 Z1942 98),(R u56 Z2872 56)⟩,⟨⟨Z402,Z4013,Z402,Z402⟩,(R u18 Z1306 18),(R u98 Z2157 98),Z3195⟩,⟨⟨Z613,Z4101,Z613,Z613⟩,Z1444,(R Z2324 u111 111),Z3500⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩,⟨⟨⟨Z172,Z3933,Z172,Z172⟩,(R Z1176 u95 95),(R u56 Z2028 56),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4031 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2220 u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,Z1490,Z2345,Z3589⟩,⟨Z937,Z1780,(R Z2644 u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3952 u78 78),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1225,Z2077,Z2991⟩,⟨⟨(R u15 Z519 15),Z4049,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1399,Z2247,Z3325⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4138,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,Z1513,(R Z2381 u78 78),Z3635⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z2707,Z3862⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z3991,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1268,(R Z2112 u97 97),Z3091⟩,⟨⟨(R Z560 u79 79),Z4068,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1425,Z2269,Z3451⟩,⟨⟨Z793,Z4157,Z793,Z793⟩,Z1606,Z2474,Z3726⟩,⟨(R Z1044 u23 23),Z1898,(R u56 Z2768 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3918 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R u98 Z1949 98),(R u56 (R Z2881 u55 55) 56)⟩,⟨⟨Z406,(R Z4017 u23 23),Z406,Z406⟩,(R u82 Z1323 82),Z2170,(R Z3199 u61 61)⟩,⟨⟨Z617,(R Z4106 u39 39),Z617,Z617⟩,Z1452,(R (R Z2328 u111 111) u125 125),Z3524⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3789⟩⟩,⟨⟨⟨Z176,Z3938,Z176,Z176⟩,(R u56 Z1198 56),Z2042,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1370,Z2224,(R u63 Z3268 63)⟩,⟨⟨(R (R Z668 u78 78) u79 79),Z4124,(R (R Z668 u78 78) u79 79),(R (R Z668 u78 78) u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2355,Z3596⟩,⟨Z949,Z1792,(R u56 Z2654 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3956 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1239,Z2088,Z2997⟩,⟨⟨(R u15 Z529 15),Z4054,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1404,Z2254,Z3335⟩,⟨⟨(R u15 Z779 15),Z4142,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1519,(R u63 Z2394 63),Z3644⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z333,Z3997,Z333,Z333⟩,Z1280,(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨⟨Z569,Z4072,Z569,Z569⟩,Z1429,Z2276,Z3460⟩,⟨⟨Z821,Z4165,Z821,Z821⟩,(R Z1629 u31 31),(R Z2483 u111 111),Z3739⟩,⟨Z1057,(R Z1903 u97 97),Z2788,(R Z3896 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
