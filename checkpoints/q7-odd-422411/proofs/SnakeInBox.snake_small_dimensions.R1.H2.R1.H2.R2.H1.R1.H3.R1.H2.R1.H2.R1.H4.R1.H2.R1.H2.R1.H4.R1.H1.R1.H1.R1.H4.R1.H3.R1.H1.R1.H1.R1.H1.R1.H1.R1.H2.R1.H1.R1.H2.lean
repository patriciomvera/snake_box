import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (lf 56628540203047) (lf 12027736550504854511622) (lf 66527500755017)) (node (node (lf 1140973575) (lf 105564793733166) (lf 1140973575) (lf 1140973575)) (lf 97318524510375) (lf 12322848423588720590862) (lf 1099011914909499570)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 102816619585683) (lf 14564368595) (lf 8658067521)) (node (lf 120409073885339) (lf 12685107355) (lf 14832853147) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 5973352521) (lf 1117024664621465800)) (node (node (lf 783705509597364358) (lf 117660227125306) (lf 783705509597364358) (lf 783705509597364358)) (lf 62125695688721) (lf 12396576851988690042896) (lf 139104664330421)) (node (lf 5838659591) (lf 16443154611) (lf 12617996333166656897094) (lf 3514795)) (node (lf 121508719730837) (lf 68723839311901) (lf 14832803997) (lf 3211591))) (node (node (node (lf 1812062219) (lf 126453501706256) (lf 1812062219) (lf 1812062219)) (lf 96218878664843) (lf 1486230763086635018) (lf 62129722695729)) (node (node (lf 114910844559497) (lf 138551351017536) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607919) (lf 16174948497) (lf 16712106216)) (node (lf 31337759301641) (lf 12282380438) (lf 66526426882121) (lf 3178789)) (node (lf 1318945) (lf 9298023808193998979228) (lf 14564335777) (lf 3424599))) (node (node (node (lf 7453250302387237781643) (lf 133051108442136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685025453) (lf 14027432139) (lf 1990771)) (node (node (lf 82814444134824463330082835) (lf 126458467762266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32439284441139) (lf 133604958691475) (lf 14020102025498824900668)) (node (lf 1946378251) (lf 66524816023577) (lf 16711885001) (lf 3506479)) (node (lf 12953329821) (lf 12953452704) (lf 56631493189671) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 127008023060679) (lf 13282160193960348811304)) (node (node (lf 43433863553039) (lf 102266795671606) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 113813078204559) (lf 68727329415253)) (node (node (lf 954862087250813074) (lf 138555109113976) (lf 954862087250813074) (lf 954862087250813074)) (lf 1089971177462849682) (lf 14832836821) (lf 3162371)) (node (lf 981870491076804746) (lf 846779546229620890) (lf 68725718605909) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 14027399367) (lf 1117024664621220008)) (node (node (lf 927837190347636870) (lf 131953878499386) (lf 927837190347636870) (lf 927837190347636870)) (lf 62126769446953) (lf 14027448521) (lf 1135041812513849524)) (node (lf 118207768879251) (lf 1098981675319574676) (lf 119311441748167) (lf 3457297)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 5033385995) (lf 136349106503696) (lf 5033385995) (lf 5033385995)) (lf 102266125508746) (lf 120410282221707) (lf 13577380161132188991536)) (node (node (lf 7674638247921714299016) (lf 1687630) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 63227757764691) (lf 2072819)) (node (lf 119307817394327) (lf 35737953558581) (lf 66526426767385) (lf 3309861)) (node (lf 2214797329) (lf 35738221944865) (lf 14765654176) (lf 3359067))) (node (node (node (lf 86321394720907) (lf 102265050841116) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 14832771277) (lf 1666395641519816754)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 1089990970954121427) (lf 16980549853)) (node (lf 50031738724379) (lf 1531963) (lf 9150562459341049888920) (lf 3162419)) (node (lf 12953329809) (lf 1745097) (lf 1612345298024710182) (lf 3309929)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 127008023044231) (lf 132506789404873)) (node (node (lf 5301723143) (lf 119858981978166) (lf 5301723143) (lf 5301723143)) (lf 96218677297294) (lf 114363102445710) (lf 13724936101522781667380)) (node (lf 1677910023) (lf 4094074931) (lf 14832803989) (lf 3227907)) (node (lf 1286173) (lf 35738222026781) (lf 12839492372788570325020) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 85771570872336) (lf 40133852274697) (lf 40133852274697)) (lf 15637815465) (lf 15638077641) (lf 1639371844329504812)) (node (node (lf 82209907429036952849072136) (lf 113262583201856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91882494649641645356941328) (lf 14027448465) (lf 66528305946681)) (node (lf 118209782145171) (lf 31339772698647) (lf 118761685926086) (lf 3244315)) (node (lf 2214813711) (lf 106115557138589) (lf 6376087631) (lf 3490127))) (node (node (node (lf 11476770955) (lf 102264782405656) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 1679437) (lf 132507057856689)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 63227757748243) (lf 1990843)) (node (lf 720660063086346376) (lf 66524816023607) (lf 14564384969) (lf 3309863)) (node (lf 35736342732825) (lf 11806492703664571351072) (lf 23757373539) (lf 3539291))) (node (node (node (lf 112710479093899) (lf 119857237147676) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349415) (lf 14832738445) (lf 16443662547)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 11289668611578937106450) (lf 1089990970954113170) (lf 139104664527069)) (node (lf 6107127819) (lf 32439015923739) (lf 50033349713947) (lf 3359031)) (node (lf 1417385) (lf 47834058006599) (lf 127008828350631) (lf 3285391)))) (node (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 819750800968704134) (lf 1646665) (lf 136905372803273)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622121) (lf 62127843434569) (lf 136905641320629)) (node (lf 3691175955) (lf 7852236853) (lf 48934106587207) (lf 3326211)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 14832853149) (lf 3195205))) (node (node (node (lf 900812294115631238) (lf 105562780467216) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 15638012041) (lf 138554573168812)) (node (node (lf 114909770817679) (lf 1572928) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783081) (lf 132505178579089) (lf 13872528070710125068344)) (node (lf 963870386017198226) (lf 1396146124410372118) (lf 118211594469526) (lf 3440927)) (node (lf 1288081172622163990) (lf 139101174472861) (lf 778319) (lf 3293523))) (node (node (node (lf 13624270987) (lf 119856968712216) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 6241787981) (lf 132506990739632)) (node (node (lf 5570224147) (lf 131955757547606) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320592) (lf 12470512453668838203410) (lf 70926889558077)) (node (lf 972865490711134344) (lf 66524816023605) (lf 136903762043033) (lf 3326251)) (node (lf 106113677893785) (lf 106115489988768) (lf 1982691) (lf 3514795))) (node (node (node (lf 918828891648401546) (lf 133051376877596) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417126) (lf 44535523139599) (lf 16309313747)) (node (node (lf 15944596496403) (lf 1982578) (lf 15944596496403) (lf 15944596496403)) (lf 100617462112403) (lf 7852433491) (lf 1056863)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 12765570287405265141786) (lf 3522871)) (node (lf 1368103) (lf 56630151012359) (lf 127558852591782) (lf 3482023))))) (node (node (node (node (node (lf 141838208024582) (lf 3539315) (lf 141838208024582) (lf 141838208024582)) (lf 56628003266567) (lf 118211393167559) (lf 66527500754985)) (node (node (lf 25839664226311) (lf 1425454) (lf 25839664226311) (lf 25839664226311)) (lf 97318524510351) (lf 12322848423038629232654) (lf 2007157)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 133603213631667) (lf 14832804051) (lf 8658034801)) (node (lf 120409073868947) (lf 12550824107) (lf 14698569931) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 7047094345) (lf 1117024664621465768)) (node (node (lf 927820697673220230) (lf 119859250413626) (lf 927820697673220230) (lf 927820697673220230)) (lf 62126769446957) (lf 14027448525) (lf 1135043461982863572)) (node (lf 5838921751) (lf 12685058197) (lf 12617996333166656897046) (lf 3547567)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 16980353229) (lf 3293511))) (node (node (node (lf 2885804043) (lf 1179664) (lf 2885804043) (lf 2885804043)) (lf 102816082649227) (lf 1486237360156401674) (lf 70926084153393)) (node (node (lf 114910844690577) (lf 117661569302606) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849681) (lf 8855378520966094717072) (lf 16712106200)) (node (lf 48929945346057) (lf 100617260679318) (lf 48934106505241) (lf 3195173)) (node (lf 2214830105) (lf 1581121) (lf 14765719760) (lf 3473751))) (node (node (node (lf 15944059559947) (lf 136349643374616) (lf 15944059559947) (lf 15944059559947)) (lf 11879686285) (lf 14832738507) (lf 64329148424243)) (node (node (lf 10134659219) (lf 1785946) (lf 10134659219) (lf 10134659219)) (lf 63225610018867) (lf 133605361377491) (lf 14020102025498824769596)) (node (lf 3959660571) (lf 66524279021593) (lf 14564270233) (lf 3522863)) (node (lf 106113677861009) (lf 696397) (lf 1612345848116297798) (lf 3359079)))) (node (node (node (node (lf 9799024774) (lf 3375481) (lf 9799024774) (lf 9799024774)) (lf 127005338443943) (lf 127008023109831) (lf 13282196222757367775272)) (node (node (lf 3154239499) (lf 105565330604086) (lf 3154239499) (lf 3154239499)) (lf 96768768688294) (lf 114363102478534) (lf 68727597867093)) (node (lf 954862087519248530) (lf 1089973376486105234) (lf 16443449557) (lf 3187075)) (node (lf 981886983818403986) (lf 1548349) (lf 68725718605901) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 14564270279) (lf 1941613)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 132505178595529) (lf 1135043461982617780)) (node (lf 100615582834823) (lf 1499191) (lf 119311441748119) (lf 3522833)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 139103053652125) (lf 3359055))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (lf 102266259726474) (lf 120410416439435) (lf 13577380161132188794928)) (node (node (lf 7674638256168252850316) (lf 131955220676686) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 63228026200147) (lf 2072795)) (node (lf 119307280507017) (lf 31339772813337) (lf 14564384981) (lf 3326245)) (node (lf 4362346521) (lf 35737953509409) (lf 14497218720) (lf 3391835))) (node (node (node (lf 95117487743115) (lf 105563585773596) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 15906513101) (lf 1666395641519685682)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 981902380739747986) (lf 16980549821)) (node (lf 3959644179) (lf 33539064487979) (lf 1794139) (lf 3277107)) (node (lf 864779649611399312) (lf 1745101) (lf 128108608643271) (lf 3342697)))) (node (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 963883583378350214) (lf 132506789404841)) (node (node (lf 5301985295) (lf 1490998) (lf 5301985295) (lf 5301985295)) (lf 1450033) (lf 113813011087502) (lf 13724936103172250435636)) (node (lf 3691192343) (lf 7852171315) (lf 16443416725) (lf 3260675)) (node (lf 33537319477275) (lf 68723839311931) (lf 14832853205) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 95667175669776) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 14027399305) (lf 139104396091597)) (node (node (lf 88520417992845) (lf 117660629778496) (lf 88520417992845) (lf 88520417992845)) (lf 106114751783085) (lf 132505178595473) (lf 66527500640313)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 118761685926038) (lf 3391773)) (node (lf 2214780943) (lf 139101174472885) (lf 778331) (lf 3539279))) (node (node (node (lf 13624254603) (lf 105563317338136) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 5436448843) (lf 132507057660081)) (node (node (lf 3422724115) (lf 119861129461846) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 63228026183699) (lf 1794235)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 16711885015) (lf 3162411)) (node (lf 35736342732817) (lf 11806492703664571285536) (lf 23757471843) (lf 3178845))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349391) (lf 15906480269) (lf 16443662515)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 11289920813158069854226) (lf 1744981) (lf 139104664395965)) (node (lf 6107389979) (lf 1414163272303001642) (lf 12765570287955625001034) (lf 3408183)) (node (lf 1482921) (lf 56630687899719) (lf 127558852821190) (lf 3375473)))) (node (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 1035923583082487942) (lf 5973286983) (lf 136905372803241)) (node (node (lf 113811198713999) (lf 138550679928886) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688745) (lf 62127843434513) (lf 139104933028053)) (node (lf 5838659603) (lf 7852171285) (lf 48934106587159) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 121510733455517) (lf 3227973))) (node (node (node (lf 900812294652502150) (lf 113259361976336) (lf 900812294652502150) (lf 900812294652502150)) (lf 1342097980676988938) (lf 1663051) (lf 131957301805228)) (node (node (lf 114910844559503) (lf 131954281152576) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 16174948553) (lf 13872528070709319761976)) (node (lf 963870386017198214) (lf 100617327796375) (lf 1777753) (lf 3473695)) (node (lf 1288081172622163982) (lf 139100905971869) (lf 14832836817) (lf 3342675))) (node (node (node (lf 11476885643) (lf 126454038577176) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 7315529805) (lf 132506990543024)) (node (node (lf 3422773267) (lf 133055269191766) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497287824) (lf 120410953392339) (lf 68727329366109)) (node (lf 972865490711117960) (lf 66524279119897) (lf 16711885013) (lf 3359023)) (node (lf 10805813401) (lf 12953551024) (lf 1892455) (lf 3162467))) (node (node (node (lf 918828892453707914) (lf 136349911810076) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 43435743043599) (lf 16309313715)) (node (node (lf 29139004497941) (lf 2031736) (lf 29139004497941) (lf 29139004497941)) (lf 133602945179827) (lf 5704933397) (lf 25636634718)) (node (lf 102814874558611) (lf 103916399648939) (lf 121510733439179) (lf 3211577)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 127008761233574) (lf 3539313))))) (node (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (lf 10847144907794660253702) (lf 127007486189767) (lf 66528037642313)) (node (node (lf 3154255887) (lf 131953073193006) (lf 3154255887) (lf 3154255887)) (lf 97318524477583) (lf 114912858300615) (lf 68727597867123)) (node (node (lf 117110136316053) (lf 136355683172466) (lf 117110136316053) (lf 117110136316053)) (lf 133602945163411) (lf 16443416787) (lf 8658034753)) (node (lf 120409073868939) (lf 12550824091) (lf 990912328639266970) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 7047159881) (lf 1080992019110232232)) (node (node (lf 927837190414786698) (lf 126456320278586) (lf 927837190414786698) (lf 927837190414786698)) (lf 62125695672337) (lf 132505178595533) (lf 1135043461982863540)) (node (lf 47832446984199) (lf 16443220149) (lf 12617996333166656798742) (lf 3383707)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 14832738461) (lf 3342663))) (node (node (node (lf 5033287691) (lf 131951059927056) (lf 5033287691) (lf 5033287691)) (lf 102266259734699) (lf 120410416455883) (lf 62129454063665)) (node (node (lf 6493974569610265067656) (lf 119860592590926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 1728595) (lf 16712007896)) (node (lf 48932092846103) (lf 12282282134) (lf 66526426882073) (lf 3227941)) (node (lf 2214830097) (lf 35738222010417) (lf 120960776274080) (lf 3490135))) (node (node (node (lf 24740957921293) (lf 138548666662936) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 15906480331) (lf 63228563054643)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 32439150206995) (lf 120410953375891) (lf 14020102025498287898684)) (node (lf 6107144219) (lf 94300641436780481776877608) (lf 16711884953) (lf 3211569)) (node (lf 10805780625) (lf 178126521466952) (lf 1612345848116297766) (lf 3424615)))) (node (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 118211393151111) (lf 13282196226605859799080)) (node (node (lf 5301723147) (lf 113261912113206) (lf 5301723147) (lf 5301723147)) (lf 96768768688270) (lf 936862535504150670) (lf 68727597867061)) (node (lf 1237015) (lf 1482805) (lf 14564368533) (lf 3195139)) (node (lf 981886983818403978) (lf 35738222026805) (lf 68725718605853) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 15638012103) (lf 68727060930637)) (node (node (lf 82208726765350394861289480) (lf 136351925076026) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62126769446929) (lf 114912858284177) (lf 2039929)) (node (lf 118207768879239) (lf 31339772796967) (lf 119311441649815) (lf 3391763)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 9298154428528259072156) (lf 3440975))) (node (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 113263389532298) (lf 13577380161131920359472)) (node (node (lf 7674638256168252850312) (lf 133054732320846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 63228026216531) (lf 2072763)) (node (lf 119307280490633) (lf 35737953558569) (lf 136903762043093) (lf 3162407)) (node (lf 4362346513) (lf 11806208974138999439392) (lf 120960776274080) (lf 3440987))) (node (node (node (lf 112709673787531) (lf 113260167282716) (lf 112709673787531) (lf 112709673787531)) (lf 8707709976289488486540) (lf 14027432077) (lf 1666395090623021106)) (node (node (lf 14161207443) (lf 1884262) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 1089988771796639890) (lf 16980484317)) (node (lf 6107127827) (lf 33539064487963) (lf 51133398278219) (lf 3309875)) (node (lf 368681) (lf 14228750536) (lf 128108608643239) (lf 3244397)))) (node (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 1035941177416278150) (lf 136904835915977)) (node (node (lf 96216999387275) (lf 131953610063926) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 1712209) (lf 139104933028083)) (node (lf 5838675991) (lf 4094107701) (lf 9003002018649834406036) (lf 3285391)) (node (lf 51129505521691) (lf 33539064504349) (lf 14832853197) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 100065222246416) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 15638143177) (lf 139104396091565)) (node (node (lf 88520417992841) (lf 119859653066816) (lf 88520417992841) (lf 88520417992841)) (lf 97318524526737) (lf 16174948557) (lf 13872528070710125199448)) (node (lf 819738705199775878) (lf 1396146674501828630) (lf 972895731106496662) (lf 3359007)) (node (lf 1812127759) (lf 106115557073053) (lf 6376054863) (lf 3244369))) (node (node (node (lf 10403045515) (lf 113259898847256) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 6241755211) (lf 132506789224625)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320616) (lf 12470404365078758055954) (lf 138554707230906)) (node (lf 972865490711134356) (lf 66524279136281) (lf 14564384921) (lf 3244331)) (node (lf 35736342700049) (lf 11806492703664302850080) (lf 1884387) (lf 3244381))) (node (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 8707854109071898132620) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289920815357093109778) (lf 5973385299) (lf 139104127525053)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 12765570287955625000986) (lf 3424567)) (node (lf 1482925) (lf 56630687948871) (lf 127558852821158) (lf 3408241)))) (node (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 1035927981128999046) (lf 7047028807) (lf 132506789159081)) (node (node (lf 113811198697611) (lf 105565599039546) (lf 113811198697611) (lf 113811198697611)) (lf 35737416622097) (lf 62127843418129) (lf 139104933028021)) (node (lf 47832446984211) (lf 12685058227) (lf 48934106488855) (lf 3449251)) (node (lf 88521223397517) (lf 68723839311925) (lf 121510733389981) (lf 3293509))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (lf 1342104577746755594) (lf 50033081294923) (lf 138554371571884)) (node (node (lf 114908697043081) (lf 133053792796736) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849705) (lf 14027399313) (lf 136905641238745)) (node (lf 963870385950048390) (lf 100617260679318) (lf 66526426882133) (lf 3490079)) (node (lf 1288081172622131214) (lf 139100905906333) (lf 14832836769) (lf 3359063))) (node (node (node (lf 13624369291) (lf 1245208) (lf 13624369291) (lf 13624369291)) (lf 11611234445) (lf 7315628109) (lf 132506722107568)) (node (node (lf 5570256915) (lf 136353804124246) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 133605092925651) (lf 68727329366077)) (node (lf 1269787) (lf 35737953443865) (lf 14564368537) (lf 3408175)) (node (lf 106113677893777) (lf 12953551008) (lf 57731273482311) (lf 3260771))) (node (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 12322848423588720623686) (lf 16309182643)) (node (node (lf 86321931657363) (lf 2064508) (lf 86321931657363) (lf 86321931657363)) (lf 102816485367955) (lf 6241853525) (lf 8658067577)) (node (lf 102814874558603) (lf 12685107379) (lf 14832853203) (lf 3359035)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 1908841) (lf 3359091))))) (node (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (lf 10847144912192706764806) (lf 113812943986823) (lf 66528037642281)) (node (node (lf 5301739535) (lf 136351119769646) (lf 5301739535) (lf 5301739535)) (lf 96218744414351) (lf 114912858267791) (lf 66528306159701)) (node (node (lf 117110136348821) (lf 138554706460786) (lf 117110136348821) (lf 117110136348821)) (lf 837769598330101906) (lf 14295916693) (lf 8657969217)) (node (lf 837755303000948874) (lf 12550758555) (lf 1810525) (lf 3277117))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 99135754527527676485877768) (lf 1117020816129196200)) (node (node (lf 927837190414786694) (lf 1523770) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 114912858316945) (lf 1117027414004367540)) (node (lf 100615582834835) (lf 16443154581) (lf 12617996332616565440534) (lf 3375377)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 16980353181) (lf 3424585))) (node (node (node (lf 2885902347) (lf 133050571571216) (lf 2885902347) (lf 2885902347)) (lf 95669055742090) (lf 113813212455051) (lf 13577380161132188991568)) (node (node (lf 7674566190327676371080) (lf 126457662455886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 50033618231379) (lf 136905574121688)) (node (lf 84628054252200188107210772) (lf 100617260679318) (lf 66526426865689) (lf 3260709)) (node (lf 4362346525) (lf 35738222010401) (lf 14765719712) (lf 3539287))) (node (node (node (lf 42333143965709) (lf 100066027552796) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 13758980237) (lf 1666395641519816786)) (node (node (lf 14161191059) (lf 133055537627226) (lf 14161191059) (lf 14161191059)) (lf 63225878454323) (lf 133605092909203) (lf 16980549869)) (node (lf 50029725442067) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3244337)) (node (lf 12953329817) (lf 1679561) (lf 1612345848116068390) (lf 3457383)))) (node (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 127007486173319) (lf 136905372803303)) (node (node (lf 3154239495) (lf 117659958689846) (lf 3154239495) (lf 3154239495)) (lf 96768768655502) (lf 114363102478478) (lf 13724918087124272185396)) (node (lf 1677910035) (lf 3825639475) (lf 16443482325) (lf 3219847)) (node (lf 981886983751221386) (lf 35738222026797) (lf 12839352759550854397980) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 83572547584016) (lf 22541666230281) (lf 22541666230281)) (lf 11879653513) (lf 14564335817) (lf 68727060930605)) (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91882494582086001678942224) (lf 16174948559) (lf 66528306077753)) (node (lf 118209782161559) (lf 31339772796951) (lf 118211661586583) (lf 3424537)) (node (lf 2214813719) (lf 103916399599773) (lf 6376087639) (lf 3457359))) (node (node (node (lf 10403029131) (lf 100065759117336) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 119860459298954) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 136353267253326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 50033618214931) (lf 1990875)) (node (lf 119307817394313) (lf 35737953558553) (lf 119311441764505) (lf 3211559)) (node (lf 18143888220177) (lf 11806492703664571351088) (lf 1859683) (lf 3490139))) (node (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 15906611405) (lf 16443662563)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 63225878437907) (lf 1089990970819895442) (lf 16980484285)) (node (lf 3959644171) (lf 33539064422427) (lf 51133398212635) (lf 3326259)) (node (lf 160532187676712) (lf 1630279) (lf 128108608413863) (lf 3260781)))) (node (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 1035945575462789254) (lf 136904835915945)) (node (node (lf 113809185431691) (lf 133053121708086) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688749) (lf 62127843434573) (lf 136905641320661)) (node (lf 47832447000599) (lf 7852204085) (lf 1761367) (lf 3293443)) (node (lf 33537051025421) (lf 68723570860077) (lf 16980353243) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 102264245534736) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 14564270217) (lf 132507057627309)) (node (node (lf 97317584773263) (lf 126456722931776) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849709) (lf 14027432081) (lf 13872528070710125199416)) (node (lf 963853893275631750) (lf 1396146674501730326) (lf 118761685827734) (lf 3408159)) (node (lf 1288047087359016974) (lf 139101174472877) (lf 778327) (lf 3277139))) (node (node (node (lf 11476787339) (lf 117657945423896) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 7315497035) (lf 132506990739664)) (node (node (lf 3422740499) (lf 1753174) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 12470512451469814947858) (lf 2072701)) (node (lf 972861642219094152) (lf 35737953542169) (lf 136903762043081) (lf 3309867)) (node (lf 88521223381137) (lf 106115557105825) (lf 16242229475) (lf 3318163))) (node (node (node (lf 774704907479523466) (lf 131951865233436) (lf 774704907479523466) (lf 774704907479523466)) (lf 25841409253391) (lf 1695823) (lf 134706483585203)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (lf 102816619602099) (lf 6241820755) (lf 1139544861982818492)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 12765570287955624935450) (lf 3506487)) (node (lf 12081004712) (lf 47834057990151) (lf 1044962122311188646) (lf 3457393)))) (node (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 4899528713) (lf 136904835670185)) (node (node (lf 113811198697607) (lf 113262180548666) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446959) (lf 62127843385361) (lf 136905641074869)) (node (lf 3691175943) (lf 12148170901) (lf 47834326425623) (lf 3482023)) (node (lf 121506572181645) (lf 68723839311917) (lf 16980353237) (lf 3342661))) (node (node (node (lf 1812045835) (lf 119856431841296) (lf 1812045835) (lf 1812045835)) (lf 102816082665643) (lf 50033081278475) (lf 1974385)) (node (node (lf 114910844559501) (lf 136352327729216) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783057) (lf 132505178546321) (lf 136905574121688)) (node (lf 1253401) (lf 12282380454) (lf 48934106603545) (lf 3522847)) (node (lf 1288081172219478030) (lf 9298010295745849426076) (lf 14832771233) (lf 3408215))) (node (node (node (lf 13624500363) (lf 131951596797976) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 7315496973) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 138552827412566) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 118211795902611) (lf 14020102025498824900700)) (node (lf 1946378259) (lf 66524816023593) (lf 136903762026649) (lf 3457327)) (node (lf 10805813393) (lf 106115489988768) (lf 57731273482279) (lf 3309923))) (node (node (node (lf 1140973579) (lf 100067235512366) (lf 1140973579) (lf 1140973579)) (lf 1360112928808026126) (lf 12322848423588720623630) (lf 133605898215603)) (node (node (lf 99516071190675) (lf 133057014022256) (lf 99516071190675) (lf 99516071190675)) (lf 133602810945683) (lf 7852499029) (lf 8658067569)) (node (lf 120407060603019) (lf 12685107371) (lf 14832853195) (lf 3391803)) (node (lf 30239724199943) (lf 12027736550504451858438) (lf 66528037642343) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220615082ad1101 0x2204419829f1071 0x242e21783ec9103 0x24362498429091d) (w 0x1e2c39ac8230e69 0x2446411878a921f 0x1e4a489c1730371 0x1c843c847938e46)) (q (w 0x203a3c8c73d07aa 0x1e3e3c7880f9022 0x204a48ac3d50d6e 0x245e39f86b90e46) (w 0x1ad23adc8230eb5 0x5cc45249198bfe 0x208437d491b91c2 0x208c40547258e4a))) (q (q (w 0x247e4118820923b 0x1f9a3bec8230ef9 0x247c40547e78e3e 0x1dc2490c6fb123f) (w 0x10c4314491d923a 0x249611686289247 0x2a493c0210921 0x1184485492980b2)) (q (w 0x1fca496c4911257 0x24c6410892f9046 0x12b625384ad07d9 0x2a499c44707d9) (w 0x1c8c39f493580ba 0x24e61008278926f 0x1bea49dc29f07a9 0x1c8c416493d9056)))) (q (q (q (w 0x1cea39fc73f0df6 0x21da49fc75f0ff2 0xfbc24849418722 0xf441c888709287) (w 0x251e0868340928b 0x124a4a4c1730375 0x1acc326492d925a 0x234c20588e09297)) (q (w 0x253e2588490929b 0x1d043b4c8150ed1 0xcca4a8c1ef05e6 0x17bc313495386a2) (w 0xe4c1e74955885a 0x1974235865892af 0x256e00e803a92b3 0x2576214842f0a6d))) (q (q (w 0x6ea3f1c92f0fc5 0x1df43c5492f927e 0x1c543a381ee92bf 0x1d1e280892a8e2b) (w 0x1f543cdc8090f35 0x17d22c7c58f07ca 0x1d4c11d47d58426 0x1564362492b8e16)) (q (w 0xf4c48781bc92c3 0x2596121800a92c7 0x1eba4b3c4af0b95 0xb341f047af8ff2) (w 0x25ae25d85ca92d3 0x1d843d8c7d90f61 0x25be1d981f692db 0xf841ee8261059a))))) (q (q (q (q (w 0x1c7638e877492e3 0x1dd640d881d0f19 0x25ce0bd817d0015 0x1dfa3e4c8230f91) (w 0x25d639b877f903a 0x1d024bbc7c91031 0xefa495c1ef1256 0x25e61ee83e104c2)) (q (w 0x1d2c1f2871b0f3d 0x25f625483ec92f7 0x171c2e585a30b3e 0x2606205848a92ff) (w 0x1bea4bec59512f9 0x128c2e44827904e 0x158c2ae83ed0b46 0x167c1f6498392fe))) (q (q (w 0x84c14549858b46 0x138c29849878582 0x262e38f875e9313 0x240c5498d84fa) (w 0xcdc445418b831a 0x263e25183ec831b 0x260a4c8c5b71185 0x16e44c8499383ce)) (q (w 0x158c2ae898e9323 0x265e2e385c9132b 0x1ae23b8c8230ee1 0x1dc43c549998f1e) (w 0x6da4cec3371337 0x1c843bb4917922e 0x1f0640887c0933f 0x268e29289a18e72)))) (q (q (q (w 0x202c3dec8230f79 0x269e38e8738934b 0x26a632687230ff5 0x1bec3af87f91051) (w 0x1d8a4d6c27d1357 0x1f043d649af8e46 0x26ce15983de9363 0x84c1a349b5876e)) (q (w 0x26e640e881a936f 0x1b0a4ddc7210e79 0x8c40fb49bd8ab2 0x1dec40b8742937f) (w 0xae40fb49c183de 0xf741d383a51387 0xacc0fb49c587c2 0x9f43908760938f))) (q (q (w 0x1e5c1f247218e7a 0x7bc38d874a8e7b 0x1d2e34a86c28e37 0x7da4e3c2b9138d) (w 0x1d0c0f749c9874a 0x1b44184470f8e1e 0x139429947438712 0xd9e4e083669397)) (q (w 0x1dca4e0c2c107b5 0x273619c83750efe 0x2a4e7c44b0015 0x208c3d549d18602) (w 0x274e25d89848f57 0x1efc4eac81d0f95 0x27664d381b693af 0x276e38086fd117d)))))) (q (q (q (q (q (w 0x26141f684b50b85 0x1b0c362869b0c32 0x277e205849093bb 0x221a4f0c937036d) (w 0x1bfc37e89010582 0x1c0c38388be910f 0x27963d7873a93c7 0x8240fb49e78902)) (q (w 0x179c3f387c293d3 0x1b1419289be8f87 0xf7a4dfc2610d86 0x7dc4f5c3b7058e) (w 0x2556116895493db 0xf741f08565137d 0x68408549bf83ce 0x6f24f7c3230a22))) (q (q (w 0x1d7e3af871f0e76 0x124424580590141 0x122c23183ec93e3 0xc7419f49f38b92) (w 0x27de4d181bc93eb 0x27ba4fcc4a313e5 0x62c03049ef81c6 0x271a4fdc4630b2a)) (q (w 0xa424fec21313ea 0x105c02f89ff8426 0x280604e8491091e 0x280e1c9839110f9) (w 0x1bec1e989111041 0x21ca488c3a11043 0x22f2502c8a50722 0x1b4c36888b5099a)))) (q (q (q (w 0x21d41d088fc940f 0x282e2ff85e69413 0x42a3c8c7910379 0x90c1464a0d863e) (w 0x9f2508c09d141f 0x18dc32b4a138ebe 0x285e26f8532942b 0x196c32c84310c4d)) (q (w 0xc84339830a9433 0x82415c828e9437 0x22940b18872943b 0x20ae3ec882a943f) (w 0xd02510c73f0379 0x1972511c1270602 0x1fda512c42f086a 0x103c248471f8e3e))) (q (q (w 0x289e14e83d48fef 0x113a400c8111001 0x208c3fe4a2988c2 0x1964235863c8ffb) (w 0x189c32e48238cba 0x18f41f3846b1457 0x1dd41e84a2d9432 0x224410088e08eeb)) (q (w 0x1ffc40e8772945f 0x28ce40586ba9463 0xdd251ac9b91019 0x20543844a3792be) (w 0x7bc00187411473 0x1ffe40e87fe9477 0xe251ec2930cb5 0xd4445c4a3f886e))))) (q (q (q (q (w 0xcf2521c8fb1483 0xa522c1f905be 0x105a384c70b0e12 0x26e43fa470b8852) (w 0x291e01484908feb 0x123a524c6850cd5 0x922385c4930e16 0x292e148828f04b2)) (q (w 0x29361a7835110c5 0xf6a527c95f06ed 0x7cc1668a51877e 0x12ac1f64a5383e2) (w 0x1c8e391878494ab 0xf523c2c2010bd1 0x17fc35d4a5786a2 0x296e11a829094b3))) (q (q (w 0xcd252ec50b0d4d 0x297e1aa811313b2 0x298612d82610519 0xdd2531c2290519) (w 0xa344414a6585d6 0x29a628284ec94cf 0xc22535c4ab0921 0x194c31d4a6d8642)) (q (w 0x29be30886568ca7 0x25f2538c68511a1 0x171c2e5897d8b26 0x29d625785c294e7) (w 0x2216442829d1089 0x221253bc26f053e 0x1be452c48859102 0x29e616f834094b3)))) (q (q (q (w 0x105253dc355117d 0x14e42998a7d8856 0x1544201853694ff 0x1f9640887e49503) (w 0x124a541c30b0681 0x100c1f64a858816 0x2a262ca83ec950f 0x2a2e013802b0a71)) (q (w 0x1232546c50907d9 0x122a547c0230056 0x7d416e4a918806 0x1d1e3a385369527) (w 0x195c32d82310c4d 0x2a5e28583ec952b 0x152c54cc55107d9 0x2a7620685389537))) (q (q (w 0x28f254fc56107d9 0x140c1f64a3d8c56 0x2a8e2c98a889543 0xb62552c5450d71) (w 0x179a16cc2db03e2 0xb6e37c864d0fc6 0x263a3f1c2310d89 0x12bc2454aa78952)) (q (w 0x1d8e4d487629553 0x26a625484a31541 0xf940018a390f2d 0xc1c18e83dc8f2f) (w 0xb841748a3a9473 0x2aae19286aa85c3 0x140c2e34aad8de6 0xfb2558c533155f))))))) (q (q (q (q (q (q (w 0x11a42e34ab38976 0xfac2b48ab58b96 0x840054ab787ce 0x25ee4bd81ee9573) (w 0x2aee1f0826107b9 0x2af62e4842f0b8d 0xf4a55fc42b0825 0x21441a4ac1946e)) (q (w 0x11c4064487f90fe 0xafc1464ac388d2 0x16dc08a81b8958b 0x2b2640e8736958f) (w 0x2b2e0f484b70b91 0x247e37d891f0d71 0x27544124acd8d0a 0x10f421f8796959f))) (q (q (w 0x2b4e2a9853295a3 0x2b5619a89a70379 0x2b5e38083a107a1 0x2666382899907a1) (w 0x170c2e381df0985 0x18f256cc3eb07d2 0x183c32e4adb88de 0x2b7e0ec83dc95bb)) (q (w 0x1ed23e5cac90f95 0x128625083e50f36 0x1e6e26784c70f2d 0x1ed62b1855d07d9) (w 0x1aec14985fd0cb9 0x2a7a564c36107aa 0x12d45594a9f8ab6 0x195c1328ada9567)))) (q (q (q (w 0x9040fb4ae18cba 0x2b960b181b895c7 0x2b9e41781c51099 0xa42574c40b0a71) (w 0x8c4f84a6394c6 0x1542474aeb8922 0x1e243d44aed80ba 0x110600184410e32)) (q (w 0xcd24cfc99f0f89 0x26840de4aef934e 0x268c0dc4af18a46 0x17d2579c1231347) (w 0x86a57ac20f0c26 0xee41ee4af78452 0x1bec41587c495f3 0x1bea57dc5251057))) (q (q (w 0x8341a24afd904a 0x2c061d48ade95ff 0x1bec40d881d1049 0xf92412c6df1037) (w 0x1f643e2479f8f3e 0x2bee0918afa8f8b 0xde4581c7231059 0x1e543bc4b058df6)) (q (w 0x1bec19a882d0ef3 0x2c2608b8355160f 0x14ca585c1e50141 0x122a586c5310052) (w 0xdd2587c48f004a 0x12bc5874b118732 0x2c560f383dc9627 0x14c258bc7790671))))) (q (q (q (q (w 0x105a58ccb0d082a 0x1b0a58dc48b161e 0x154c2e14b1d8aa6 0xd04013821a963f) (w 0x48c0dc4b21867e 0x11bc23585c29647 0x24c649886fa964b 0xf82593c5ff0bc5)) (q (w 0x3b41a04b2985a2 0x2cb630b86c49657 0x104a597c20f0be9 0x2cc62f985f50056) (w 0x17ea599c40f0bf5 0x1afa492c5f3124a 0x8b43124b358c1e 0x2ce634186e2966f))) (q (q (w 0xf9259dc1730aed 0x154c58c479d8f3a 0x1f3e3ec87ce967b 0x6aa3eccb030df5) (w 0x40c28a4b0380f2 0x1f663ec83748a2b 0x15d259fc38b07b5 0x172a567c6fb159e)) (q (w 0x14c25a0c5c90a12 0x183c32b4b438816 0x2d1e04381ba968b 0x6ea5a4c34f07a9) (w 0x256a4f3c08713ce 0x394506495b8456 0x221e44389da941b 0x2ab2442c3c31109)))) (q (q (q (w 0x1c0c48c4aad8a1e 0x244e2d989129233 0x2b6257fc12b15fd 0x16944fd4ad98b42) (w 0x279e2dc89e693f7 0x24424fcc3e713f1 0x72448949118e02 0x1c5e38b80029697)) (q (w 0xa38cc7190005 0x1c44001470d8e1a 0xe38980028e23 0x7ba070c72d01c1) (w 0x1d140f747138e82 0x7be3a481ee8e5b 0x109a1f2c79907c9 0x20b437d44278f4e))) (q (q (w 0x1bee41486fa8e83 0x382399c81d0e65 0x204439740e1903a 0x109e40884268e5f) (w 0x1caa394c7f90e51 0x20543ed472b8f2a 0x1d2640a874c8e8b 0x1c323a6c8150ea5)) (q (w 0x205c1f2470d902e 0x1c46404871087cb 0x1f72396c8090e59 0x1fc43f747538fe2) (w 0xe3f880028f2b 0x1ee23ccc7d70f45 0x1f5c38b47a38fae 0x1e763eb879c8e2f)))))) (q (q (q (q (q (w 0x1dba3acc7890eb1 0x1e2438c476f8f12 0x194e23586528e33 0x2c8a3c4c70112ad) (w 0x11c44fd47a78b6e 0x1f5e0028a008f73 0x1e723edc5b715f5 0x7da3eec5410a7a)) (q (w 0xfbc24547ef8652 0x149c0da84828fe3 0x27543e087af0af2 0x1fe657e88270df6) (w 0x18f413281f11455 0x2c42408ca951013 0xf1435b481582d2 0x26e440586490dc2))) (q (q (w 0x1bec57e87250e3e 0x20760118346902f 0x196a414c39107a1 0x10844bd482d88de) (w 0x1804301897a8843 0x180e392878a8c03 0x148a3b6c7170ed9 0x2c6a4abc6b9134a)) (q (w 0x5943d349fb888a 0x28ae3198a949403 0x113a57dc9e50375 0x12442458b1180b2) (w 0x1974132863c9647 0xe7c38d4b4d8cae 0x2d4634b8b34969f 0x2d4e1fb83f10f2d)))) (q (q (q (w 0x13aa5aac9d515f9 0x1c643f04b5781da 0x2d6e0ef85c896b3 0x1b825aec5a5096e) (w 0x180c1ea47f58fea 0xf543c786ba96bf 0x195c14985fd0f1f 0x1c643dd4b618cb6)) (q (w 0x2d8e16381f68f77 0x21c24d8afb08fd 0x2d9603e81ba95f7 0xe25b3c165158d) (w 0x183c5704b698456 0x2db6099800a96d7 0x8a419f4b6f8262 0x2dce273853896e3))) (q (q (w 0x2d425bac4110a71 0x26ec0dc4b518ab6 0x26e43714b77927a 0x2dee0e289e696f3) (w 0x15d25bec79307a1 0x2de439b4b7f92ee 0x255e08b895696f3 0xe640b48b7f0dc5)) (q (w 0x1420b849096ff 0x2e0e2278b8180b2 0x198c2ba4b859636 0x14da5c3c6e3102a) (w 0x8c0054b89821a 0x2e3616f89469717 0x7da4abc35512ad 0xe941f08b8f859a))))) (q (q (q (q (w 0x2e4e1f88ad09723 0x2d642e84b9587ee 0x2e5e095800a96b3 0x1cd4407878b1591) (w 0x24d42494b998e72 0x115e22b8440926b 0x7da5bfc58d16fd 0xb2c1308b9b8762)) (q (w 0x18bc316897a973b 0xf84149864c92f7 0x98416b4b9f8d5e 0x1aea5d0c3e107ba) (w 0x1ad43f9880b173e 0xe4c4cc4b9f9016 0xe9c1ef4ba386c2 0x19541f04ba5858e))) (q (q (w 0x2ea63078b30974f 0x2e1a5d5c4c50a65 0x15d25c3c58d02d2 0x2caa5d6c1650b1a) (w 0x20043e64b2b81e6 0x2ec61f78538975f 0x7da5d9c0250a71 0x541ff4bb584c2)) (q (w 0x16a42d583ec976f 0xb3c16481f68b53 0x14c407684ee8b57 0x1fb43184bb98a6e) (w 0x2eee30885f28fdb 0xf7a5dec5cf0cd1 0x10242f94bbf85a2 0x10b421486569783)))) (q (q (q (w 0x11fc5db847c9787 0x2f16168865c976f 0x1ad435d83170d21 0x2f1e09785368d23) (w 0x2f2622c845508f9 0x2f2e1f386111699 0x7da5e6c4650899 0xb7c5de4bcf85f6)) (q (w 0x2f46076800a977b 0xecc5e9c2cb03ed 0x2f5e3ef85d097ab 0x1faa5bac13316e9) (w 0x1d441024bd98e36 0x17ec21685f48ea3 0x1d4638b875097b7 0xf525eec4110a6d))) (q (q (w 0x4a40054bdf8f16 0x17225f1c12d17c3 0xd7c3c44be59566 0xe4c4104be78552) (w 0x2fae0908ad097d3 0x28825f6c3f50a41 0xaa41e74bef822a 0x1a34345897b06be)) (q (w 0x56a5f8c6e50dc6 0x27be1ee815913de 0x2fce24b862d0c8d 0x2fd65f2854b0b8d) (w 0x2fde1f484291771 0x2fe61f484091771 0x19aa5d5c10d1755 0xcfa5fdc2df098a)))))))) (q (q (q (q (q (q (q (w 0x38c0854bfd8606 0xfb2085c15902b6 0x8622cdc59d0b36 0x16762fa85f30056) (w 0x2ffe268811b0a4d 0xfb2600c61907d9 0x17ca601c5570a9a 0x18545e04c058c2a)) (q (w 0x17cc2158b309783 0x159c2af83ec980f 0x2e765ce83e08acf 0x242a604c60f0d89) (w 0x1b12485c50908d2 0x50c0de4c0b8c32 0xe4c1e841438162 0x303e1c983d2981b))) (q (q (w 0x1ea2608c69d0d81 0x200433347a98e32 0xc041a34c13904e 0x305e2fe85e6982b) (w 0xc943544c198d7e 0x307634e81f69837 0x307e2308463163d 0x308631281f30d51)) (q (w 0x20ac5f6c4cd17d9 0x308e34c86c29057 0xd02612c7750dc5 0x10bc5e54c278a56) (w 0x30ae08981b89853 0xf6a221c7a90885 0xc0c59047a9874e 0x2e1e1cc8b86985b)))) (q (q (q (w 0x17ca617c2310c49 0x306c1ee4c318816 0x122c2158b1a9867 0x30de2ec85fa986b) (w 0x1d9261cc69f0d85 0x14da157c2af0e1e 0x1b0a3b2c40d124e 0x14141f649278d36)) (q (w 0x26404b800a9877 0x186c307821a987b 0x310634d83ec987f 0x55a621c6830d8d) (w 0x311620b8029003e 0x311e1f484031771 0x1b8a624c057091d 0xf943d04c4b8d0a))) (q (q (w 0xf741628bd487cb 0xedc4b74bd587c2 0xa8c154871a989b 0x314609181bc989f) (w 0x2a32629c0230431 0x17f42fc4c5588c6 0x24f43e7857698af 0x316e216848a98b3)) (q (w 0x317627381310a65 0x122a62fc4650cad 0x129452a4c618a52 0x12ac30c8b4c94ab) (w 0x12ac5484c6387da 0x260458884909523 0x48c4894b118816 0x319e2018b2298cb))))) (q (q (q (q (w 0xc1a404c4651011 0x317c5a64c69863a 0x20264048a9498d7 0xbc2636c4631541) (w 0x12242c24c6f8ed6 0x85c5994c718a72 0x85c20785f898e7 0x31de28084ee98eb)) (q (w 0x102c29b80ed1685 0x3c40748ae898f3 0x17cc21a892498f7 0x30162028c0498fb) (w 0x1b0263fc2290431 0x11942454c818c2e 0x32161da81f69907 0x1482643c4cd0a45))) (q (q (w 0x17fc3264c89899a 0x32362158b229917 0x1a144cc4c8f87ce 0x4542668af09333) (w 0x15cc4eb852695e3 0x324e16f833e9923 0x261264ac69d0d85 0x325e2e585c90ac2)) (q (w 0x2e3a64cc11315a9 0x1c8c1bb4c9b858e 0xfb42378656993b 0x328617589cc993f) (w 0x2a7a651c60f0be5 0x165c53a4ca58946 0x32a635e8656994f 0x1b0c1ee850f1835)))) (q (q (q (w 0x32b628586a89957 0x8c43144caf8d82 0x9641234cb1886a 0x32d60b485749967) (w 0x14da5e8c02717a1 0x1d3411e4cb7881a 0x155429b4cb98e26 0x32f61b088989977)) (q (w 0xa3a65fc3a11135 0x129c2274cc1857e 0xe6437244a78926 0x14dc280892c9987) (w 0x25ea662ca9d081a 0x7da303c6050c0e 0x1c62663c3af075a 0xf42664c16b02de))) (q (q (w 0x1b8a665c359073a 0x33361ce83d1062e 0x333e14a82990e25 0x33460b681710e2d) (w 0x334e2d285a107d9 0xd5c1e84cd58b86 0xa640f74357871a 0x32fc4334cd7852a)) (q (w 0x8c1428c7e997f 0x336615b828c98ff 0x13aa66dc09d0925 0x8741484cdd8a02) (w 0x14245444cdf94c6 0x27de08a89f69513 0x2d5a670c20b0be9 0x2af42b44b578a02)))))) (q (q (q (q (q (w 0x15e44eb852099c7 0x339e25885c899cb 0x2e6a674c2cb07c1 0xec41ee4ceb876a) (w 0x33be5ae87b499db 0x33c6080817b034d 0x1e3e14f85ff0f1d 0xa2a679c22d0439)) (q (w 0xe9c4e44cf58416 0x33e6130865a99ef 0x1e237ac6f515b5 0x33ee0d281a704ce) (w 0x33f60b285b30375 0x2a67fc40507d9 0x123a680c0e900aa 0x7e413e4d038142))) (q (q (w 0x1b1461086c29a0b 0x27404f800a9843 0x34164d78d049a0f 0x34262988bd10a6d) (w 0x342e0f882b71431 0xf523b1c76304f9 0x31dc29b499d933a 0x343e075800a9a1b)) (q (w 0x337c10e81f10491 0x344666f805b1496 0x7da514ca290921 0x1d1c2484d1384be) (w 0x34561278a3a8e8f 0xd1268bc44d0b09 0x280c4534d198426 0x26761a7899c9a37)))) (q (q (q (w 0x17cc2fd822d0431 0xe440e983d28433 0x2a7428085369a3b 0x102c2fd4d1f881a) (w 0x348e20582189a43 0xd1410d81f31505 0x349668685389507 0x7f610181fd1475)) (q (w 0x19aa101c2a1106d 0x100c6104d2785d6 0x1a0c3fa86489a53 0x1fd636286c30bfa) (w 0x9e2695c7ff0cd5 0xbac1994d2d935e 0x2d2614f8b489a5f 0x102c542874715d1))) (q (q (w 0x34c616387a88e8f 0x34ce21a842d0a6d 0x29f2379c6f31835 0x29f629c8533004a) (w 0x34d654180230689 0x34de01180250bf5 0x34e61f3895d18cd 0x220a69dc6790bb1)) (q (w 0x8e451d4d3d84fa 0x7e46494d3f846e 0x26bc391827906e6 0x28d651a86e09927) (w 0x1242535c40714d5 0x35062558b4d085a 0x2a9a6a1c60f0be9 0x35162e385cb0b42))))) (q (q (q (q (w 0x113a6a3cc550b91 0x113c2494d4988ca 0x353613481f69a97 0x196a6a7c4051309) (w 0x32942e44d4d9a9a 0x354e231844e9aa3 0x105a6aac6610bb1 0x9b40fb4d57885a)) (q (w 0x356628786c284db 0x28ea6adc42b082d 0x6626aec06300ca 0x195a0b3c16701f2) (w 0x17ec3124d5f8c32 0x24c042883a9ac3 0x35962a989909ac7 0x28826b3c49b0c99))) (q (q (w 0x48c2914d698126 0x227c0b1886c9ad7 0x22a40b188769adb 0x35c614f88b09adf) (w 0x22b26b9c0931161 0x35d6428889d137e 0x9226bbc7170ead 0x2e2a6bcc28b04b6)) (q (w 0x2e2e146828b00aa 0x1ada6bdc3a703ed 0x103c0164a35946a 0x104e5ed8412805b) (w 0x13aa5bfc4cd16fd 0x18d46854d7d8a06 0x35fe2ec85f69a17 0x189a6c0c23f1105)))) (q (q (q (w 0x2acc32e4d839a66 0x361e2ec85f49b0b 0x1afa6c4c211068d 0x29c44664d8b8bde) (w 0x363e34288f89b1b 0x1a144234d9191fa 0x1b446924d939096 0x171c55a85ac9a4b)) (q (w 0x365e12383889b2b 0x1d0a6ccc25903ed 0x16b26cdc38901d6 0xe941ee4d9d8a12) (w 0x10fc21e879a9b3f 0x368e1c382909b43 0x7dc1d282fd0711 0x369614182b30572))) (q (q (w 0x172a6d3c47100f1 0xfa42d64da98a76 0x36b655e8dab87ce 0x36be2c3853b0b8d) (w 0x36c62998b0d0269 0x36ce69b8215051d 0xfb26c3c6d11b0d 0xa3a6dac4b7097a)) (q (w 0x7da6dbc021004e 0x36ee15e8db9856e 0x1b0c6dec435166d 0x2cdc3624dbf8d82) (w 0x36fc354850b07d2 0xc5422c84209b83 0x1b7c3238253044a 0x108637f86490dc2))))))) (q (q (q (q (q (q (w 0x9226e1c281067d 0x19226e2c28f00ae 0x372614f8dc78bfe 0x2f2a6e5c3ab07b5) (w 0x19625e5c3e91566 0x2acc2e14dcd8c1e 0x12fe25f83ec9b9f 0x10526e8c505154d)) (q (w 0x374e2778bb9000e 0x17d26eac4350c51 0x25b413e4dd78c2e 0x255e2a2895692db) (w 0x33ca6ecc61507d9 0x376e00380ed0682 0x3776258809b091d 0x105c6efc4631645))) (q (q (w 0xef437b4de19636 0x13346484de38b52 0x31660b48c589923 0x3796456854510a1) (w 0x34226f3c4cd1969 0xf826f4c0050056 0x3cc1854deb8572 0xa3233bc3210cee)) (q (w 0x37b621886250caa 0x37be1f483eb0985 0xc8419f4df18b86 0x14cc33b83409be7) (w 0x4c40054df58d86 0x165422485849bef 0x37e610881368893 0x37ee298842d1631)))) (q (q (q (w 0x37f615983b707b5 0xc2a6ffc0570515 0x38061a2833f01d6 0x167c701c63b0ded) (w 0x10cc01c4e0587d6 0x3826303864a9c0f 0x25aa6ffcdff051d 0x358a705c3e70f6a)) (q (w 0xcfa706c4af0982 0xa3a707ce0106fa 0x1242708c231045a 0x35026f6cd571bda) (w 0x113c4864d4187ce 0x186c4114e1387ce 0x30ae0e18c2a9c2b 0x14c470bc42d0d89))) (q (q (w 0x386e1d483dc9c33 0x219a490c9211231 0x1a7c1f64e1d82c6 0x38862a58aa69c3f) (w 0x2a6c2e54e238b92 0x3826704864c9c4b 0x3dc16f86830651 0x26e40cc83750dc6)) (q (w 0x3de1cc87330efe 0x2d5a329c2650ca5 0x143c3794b578a56 0x389e0ec8cec8de7) (w 0x303a714c1e319d1 0x16cc59d4c0f8e02 0x33c61d68cf09677 0x312a255c4ab1abd))))) (q (q (q (q (w 0x16dc6b54c4b8dfa 0x321e2d78c869abf 0x2eb26b5c1331b11 0x16e45a34bad8b66) (w 0x2fde2178bf6968f 0x2fb24a4c5b31291 0x16dc5ff4bed8b62 0x2d9e0e18b6697ff)) (q (w 0x332a647c42f191d 0x16dc6284ccb8dfa 0x36263818dc898a3 0x27e26e4c5571c31) (w 0x16c441549f987d6 0x38560f88e149057 0x2b32490c7031241 0xf9c4fd4acd8dfa))) (q (q (w 0x2bee2dc8afa93f7 0x3392612c7011849 0x1c046664ce58b5e 0x2bc62d98af0999b) (w 0x1fe24fbc5b713ed 0x1c0c5cf47f98b72 0x205e37e8816973f 0x2e625b0c70516c1)) (q (w 0x1bfc3fa4b998e0a 0x2b263828ac88feb 0x2960528005014d 0x29e09c80070275) (w 0x322209cc6ff17e5 0x155c623413b8b5e 0x32263698d2497e7 0x2fa25a4c7071691)))) (q (q (q (w 0x16bc6484be98e02 0x1e3e383878e9923 0x18ea692ca631bd9 0x845d9463b84be) (w 0x37b610883449767 0x61e0028007030d 0x33aa70cc58d1895 0x38ae1f083dd0572)) (q (w 0x7da716c4c715a1 0x17bc6794e2f9c22 0xecc1ed4e318056 0x37fc12f82489c67) (w 0x355c2454e358516 0x38e654f86c29c6f 0xa3a71dc3f50bcd 0x174a71ec07d03f2))) (q (q (w 0x1c10d4e3f8fc2 0xfd447a4e418616 0x105429b4e4391a2 0x84c1048a189c8b) (w 0x392601083449c8f 0x36fa6e2cdc50515 0x384c20b4e4b8426 0x393e72583449c9b)) (q (w 0x123c1f7843b19c9 0x394e02d8b8a9ca3 0x18a62fa8bdb0c51 0x2adc2e48a8d0b95) (w 0x140c26185c2951b 0x182a72ac3e907d6 0x161c5f24bd997b2 0x396619286c09caf)))))) (q (q (q (q (q (w 0xd0272dc09d0015 0x241272ec6c10642 0x23ea72fc8f10bfe 0x1934730c8ed0bfe) (w 0x104e20985fa9cc7 0x208a732c68511bd 0x14142994e67845a 0x37fc01080a29cd3)) (q (w 0xe2c4e04e6b851e 0x39be71a865a9cdb 0x1b8a738c2c107c1 0xea739cbad12ee) (w 0x33dc4e04e758872 0x365a73cc2091cef 0xf6a73dc00901d2 0x4bc1a04e7d859a))) (q (q (w 0x3a062d28a9a9cff 0x25ea741c029026d 0x8a45fe4e85893e 0x367c0fb4c2d985a) (w 0x3a2610986289d0f 0x1ea2745c2f703ed 0x14143544e8d8566 0x240c34288fe9d1f)) (q (w 0x21ec2c688e89d23 0x1e1e38a87869d27 0xf6a74ac6851131 0x4546434e978572) (w 0x3a6e2878c209d33 0x316e312843118b5 0x1e7a74ec5ff0d6d 0xac24847598eb2)))) (q (q (q (w 0x5840af87189d3f 0x58629f879e82bf 0xf841d383a517a5 0x2ce43614bd387ba) (w 0x3a86161828c9673 0x3a8e16282cb1d15 0xd02752c0290689 0x3a9e1818bfd004e)) (q (w 0x9c1068e8b0681 0x3aae29681369d53 0x2a680c0211a01 0x321a756c0eb1b6e) (w 0x35ac6fb4eaf8a8a 0x39260118e489bef 0x3ac6218842f0d89 0x4da759c4070919))) (q (q (w 0x1aa275ac5530aca 0xa4275bc30305ee 0x3a41a04eb98422 0xd0275dc3010712) (w 0x84c19f4ebd8262 0xd141078e8a9d7f 0x206c6254ec18682 0x32bc362481b8dfa)) (q (w 0x33d2761c61b195f 0x60c5c54ec58572 0x3b2665686c49d8f 0x27ba765c617195d) (w 0x79c1f085c7045e 0x181c2a086b49d9b 0xf82767c6fd12f6 0xbac19a4ed183ce))))) (q (q (q (q (w 0x1aa42828b0c9da7 0x1ec42414ed5995a 0x31e40054ed7927a 0x14c42bd848a98f3) (w 0x231c100888c9db3 0x3b7617c833e9db7 0x21c276fc48f1191 0x6ec4a48ee182c6)) (q (w 0x1b0a772c7211dc7 0x3b9e1ee86f70b7a 0x3b9c774c6510d81 0x183c2ce4ee787b6) (w 0x39f460e8ee69dd7 0x313460ec3db058e 0xdd40b188749dcf 0x1bac3604eed8efe))) (q (q (w 0x3b9c60e861b1ddf 0x1a5634a86c0983b 0x171a770c1731dc1 0x2a845864ee7930a) (w 0x3bc617588a69543 0x3bce091811310ad 0x6b40d3804f00f1 0x8c124828c9deb)) (q (w 0x5944344ef7800a 0x214408a88a09df3 0x213c08a888e9df7 0x1bbc32c4ef39de6) (w 0x3bfe49f89489dfb 0x3bf41ed4f0184f6 0x25be4b783dc9dfb 0x2172781c3b307b9)))) (q (q (q (w 0x8045094f0583ce 0x20dc4528113010a 0x134c0704f0790a2 0x7f407c810f05de) (w 0x3b9439b82370472 0x16cc0428cfd1e02 0x78442e817310ea 0xecc1ee81c103ce)) (q (w 0x23e44768843061a 0xb4414986c903ee 0xb341608883058e 0x1b3445386cb1dfa) (w 0x2143908cfc81c3 0xf740e081e110d2 0x134e41b81f70766 0x9f2390c9bb1291))) (q (q (w 0x2144214ee59dfe 0x134c0e08ee51dff 0x1b242ec85f503f2 0xb4416382c11106) (w 0x1b3477e8293059a 0x3bf416682c712de 0x38636588e301c2 0x23ca269cd2d0e81)) (q (w 0x1972696c8990402 0x10bc4c44ee58966 0x1bfc37d49898852 0x3c0609183369dfb) (w 0x9f413c80431a29 0x3c2e0b18c2a9e13 0xf42786c29f07a5 0xce2787c34f0396))))))))) (q (q (q (q (q (q (q (q (w 0xc5c0f742e985d2 0x4b40054f118446 0x3c4e0498a12825b 0x208a78ac50b0d45) (w 0x13346934f178c1e 0x1a3c3b788069a4f 0x9b2347c31305e6 0x23b2136c057009a)) (q (w 0x22ea3b7c48107ea 0x23b2440ca771102 0x3c6613e88930402 0x3c6e47e87891171) (w 0x3c7638387051201 0x216a78fc5a50f69 0xd445af4f218396 0x16343808e7296bf))) (q (q (w 0xb141ef4e738742 0x3c961fa84809e47 0x3c9e13582650195 0x6ea794ca631105) (w 0x3cb60b98f2b810a 0x38025a7c39d169d 0x4c1034f2f8cc2 0x18a2798c27904f6)) (q (w 0x1b82799c5f51c22 0x1922357c6490d5e 0x3cc236ec6b70dba 0xcfa798c7130e92) (w 0x2643fb4f359d16 0x283e04a8a0e9e6f 0xa3279cc38b07b1 0x1e941ff4f3b813a)))) (q (q (q (w 0x292a79ec71907ff 0x8441474f3f813e 0x2f462258bd09e83 0x25c7a1c44b091d) (w 0x3d1e0b787089e8b 0x1b0a7a4c60f0d81 0x82c6eb4f4b8aca 0x1fb639687ec9baf)) (q (w 0xf4a7a6c16310dd 0x208a51ec6e5147a 0x196a7a7cdcd04be 0x32743a04f518982) (w 0x3d4e25885ca993b 0x16846da4cef99de 0x1ed47aac5cb0b8e 0x164c6314f5796ba))) (q (q (w 0x3d661568d6698c7 0x2aca7adc1f90671 0x1f41474f5d96a2 0x27ee25189fa9ebf) (w 0x172a7b0c4af15b9 0x47c3844f639b6a 0x3d9e18e89c09ecb 0x3da621c84330cb9)) (q (w 0x5540a8801d147d 0x8c679401d8646 0x3dae55385c2947f 0x3612349c4f90d25) (w 0x36d42e64f6d8c32 0x3dc6126892a9edf 0x3dce5f2855b0b8d 0x36d20d6c50d0359))))) (q (q (q (q (w 0x3dd62e385c90aba 0x3dde3c5877d14c9 0x194e2e486530ded 0x2d1a7bcc7031d39) (w 0x1074306473f8e7e 0xfb22f4c5e50bd2 0x183632d8a2508de 0xcca772c2d11dc9)) (q (w 0x3d1a1a9c35303f6 0x3dee3898f4782d6 0x17227b2c1191ec9 0xb447becb410c1a) (w 0x3e062ca8a9e9eff 0x8e40ff81fb05c1 0x2a7c4b54f83846e 0x2a9c54f85ca9f0b))) (q (q (w 0x2a7a7c3c5a10b4a 0x3e262e485cb0b4a 0x19b27c5c69b14a9 0x201c2e886690d26) (w 0x1a4e389871b0e8a 0x22c38b474583f6 0x8dc13c4807811e 0x1924211860a9f1b)) (q (w 0x182e12982570c96 0x339a7c7c4c116b5 0x14243064f9183d2 0x3e567b287129f27) (w 0x9ea7cbc4af0cb9 0x18dc6004f99927e 0x12fa600c65b0cba 0x2c8225ccc010972)))) (q (q (q (w 0x2b8c14644bf85f6 0xcfc6ff8eac95c7 0x20f2756c2131a32 0xc846e04f9b810a) (w 0x49c0054f9d9b7e 0x1a5421a8c2e9f3f 0x10d43614c2f8e96 0x3e86608869d0c4a)) (q (w 0x2fa27d1c1f90bcd 0x16645ad4fa5853e 0x2d0430685ca96b7 0x3e9e04989488c1b) (w 0x38027d4c2091c01 0x171a7d5c27d03f2 0x4341a24fad953e 0x3ec625e89849f5f))) (q (q (w 0xcf27bac1e51ee9 0x7618e81f3003a 0x3ece30782c11641 0xbd27dac4cd1491) (w 0x1e9c44942f58eda 0x3ede62888928edb 0x3ee63c5873518a1 0x5e27ddc3511125)) (q (w 0x9fa0bcc7110e62 0x23e2398c1bd127e 0x1c5c66b493f8606 0x3efe04f828e9f7b) (w 0x9d47e0c28f1105 0x3f0e149807d03f2 0x224a17ac0db05e9 0x2e2c4414fc58246)))))) (q (q (q (q (q (w 0x3f1e14588829717 0x1e9a7e4c2a707a9 0xe8a577c12315de 0xf941fe43a38f0e) (w 0x1e1e508888287cb 0x258a508c09d14c5 0xe844364963810a 0x25964b288829f97)) (q (w 0x23227e6c3490e25 0x2440bc4fcf8126 0x9846e64fd1811a 0xb2425c4fd384d2) (w 0x3f5604f82908973 0x258a7ebc0851441 0x1d5c11e4963853a 0x59441847578e2e))) (q (q (w 0x2cce2ec8b329fb3 0x220a7edc07d18a1 0x2144184fdd9382 0x3f8650088749fbf) (w 0x220a21cc4390071 0x13345d64fe3938e 0x3ede4dd8fb69fcb 0x220a7f3c6170bf1)) (q (w 0xd4447d4fe9810a 0x3fb62878eb69fd7 0x1972379c6f30d85 0x3fbe259861b059e) (w 0x3fc611f82b50519 0x32f65268cbd109d 0x29ee5268a7b10a5 0x6f27f9c9ff1105)))) (q (q (q (w 0x3fde08a8ff58126 0x3fe615d8209051d 0x1e7a7fdc29f1041 0x24c4326415f82be) (w 0x3ffe04288449ffb 0x26b2800c4550881 0xc4c17a50038402 0x21241a888348627)) (q (w 0x2f3602f8bcca00b 0x6ea803c5131419 0xe844815009926e 0x594472500b90ee) (w 0x34141a2500d90ee 0x403e49b8cfc9a0b 0x21d2808c17316ed 0x58c5bb50138722))) (q (q (w 0x8044b68f24a02b 0x405e0868d0492db 0x23e280cca210e82 0xa74421501b8d92) (w 0x12fe25f81f6a03b 0x380280fc3bb03ed 0x3cb44215021841e 0x26ec1398948a047)) (q (w 0xe4c49e8be9193a 0x314446b502582e6 0x40a609188d6a04f 0x40ae46981231121) (w 0x1f1a816c9bb19f9 0x106c1fe502f962e 0x40c60b2887487fb 0x4ac04c82170059))))) (q (q (q (q (w 0x3a2c590402d8066 0x140038188a067 0x40d6803815a8313 0x40de0028007031d) (w 0x380270fce1f0d85 0x2cb40fb5039845a 0x40ee17d8e7e965b 0x40f6382829f16bd)) (q (w 0x40921d1c2570745 0x1c1c7fd50258e02 0x40fe75b86c29ff7 0x23da820c2eb0fb1) (w 0x80471d5043853e 0x22341a888cea08b 0xbac266866ca08f 0x412e34c8f48a093))) (q (q (w 0x5d60ba81770e2d 0x1e5a0bbc6990d81 0x18cc5a2504d8992 0x19661348658a09f) (w 0x133464381af0ae9 0x414e0b181baa0a3 0x23ea807d00f0fa1 0x415647e88f7183a)) (q (w 0x20ea811d023114d 0x3a7445650579e5a 0x210a82cc8a51152 0x417647b905b8542) (w 0x22ba82fc64d11ed 0x7d416b50619292 0x78c594506383e6 0x419e049889ea0cb)))) (q (q (q (w 0xf72101c2031151 0x2f4a6bdcd9f1af6 0xa8441d4bd383c6 0x58c5a350699196) (w 0x387670e8888a0d7 0x41b641b81631061 0x2282837cd6f0542 0x408c4714f4d9e9a)) (q (w 0x41c649e89bb2047 0xf72839c3a71e45 0x33ac56f507599d6 0x41e616383daa0ef) (w 0x1b8c06984fb0d1d 0x66440a8bad170e 0x1ccc3bf89d51372 0x2140e28cfd0e6e))) (q (q (w 0x3f5c41e40d38732 0x1a3e042901889f7 0x23ba5c3cd6d16ed 0x5cc4564fd787ea) (w 0x1cac0a1507b91d2 0x21441b4143926e 0x41f66b18a208e57 0x20ba759c44f1d65)) (q (w 0x41fe0dd8ac7010a 0x2172795cf2b1079 0x2ff46575081822a 0x2ff60f982290462) (w 0x219446f8b6710f9 0x42164fa8e00a107 0x422843ccfd10d5 0x42260d181a90a22))))))) (q (q (q (q (q (q (w 0x4da845c1dd20e9 0x2c8419f8341042e 0x423e0ee8b28a11b 0x2e1a0eec1dd1575) (w 0xfd44fb4b879ad2 0x14e40158a7ea123 0x24c6b65093868a 0xf6a84ac1bd0372)) (q (w 0x4184475426784ce 0x19f461386c2a0c3 0x17b43404c278ce2 0x1af42f950978d82) (w 0x17bc36250998a62 0x19bc84c852d2137 0x309c1a0833f212e 0xcec29685faa12f))) (q (q (w 0xd142f78538a133 0x19cc36186c12132 0x309e61390970cf6 0x425e163865907b5) (w 0x4266457817311d5 0x2c444c084650cb5 0x427e63e8536a13b 0x34e4850c6791249)) (q (w 0x20da69ccae90816 0x6e4042883f02e6 0x19cc6df50a3837a 0x429e29686c4a14b) (w 0x2312854c17f0b09 0x26b282bc89f20ae 0x427a4d6c3db0526 0x2f444c0509f8816)))) (q (q (q (w 0x24944918b4317f2 0x18a42058c3118fa 0x34d474f8a8297a3 0x7cc8104c7d868a) (w 0x1ea44e483da9d3f 0x42ae6989032a043 0x383a856c5050d85 0xb341ed81f3041e)) (q (w 0x42c60f98ec2a15f 0xf6a859c22d1c1d 0x176469050b586fa 0x2d0c2828bb8a16f) (w 0x102c29b50b98816 0x41e61db9078a177 0x382519c7251465 0x5cc46250bd8ca2))) (q (q (w 0x6f40dc809320ce 0x43062ff8a32a17f 0xcfc590822907b5 0x4316205892ca187) (w 0x380e0fa83b31c05 0x39a652e8e690d4d 0x208a863c07d1441 0x7c416690c98c26)) (q (w 0x32167138c84a197 0x2afe014852d157d 0x21a4866c1651145 0x23a40b180d2a19f) (w 0x2424456884910f6 0x418c19283da81a7 0x5542838a0ca1a3 0x28360978e7f0a66))))) (q (q (q (q (w 0x24c615089311acd 0x2c82869cdc11c01 0xac10d50d5863a 0x3ff62ff8ffca1af) (w 0x39065908e411c01 0x2c8225fc26f097d 0x326c1f050d98c36 0x2b9448988709937)) (q (w 0xe9c5fe81f6a1b7 0xf741f08bfd874a 0x83c11885f4a1bb 0x24be497827aa1bf) (w 0x3802870c67b21bd 0x19641ef50e38452 0x10cc01d4659858e 0x39d2872c0c50196))) (q (q (w 0x9bc4404e758466 0x3c962da8f249103 0x39ea7acc7071eb1 0x7cc7654e7b81d6) (w 0x3c4e2dc8f129d97 0x3eca49dc7071275 0x1c0c6e34fb38c36 0x42c660e90b09b8f)) (q (w 0x33ba72ac5011ca9 0xfa47b64cef83ae 0x3d5e0eb8f569edb 0x2bca2dac5b51fed) (w 0x7344b14af38b6e 0x1dbe2d7876e92c7 0x182a51ac6fd1469 0x16e46b441ed83da)))) (q (q (q (w 0x16c62d88ed68c17 0x50a39fc5b90e7d 0x16bc82841438392 0x35a637e8e088b5f) (w 0x376a5f8c70717e1 0x16cc7964ddb81e6 0x2d7e3828b5e9c13 0x2e465d28b9107b9)) (q (w 0x232c4638d8d1231 0x3cb624088c89daf 0x240446c8e911549 0x946864e9190be) (w 0x3a7c0fb4d0d9766 0x414631a865a9fef 0x439e1d9906307b5 0x40e2874cce903ed))) (q (q (w 0x3a126c1cd8303e6 0x1934346868b06c6 0x3a1635a86bb0c92 0x4ec35a85dd0ccd) (w 0x207c3de87fd101e 0x2fba2eec4cd1032 0x210c42e8667810a 0xd8c6ae80ac8ffb)) (q (w 0x504088810f06b6 0x1c9427d8acd0e4e 0x20f446c80850542 0x215c46f886f11b6) (w 0x199c46e40ad8ffa 0x2b40a0c84910c6 0x21643698de4815b 0x24dc83f8cfd02c6)))))) (q (q (q (q (q (w 0x213441780850e82 0x57c795435b8a8a 0x50c49b8111093a 0x214150874109f6) (w 0x20f446c85470a92 0x2b41ad885710de 0x2dfc42c40ad8282 0x57e2a2885c8287)) (q (w 0x79c1adc7fd11ad 0x20ba1b1c1c103d2 0x2b9224ec8490a8a 0x2e9474344fb822a) (w 0x21d470c88e28a8f 0x1a1448c880d1372 0x16342ee8c4a8a93 0x1a142a4887711ca))) (q (q (w 0x2adc2618a8c8a93 0x199e6d78acc8bbb 0x2e82393cde51141 0x50c42647fd9d3e) (w 0x50e34285451bca 0x33ac437858d1035 0xe2c46f88dd11a6 0x228c2c68868901b)) (q (w 0x3bf438f8d6896ff 0x13345aa8cb497df 0x24244748e93115a 0x14042c24e1990f6) (w 0x3a4e02c85849d0f 0x171a333c6671035 0x7240a04efd9d0e 0x23aa0a0c84910c6)))) (q (q (q (w 0x7244214f2ba106 0x6b42e3503990ba 0xd8c1ee41ad8b42 0x20fc0e48858a0ff) (w 0x236c5b38878a107 0x7244184b6790c2 0x206c2c6884d21d7 0x504056908316ce)) (q (w 0x43a449e89bb1e56 0xe2c1d383a9074a 0x17da056c36320fe 0x152424088ed07de) (w 0x26546b185d91192 0x125429d86fb0f5e 0x26560e28cfc8a93 0x23ac43e90ed810a))) (q (q (w 0x163443750ef9096 0x161c2e4854911a6 0x24f44dd90ef1036 0x239c87688788a93) (w 0x3f9447450ed908e 0x43b42a488dd10f6 0x3b34118822921de 0x2bf44ea83e11742)) (q (w 0xea4137893d1376 0xd8c05683dd0716 0x2d2a056c0ad17a6 0x22bc4758549822a) (w 0x7247044bd390ca 0x215c41e88a111a6 0x22ac2a488e69c13 0x23da2a4c861108e))))) (q (q (q (q (w 0x161c2e3853b1232 0x2f4c7f2c81b0d0a 0x9bc3fe88ed1086 0x24f44dd87251016) (w 0x50470485490716 0x24f44dd8363015a 0x2b444364141a0fe 0x15e406b8019083a)) (q (w 0x321c09d858d0fb2 0x25ea00cc173099a 0x13cc00c88e50c0a 0x1b8411385c70ad2) (w 0x12c435a858716fe 0x50c333881b0d0a 0x36b4795830d151a 0x1c9440c880b077e))) (q (q (w 0x2bf44ea88270f82 0x33ac1c5893d1376 0x50e16283e08033 0x33ac70c40198032) (w 0x2d9a00cc80d0032 0x33a400c88e719d6 0x24f44dd907f0282 0x23f200cc0ad06c6)) (q (w 0x1ff447d88ed1fca 0xe2c392880b04de 0x506056836307ba 0x161c2e38acb0f69) (w 0x161c65a45499036 0x1524457887d1eea 0x161c7ba4549899a 0xe2c2a488eb1036)))) (q (q (q (w 0x152657e89d5190a 0x20342a48f571c31 0xd8c1ee814119d2 0x6647c80ad0032) (w 0x21da056c1c310f9 0x1b4c00c41418386 0x418c1148e0e8a93 0x9bc333c3e11742)) (q (w 0x163a3fec36307ba 0xfc408a90950386 0x232c42f80930902 0x2362303c45d0c0e) (w 0xc341d886071ad2 0x15a435a84f303ee 0x2af47c884950a76 0x1b842c385c90b8e))) (q (q (w 0x202c3f986851036 0x1bec3d787251032 0xa4c1c5893d1376 0x2b4572460784c2) (w 0x7dc08a83b110fa 0x181c46f8865115e 0xf8449e89bb04c2 0x152400c856b07ba)) (q (w 0x181e1b187fd19d2 0x2e6a406c1c315c9 0x454406887b03ba 0x237443188ad07ba) (w 0xd8c3fe8ce90c0e 0x7762a4893d1376 0xf741d883b51fed 0x12545cf8e5f0c0f)))))))) (q (q (q (q (q (q (q (w 0x203443c85990b92 0x22ac47f8545022a 0x77443088db120a 0x26ec392801906c6) (w 0xf720eec549127a 0x1ed42e545498cce 0x164c2ca8db50ccf 0x6413785491eea)) (q (w 0x43aa00cc36303ba 0xd6c0eecae70386 0xb441b1896919d6 0xf841b183dd0032) (w 0x714572435b86c6 0x1ff62ae8be48a93 0x395c40d48db8b8e 0x43bc5448be491cf))) (q (q (w 0x211c2a4887896cf 0x15745b388e71156 0x434095803902b6 0x41941df8323003a) (w 0x272449e89bb1c16 0xe2c4b483e104c2 0xd8c00c835b07ba 0x644b483dd19d6)) (q (w 0x714510454986c6 0x74042887b021a 0x15240fb88490762 0x41941ee83e104c2) (w 0x641b1896906b6 0x7cc1188cae8033 0x152684583be86b7 0x11c44fc80a9018d)))) (q (q (q (w 0x2471c8db51596 0x26fc3608e75211a 0x85c2f786c30ab6 0xc944fa8b210d82) (w 0x9bc5d08549063a 0xd6c1ee8bfd04c2 0x2a600c836307c2 0xc741928fb30d81)) (q (w 0x32bc3078e408a93 0x2ff41ad80a90a92 0x9bc00c83dd07c2 0xfd4470401986c6) (w 0xf82054c525190e 0xf741d58f0321c6 0x3b8a43cc01906c6 0x3132473c93d1376))) (q (q (w 0xd8c00c83dd10f2 0x171c52e86528033 0x172c6468a8c8ca7 0x272624d8f2490f3) (w 0x3a1243ccab710f1 0x21743f9880b0a8a 0x23b42ff872511fa 0x210c47d829311ae)) (q (w 0xcfc870836319d2 0x11225b3c0190452 0x148c47187b5098a 0x229c46b81730016) (w 0x1f044dd81bf02ba 0x14ec413893d010a 0x23dc5b38ecd15fe 0xd14182810d1086))))) (q (q (q (q (w 0xd8c6748229067e 0x229a224c0190da2 0x3b7a5b3c0190da2 0x1a2c5f7849508f2) (w 0x5a42bb86e30876 0x9f4471807d0b1a 0x27d443a81f90d9e 0x23f40fb830d0762)) (q (w 0x20644ea898b11f6 0x2d9c3928afd0df6 0x98422482930716 0xf8447b801920fe) (w 0x133c22b444986c6 0x20c65a8c591986 0x238c13e858d0112 0x27d443a86cf03f2))) (q (q (w 0x235c0fb88430762 0x262c64988fd0472 0x1bec3a0881913aa 0xe2c00c872515fa) (w 0xd8c1f082610526 0x25a483f83e105a2 0x20e5b3844906c6 0x620afc15f11ad)) (q (w 0x172200cc0830d92 0xae444140838b2e 0x11261048e0e86c7 0xd8c1ed81f31106) (w 0x37e41a044578032 0x3a2c6e18ebb067e 0xe0018c6e88f3 0x11e61ed8e8d08f1)))) (q (q (q (w 0x1a2e46a854510b5 0x79c441845708f1 0x58c56344798032 0x23b46c8892096cf) (w 0x35bc5634b7f82be 0x26ec5bf88d910be 0x45480a4b7f927a 0x237443188ad10f6)) (q (w 0x7840e0847916fe 0x3a24441447983ce 0x6423c85d91737 0x27d4707447988ae) (w 0x13ec43b4bd38426 0x33dc5bf4bef90be 0x33dc80a88ac96ff 0x237443d8863022a))) (q (q (w 0x3ab44414b7f96fe 0x7840f38b7f17fb 0x6422b847907ae 0x647ee84578382) (w 0x220c2248cf688f3 0x112623c83a50032 0x316650c82691459 0x11e42248a5307ae)) (q (w 0x8246e2445788ae 0xed4646c1f718df 0x2f4c1eb84570762 0x11e400c84491106) (w 0x115e7b480388893 0x220a23cca5318b1 0x271600c8449138a 0x2b9a4fec9fd07b9)))))) (q (q (q (q (q (w 0xae44218b7f0392 0x220c4fe83dd057e 0xf7467584490032 0x112400c88830572) (w 0x30d42b18c5495cf 0x125476b85c90b96 0x1fcc4058b9f1ace 0x17fc49087251b26)) (q (w 0x2e7e0e28b7696ff 0x2dfc43b88451ade 0x172c703815a96ff 0x210450f8b9e97a7) (w 0x2f4c29d8b7f10e6 0xc8c00e810d0256 0xafc15c8293077e 0xae464283dd0566))) (q (q (w 0x644e2888313fa 0xc8e2248ae707ba 0x21ec08681c52029 0x7dc42483b1003a) (w 0x4fc1ee83231aea 0xae415f82b315ce 0x271444184490786 0x1764744401d8032)) (q (w 0x112400e83e0827f 0xc8e7388882803b 0x7600c8449003a 0x229442d84fb10e5) (w 0x2fbc454444991aa 0x13ec43d49c591b2 0x2b9e46e8863115a 0x24f44dd84fb10e9)))) (q (q (q (w 0x784453885d11ae 0x79c00e81c10da2 0x2dfe5ce83dc89f7 0x26ca5cec2bf07c1) (w 0x337455749b3876a 0x1a0436780ed09d6 0xefc19282fb0682 0x13ec1f083dd0566)) (q (w 0x6436888830baa 0x50442f4aaf803a 0x13ec7158aae8283 0x35e2557c0191106) (w 0x27f410983df1bfe 0x1b4444184fb155e 0x270200ec01d0032 0x371223cc2c108f2))) (q (q (w 0x208c51684fb845a 0x2e7e77f9018955f 0x2e7a347c68f1091 0x220c5f7c1c103d2) (w 0x43a45cf4c858526 0x36a44904c938526 0x17fc3268d8f092a 0x330c05688649987)) (q (w 0xa4c4768c930282 0x1fcc1ee83a7074a 0x70c3474c938e4a 0x218c67b887b19d2) (w 0xa4c64283dd1926 0x1a3e64288831c36 0x324e5f781e920b9 0x1a3e441868f07c2))))) (q (q (q (q (w 0x1a3a661c1c91091 0xbdc4f4468f8da2 0x35a67468341068a 0xf740ae81c116ed) (w 0x43414083a50712 0x271c17b8341067e 0x43486382889aeb 0x27a419f834506f6)) (q (w 0xf841ed81c1074a 0xdee3478e8d1aea 0x220a347c3ef1711 0x35ea5c4c3e11926) (w 0xd145c48c850452 0x324e00e837b025e 0xbdc6498e8d13d1 0xdec73f812f068a))) (q (q (w 0x8a4720437b803a 0x7cc86a49e99c02 0x2e2464283dd13d2 0x229c57288749713) (w 0x7043a0893703c2 0x12547a14c85821a 0x17fc6b3864d1192 0x1c943f988ed1086)) (q (w 0x844142800b0daa 0xbe447b8c85068a 0xdec4e382bf0526 0x324c64283409927) (w 0x2a642c37b1712 0x193446484951e86 0x1b5447b85ff1ace 0x35ac75e82851086)))) (q (q (q (w 0xf7418e89f511da 0x271c39287f3190a 0xdec5c482bf0526 0x179a642c8fb003a) (w 0x7e419d80f31762 0x2ec618e8e010616 0x7dc57283b510e9 0xec443a4c93914e)) (q (w 0x8244538c9315ca 0x2ec41a0833f021a 0x1f943a089370bfe 0x23ec47688f7104e) (w 0x2e241f083db0382 0x2e26642801d06f6 0x98454d85a5077d 0x2fbc1ee85cb0b92))) (q (q (w 0x2ec6149864d092a 0x2fbe0f4905b17dd 0x9845d881f3097d 0x17fc5f783dd07c2) (w 0x2d2a25fc7250fe6 0x29e41ba4b4b821a 0x29e64068163021a 0xd044718b4b10b9)) (q (w 0xbec367903b1086 0x2d2e45389c7057e 0x1d04391893714f1 0x78443a4a799e0a) (w 0xf841ed838b14f2 0x12fc44188a71696 0xdec00e8741126e 0x23ec47b88ed1712))))))) (q (q (q (q (q (q (w 0x12fe83189e886f7 0x211253cc4c30b95 0x206a5a5cd6f168e 0x7a45a54b898b0e) (w 0x7cc7d44b4b8382 0xed415983da9763 0x10864bd8420876b 0x348484f822d17a1)) (q (w 0xdf44d64bd19862 0x4341a0834503f2 0x7040f48d6320fa 0x741bd85d917a2) (w 0x1b4c80649ad9106 0x3a2486f8eac97df 0x26b61bd85d9135a 0x1d04804906f2031))) (q (q (w 0x17645e881e91ac6 0x220c1bd801d0382 0x58c39f4c85935a 0x3a7c09f8c849927) (w 0xdd209fc37b135a 0x32161cc89ad82c6 0x170425490a11685 0x102c69c813313e2)) (q (w 0x358c4734d398d9e 0x7a445386cf1a72 0x4fc36888830382 0x18a2473c01d06f6) (w 0xcfc756867b0572 0x4fc4738d398426 0x2ad453c413f86f6 0x3b042fb84090a5a)))) (q (q (q (w 0x9845d0820f0462 0x2f4487483dd07c2 0x741bd83a50bb2 0x4fc1ee83e104c2) (w 0x26bc7e7827c8bef 0x220c2ec8bd10e82 0xa4c2fb908503f2 0xdec00e83dd07c2)) (q (w 0x2a6c55845f7827e 0x367225bc4b71b6a 0x102c7c88f5313f2 0x29e678988c891cf) (w 0x29e4558c1c310b9 0x7e408688e710ea 0x27d483183410d9e 0x9841df82fb2076))) (q (q (w 0x220c1ee83e10526 0x1cec3d78f2c91cf 0x17dc36888e694f3 0x17de09f837b003a) (w 0x4fc2fb89fd07c1 0x7841ee413f86f6 0x4fa2fbc13f0752 0xdec30388e783c2)) (q (w 0xcfa2fbc13f0bee 0xf845d0820f21c2 0x27f62ba88e28c0f 0x181c1bd4d6b93aa) (w 0x4fc47385f716fe 0x4fc69c85f6827f 0x1554506413f86f6 0xd045fd909286f7))))) (q (q (q (q (w 0x1ffc6b18a21021a 0x42cc32e45f795fa 0x40cc0f982cd1cfa 0x181e09f8d31095e) (w 0x181c47c86850bed 0x17de00e88830382 0x23f2303cde9068d 0x43430545f78bee)) (q (w 0x2e440f485f691cf 0xa4c5cf45f7827e 0x2c84720831d07b6 0x784506c88314a6) (w 0x17dc09f81c103d2 0x28360ee8a0c96ff 0x13041c58b890b91 0xdec47c8a0d177e))) (q (q (w 0x17dc5bf801d027e 0x212c77288d0941b 0x43404280931b06 0x58c40680ad0376) (w 0x2834457887d10ca 0xdec09f893d1376 0x745bf85f71106 0x4fc4b490748bef)) (q (w 0x17de47d8b7f0bee 0x1f470689df1ac5 0x28840868ec0901b 0x7a440681c11a62) (w 0x283600e813f0bee 0x102c69084af15d5 0x2836506888296ff 0xefc29c85ef212d)))) (q (q (q (w 0xf6c335831d098a 0xd041a2829305be 0x43457e87ff2032 0x7045c4c6851442) (w 0x21f25cfc1e9101a 0x23e25fdc8af20a6 0x24f44dd8bfb173e 0x740e081e9101a)) (q (w 0x2834441813f0bee 0x151a506c8fb03c2 0x2e245fd4547a15e 0x77447c893d1376) (w 0x2ca42a3837b101a 0x4fc00e85f7141a 0x20347bf85ca8a8f 0x41d42a34b899c1a))) (q (q (w 0x4fc2fb8a0d215e 0x16545e583ec8a8f 0x2ca40694b9f8b26 0x2e7c2c38b910656) (w 0x41d409f801d17ea 0x42bc50688830a8e 0x41c2069c13f0bee 0x220c36781e90382)) (q (w 0x41c22a3c0d30da2 0x220c1bd8b2903ba 0x4fc36885470d9e 0x25a483a801d01a6) (w 0x1daa00ec13f0a8e 0xc6c17986310f2a 0x1b94371823708be 0xddc0cd819902ce)))))) (q (q (q (q (q (w 0x21741cc8c850b1a 0x34e47188fd10ea 0xcfa0b3d03111c5 0x270467b837d0412) (w 0x66e09f801d0333 0xbce09f801d08f2 0xbcc16083b5155d 0x3ab409f801d0336)) (q (w 0x7609f801d0582 0x7a425f413f8d9a 0x66c78189e88337 0x408a0cdc13f003a) (w 0x24f44dd81e90d96 0x70409f8883003a 0x66e0cd83e105e7 0x66a18dcb711641))) (q (q (w 0xdca0cdc01d0d92 0x436a1dac38b046a 0x235c45381151376 0x21846f3885888bf) (w 0x117c42b884d10a2 0x1b2c31586f70b0e 0x1f3c14983d71b8e 0x26ec0f089c50892)) (q (w 0x246434181c103ce 0x31341ed8827101e 0x1bec38f89c51762 0x7040f381e10892) (w 0x2b9c0af893d1376 0x66c00e81e103ce 0x4fc49e89bb0382 0x7da0afc01d0d92)))) (q (q (q (w 0x37ac0fb445f9762 0x3c0c0cd89b5097f 0x12fa0afc01d02be 0x7da2a3c9b51e06) (w 0x436a2fbce331bfa 0x18c650581f91f5e 0x1bdc1f785bd1771 0xa4c6e3862b0c62)) (q (w 0xecc71986cb1c0a 0x1c7c3418dfd03ee 0x1bec49089bb0fca 0x704453893d104e) (w 0x1dae00e8bb103c2 0x2c70189c715c5 0x128c55384df0a0a 0x26145d885c30a66))) (q (q (w 0x109a26fccc51502 0x1cf4302849f0062 0x114421d85790996 0x137c2e08a9b091e) (w 0x1c3438487a10802 0x1b2c03e807f11c2 0x231c4dd87cf0376 0x209c086810f0222)) (q (w 0x21045bb873f127a 0x1dac478885b143e 0x79c0f081c10a2e 0x740cd815f03d2) (w 0x7e45254031827e 0x1b2401888fa8803 0x4fc4534031803a 0x14dc1f78630884f))))) (q (q (q (q (w 0x70436590db021a 0x209c3f2893d1376 0xc429d81e1084e 0x137a213c01d02be) (w 0x43446389bb16ca 0x21045bb873f127a 0x109c47d449f943e 0x66c0af813f093e)) (q (w 0x7a40f081c1003a 0x7436480310a76 0xc600e819b0a8e 0x23da0afc1e11695) (w 0x3c0c4f640318062 0x109e57288728337 0xc400e82f312e1 0x38cc364845e893f))) (q (q (w 0x127c22fc2c11a16 0xc600e813f0062 0x232443a8c931085 0x17645e888a7093f) (w 0x7a40f081c10062 0x1b2409f88830032 0x194c1ef413f803a 0x3c8a265c5a70772)) (q (w 0x77424f44df876e 0x132c1bd81f709be 0x176474f8bd1114e 0x1b3444180191e06) (w 0x1b2400e8031027e 0x2ec47444019803a 0x6436486cd0bb2 0x66a00cc01d0062)))) (q (q (q (w 0x7436490af05e6 0x28a09fc0310032 0x414401280b9090e 0x17ec6ff828f13d6) (w 0xb041098e3303ee 0x1b2485785d9027e 0x6600e80310032 0x271a00ec3011d79)) (q (w 0x84c19f8ead05ee 0x4fe1048dfe8063 0x272a0cdc3051d79 0xd843c742f38262) (w 0x127e1b0885c86f7 0x137e44f90111189 0x6aa0ebc1d70345 0xfd446645478a26))) (q (q (w 0xfa42808e448c63 0x1b3446f465389de 0x1dae02f8c488e7b 0x23c23c7c0951d41) (w 0x18c664385250c62 0x3f22329c65314fd 0x3e9c464479586be 0x233651583ec8f43)) (q (w 0x2a5209fc2bd027d 0x2c8c24583e708ca 0x25c662f844e91e3 0x27161f584a51199) (w 0xc2c190831d0ded 0xaf4104828a9397 0x27b673f885c93d3 0x122a506cb2b1505)))))))))) (q (q (q (q (q (q (w 0x133446b4a7f94aa 0x17402a870a9507 0x2b8e268904c955f 0x235a573c4b31e89) (w 0x1be456045b78b6e 0x2cae2228a9e9583 0x17225a5c2111e7d 0x12325b2c59903c2)) (q (w 0x2a6c25184451a6a 0x103429b86cf000e 0x145a585b70266 0x16e62dc88c896e3) (w 0x21525fdc1cd1085 0x2dc42dc4c498396 0x292447e4b718da6 0x10442718c3698bf))) (q (q (w 0x16dc5b8821716ea 0x2b065018ac089c7 0x138c2d9c5b311c5 0x347c2778a9c89c7) (w 0x1c6864a9d800e 0x348433f834296e3 0x2dd6271800a8cff 0x1b1419f8dab166d)) (q (w 0x116c2504c9383c2 0x347e36785b29a1b 0x152c2968aa70915 0x35d602c84909a73) (w 0x21726bcc6971639 0x136c58c4d7b83ca 0x311a6c7cc211b07 0x3bc1a04c478aa2)))) (q (q (q (w 0x1614077c0550016 0x123c69c848b0a52 0x2a9c2718a9b088a 0x16dc2a88a890a96) (w 0xa4c1508a669b23 0xa447f481b69b3b 0xb6c3fd81f9126e 0x17fc4218d9d0c9a)) (q (w 0x2dd402d88f70df2 0x1214243858502ba 0x14cc298810d07de 0x12542db82f309b6) (w 0x171c0e085c30962 0x36442e18aa71b22 0x15f4543853085b7 0x23ea3fdc5950b26))) (q (q (w 0x16dc6c887fb05b6 0x434a16dc5b911da 0x2a9c58e87fb8d3e 0x1b4c68f85b7163e) (w 0x1b12543c2db0d96 0x2dd65538a9f1c6e 0x2dd42a98d290a61 0x16542c9857d0afe)) (q (w 0x1b2c68f84e3150e 0x1b2c6c74a8785b6 0x170c2be8dfa96eb 0x35945ba8eb10d8a) (w 0x347c16d8a871322 0xa4c146888485b7 0xb6e16d85b28afb 0x23324c8ceb10985))))) (q (q (q (q (w 0x12bc2a9854b0aa2 0x14a40778c70950f 0x1654554848f1a72 0x154c2a888111012) (w 0x16dc16d84af09c6 0x2a441f640ef8d96 0x29d42ca85930afe 0x3be2db82db01de)) (q (w 0x16ca16dc1ab03d5 0x1612077c5b901de 0x13b45bac44b15da 0x17643ea80a10012) (w 0x11bc3768b4c98e3 0x2c5b78b729a3f 0x2dc5bf4b738bb2 0x34841098b7fa13a))) (q (q (w 0x11145b9892517ea 0x154c2a88a9b18aa 0x102c248805918f2 0x16dc07784e31302) (w 0xd8449d44e38b72 0x138c25785b896e7 0x34e626d8aa69a53 0x35962ec86c317a1)) (q (w 0x2a9c54d84db1685 0x363e07784e30946 0x363c54d90b91ac9 0x16e425180ef1a52) (w 0x2d0a694c5b709c6 0x2a9c54d8d6589ba 0x138c2dc84a301de 0x345a077c5b71a52)))) (q (q (q (w 0x1b82271c00901d2 0x2a6a3bac6f90eea 0x3bc4494d17888a 0x7a423c80a09a53) (w 0x217223cca7b03c2 0x36467698d8f8226 0x11e435c88130ef2 0x1b2c37c86851a52)) (q (w 0x27647694d298da6 0x226443184790226 0x1b4c36580ef1a52 0x23e40ae807d0382) (w 0x1a14089891693b3 0x22ac456885108f2 0x3bc37c89d91112 0x1f40e086d30d96))) (q (q (w 0xbac52f447982ba 0x22bc44d890910ca 0x16140ae8479120e 0x1b4c36580ef16ea) (w 0x1f458985c90382 0x122c29485b9091e 0x14ec2dc8d171302 0x213a23cc5550aa6)) (q (w 0xe4c5d1877506a2 0x9a413283db1172 0x1dd6077862b0c72 0x1dc0f5826304cd) (w 0x2a6c23a819d0166 0x172468b848f0b0a 0x1a143ba8b750aaa 0x17240e0853b0d96)))))) (q (q (q (q (q (w 0x23ec2dc84790aaa 0x5744f040778aa6 0x123c2c2881300fa 0x345c1aa81130d76) (w 0x218472f8897120a 0x16e407786f911fe 0x2ce2aa85530a76 0x2cc3698077114d)) (q (w 0x154c2ec85b917a2 0x1de2e481c108f2 0x44c19a891d14b1 0x219448182eb06aa) (w 0x22bc44d88f51212 0x1b2c07780b300ee 0x17240e0853b0da6 0x16e423c8bd10aaa))) (q (q (w 0x318203bc5530bb2 0x16dc2dc80770b06 0x1dc71085b680ef 0x1cd40db40778b72) (w 0xf4c175878b10fe 0x3bc37c8a031582 0x67607485848167 0x220445380b311f1)) (q (w 0x220c0f381db1172 0x5740748d111b62 0x43424384850b0a 0x2c345a185330a62) (w 0x1b2c0778aa709b6 0x170c2588a750da6 0x1dc2e381c10b72 0xa844c640778b6e)))) (q (q (q (w 0x1b3c03b85b28167 0x100c76c40778b66 0x164c54c85b907da 0x16e2077c0770b2a) (w 0x16dc077807712fa 0x3be1aa885c80ef 0x2c420dbc57b0919 0x16ca133c98108c6)) (q (w 0x100c4c2407780ee 0x11e674d86c288eb 0x170a242c1d3105d 0x151442a457b9546) (w 0x7440ea88308b67 0x1216242884c83ab 0x16de1d086851849 0x31c066826300f5))) (q (q (w 0x16e608b88d680f7 0x1b0a37cc1f91a79 0x3d6444a47759836 0x301a409c88d106a) (w 0x8a470a484f8c1e 0x2256775860f0bea 0x1a0244bcaa30b91 0x337a48bc5030a1e)) (q (w 0x10a4298491d8486 0x1e2c3e489fc931b 0x221c45747c980ee 0xf361e683d51406) (w 0xa4c146901d1105 0x7560ea848493b3 0xa4c14690431105 0x278653d888a890b))))) (q (q (q (q (w 0x240a52cc0ef1125 0x14c252fc7030dfa 0x10c421486bf0ce2 0xf3411a8a4e94f7) (w 0x118c32d80610526 0x16fc0e08b2508e2 0x28dc1e64a4f9406 0x245c6ff82df0526)) (q (w 0x140c29885eb12aa 0x38443138a4f0b5a 0x7046d586d104de 0x1b2450185bf15c2) (w 0x28de13182dc879b 0x1e2c47e870107a1 0x23ea527c3770efa 0x1dc6b540ef81de))) (q (q (w 0x2b067188d089533 0x203c47d86fd0d6d 0x1a0434190db0e72 0x14bc20a85eb1a1e) (w 0x17f43648dab0052 0x2a522f5c077021a 0x19e42d685fb164a 0x1b246d585310a06)) (q (w 0x23ec52c85ea96eb 0x2c09481c111fa 0xa436485bf15c2 0x2b845608b75114e) (w 0x17ae36885bf0d92 0x2c9454a8bdd0015 0x14cc27385030b5a 0x16fc2f586c91b56)))) (q (q (w 0x296633886c28bd7 0x17ac5bacb6b1632 0x17ae2df86c91b56 0x309444d899d10c9) (w 0x2e8e65e8a031e3a 0x3dc464873f1061 0x221c86d8ee10e6e 0x7a447e80770382)) (q (w 0xa341498ba31172 0x2ab435581f50492 0x4a434089170d06 0x17c4299810d1a1e) (w 0x37a4005841509ce 0x9bc52581f91a12 0x7043648dab0b0e 0x7bc5eb0da2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(12,1116998822741934174),(14,118210050842771),(22,8523328107792261324935),(24,1040437629345521839),(59,95),(61,515044717463179285298995609736),(65,139102919458976),(82,113261375783055),(83,117659959230615),(84,6937153602757642903437406078885910),(86,1134992876326101017),(89,15680241395252085268494),(105,2329628210755845732575729892122248234918803943168820903962),(112,139104396050625),(119,136349642858551),(123,185597830922374798585007333606039008036186445615022139),(133,65289816489413132611166344),(150,968358042658816138),(156,13577366650333038239821),(157,12618090910408166268998),(159,1085468127255666827),(160,1080949682677350433),(161,106114483224721),(175,86447051408898360045600847),(176,15052944032347686764569),(179,14631010331),(186,1824007880823758854),(187,136905507012789),(188,27202970889757340920266758),(195,102265051635847),(196,119857237680263),(197,119859250954395),(198,93698835389548385819475990),(204,1085473625619226799),(205,133605092679827),(206,8117553796212874993811),(214,959370085461631116),(219,66801232157986431163744398),(234,702645114417717281),(235,56825306493165181198278796),(238,85772108693537),(246,911232676960712175905661231149),(247,222104838832168),(254,31131758528153741401669642),(257,8855274904080005603375),(268,8523413684433464967302),(307,8523391177432659263695),(310,71333560143779537324466315),(343,33851841631294956146851856),(364,1080969475564880016),(365,4462605538603907146411177665495180),(368,17833685210871661313736710),(372,11437247068317056942099),(377,986407080079843475),(378,34456525915544701768908806),(393,35365286342613526883942406),(397,1035928531555983534),(401,132504104468526),(425,11437526291494759424041),(427,96718788228419618550841369),(429,1135044011536818345),(433,106114751733806),(435,36269877760486248263516184),(445,299615645461891771488432029721),(465,37480722073013039694938140),(474,1414234198319259698),(486,102033486717179459464365693664550812625127438127239365612838256666),(498,30830707804499984368852998),(510,12027736552154121953286),(511,15053002578592818323462),(512,837765747488931879),(521,8523413693231168536710),(528,4237642504136466491769222900821201007961079848),(531,708171221461708928260222746646),(540,1049431081818857606),(544,2878034390303264292870),(545,3320756248072293531654),(548,5801338663746843256998559864307744),(555,8892123369431062618246),(559,626472622171585103665443561647),(570,1139532216189706439),(572,623997044361407791259945992392),(578,1080957378587271217),(590,9150269686874108518416),(591,83571004416057),(592,3099417838839076028432),(595,65894168840374084862853258),(597,1121528814205788361),(598,116562259992721),(603,968388829588406417),(604,1121528812594897041),(607,869293695874465952),(613,76473708765663080014413981),(617,4722789847626051567654),(623,539804123670901261113053413398),(625,66499000698578074529357971),(637,8597020504648110669993),(650,73752592536779443454320793),(675,74054823978158554413744268),(676,75264524470952838343073969),(691,136903761952921),(701,120411020460232),(702,8855202846491604951089),(711,3431499767861029175324),(717,121510733349021),(718,8560329705972183711912),(724,139103053611165),(725,132503232192657),(727,856757874586225719177231654945),(728,4722776353871411855374),(729,7600743172038122463310),(730,10551929466763308433433),(731,309521584070553915114117136413),(732,117651435364375),(750,614090802930859809133275840656),(756,891425031574052344718489354278),(757,330794508123477536631146222086828342870154),(763,1139516820409409704),(768,36573880323514957748928556),(769,21542994014),(771,7969961814379671502983),(773,576504186167099414),(774,1085489020191244448),(788,9150666051479267508390),(792,6937183316948720518830955654995990),(797,131957301805227),(809,599232500292500697545736077446),(812,1085495066498539680),(819,114362900807833),(827,134704335896755),(831,601708682491827883464031781014),(837,8486466127797655748697),(839,118761684787223),(840,7627107077052457967525339046019156),(841,7504798598752878630140239046606888),(842,139104933011688),(855,63145794043468081231188187460934246448),(878,62481180045575623294736281731837919280),(889,1121529362955043005),(890,130306960498860),(892,1360182756185079822),(893,28455207006),(900,213856219643910),(901,8486466158039661658246),(902,216055242899462),(903,216057524879400),(904,218254266155014),(905,213308745809960),(906,220455571390504),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,3449143),(911,3481969),(912,1932094271880691726),(913,3547451),(914,27717009502),(915,9150548933144977547322),(916,3481873),(917,837748699420811279),(918,218256548134952),(919,3449113),(920,28411490944058791521599502),(921,3416349),(922,3383583),(926,117660294545494),(927,576504185160417297),(928,28992077918),(929,56826413423925238221193362),(930,503638508511097501598698292581171825311783),(931,1040449725315334286),(932,3186983),(933,139104933011672),(934,3186987),(936,30829305680793252013359110),(937,3285347),(939,2140020494574620327942),(940,164382626119752),(941,3383599),(943,1364642366287429646),(945,316946806048744545341571121166),(946,972895730972352647),(948,3186995),(949,114363102224523),(950,1288129554824822810),(951,100953791849970842697588750),(952,3383607),(954,9298280542512233480381),(956,3547447),(958,3383611),(959,3416379),(962,13208332681418425950255),(963,932347939015188526),(964,11806479192865622130736),(967,1085463728873414795),(968,316941062212147251711582584846),(969,3547457),(970,96718788480624495413166097),(971,3099395317538511470598),(972,3318087),(973,27506272503542194532073478),(974,222656742391880),(975,224306009833544),(976,10552465401716840718368),(977,3318099),(979,1288077325875019802),(980,106115422879917),(981,3383631),(983,3481935),(984,3514703),(986,14564294809),(988,8154384220769223819403),(989,186368428949510),(990,3383639),(992,3449175),(993,1544791853705510950),(994,3514711),(996,1445775333328044058),(997,2842911),(999,3514715),(1002,1044962122311065775),(1003,64685206127272410331078795),(1004,4722789854223926706202),(1005,576509136654090295),(1006,1824024375511933004),(1009,136903694622889),(1010,3449191),(1011,3481959),(1014,4132561606655254822952),(1015,9002857882568285814932),(1016,114363102478407),(1018,75263601827462591728287792),(1019,1040445877024571527),(1020,38688983926947801589170246),(1021,5111783788315420822729688163500215),(1022,1085488471039279257),(1023,3416435),(1024,3449203),(1027,222654258888719),(1028,76171477306276165937881288),(1030,8892371093249090510863),(1031,3449209),(1032,76171477306276165937889480),(1033,911196412064095052748571549750),(1034,11585118278274758623261),(1035,309521584107542002496432750657),(1037,4612231017210527318076),(1038,824256598411174023),(1040,4722789856972772868128),(1041,1135039612819210412),(1042,4722929496601989464156),(1043,28186771550),(1044,96718788228419618752167965),(1045,38689869442725882091987023),(1046,1085489020191482032),(1063,75264524642109967430238414),(1084,74961444560407829555708056),(1087,819750799357165583),(1088,1080969473349263407),(1090,1080959577744744497),(1098,76171514199764864320585902),(1099,120410483523744),(1126,76473708761179823500034248),(1133,132505916407961),(1139,680113917779107872),(1144,74962293182698311858643142),(1157,14832836817),(1158,113813011112078),(1159,2629919),(1160,4612109392529710120989),(1161,1288079525166710806),(1162,316949224343213728106459562016),(1163,1094498969097773234),(1164,13872496542763753201752),(1165,1035947773545725979),(1166,69520134529876093897367686),(1167,4722911482202540408888),(1168,4464634545523806421080),(1169,1117024664621293736),(1170,9150666051479267770566),(1171,139104932790485),(1172,111610229284998),(1173,1918668573440794230794),(1174,977397681265098894),(1175,28411527860067136100843534),(1176,38689795660254835544285201),(1177,954876934080757899),(1178,7637843844463923937414),(1179,3547423),(1180,11142297321521979711530),(1181,11806425149669892284448),(1182,28723642462),(1183,102816619585650),(1184,8855139778499468304443),(1185,114363101986887),(1186,6490910862178492698276088439570464),(1187,12282380311),(1188,1288079525166710798),(1189,911162559004888571988586995760),(1190,8043712770668483002454),(1191,113812742217870),(1192,34456378341592113233592338),(1193,11437526296992653131814),(1194,136355079839911),(1195,316949224343168704206558650393),(1196,132506722082992),(1197,109962371203209),(1198,118211527385238),(1199,2629947),(1200,136904768675993),(1201,38689094508320955268513809),(1202,842267148361449518),(1203,132505648357536),(1204,132504104542368),(1205,132505648308384),(1206,2089320948200596116642836349575182),(1207,1139516820140916896),(1208,8892375598502281568394),(1209,102814874558598),(1210,2580767),(1211,3121499),(1212,9298028310144358809756),(1213,37783101318056363772248104),(1214,121510733422799),(1215,139102718124192),(1216,1040449725382910154),(1217,139102113759385),(1218,16980353224),(1219,8892371081157080899754),(1220,1094495120404390089),(1221,3481903),(1222,972895731106586825),(1223,116562259992776),(1224,9187559527530716823696),(1225,139102114029721),(1226,1288079523153321998),(1227,120960171901081),(1228,309521584070535900715876286496),(1229,2629943),(1230,316932297130984129881297854486),(1231,2810167),(1232,2810143),(1233,28413003779752411122581526),(1234,3088727),(1235,2547999),(1236,121510196551887),(1237,20335034462),(1238,1414163272303001629),(1239,3547439),(1240,2810191),(1241,869290946961080477),(1242,1139516820342284448),(1243,1040432131183337622),(1244,3416445),(1245,3514655),(1246,136905573982361),(1247,16711688345),(1248,132504104698031),(1249,869293696008708268),(1250,76473708761179823164465352),(1251,106114953126063),(1252,100949475365900790123339790),(1253,76473487377727441545355410),(1254,18136064257745605194104854),(1255,986402131471908998),(1256,842273747645841542),(1257,139104395960529),(1258,3416411),(1259,2842967),(1260,765691111020175409),(1261,136352327803005),(1262,139104932995288),(1263,1040449725382910094),(1264,9150449851754151936057),(1265,136352327802993),(1266,2744607),(1267,2951834874649145196561),(1268,1085468127255675049),(1269,1139543209829310624),(1270,118209782366232),(1271,8154433764212744593544),(1272,7674777888649368436870),(1273,7822356349788219818144),(1274,103916131229862),(1275,3247018808625516978190),(1276,113813212414112),(1277,1035948325181448397),(1278,12766128735408997679130),(1279,1040432130981970062),(1280,10551947485560401297437),(1281,1134992872366907451),(1282,8486340029205837258813),(1283,864793938631483456),(1284,138548934615101),(1285,13208413754460270542886),(1286,599232500034115663481835536518),(1287,842269899086766219),(1288,932341341543014539),(1289,28411527860064937077555214),(1290,1085495067505434797),(1291,972895731307430035),(1292,9150670557827942449320),(1293,134702658117778),(1294,869295345141883022),(1295,1035930179346415643),(1296,576512431497592846),(1297,102816619372691),(1298,132505715417264),(1299,96718788228417968880746513),(1300,8043712772873949134986),(1301,76473708761179823231574216),(1302,76171477306276163790143656),(1303,8486484158686758821927),(1304,3039543),(1305,4722911475605470642232),(1306,37783396497499936803749944),(1307,8855301943827094438029),(1308,7121280982050149761170),(1309,1918659564040838266886),(1310,63144820767606640298569235107154460704),(1311,1049465169229701263),(1312,105561236906039),(1313,136352327213111),(1314,100615380688935),(1315,936862532081139847),(1316,13651153631026661179442),(1317,837765749099577482),(1318,1116976274834137143),(1319,623941427058275428285553049626),(1320,76169447916702588443394204),(1321,9298244486775166017692),(1322,132505379938511),(1323,96718788480624496352821280),(1324,136905506881747),(1325,96218408665131),(1326,1117027414004408500),(1327,138554572284025),(1328,103915594293390),(1329,96218677321870),(1330,11585073225236054728730),(1331,96768432914478),(1332,1103514963975757970),(1333,1085481323139809415),(1334,1103514961828012178),(1335,1085497268072218825),(1336,9298086821201158496334),(1337,120411020452000),(1338,132505916866767),(1339,1080943079768596527),(1340,10589358891514936737806),(1341,9187573042178493653193),(1342,8486470663288824971407),(1343,1085484072322023622),(1344,118211393167510),(1345,117655462436947),(1346,1040449725315760270),(1347,9335137995265630986447),(1348,121510733488328),(1349,118211594215559),(1350,9150548945242827260056),(1351,936862535503896711),(1352,1085485721589465289),(1353,8855301946026721869968),(1354,9150670557827942711496),(1355,134704738697416),(1356,1878120897555611674),(1357,14564384972),(1358,8929206034605582499975),(1359,16711885004),(1360,8154433776310325674119),(1361,14832853192),(1362,113643749955257344492765209),(1363,14228791503),(1364,132505044336838),(1365,1135043461982617789),(1367,8486466158036507517062),(1368,10200817693),(1369,16174973137),(1370,14497194144),(1371,1117010369090683032),(1372,83022926962826),(1373,12953428128),(1374,14765596832),(1375,119310837670039),(1376,8597155634077878247562),(1377,8154384215269987958920),(1378,869290946759630990),(1379,1288077324331466777),(1380,7626978365443625745080110658355225),(1381,120960037953681),(1382,4612231017210527285304),(1383,4722789871818260496410),(1384,27506161805062804009533446),(1385,136903627784342),(1386,28411823044005510519111694),(1387,11806479192865420607517),(1388,1080982672120594589),(1389,138554371711148),(1390,1121528813870252208),(1391,106115489833113),(1392,1135039612819579088),(1393,34759827421229969580310534),(1394,10551960980964577091606),(1395,1085487920612253835),(1396,1040449725517127830),(1397,7674777888649368625296),(1398,114363102093451),(1399,3209985700644520198170),(1400,34759975017706602023297038),(1401,3247018808627060539418),(1402,1085494518957400233),(1403,1035925232752582790),(1404,139101174235293),(1405,4169319985712998858769),(1406,27918336094),(1407,100616656593031),(1408,106115422724249),(1409,4462635249165255837419295248351370),(1410,4722789853673566847002),(1411,4722789852024635015190),(1412,38690090763120168722120729),(1413,6420192101313167835270),(1414,118761685926023),(1415,114363102478471),(1416,8523377664984039940300),(1417,132505044336775),(1418,12953551001),(1419,1950088878576943126),(1420,8486475169637500305608),(1421,8486466158589753508040),(1422,16712106199),(1423,136903963369680),(1424,1035928531555958952),(1425,981899081869263046),(1426,15906570445),(1427,13208413754460270772294),(1428,132504104468625),(1429,1121516718302814411),(1430,1121523315305250988),(1431,1044962122311065769),(1432,8560329705974331457736),(1433,1089998117309563015),(1434,1121530463808970968),(1435,1080992019110232231),(1436,114857140314786375599358012),(1437,1558296054712582203),(1438,9187514494833246453960),(1439,12953452605),(1440,14295892128),(1441,1040450275608510671),(1442,1121528814205984976),(1443,1288072926284955665),(1444,96718234826095207838384153),(1445,7637789816663504404615),(1446,1135039612819472588),(1447,1842040971433844776),(1448,1121529914053157077),(1449,26297235985448724523532298),(1450,23287824478),(1451,119861331779735),(1452,459421589025406982),(1453,120410483171473),(1454,13758603409),(1455,4464535439940503601184),(1456,596758433233301074223644999712),(1457,1085473625149415592),(1458,120410483466397),(1459,10551929455767185498137),(1460,900811744359817350),(1461,9298280541963484373200),(1462,968374535333232778),(1463,118209782145162),(1464,8929206034601757237383),(1465,96718530190178666863132697),(1466,41875732788927864290165856583745650888),(1467,576512431497625622),(1468,10589007627788848169020),(1469,2951834874648943869969),(1470,15975456864322930016288),(1471,40047679169253826354292815279150080143),(1472,69521130771167260804972683),(1473,569518312424587249826945130696),(1474,69521278372141998269890760),(1475,510087516992149416944947429398),(1476,72846303995923495083433999),(1477,792727003308638254),(1478,12281339927),(1479,1085473625149415596),(1480,132504104689824),(1481,225331384385924658206408327174),(1482,27506272508047443628711954),(1483,824242854582960266),(1484,710650428004830577800832614425),(1485,74962256293718160435380270),(1486,106114617442449),(1487,1135039612752470235),(1488,8855306445777454497936),(1490,1085473625619144864),(1491,1085495617328259232),(1492,75264524642109967228846280),(1493,118761684885527),(1494,1558314196654506013),(1495,3039579),(1496,1089973376687399081),(1497,118211594018951),(1498,103915929870504),(1499,6775131975356348764950071230414920),(1500,8929206035155875692742),(1501,1085494518957547718),(1502,1666456668710273139),(1503,1085473625686147217),(1504,1121523315976626377),(1505,132506990485703),(1506,1085495067505336465),(1507,972895730301067417),(1508,12322848430735546228806),(1509,138554640228553),(1510,130305953980587),(1511,1094475326778867880),(1512,74962330121229603585056975),(1513,65288193085858804795572358),(1514,139101174235281),(1515,27112816739),(1516,36271648864101102147436584),(1517,127008761258150),(1519,15200693613226860347424),(1520,968358042658750598),(1521,118207768879242),(1522,132505916833952),(1523,96718677800186443045756969),(1524,4612109392530448449568),(1525,225331384385924658206475477010),(1526,103367400792108542938767439),(1527,1080966725376016411),(1528,7708107968796173888456230609363004),(1529,9187568539678377894089),(1530,132505916858528),(1531,1089990971021205705),(1532,8929264583050610270409),(1533,9664208929),(1534,127005875372078),(1535,1540294300318351379),(1536,9187564032779745624237),(1537,136903762043084),(1538,1121523315976560841),(1539,8560329705974532849870),(1540,136905372786904),(1541,136905372664009),(1542,96718788498638895130804256),(1543,11806479192865622065184),(1544,139104932921525),(1545,4722888963654916227154),(1546,842273746773524627),(1547,1612416766616059942),(1548,108208048433055081739894822),(1550,139104932995265),(1551,136903627743435),(1552,623997044361407791259610415304),(1553,136905506881717),(1555,1121529913381937335),(1556,1135039612752437449),(1557,10551960978765352484889),(1558,8966153550553756868782),(1559,9335174031211019157681),(1560,1044962122311327951),(1561,9298262528113455407264),(1562,8486479672687237652682),(1563,133056410730662),(1564,136903694917813),(1565,134704336044232),(1566,113809252556943),(1567,9187564044322335940742),(1568,1139547611365736648),(1569,136904768684149),(1570,69521204585161304847884436),(1571,1089990971021189321),(1572,927825091357057057),(1573,14020088512500852293692),(1574,139101174472872),(1575,1842034374364004401),(1576,1288077325875019790),(1577,819750800968704143),(1578,121510599155912),(1579,127006881923177),(1580,76171477306276164662591656),(1581,8855486620551492485288),(1582,1094493471136735379),(1583,13651725588179337232434),(1585,76171514199759366292889804),(1586,10551947485560669921312),(1587,8043748804420351656137),(1588,851282596369686674),(1589,1135039612819472587),(1590,121510196502728),(1591,6863013050920530706601),(1592,22107799465530401437323982282089582901194344489094),(1593,1040455772629557383),(1594,1044962121035997319),(1595,1089990971155439762),(1596,8523368657784717525126),(1597,1040449725315375251),(1598,4908912639373555927299068930474130),(1599,100067437764751),(1600,136905574113449),(1601,1067467474789310662),(1602,1414199006430904349),(1603,12618090910408166268950),(1604,968382784086392978),(1605,111225898316026437949849648),(1606,6863013053119621095596),(1607,119861331747017),(1608,34760011924705551143452694),(1609,343046002946022600773293198967801422168225),(1610,139104932790453),(1611,139104932724896),(1612,28411823044005510519136270),(1613,132504104632480),(1614,4722789854223926640666),(1615,8892375600151817486536),(1616,34758831188952051053969430),(1617,1121528813870399686),(1618,136903761993935),(1619,1139543211574493391),(1620,9187582063123053093072),(1621,76171514204262965718818976),(1622,1135041812513890484),(1623,1135044011537268916),(1624,1117024664621359281),(1625,97318457401482),(1626,104575551798932480008347677),(1627,972895730904776839),(1628,2140056523923073073162),(1629,118210788794518),(1630,1116992773347090489),(1631,9297978754048064987190),(1632,869290946491195534),(1633,1116971880478416921),(1634,968387729405624455),(1635,103916399558813),(1636,224854087524358),(1637,11806479223652350337056),(1638,114859759342597481028821024),(1639,1747432393037717551),(1640,222657211752454),(1641,14832697501),(1642,118761216082077),(1643,1819489987075645487),(1644,1085463729074946190),(1645,932356186829086859),(1646,981904030141407378),(1647,8486322025257252274310),(1648,1044962122311000233),(1649,74961518360898222146453656),(1650,27506309415048039130251290),(1651,120960171901073),(1652,106114214789265),(1653,106115557032093),(1654,106115020095645),(1655,113809990819985),(1656,8117409665079062012051),(1657,1049465169229701254),(1658,1040428282691272873),(1659,106115557187752),(1660,1085497266528559277),(1661,544755278406032920444406988938),(1662,1288079523354746894),(1663,1040448076048335047),(1664,10403111055),(1665,62871780481830024744353926),(1666,15975704609030874193934),(1667,113811198722191),(1668,972895730300936330),(1669,9335169526511208620205),(1670,4021768554972837380112),(1671,98416425255046),(1673,130304208887976),(1674,18438037404183536125165574),(1676,127005875363990),(1677,1135009371148263485),(1678,96718788228419618215272465),(1679,1085497817895248080),(1680,1040455773166624934),(1681,69823804979453883109982342),(1682,576949579437753854169768378502),(1683,111829918476942290041921591),(1685,1878064824006098994),(1686,9150620988537844391975),(1687,11437499272096421175334),(1688,132504104689837),(1689,128107534688406),(1690,599232499111764944048062873743),(1691,127008760782983),(1692,986406530055807183),(1693,1859795),(1695,17833574512392270791196678),(1696,1135039611141693582),(1697,1121528813870399654),(1698,118761148645533),(1699,977395481973424288),(1700,130306759286922),(1701,8043712773423704948874),(1702,8892267496166426804392),(1703,1139537714150498503),(1704,1121517268058628256),(1705,121510666264714),(1706,1859699),(1707,1049465171377447046),(1708,136904030486741),(1709,1035947225669755014),(1710,15717511525130361974661126),(1711,1540279456911474743),(1712,72544146377539579370864806),(1713,113259361722383),(1714,8966158070098450620623),(1715,111225898279992691517685777),(1716,869297544702058646),(1718,927843788289327131),(1719,1080966175620202523),(1720,7600923311624432263215),(1721,927847080649941007),(1722,936862535571259531),(1723,164378196393990),(1724,136905506873557),(1725,10805714968),(1726,995415378779332754),(1727,1089998668676251814),(1728,102815948431406),(1729,69521315274641193637101768),(1730,132506722140336),(1731,127558852501670),(1732,111225640025577860217970735),(1733,9187577554024525258919),(1734,9298248997517256466510),(1735,10200997911),(1736,11437665936069160796215),(1737,9298248963432396005392),(1738,9298140916629864972444),(1739,56826413405907541311045770),(1740,98967926169768),(1741,56826413423925238221193367),(1743,106115422920864),(1744,27506272503543844001349638),(1745,842269348727054478),(1746,58337570675922776699854991),(1747,995390085313699978),(1749,1135028616763613340),(1750,1135026966354985116),(1751,10738180185),(1752,7969961829223346929810),(1753,1040455770549117063),(1754,14228791441),(1755,96768768532615),(1756,1085466478122492072),(1757,132503232192687),(1758,1080992019110371495),(1759,1121530463741853863),(1760,76171514204273412018700455),(1761,824256600223375531),(1762,837766299459616934),(1763,13577348635934797389872),(1764,136903627784393),(1765,139101174456496),(1766,1121528814205984944),(1767,132505916866772),(1768,134704336085199),(1769,4908912642396202648349303235002568),(1770,1117024664621359272),(1771,1121523315976298665),(1772,1121524415823773900),(1773,1049465171175858323),(1774,113813010899089),(1775,8154442779661491069126),(1776,569519219266552935536223912070),(1777,9335151509361906786461),(1778,9150422813659485626426),(1780,118761685573767),(1781,106114617516192),(1782,100617059221639),(1783,1080981022584717456),(1784,8855428066060157960336),(1785,134702456807590),(1786,9187451444436852465814),(1787,7932924208295196156042),(1790,139101174358189),(1791,96768768655499),(1792,1089973376687440038),(1794,9335151511561802580140),(1797,132504641339545),(1798,132505177284623),(1799,1089975025954881702),(1800,128104850071694),(1801,981898531710288010),(1802,1135044011469701289),(1803,136903694819527),(1806,837769596718465051),(1807,1121515068162900149),(1809,990911229463224480),(1810,118211460300960),(1811,106115020071065),(1812,106114214731921),(1813,106114617442461),(1814,225331384349031170059056332806),(1815,1049437680969285774),(1816,128106460790951),(1817,139101174407344),(1818,1067455378080784550),(1821,13208337187767973437478),(1822,96768767614991),(1823,27381350499),(1824,73148498426729119549341864),(1825,9298194954321929101383),(1826,69521204589668203077222534),(1827,74962293209700666021634215),(1828,12282093703),(1829,9187577558970112794791),(1830,569518312424582741825109966982),(1831,9187577558970112794774),(1832,4219253764885110406635521900691482),(1833,792729752087707787),(1834,1080981022718935184),(1836,136904768463029),(1837,932341339932188806),(1838,1121523862846480534),(1840,136354877808745),(1841,111230326025504734633918512),(1842,9298122849998177460310),(1843,9298244477428377657511),(1844,9150688575523980214422),(1845,7600851288121161212048),(1846,132504104591421),(1847,8892267494516890919078),(1848,132504104591520),(1849,4612208486017445404701),(1850,128103306305670),(1851,1085473625619161256),(1852,8892199941072705937575),(1853,6936818040514165268627),(1854,132504104698025),(1855,118209782366361),(1856,121510599254173),(1857,963879731866034322),(1859,8117553800061904306330),(1860,74962256293718160435437736),(1861,842273747646120104),(1862,106115422871725),(1863,1135041812513841332),(1864,62478827583202574600462077227852234808),(1865,8117553796209653702795),(1866,9150404784419448447030),(1867,106115489980585),(1868,12618090910408166268953),(1870,113643749955257346237980728),(1871,1089998115900416169),(1872,1085463728873414798),(1873,7121285486199533084817),(1874,109413689245831),(1875,133603213631623),(1876,842273747176317063),(1877,8006783227888810475654),(1878,127005875372207),(1879,103367622207080622914215958),(1880,16711819465),(1881,539804728908916651923290013831),(1882,1121515614361501830),(1883,9298262511619103187123),(1884,824254950485901447),(1885,846779546565165203),(1886,118209782366355),(1887,127005875388591),(1888,1040434330542112918),(1889,9298280542513910939817),(1890,1040437628540108969),(1891,8080516174183870578843),(1892,9298280544163245916340),(1893,1135044011537260713),(1894,118760209195161),(1895,62476251402708055010567876863376916520),(1896,12953452697),(1897,11437499272096421175318),(1898,9298262528113656627335),(1901,8486430115490425069607),(1902,100617462005907),(1904,119857236893723),(1905,86446239585475346231984142),(1907,139102718066848),(1908,1121530463809020081),(1909,75264524642109965081100456),(1910,1878086810547478578),(1911,139104932921533),(1912,102262299353139),(1913,117659959230487),(1914,544755279439118145865691332752),(1915,6862981525173181931655),(1916,837755298705260571),(1917,963872585039691799),(1918,8117553797862142509210),(1919,9664061455),(1920,1396163716999208998),(1921,139101174407328),(1922,12953329688),(1923,38219077783379907297194162266996858912),(1924,6125438744705404038538038238920710),(1925,10551960980966120595481),(1926,96718788444595699669393440),(1927,11806492703664571342873),(1928,1819518574713471015),(1929,2914801762269296590870),(1930,1135043461982863577),(1931,9298280541963484004524),(1932,11142869348493644128270),(1933,11807051219837286547504),(1934,136355549028417),(1935,121510598779033),(1936,1035911484024561697),(1938,12322888959833724805134),(1939,8744693534779314937998),(1940,93469830922286),(1943,837770148085809267),(1944,6125540256393235927987932551790632),(1945,74962256293718159898493070),(1946,842273747176325286),(1947,1040445877024596103),(1948,106114684551229),(1949,932341891634380939),(1950,30830781564451929039388678),(1952,824255500577259655),(1955,213858971246598),(1956,136905574195431),(1957,16712106137),(1958,963872585308356635),(1959,76171514199765414411894955),(1960,132506990280849),(1961,118761148645521),(1962,118757994504337),(1963,10537345169),(1964,13577312602188029632529),(1965,1396207697397170198),(1966,1121529914053157073),(1967,96768768655375),(1968,1121528813870244016),(1969,118761484189841),(1970,213858702778378),(1971,1085473625216540847),(1973,120960776306895),(1974,136905372541104),(1975,990910679505698961),(1976,1918682085339187970058),(1977,136905372696736),(1978,14765203601),(1979,11843327642267988451354),(1980,13872496542763753201720),(1981,2176950012070290743302),(1982,1085486821167988896),(1984,136904030511321),(1985,2176963526717933445159),(1986,1121528812058255520),(1987,1121517817142968477),(1988,136903157612701),(1989,9335174032310597722319),(1990,11142099159290017587238),(1991,132505916383377),(1992,120960172171409),(1993,1085489020795486384),(1994,2029376059480614297610),(1995,132506722099376),(1996,1292559484488859662),(1997,963849490866233359),(1998,76171514204273412018692263),(1999,824242854582894726),(2000,9335174029561080225960),(2001,1612380482799722566),(2002,37783101250491923128770592),(2003,10551947481162623344672),(2005,747788930603469424215170867214),(2006,136903963279520),(2007,12282282007),(2008,139103053684881),(2009,75264524651099022461124785),(2010,111830250545370408986271794),(2011,1932144301538803726),(2012,1445703312832987150),(2013,100063678832697),(2014,19646963250823611354791942),(2015,932341891634348167),(2016,96768164479022),(2017,3288653839),(2018,12214525975),(2019,96768433111086),(2021,7600761188634916823101),(2022,14314966166514163875880),(2023,13824811023),(2024,27203745788116975902408719),(2025,1121528813870096557),(2026,932341341542989959),(2027,8855473044873370263623),(2028,702640712814125072),(2029,1288108114348269600),(2030,132504104697902),(2031,702640709861343247),(2032,10552240221737351307296),(2033,106114953125934),(2035,1121523314097201318),(2037,136343804387383),(2038,9298262516566905512115),(2039,1121528812259319953),(2040,842269349196734606),(2041,1040432130646196270),(2042,10551960991960700026902),(2044,824254950418817166),(2045,4169387534761486311456),(2046,38690090848697360352673840),(2047,1080943082922696719),(2048,3431445719713805582342),(2049,38689426680315922522431502),(2050,9150404794861318774800),(2051,134702188167317),(2053,9298239962829606625341),(2054,1080983767806246939),(2055,1562799100624347150),(2056,4722789871266356789270),(2057,85766269542459),(2059,15975704552955713871886),(2061,2072690),(2063,1139514621117661341),(2064,106115422879912),(2065,86446239720610825192726560),(2066,37782400260706323283697696),(2067,1288147144863383566),(2068,14361747479),(2069,981902378725490711),(2070,1932094270068727822),(2071,1544764912113598486),(2072,10469728283),(2074,74054676251068184176828552),(2075,119859250946183),(2076,10201727009),(2078,36574175430877293685628960),(2079,76171514087164425658622131),(2080,38689869402176441069002778),(2081,131945757810735),(2082,108202698242195238399959087),(2083,9150512902143969075257),(2084,111829881506892948957519927),(2085,1121529914053157045),(2087,9335174030110903369933),(2090,106111194562672),(2091,5801308950768048714567620959264800),(2092,7626800101776549144912080545464376),(2094,131951059410991),(2095,13577884572536523063344),(2096,86447494243346117275418638),(2099,927843781712404495),(2100,8855364976073895190575),(2101,10551893426970166534161),(2102,837755302261776400),(2104,65893320006381431368835104),(2105,869297544030847121),(2107,106114147655833),(2108,139104395731117),(2109,1117012566838542363),(2112,10201260055),(2113,981868291314892833),(2114,1089975026156232870),(2115,86445280354781864403402766),(2116,465519862336850895076083253388),(2119,132504104444049),(2120,31133086873890274567987214),(2122,708163969013839079286820306966),(2123,132506721984685),(2124,1135026965348057115),(2125,1121523315305406631),(2126,72846304009446391815987376),(2129,708167595791243879978815979542),(2130,9187573055373639573671),(2131,1121523864994111639),(2132,8117553796212875042955),(2133,72846267003352858871840936),(2134,136903694917843),(2136,1121529364297031849),(2137,8929273574304731529385),(2138,106115422904496),(2139,1089998117846769830),(2141,1040450275608486038),(2142,1139543212782264497),(2143,708167596529302794111547605014),(2144,38690090848697360352739384),(2145,8486371572000851640494),(2146,8523373161384681005198),(2148,9298244507665215881385),(2149,1135039612752240809),(2150,981886977240703003),(2151,981886983817609243),(2152,9039985566143269421200),(2153,623997044361407791257596911796),(2155,1035937327380496551),(2156,75264524651119363426238638),(2157,86446239585475346231984150),(2158,9298280515572252205216),(2159,1040455771018895529),(2162,435805674616520401644369838214),(2163,9335133471322622247056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c47d848516bd 0x297c838441580ee 0x105445c81e911f6 0x1b2407b88830496) (w 0x1dc2f586d10382 0x1edc112871481ef 0x135c6078ccd049a 0x92e1e886e309f2)) (q (w 0xdd41bb80df11fa 0x1dfc4dc8a990f16 0x3b8477187370e6a 0x229c3308a031e3a) (w 0x105603b86c90da2 0x121601280210a6d 0x105445c81e90146 0x145c45380f700fa))) (q (q (w 0x17ac0e086d10b0e 0x1cd43d088e281ef 0x410c38083d30f16 0x1b145608a4b1106) (w 0x135e47e8a030382 0x1dfc1bb839910e9 0x1dc77090db0e6e 0x292c56086c489f3)) (q (w 0xb8440a46ab8da2 0x8dc11c88e310ea 0x9f449781ff03f6 0x262c39b877f1dc2) (w 0x8e603b8ee30e76 0x220c6b1889320ba 0x7a447e81c10d56 0x1b4436484d71172)))) (q (q (q (w 0xdd406f824a89af 0x280c38083771532 0x1cd43c589b90efe 0x3b8477180df8e6e) (w 0x22e447e824b80ee 0x1f424280a303d2 0x1b24330851709ae 0x17ac07b88a70382)) (q (w 0x276207bc6d10b0e 0x1e2c1bb8c0f046a 0x121639b87350efe 0xf348238b472009) (w 0x12147718d631106 0x280c77086d10316 0xf3603b81c10d92 0x135e11a87b90b59))) (q (q (w 0x32f46d88a4f0a06 0x280c77083cd03ca 0x2436881c10d92 0x9641608244879b) (w 0x16b459287b90cb6 0x16fc0f38db10a06 0xf3447e45eb8012 0x1b4436485eb1172)) (q (w 0x26e43c58a3c879b 0x1c0477187370e6a 0x17ae03b86c91406 0x14dc1608e311bfd) (w 0x79c0f48135014a 0x23f2052c009000a 0x1f405288b90bd6 0x2b840e08587079a))))) (q (q (q (q (w 0x2dd2052c5bf0d92 0x29445343cd8d92 0x16fc3648dab079a 0x4012052c0f70da2) (w 0x1e341e89047010e 0x43429984c51532 0x280c770848521b6 0x1f222f5c0771e3a)) (q (w 0x32f46d883d1098a 0x3c7420a85eb03ca 0x70436485171406 0x1f3c4fe45eb9dc2) (w 0x1aae03b83770f06 0xe6443680871061 0x2a6439b8ee30d56 0x140c2d687b9046a))) (q (q (w 0x79c0f48db1098a 0x1b242c385eb1172 0x3b8400481c10da2 0x13146d845eb80ee) (w 0x22e439b81e71532 0x17ac03e84151dc6 0x7042c385171dc2 0x1b2447e80770012)) (q (w 0x38c452d86aa882b 0x4342998537098a 0x12146b190db1106 0x121603b8a031dc2) (w 0x131428184d70d55 0x12140f28db109af 0x145c501824b0d8a 0x70436486610b0e)))) (q (q (q (w 0x3b8420a80090da2 0x79c52c8db0890b 0x1f424245eb8012 0x145c2f588b90496) (w 0x70436486610b0e 0x229c36488fd082a 0x29636880f7014a 0x14dc33e8955068d)) (q (w 0x19f430340f78a66 0x31745b685330016 0x23ec37e80d2882b 0x7aa069cee11106) (w 0x4fc3c78627130e 0x1ccc3bf89b901a6 0x436c27c8737046a 0x198407b810d025e))) (q (q (w 0x70420a832b0d92 0xf3207bc0770c7e 0x3dc47e43cd8b7e 0x1b246d58ae1079a) (w 0x240207bc0a50b7e 0x14ca1e6c6fd0dfe 0x37c86d810d09ae 0x145c501824b00fa)) (q (w 0x1b4436486610b0e 0x62125c0771dc2 0x324a242c077079a 0x121461386c30ce6) (w 0x1054364824b1172 0x1b2407b88fd0382 0x29636888a7014a 0x1b447068a792145)))))) (q (q (q (q (q (w 0x3de03b84c1092a 0x28c52585f1122d 0x56a125c6d11a1e 0x303c1498cf508ae) (w 0x245c2f88dfe882b 0x105445c8a390582 0x13e439a82350f16 0x92c0048db121b6)) (q (w 0x2a8428880f71106 0x14cc0868b19156a 0xfbc6d584c10da2 0x1b246ca85030a62) (w 0x92e03b80a50b96 0x10560e681c71061 0x105445c8ecd17a5 0x2a84288824b03ba))) (q (q (w 0x36ac2e584c1156a 0x23f436480a51b2a 0x2b14441424b8d92 0x120403e809309af) (w 0x1ebc45c88c900ee 0x13e439d80df046a 0x23f403b8ee121b6 0x24c660888281bf)) (q (w 0x29e40df45eb80fa 0x245c2f888c90bd6 0x22e455881291472 0x43406f8875038e) (w 0x198436486d107de 0x1dc77085170b0e 0x125455a824b0986 0x2c6429885330b96)))) (q (q (q (w 0x2946ca8dab0a06 0x303c45c424b8d92 0xa2c3c582930582 0x220c39a82350426) (w 0x229c07b90db09f2 0x77447e80770da2 0x21d207bc6c90982 0x130c06f84f99562)) (q (w 0x229c125812f01ee 0x14c429983ef021a 0x365424a85031632 0x36ac05285cb156a) (w 0x1b2433085870a2e 0x428c44140a58da2 0x146f480211496 0x139c3a08135126e))) (q (q (w 0x1864298810d13b6 0x2b84669842d1a66 0x16fc0f081db03be 0x1b4405286c90382) (w 0x2acc2e540df80ee 0x23f405285a101be 0x21c41f40df8d92 0x3de03b90111442)) (q (w 0x3c62125c3cd1192 0x428c440873b1316 0x8452588831ac6 0x4d45e080051bd2) (w 0x385c29884e70cf2 0x1b440868cd30496 0x2940f081df03b6 0x92e03b80df0382))))) (q (q (q (q (w 0xe4c4498a4d07a1 0x1d043c988b9079a 0x334a273c077079a 0x19c427386bf085a) (w 0x76c12585330a6e 0x37c05281c103c2 0x1dc07b84de8497 0x1dc0b9857481ef)) (q (w 0x24f43e788e309bf 0x29ec29883cd098a 0x172c66980770852 0x37c05285870496) (w 0x92e043884a81bf 0x229c36480df11f9 0x1f2c26f40df8da2 0x276c07b44e79226))) (q (q (w 0x334c6998619021a 0x16fc0f081df15c2 0x131427345eb8382 0x34cc4758531021a) (w 0x7042f58cd3085a 0x161c55985cb15c2 0xe4c5f845eb8b42 0x1e2c45c88fb11ee)) (q (w 0x244c39b87351372 0x24dc5a388428be3 0x14cc26284df0fa2 0x238c0b985f1021a) (w 0x43469945f19192 0x131433884e70d7e 0x10642f888e31b92 0x16fc0f081df19aa)))) (q (q (q (w 0x2942f585870382 0x137a273c6c90da2 0x13142f8908316aa 0x14c409783cd090a) (w 0x1064214895d14f6 0x172c6da80770986 0x16942d0858709ce 0x1b4405285eb01be)) (q (w 0x229c36488fd0d92 0x180c60640a58da2 0x23ec42e89db06c2 0x154c2aa88fd1172) (w 0x37e03b80a50d92 0x74642e81d110e9 0x154466984e79172 0x37e06f80a50aaa))) (q (q (w 0x21d22dfc1c710e1 0x8e406945eb838e 0x1ccc3bf89b911fa 0x220c5c48ee30e6e) (w 0xa4c16682c10c4e 0x16f45708f9319a6 0x16ec2a985550aa2 0x37c05286c90cc2)) (q (w 0x4042069c0770c7e 0xf3424288930226 0x1dc47e88e310ba 0x1b2406985530aaa) (w 0x13e2069c0df014a 0x34c2aa855119a6 0x29636888a7014a 0x2cd2069c07717d1))))))) (q (q (q (q (q (q (w 0x26ac13f40df8d32 0x20b211cc0770402 0x186c362448588d2 0x180e03b87248be3) (w 0x3e22303c0931105 0x44c433467183c2 0x19f63f183e08cf3 0x2422355c6ff11ed)) (q (w 0x1bf447d46e394be 0x389c4d984be8e2b 0x21d2392c1d9097f 0x172a399c077196a) (w 0x7942e5478f897a 0x73441d47a1897a 0x1c1447d47b79162 0x1c1445a47c99172))) (q (q (w 0x3c7445d47e391d2 0x4a40a9481593c6 0xa7c1e7482d81fa 0x245e4ba8378910f) (w 0x255647d870311ed 0xdd23c7c1e90f1d 0x15444c2495d82e6 0x25064a088ba930f)) (q (w 0x20824ecccbd07a9 0x19e4426482180ee 0x276e7e588d08cf3 0x23024f1c5eb1171) (w 0x21d24fec87d038e 0x403c5d64a39975a 0xf361e686e2947b 0x21ec44c81651855)))) (q (q (q (w 0x23f2371c07710c6 0x42aa527c8b90e02 0x21b252cc6c50c36 0x80441a4a5b975a) (w 0x7c48644a5f9082 0x26ae03b89aa94f3 0x17ea53dc20b1fcd 0x2c6254cc411042a)) (q (w 0x2d1a550c5030a12 0x21c41b4aad839a 0x2b0603b8ace9563 0x2b1603b80930901) (w 0x374a567cb570681 0x2a860528b191542 0x2fe25aacd8d119d 0xd1a5abccd31d02))) (q (q (w 0x1dc0dc4b6d9bee 0x6f603b81bc8373 0x6ea290c0770a41 0x1dc0df41bb80ee) (w 0x15de03b8576837f 0x15ca2bac0770ae9 0x1dc292457380ee 0x149e03b85268a4b)) (q (w 0x15e2291c0770a45 0x1dc23f457980ee 0x120603b848088ff 0x120a23ec07708f9) (w 0x1dc3af448380ee 0x288603b8a208ebf 0x1e42509c0771425 0x1dc488479180ee))))) (q (q (q (q (w 0x2b5603b8ad49223 0x2b92566c0771599 0x1dc5834ae580ee 0x2c2603b8b08960f) (w 0x205a48fc077123d 0x1dc3a0481780ee 0x209e03b88268e83 0x24f257ec07715f9)) (q (w 0x1dc37d493d80ee 0x2dd603b8bb68df7 0x2c124abc07712ad 0x1dc5bb4b0580ee) (w 0x2e2603b8bc896ef 0x304a5d1c0771969 0x1dc4904bb780ee 0x2f0603b8c2a9243))) (q (q (w 0x3b8a412c0771049 0x1dc7834bc980ee 0x206e03b881a97a7 0x3c2a3ecc0770fb1) (w 0x1dc5af4bdd80ee 0x2fa603b8fa496bf 0x400a269c07709a5 0x1dc4b64c1380ee)) (q (w 0x306e03b8c9c92db 0x40924b1c07712c5 0x1dc81e4c2580ee 0x30ae03b8c98984f) (w 0x410262ec0771ff5 0x1dc8114c6180ee 0x24be03b892e9927 0x415a64cc0772181)))) (q (q (q (w 0x1dc4984c9d80ee 0x1cc603b87309263 0x436a054c0770151 0x1dc8514cb580ee) (w 0x112603b84489983 0x2e1a519c0771465 0x1dc84a4b8780ee 0x344603b90be9a1f)) (q (w 0x18c200cc0770031 0x1dc7fe463180ee 0x268e03b89a29a2f 0x3fd2694c0772021) (w 0x1dc2134d3d80ee 0x183c31a8ec880ef 0x3ae2213cdcd1e92 0x40b449e4d6b8042))) (q (q (w 0x2c6c2328b829b1b 0x284a6cec4af0cb6 0x4544d14da98402 0x37a65518aa09bcf) (w 0x79c2b28cab0b8d 0x37e63e285249bef 0x148c3e389371a1d 0x12bc5958c349a1f)) (q (w 0x24dc0de4dfb8aa6 0x7dc1d383069c07 0x1482183c3db063a 0x9a432d47c38f86) (w 0xb1c1f083db0b82 0x2b3e56786809c0f 0x1b0430d8e07179e 0x324c4414e098d9e)))))) (q (q (q (q (q (w 0x385e36886cf1cde 0x385c16383d70fdd 0x2f9430d8acb0382 0x1b046ed8ab3153e) (w 0x148c3e3893701ce 0x38243408cdd1de6 0x235c29d85650baa 0x220a3f7c5530d9e)) (q (w 0x2e9c2e44e178582 0x1b443678c92974f 0x3d9c6a689c09c33 0x38644418d4d8582) (w 0x3bcc29187c7126e 0x2e9c0e085c103d2 0x235c3f786c10c36 0x38242b285530a76))) (q (q (w 0x9a41df47ef8baa 0xc1c1ed865b05fe 0x2f4c44442ff8da2 0x1f42488d62860f) (w 0x262c29283ef1e32 0x32d439c873b0f82 0x220c17f8293060e 0x7a40f08ef31a9a)) (q (w 0x186c5d381c10b82 0x235c26286810d82 0x14ec2ea8e090fde 0x1b3c36485650aa6) (w 0x3a9217fcf490da2 0x2e9e24887ef8056 0x2b3c182800b1c92 0x1b2417f8a4e97a7)))) (q (q (q (w 0x208c5c788b885ff 0x2acc50a8a9e971f 0x1b2447e8701171e 0xbfe17f86bd0d32) (w 0x7da50ac2c71801 0x26ec64940df81be 0xbfc6e74b8f8ec2 0x353634b86c285ff)) (q (w 0xbfe47c82ff0ab6 0x22924d0c9a10a4d 0x7da70cc8730732 0x386e47c8c230be2) (w 0x12141f081e10b59 0x1b0c34b8e1b058e 0x23e417f86c9149e 0x386e60582ff1546))) (q (q (w 0x131477981dd1a1d 0x14ec4bc831d0d02 0x334c44188d707ba 0x38241f082d10582) (w 0x315461a85d50d7a 0x293c3688b6b15c2 0x15842a988f90d92 0x386c2dd85650b7a)) (q (w 0x1d7c78c42ff85fe 0x149470187c68ebf 0x2c8418e8e4096d7 0x3b6c5094d0fa156) (w 0x38264f281bc9c07 0x30ca70dc0230439 0x1b14360855b0b82 0x1d7a619cc1d0caa))))) (q (q (q (q (w 0x17240e08ef31ac6 0x1d7e2a985611546 0x1d7c710cc0b0af5 0xb441498c1d1bee) (w 0x1d7e17f86611866 0x1d7c710cdfb1c41 0x1d7e17f86611866 0x23244768e091e49)) (q (w 0x358c6c188d71de6 0x170c0e081e9092a 0x2a8c2e38dcf14ea 0x23b41fa8b6a9867) (w 0x7046b18ef31192 0x2a245598acb0b92 0x154c6fd88d7153e 0x3db4619853b0ab6))) (q (q (w 0x30746fb88950ebe 0x220c17f86610bb2 0x235c848885c8ebf 0x7046b188ed1192) (w 0x343c1ed83dd05a2 0x37dc858853b109e 0xbfc33085d9183a 0x39025b5c75f1106)) (q (w 0x30243618b210642 0x123c1688c709867 0x183c2fa8b9f042e 0x12bc6fd8b2b1ec2) (w 0x30cc2ad855316d6 0x42c43698c1d0ebe 0x1d7e17f86610bb2 0x3d846fd8aa314e9)))) (q (q (q (w 0x1547494b6b9eda 0x298428282110146 0x30ce1ed86c31c02 0x8746ff80a3051d) (w 0x1134856858498e3 0x30cc6388005030e 0x7a41f58c3903ee 0x2a8c2e38dcf03c2)) (q (w 0xbfc33090b10da6 0x1d7c1608b6b1eda 0x11946ed819c830f 0x196c1a0863d026e) (w 0x3bdc2e085bd063a 0xf8484281f71046 0x42c436983db1c0e 0x154c1608c1d1bee))) (q (q (w 0x39bc2e083e0833b 0x2acc50a444d8582 0x674226821d1dee 0x42c436981870ab6) (w 0x1d7c16082ff0cc2 0x14cc2718db0830f 0x2a8c6c28a9f09b6 0x17d410989591662)) (q (w 0x3db45b581870c1e 0x37dc2ec875f0582 0x61e60e82ff0cc2 0x11ac0ceca9f0d89) (w 0x11363078dcd0cba 0x138e60e823f0da9 0xa342718e771ded 0x3854226821d0046)))))))) (q (q (q (q (q (q (q (w 0x39dc1244023983a 0x8c6ff828b09c6 0x15d2011cc1d1c2a 0xa32226c73713aa) (w 0x8a271c28b147e 0x8e0c382ff0cc2 0x234446284cd14b5 0x1dbc46b475f9186)) (q (w 0x238479288d28edf 0x4114448476f8ede 0x28e250ac8e111a6 0x285451fc8fd1506) (w 0x1bce37985c2942b 0x1b5252dc9370375 0xbfc3308187183a 0x6e44898ef89507))) (q (q (w 0x31b44e08d029867 0x1dd400380091542 0x14142778ab31b9e 0x7a436286c30c1e) (w 0x1dd62a98c1d1816 0x12166e784850b59 0x1212550c5d91dd5 0x307453a82c11ab2)) (q (w 0x1dd459e4485830e 0x31c62a98c089873 0x1bcc2998e7b1b61 0x154c0f387751a62) (w 0x154c0f084af090a 0x61c17f86611506 0x302c0c38c711872 0x12162a982ff0cc2)))) (q (q (q (w 0x12146048e7714b1 0xbfc33085532162 0x270473d44859506 0x3aa409b81f7074a) (w 0x42c47458341067e 0x1f9450a46f39a62 0x6f439b873913aa 0x2a451f88d28eeb)) (q (w 0x1cdc39c89d50f82 0x27c46b18e03037a 0x14ec17f88831de6 0x7840e085c11ab6) (w 0xa4c0c38c1d03d2 0x1bcc8588aa107b6 0x19840f38a83090a 0x1dd47014a1585fe))) (q (q (w 0x195444189f11ac6 0x302c36284170bfa 0x7840e08aa1142a 0x3bcc0c38c1d03d2) (w 0x42c424281e70de6 0xf6c14982ff0cc2 0x6246cb47759506 0x61c0f08775000a)) (q (w 0x23523baca831a62 0x28ba447c88f1b52 0x284c39c87c1190e 0x20fa447c88f037a) (w 0xfbc04289a31fb2 0x1f47cd8d630922 0x1b0c29d85c1111e 0x1dd40fb83211e92))))) (q (q (q (q (w 0x7840e083db0526 0x1bcc779818703d2 0x34c4441848503ce 0xbfc33090b11506) (w 0xbfc33090b119ee 0x21441f41879506 0x61c16080228eeb 0x198454184850de6)) (q (w 0x28f2011c1e705fe 0x239443b88d9099a 0x1aac47e41878dfe 0x1aae04381bc890b) (w 0x1934325825717b1 0x285604281bc911f 0x284a51ec02116e1 0x1a3c2404a3f83f2))) (q (q (w 0x29662cc8b568d1f 0x2d12550c4b5209d 0x1a6c0fb8ab30c6a 0x2a8454f8b350be2) (w 0xa4c5fe4b359822 0xa4c1508bfc96af 0xf4c7868b5696e3 0x2f666f986c296af)) (q (w 0x9646b585d90825 0x30e61098d191d5a 0x2cca681cbb507c1 0x243c0dd4b33842e) (w 0x124268ec1631a3a 0x300c70f4d83812e 0x36a617c8ebc9b2f 0x32da50bc131142d)))) (q (q (q (w 0x186461d4cb78266 0x3a3a61dc6c50d86 0x36c61a085330642 0x120205fc0bf05b9) (w 0x34cc3124dcd93ca 0x376e0b181ba9a67 0x2146f9cf990379 0x1400481369bef)) (q (w 0x381e11182789c07 0x11c00b82231a29 0x6ec13e827b01aa 0xc5449b89af037a) (w 0x38262728ae89a2b 0x2b7267cc63519f1 0x3cc270fcb4504ca 0x34541e94e079c0e))) (q (q (w 0x1d0268ac79307aa 0x62713c1bf126e 0x3e0c13e4e378d8a 0x1e4c40c8bf09c73) (w 0x1c041c987410c06 0x394e0048e5297e3 0x173212ec25d048d 0xe847864e578f6a)) (q (w 0x1ce438e8f009cbf 0x3a1664388b49cef 0x396a4f2c9e51391 0x7244294e939faa) (w 0x4da75cc8391d37 0x28a42494d6b9ad6 0xd0410889d09d93 0x26945524ed7868a)))))) (q (q (q (q (q (w 0x17ea4d2ceaf0d0a 0x12bc70f4aa58426 0x3b7e2668ac09db3 0x15e2771c2eb15dd) (w 0x126c5bd4ee5899a 0x3bae38388f696f7 0xaf44414ef99172 0x1f2e3e585789e0f)) (q (w 0x123c1f7807d13ed 0x37343554f0b9552 0x319c4c24dcd810e 0x12bc53a85970b46) (w 0x1244494848a98cf 0x14c429b80ed0eca 0x2a9c2e18475154e 0x249c5274475949e))) (q (q (w 0x293c23a8c67102a 0x319e67c82d288eb 0x30da78ec55308e9 0x1bda791c2850d92) (w 0x1b240fa8cf914ba 0x184c7918f2b85a6 0x4314319865b0cae 0x23344c283ed0816)) (q (w 0x2054257854b0aa2 0x11d652784751e3a 0x233645687051139 0x26145e18a6f11e1) (w 0x205453a8597095e 0x1c144824a6f949e 0x1bb45374f1d917a 0x29be40a8a4f14ea)))) (q (q (q (w 0x22f2791c69b0d7d 0x2c8a796c8ff0e0e 0x18645c24d4f9a9e 0x196c56e865d0c66) (w 0x1b1c37885c2970b 0x170a378ca4f0ca2 0x2e04798c44f08c6 0x1bc42558b451636)) (q (w 0x11d452784af170a 0x3b92255cef914de 0x1f2c50046f18876 0x1b2c5274a6f82ca) (w 0x2052255c4ab168b 0x15843e44f3f8ac2 0x156c3e44f438956 0x218c38288529e8b))) (q (q (w 0x2c6c55083ec9ec3 0x3d0c3e484af0ab6 0x3be452784750956 0x186c63386f69ed3) (w 0x18cc5c286570d7a 0x12ac23a8a4f094a 0x12bc5c14c67968a 0x11d45278815138a)) (q (w 0x27167b48b451e86 0x7aa5c1d01f03d5 0x2e0c37b4f7f8776 0x195c15b82bd0d7a) (w 0x15945a28b8518ce 0x325c7a18c5508ea 0x12ac54f8465149e 0x1c1c47b8f69138a))))) (q (q (q (q (w 0x12ac2ad898f1172 0x12aa4e2c9c51e86 0x3cac32d4b839e8a 0x205432b8613149e) (w 0x3b2414285fa98cf 0x13340b98ce507de 0x235c46685d91e3a 0x196c63386cd0d92)) (q (w 0x1ed462a8465088e 0x20543f18569095e 0x12ac29d8475149e 0x3da421d8b451e86) (w 0x2272633cb83138a 0x7aa78ec8a90e0e 0x1bdc7bf81f7077a 0x12242f986bd0c2e))) (q (q (w 0x119436485d90aca 0x27147b484ab153e 0x21aa795ca4f18ce 0x23927a2c8770e0e) (w 0x33927bfc8b50e0e 0xfbc7bf84cd02e6 0x3cb478e8f2b125a 0x12ac29d8a9f1542)) (q (w 0x27147b4843b168a 0x235c3648c671706 0x172423a8a4f0d9a 0x2e0c7a1898e88eb) (w 0x263c62a8474931f 0x11d62558f431ed2 0x12ae42f870710a5 0x293c0b286cb1efd)))) (q (q (q (w 0x22cc38388d8931f 0x1b245788f2c938b 0x24b4222807d1efe 0x27146f383ef0916) (w 0x2a847a284ab131e 0x293c2a9855b153e 0x77c0e085c30a76 0x2a8623a85c903ca)) (q (w 0x196c2b480b72189 0x2d161f383eb0c66 0x2e0e1f78de71ec1 0x3dfc36484cd1e59) (w 0x1f042918a4f13f6 0x263c0e08ac70e72 0x156c1f681df1e8a 0x79425581150ac2))) (q (q (w 0x14ec2a989c508ea 0x263e25884748957 0x196c5e180b70921 0x325c55084aa938b) (w 0x3cfc2ad83ed0b46 0x12ae40a898f149e 0x261435f842d1645 0x12ac2e186e90b46)) (q (w 0x263c52786cb102a 0x3d4c4e289848957 0x263c52784750dda 0x1b9c36148158956) (w 0x263c40a85c28dcf 0x271649b8c32902b 0x149477087c71146 0xa41a28ef31346))))))) (q (q (q (q (q (q (w 0x12441f78d5b21ae 0x367416782c3016e 0x14ec3668a8711ae 0x293c3658815191e) (w 0x77c0e084ab1eea 0xb3e23a898f0b92 0x2c8c46b81731705 0x2d1458887e3119a)) (q (w 0x17240e082cf1542 0x1b2c36684751eea 0x14ec255898f149e 0x20546478985102a) (w 0x1f22167ca4f0d96 0x12ae25a8475953e 0x95e12b825106ed 0x224a3f1ccbd13c1))) (q (q (w 0x7e439189f514ca 0x21d43e187c702d2 0xe2c2668bed114e 0x293c1dd88e307ea) (w 0x23b40fb82cf1192 0x8c435e86f719f2 0x18cc32d86570bfa 0x176423a884f0b46)) (q (w 0x154c36686cb11ae 0xb3c52788f90f92 0x1f22167c4ab0a76 0xb3e167866105fe) (w 0x3baa1ddc1cb0b69 0x171a167c8b9059e 0x373223ac5a703be 0x25ac77344ab822a)))) (q (q (q (w 0x20566dd88828f87 0x15d2466cdd309d1 0xfd4255498f975e 0xb3c4ee8a4e9347) (w 0x2f7a167cef90f92 0x2140dd47c98c06 0x293e266857493c3 0x22ae4558c911145)) (q (w 0x149a550c97506ed 0x30cc4514b11899a 0x146a54b45996a 0x2ebe61f802b1707) (w 0x3c025efc99b1e01 0x1c7c37d4bed86a2 0x324666985cc98cf 0x148a672d0471161))) (q (q (w 0x192a6a5c545022a 0x1c7c4a5464b855a 0x23424a5c6fb0f92 0x72c5634dd38dfe) (w 0x3b9e3e285269bcf 0x2bf2775c1c710d9 0x7a45ea4d2b9a56 0x8246ff80a29df3)) (q (w 0x7846764f1d943a 0x3cb604981be9e57 0x15e40df847b0a4d 0x2f060b28bc088f7) (w 0x196a39fc1c50e7d 0x2df43a04f3f8966 0x382c66988da96fb 0x3d1649d88d89e87))))) (q (q (q (q (w 0xb527b0c6130cb9 0xa2a16ac1f303ea 0xc2270dc28d1c36 0x158c3d04f6981e6) (w 0x3dd47bfc9850f43 0x3e9610a8fd49f33 0x26142cf86111b09 0x3d0e0ed8f428c23)) (q (w 0x24527d4c7b11279 0x196c32b82930bfa 0x3d246568c08922b 0xfe01f81789f93) (w 0x2e420bccc7f0921 0x204c4454fcb8046 0x3b4c3588d269027 0x1f443bc81231abe))) (q (q (w 0x13343e688010f82 0x3f665e189848f9b 0x78441a906b10cd 0x171a7f2c1c103d2) (w 0x417413e4fe79546 0xb3c4a288b49fd3 0x1e2c4058ac8928b 0x3fde54d8a749feb)) (q (w 0x74c1c882cf1041 0x37e449e41d38786 0x20927fdc3f51bf3 0x10ac62a4ffd8d0a) (w 0xf32215c48f0922 0x400e2e485a71f12 0x37a255dcabb059d 0x1b12804cb1f0aa6)))) (q (q (q (w 0x20a2807c5610c2a 0xb3c57e4829838e 0x24460e38910a023 0x229a80ac5bf1169) (w 0x10ac7a950199e36 0x1724258809b203b 0x163443a501f8962 0x1492812c8fd2047)) (q (w 0x2272816c13b2056 0x351a819c8ad06a2 0x21a281dc4b10ac6 0x251281ec8711676) (w 0x17124a2c8a3202a 0x1716258903b1aa6 0x111c6a9c7b51ea5 0x26ac13e45c58b8a))) (q (q (w 0x17142228d52a077 0x3dd43d08a888b8b 0x7e481d4a899ea6 0x410668a87409aa7) (w 0x411645f81c710f5 0x1d048208937210d 0xb3c82088b5059e 0x2a24149888313c6)) (q (w 0x123c80f807d19de 0x2c52820c5c50962 0x3c62826c1f7074a 0x644418741135e) (w 0x3d2827c565079a 0x2c0fb867b01fe 0x361c2ce818b0daa 0x131408682c50596)))))) (q (q (q (q (q (w 0x24f43e285210a4a 0x12c424583ef11ae 0x26404b8c7f209e 0x32c400c848f00fa) (w 0x14ec2aa8565079a 0x33bc82082d11ea6 0xa4c80f85c51512 0x22a233dc9830962)) (q (w 0x1bd2544c8e502e6 0x2c5c3a046f584d2 0x32c60228708962f 0x33be0f886351431) (w 0x9e280fc2eb1609 0xd544244279853e 0x25d46425041905e 0x321615e8cf492eb))) (q (q (w 0x6ea827c6cb089d 0xd241a6838f1ef6 0x1f244108937023e 0xf0c16787411442) (w 0xdd41c68712a0a3 0x3f32829c1b51eca 0x414c5bb8b071e8e 0xb3c3a0872305c2)) (q (w 0x23404882e18786 0x41441c7834d1f9b 0x180c3c583d307aa 0x2412828c3c3059e) (w 0x1bfc37e88ff05fe 0x414e0898d2891ff 0x24ba82bc2911105 0x76c2e4505b810a)))) (q (q (q (w 0x4ac7cf50638b4e 0x55c05a81549f3f 0x41960428a12816b 0x268609189a118a1) (w 0x4da7c9c90b1f25 0x32b4835c5531e96 0x32bc1188dfea0df 0x41c619d82f70606)) (q (w 0x1f483ac10d1441 0xfa421a903ea0fb 0xbdc1818caf0c4a 0x27a46dc828aa07f) (w 0x37c475b4db985ee 0x30e42a986c31fda 0xbdc18181f7207e 0x41c419d82431b72))) (q (q (w 0xa4261cc095013a 0x42c48554df18706 0x41fe167860aa0e3 0x421e83f8ec91191) (w 0x1b341ad8c37207d 0xcec18186f3216a 0x274401481330256 0x2d740ef8fac8de7)) (q (w 0x1334471508b99a6 0x2c461fa8b10a11b 0x1e212ec25d0191 0x42247c4908b08da) (w 0x7c430f81c109ce 0x383c441903f210e 0x1b4c6f885fb070a 0x43417b8301195e))))) (q (q (q (q (w 0xa40958e490676 0xc0c2ec89d10de6 0x25fc6528c96a123 0x2a9c6528926a127) (w 0x3a1674288b2a12b 0x3eb2848c6cd2121 0x139c7c48cd3096a 0x37c444190870382)) (q (w 0xc0c65786190da6 0x392419d810d05ee 0x274437980290256 0x36e2379c6cd2122) (w 0x159c09b4df18486 0x130422b45679806 0x70427385cd02b6 0x3eb632a85c288af))) (q (q (w 0x115c167816716ed 0x1b0c7f690071f5a 0x32bc30d8005021a 0xbdc3668fc920e2) (w 0xcec3798df10606 0x14180906f0da6 0xbdc18186f30d9a 0x37c683586c288af)) (q (w 0x151c75b4fad800a 0x115c0378fad1fda 0x186c0fb83851c1e 0xc0418186cd195e) (w 0x1be19d86f305ee 0x24f222bc5c10921 0x42343354547859e 0x3eb605488c48cd7)))) (q (q (q (w 0x40fa7e4c50509dd 0x30e44ff82890462 0xcec17b8303195e 0x30e6379824300de) (w 0x30e2803c07d1441 0x1732835c8830d9a 0x1c403485671322 0x140be8cd30352)) (q (w 0x3d2c2b2903480e3 0x187c119807109ce 0x3fb42e350358382 0x139c7a5856520e3) (w 0x40d481f861500e2 0xc0418186cd195e 0xf7403786f305ee 0x402c1e940718382))) (q (q (w 0x1e2c324900b9176 0x192639d87350e3e 0x234445889db0fe9 0x19263248d3d1196) (w 0x22c23facd3d1191 0x232c43688d11cbe 0x12643ac823ca06b 0x946128864d0c5a)) (q (w 0x94409b81e51095 0x193424a8b1f0b9a 0x24c6f9900b1ace 0x1cd438f878b206a) (w 0xda432487f50e76 0x94601e8005021a 0x232a324c10d20fd 0x17f412886491ae2))))))))) (q (q (q (q (q (q (q (q (w 0x946002906f195e 0x3a8c09b8991163d 0x3fb403789bf07b6 0x41bc3618eb707d6) (w 0xc0417b86f3000a 0x94483546498606 0x13cc7f6807100de 0x1483786c31d6e)) (q (w 0xc0c18082f70de6 0x3adc56c8649059e 0xc04181906f0d86 0x1bc379800505ee) (w 0x3f2436140718d9a 0x156c493425198ee 0x1c61be807089e7 0xc046f88eb520e1))) (q (q (w 0x70436686f3000a 0x1d6636690dc8c93 0x40fc85b89bf026d 0x32bc1be83db0462) (w 0x1c403780050606 0xc0417b833b0de6 0x192483e47f58d9a 0x11e26b8c7f5059e)) (q (w 0x41ba561cac30ace 0x12c42e14ea3800a 0x2b0e0028ac31d46 0x8cc5618eff1441) (w 0xc0481f82310c3e 0xb3c32486f3021a 0x1fd444182f7195e 0x1b3461c80710606)))) (q (q (q (w 0x20fa037cd7100de 0x149c0428847099a 0x151c51087c51f36 0x143c7ba461f859e) (w 0x111c2b383ed0d86 0xfbc30f806b00c2 0x7dc09b8383070a 0x185485b86d30bf6)) (q (w 0x17646b8806f0c2e 0x1419d810d0602 0x32bc32480710de6 0x30e444182f70606) (w 0x1d02035c7f50d9a 0x3b047ce406f94b6 0xc0c0fb8ec3068a 0x237a038c06b05ee))) (q (q (w 0x1c8449e4303822a 0x22bc6ed887c8acf 0x192608a81bc8c3f 0x1bce37d871f20bd) (w 0x1c861148c2f1c01 0x220a3facd631425 0x3d7470f42b5856a 0x2b0e24d848094b7)) (q (w 0x30e60ef84b11f11 0xbec34c8acf1845 0x2b3e35e8ace9ae3 0x292a751c5650d89) (w 0x84c20980051a6e 0x3b060f48b9c9d6f 0x2aba761c1170a49 0x115a4ffc05b13fe))))) (q (q (q (q (w 0x3492557c1491d56 0x2abc71b8c2117e6 0x640138213050a 0x3d7610988829d57) (w 0x396a7f6c52d1ab5 0x19cc7ce4e5b8042 0x82419081f71bfa 0xd141a08e4f1a32)) (q (w 0x401c53046738032 0x1b3c2ea8d71191a 0xf840e08ead021a 0x434a805c01907b6) (w 0x421472586eb064a 0x6475683db2016 0x38dc6ad892ca017 0x273c62d50359a4a))) (q (q (w 0x3af45578e371d56 0xc9434f83dd206a 0x392c140828521a6 0x64013833b0426) (w 0xa455749cf8572 0x2f6472d8aaf88ae 0x421470080eb07ba 0x273e00c89cf067e)) (q (w 0x18942fd8d211d05 0x2f646088149086a 0x421470080eb07ba 0x316e2ec8019067e) (w 0x316c725869d138d 0x273e15c8019139e 0xcfc7258699138d 0xae415989cf179e)))) (q (q (q (w 0x6433988c92016 0x124c23084908ce7 0x43477f8a12939f 0x316e44181c103f2) (w 0x1b0c36085ef08ad 0x284a741c0191cb7 0x43141f78df91f36 0x220c29d850b08ae)) (q (w 0x1bca22bc1c1021a 0x17f42f78491092a 0xf7474184571c6e 0x8a40fb8261058a) (w 0xcec0fc82930636 0x21dc57288a888af 0x417462d46f38382 0x115c1f0888303d2))) (q (q (w 0x316e0f083be88af 0x7cc8688e831741 0x319e633864c9c6f 0x3a0e258901d1f21) (w 0x86c71b8eab83d2 0x115e013845703e6 0x1bac1f081f118b5 0x430c57b8b211b7e)) (q (w 0x2d0a57bc33b004e 0x37c470189811ba2 0x2402c89bf1d6a 0x2bda6e8c0270142) (w 0x37448618dbf064a 0x2dc1ee4af78676 0x351c2454e3787b6 0x17bc0f483e10176)))))) (q (q (q (q (q (w 0xc9472c86c3086a 0x38dc01381f30436 0x2ee00c845715ee 0x7a4681cce91a05) (w 0x2bdc71b80bb1a8f 0x2f3a05dc01908ae 0xf741f0908504c2 0x2b9222bc33f19d2)) (q (w 0x70443a897592ea 0x3924014892c95ef 0x286c3618df10ab6 0xcfc71bc0eb0032) (w 0x3bfc7f440bb8176 0x3af4776875c9d7b 0x7a40f088a70ebb 0xf841148bb49ddb))) (q (q (w 0xb7c0fc838b1dda 0x642a98df49ddb 0x20dc77d90649beb 0x21bc0428648a017) (w 0x237a324c831109a 0x1d741cc886516ce 0x3af43b089bb0c92 0x7040f481e12016)) (q (w 0x26fc1ed83dd0526 0x1d7418e8eec8ebb 0xb7c1a281f91106 0x2ec6fa80190682) (w 0x2be60f08af88ebb 0x7e444189ab1d79 0x2e8205dc0bb068a 0x2ea4d5c3e10452)))) (q (q (q (w 0x27ca05dc75d1df2 0x1d760f484b11682 0xf84674831d1769 0x2ec46449f387ba) (w 0x340c1ee40bb8ce6 0x1bfc77c88d08ce7 0x17bc3ae4bb59196 0x340c18d85611cb2)) (q (w 0x7a41ee83e11ea6 0x36fa3aec33f1d82 0x1d745da46eb8dd6 0x3be41e6475d8176) (w 0xedc16283da976b 0x1d740f489f29a07 0x1fd23aec0bb176a 0x3af24f9c1c120d2))) (q (q (w 0x1bac1ed4b8f971e 0x2ed6114820f0dd7 0x2ed475ec6c91c01 0x316c1ed4bb583e6) (w 0x7cc10482291356 0x2bdc45449ab83e2 0x4340f088fd0dfe 0x26ac1a2833f05be)) (q (w 0x26ae3ae8bb50176 0x400a57bcdd31195 0x25e42ad8af7154e 0x2ec5da89ab0cfa) (w 0x26ae05d895503e6 0x132e0f08ced0995 0x35aa5dac9550175 0x18945578d210506))))) (q (q (q (q (w 0x392c21a81491dba 0x30447198c951c9e 0x17648738f030d3a 0x4344ba4aaf8d92) (w 0x25d619f834505be 0x38040fc81c1171d 0x439c44186cb0d92 0x2e3e4d5875d1742)) (q (w 0x10d455f85d91ac1 0x32547278e4b0d92 0x37f40fb869d1822 0x84c5578e0098b7) (w 0x3e840fb4aaf8d92 0x37f462d8aaf19db 0x2ed44d5875d171e 0x5dc6de833e8ebb))) (q (q (w 0x23f24d5c2fb1846 0x2ec47b86ff0eba 0x23f23aeca830177 0x27d41ee4a838e2a) (w 0x1d763ae8a8293eb 0x1d7419f8e370689 0x3d2432a8c7c8ebb 0xbe417d83211cba)) (q (w 0x14b44f842f98676 0x29540a48aaf826e 0x2ed6635848e971f 0x29545c780090142) (w 0x9c6048f490d3e 0xbe41a0831b1f66 0x3d2459042f985a2 0xbe41ed831d064a)))) (q (q (q (w 0x1b3c2528bae85f3 0x30fc687865b1c92 0x7dc84b8fd304d2 0xf8218dcb6307b6) (w 0xc6c17c83dd0a92 0xc6e6ed864885f3 0x192613e87611376 0xbe45c7ca830031)) (q (w 0x3e6a17cc0bb0eba 0x241a24ec085093a 0xc6c77d475d91fe 0x7844b4431b837a) (w 0xbe605d82f914a6 0x38247fc16320b5 0x241e73e81f32166 0x20c2e48c8f1309))) (q (q (w 0x2aba041c4af12fe 0x15a41a08da90266 0x1bdc2858a5d0642 0x1b241eb80e10ca2) (w 0x1bbc32d450b983a 0x261453a850b07b6 0x20c0f484af1326 0x25fe3658c8e8a17)) (q (w 0x234c42c85451e15 0x2f22469c4af11d2 0x1f442ba4aaf926e 0x235c2668aaf02e6) (w 0x22843938af098b7 0x23e4393cc5b10a2 0x234e03e805911a6 0x2abc3e88b3b11c5))))))) (q (q (q (q (q (q (w 0x1f4449b8c9295e3 0x2bc43ba81730aee 0x3bec45588a08eeb 0x234c247843b0eea) (w 0x1dd625788830016 0x1dd400480a11c25 0x2c8c1f784070806 0x25fc53a8ca70b0e)) (q (w 0x7040f4850b07ce 0x12bc26589930106 0x2ec17c86c9183a 0x15245b140a19192) (w 0xbe64b483dd07c2 0x101e5bb8b8d0fb1 0x1b52265c2c118dd 0x28b45b586c3159e))) (q (q (w 0x7dc7b383250baa 0x196c13484cb0bee 0x270475684af1f2e 0x2ec05082c11192) (w 0x30b41ad903e8143 0x4da05dc3db2186 0x78c05b80c313be 0x24d2265c2d71cf6)) (q (w 0x374475d83890bde 0x7d41628259195e 0xcfc1a082170996 0xf6c1ad80bb0eb2) (w 0x4dc6e48c20858b 0x1b4c75d8eb504a2 0x26ac34e869f0502 0x84c0fb83a507b6)))) (q (q (q (w 0xcfc1048e4b0422 0x26fc7468d6900d6 0x6436683cc8997 0x152605084cb0a17) (w 0x3702285c50b0141 0xe9c1d281f71d96 0xb16366833f058a 0x61c509830310c9)) (q (w 0xf6c0fc82931dfe 0xb14035837d068a 0x7a40e089bf1106 0x1d74369875903c2) (w 0x2cdc70741878d9a 0x1b0c5a190d10176 0x154c5f982510d8a 0x152457b8187003a))) (q (q (w 0x1b4c366875903d2 0x2cda0c3c0a10a16 0x1ac19f82c58bde 0x1b0c6d885311b92) (w 0x742a982510d8a 0x2362181c6d30d9a 0x1d8c509885f022a 0x12543d482931dfe)) (q (w 0x17f411685c303ee 0x1aa46578cad0a1e 0x7044df888321a2 0x17de0fc875903d2) (w 0x27cc42a81151185 0x1b042f785c115d6 0x7e42fb8dbf0d86 0x1d640f489bf1106))))) (q (q (q (q (w 0xc0c0c385490d9a 0xd120c3c0a10a16 0x61c035c33f00d6 0x28436880a10a16) (w 0x284c4068136830f 0x7e4754810d1cf6 0xa4c19f83412186 0x33dc0fb83db05ee)) (q (w 0x399c70743039a62 0xc0c0f98e7d059a 0x7a40e088830d9a 0x61c0508d3103ce) (w 0x2e440c380a10332 0x28436881870142 0x61e20a88b88143 0x6661f68a251b9d))) (q (q (w 0x3540908197007d 0x2d1c04386ab015e 0x65e30d865c807f 0x220a106c20d00d5) (w 0x300c4ee43038422 0x15266c189f08a17 0xf622fbd04304f9 0x8c16746a98596)) (q (w 0x1aa60f186a88047 0x30323aec1c316cd 0x1c1c78647018e02 0x1dd62ad8f228ec7) (w 0x19ea3d4c7071cbd 0x1c143ca467b83ca 0x115e3ac84568f2b 0x2692406cb811635)))) (q (q (q (w 0x7244d148ab8dfa 0x24d60e38d1c91a7 0x15224bfc05513fd 0xf347484549800a) (w 0x268e3818d16879b 0x40b2383c70716ad 0x19fc57449a58a2e 0x1b7638186dc8cff)) (q (w 0x401a382c7051229 0x7743244915859e 0xf0c16783d28c93 0x27ce30b8b2e93bf) (w 0x32624ffc0291fd9 0x7d42134a258e06 0x2b3e37e8ffc884f 0x3c724bfc00512fd))) (q (q (w 0x4c1894aeb8572 0x2bc61498f5e8627 0xac257bc1e10b8d 0x2112158c72d0ece) (w 0x2e3a396c8490e06 0x1bf442447678d96 0x406c5c74b2f9096 0x2d5e0868a3e966f)) (q (w 0x15a2393c72711c5 0x170c37b84350d42 0xcfa350c7270b0e 0x2ee2393c34116ae) (w 0x272c2de859f1fb2 0x1d9c3508da90e4e 0x19840f081e70382 0xa4c44186cd166e)))))) (q (q (q (q (q (w 0x3841ed86510caa 0x2e3c83c81f7171e 0x28f405145bd9cfa 0x84c6ff828f1d6e) (w 0x11dc2de82c108be 0x17640f487670142 0x2e3c3668b370cc2 0xedc48381f688bf)) (q (w 0x19845c7845f0766 0x117e38188f7166e 0x43444182a11425 0x117e22f88fa8b7b) (w 0x62350c11510b1 0x84c677445f88be 0x287471981f7051e 0x20cc00c872d0582))) (q (q (w 0x117c03e8093010e 0x117e05081e9171e 0x2e3a393ccd91105 0x2e3a3b3c45f13d6) (w 0x117c3b3896912de 0x1d9e0e2887088bf 0x21da419c4cd1471 0x4332381c87b0e06)) (q (w 0x255400c49079dc2 0x126c469401988be 0x26fc0f488651096 0x117e37f80190142) (w 0xf6c61786cd1c81 0x2aec22f83b71bfa 0x176c00c81f503e2 0x8b46e58e0091a7)))) (q (q (q (w 0x1b143a581f70462 0x20bc4fb853b192a 0x26fc0e080a10936 0x624b7c1e90032) (w 0x624fbc5db19da 0x1492390c1f30e42 0x3804086874b0a76 0x9f250ec019068a)) (q (w 0x8242f388830c86 0x27dc0f98a1d03f2 0x26bc3e087e50d9a 0x25bc79287b30f5a) (w 0x7da321c0a107ea 0x1d641f08f030e42 0x190e2ed80190c86 0x25e41928dbf13e9))) (q (q (w 0x190c22f875907ba 0x64400c85db11a6 0xd9429f814688bf 0x7bc07c877b0f3a) (w 0x1940338d5d0e1e 0xd9637f88fc81f3 0x9f429fc2091105 0x262c75e81f903ee)) (q (w 0x7040de86cd0e76 0x185c34a8e9e8e1f 0xa8429f46958032 0x216c08a870f1d7a) (w 0x26fc36686951082 0x1c3e0f481f70032 0x1dee55f82fb186d 0x439c7278e4b1d7e))))) (q (q (q (q (w 0x1a7464a8fa103d2 0x28423b870f03e6 0x1a54390470f8032 0x1e7678181f70e43) (w 0x1c3c3ac87ad87c2 0xd9622f801906ca 0x1d844dd89bf0635 0x1b3470081f904fa)) (q (w 0xf6c44182930d92 0x64468183b71bfa 0x2aec0e081f50a2e 0x51a469c01906ca) (w 0xb94187871902c2 0x4540b1839506ea 0xc437c40fb81f6 0x3e407d88af00d6))) (q (q (w 0x2bc017806700c6 0x1cbc394898b0162 0x1cec1fb83f10efe 0x6f425587370e72) (w 0x212c08a849b16e2 0x23d44df81e910ca 0xd9455d81c111a6 0x2841e1832b08be)) (q (w 0xc637f80190d5a 0x154c26585bd0a6d 0x18e00c806b03f2 0x18c033c42d0589) (w 0x1bfc39e85530d8a 0x18e00c806b0382 0x18c0f486cd1095 0x1b2c5dc40638dfe)))) (q (q (q (w 0x32543a58e0100ce 0x6427985530d8a 0x220c3648faa80cf 0x3e614981f51bfa) (w 0x3e8438d85db07fd 0x3e439081f7061a 0x3c20f802f00ca 0x1ca44c580b1015e)) (q (w 0x376c24d8b7b0e76 0x228442b883d1e9a 0x704050829300ce 0x26fc0c8803100c6) (w 0x3af2007c1e90032 0xa84324402f9c66 0x1b142a9883d1142 0x7e4104822d1106))) (q (q (w 0x38cc1db81f7005e 0xc4031800f07b6 0x7a400c89bf0322 0x1b0a007c6ff11fa) (w 0x237c4bc8553064a 0x1e7400c83dd0eb2 0x3c3ac83e11576 0x1bfc0c880190062)) (q (w 0x2846fe8606801f 0xbc6b1853e8063 0x1c84050847703d2 0x2be0f4824a80cb) (w 0x34645e78abf186d 0x32547d08e4b1d7e 0x358c0fb88830d3a 0x28423b81e900ca)))))))) (q (q (q (q (q (q (w 0x2bc01880658032 0x392c30340318142 0x1eb44bc89f5064a 0x28401883dd1576) (w 0x2ba018c6ff0032 0x3c01887590d9a 0x64400c80a10dfe 0x2fbc0dd400f91ee)) (q (w 0x211404381c102be 0x21da018c0a103d2 0x3cac057c87d0dfe 0x2aec11487ad03ee) (w 0x3c00c875907c2 0x1a7472590e68163 0x154c43740f98032 0x8b443986c50c86))) (q (q (w 0x21c00c81f7041e 0x21f407c80a11062 0x7a437f800f03c2 0x18c03340f98162) (w 0xa4c789811510de 0xedc6fe83db1106 0x20c443e808701f2 0x26fc0f481e1109a)) (q (w 0x7e400780190142 0x18e37f80b10382 0x2c403181e110ed 0x7d475e4063801e) (w 0x3e82058c01900d6 0x11dc0f98c950ef6 0x641a2833f0142 0x21bc1fa870e81f3)))) (q (q (q (w 0x126c0e080671b9a 0x21dc41887ad00ca 0x28457c80b11df2 0xd14086806b001e) (w 0x1492032c01900c6 0x22472189c91362 0x1bfc42588df11ea 0x19d44f988f708ee)) (q (w 0x1b04441853b0aa6 0x2841188deb0cfa 0xf841a2810d067e 0x3cac70081e108ae) (w 0x1ac0078065015e 0x7da031c01900c6 0x78479580631576 0x3e0078065015e))) (q (q (w 0x392c44180930141 0x9840fb832513ea 0x40ec00c83dd07c2 0x7e41928e4b1106) (w 0xf7413081f713ea 0x3c00c83e10526 0x14ec7fd88ec80c7 0x19d44f988d70142)) (q (w 0xd6c19f82310d82 0xf841148345021a 0x64031867d0aa6 0x287c39f4063801e) (w 0x235c7fd88731082 0x2840f081e9001e 0x18c00c85530a76 0xd148528f9c80cb))))) (q (q (q (q (w 0x64032810d0682 0x7c41188a5080cb 0x308431289ab00cf 0x28423b8def0862) (w 0x36aa057c0190d8a 0x26ac03386250d9e 0x2bc2e180190d8a 0x19403181e903c2)) (q (w 0x43471d807680cf 0xd040fc89bb0fce 0xc845ec893d0df6 0x1b0c050800f21a6) (w 0x19c00c86c50bfa 0x19403181e10382 0x2d1c2c38b7880cf 0x210450f8b1f1c32))) (q (q (w 0x1c4207dc8d511ea 0x8ec495875505ca 0xe2c1bb83750096 0xa4c15582a507b6) (w 0xfe43bf871f1ace 0x2bec4f387370e76 0x284498849b168e 0x57e83a8df4828f)) (q (w 0x51c0f081c11e9a 0x17f40e080a1010e 0x101a0a3c0190d8a 0x212c0b181618732) (w 0x19c07d81471062 0x1943618683015e 0x18c0e081e903c2 0x1960508019001e)))) (q (q (q (w 0x18c0e0800f02bd 0x22844f286aa80cf 0x229404380671df6 0x26fc0508065106e) (w 0x18c0f481c10032 0x240c6b7816080cb 0x3c03288771152 0x19603181e10382)) (q (w 0x84c39d80b31105 0x21c4ba8ddb03f2 0x7840e088750142 0x23dc032806311fa) (w 0x262c7f44067914e 0x220c6b18ddb0e76 0x212c4ba81f90426 0x1940338831106e))) (q (q (w 0x7a40e080a108ee 0x210a032c06303c2 0x32b2033c06303d2 0x1b0436290d10da2) (w 0x2be00c806b0426 0x26ec3f98d670061 0x3c13e87610eb6 0x17f403381f903c2)) (q (w 0x84c4418d63015e 0x7a400c806500d6 0xa4c050847700c6 0x194035820f2042) (w 0x132c05d40318032 0x18e01880650032 0x18c1d286d11b81 0x64032806b0062)))))) (q (q (q (q (q (w 0x372c375802e8063 0x3902017c0190062 0x1c847d081f71bfa 0xbc3668019185e) (w 0x1b34018402f8062 0x7a46b1903a80c7 0x220c149800f08ee 0x2f545d0400f8142)) (q (w 0x18c39081f9001e 0x3be416b400f8062 0x18c390800f0162 0x3e40fb400f8062) (w 0x1c840078dfd0426 0x3e017803100c6 0x372c1db869503ed 0xbc00783db1c66))) (q (q (w 0x3ea43b7400f8062 0x1ac73c800e805f 0x3f4c78b40318032 0x17046a68ab280c7) (w 0xc2c0fb82690cb6 0xf8401889c11ece 0xc600c800f0582 0x402459e84b51875)) (q (w 0xc41a08eb5026e 0x3ab457580a30012 0x11dc1608ec11eda 0x39244df800f0142) (w 0x7a459440318032 0x3c17c801880cb 0x70447380a080cf 0xb0444180190046)))) (q (q (q (w 0xd12057c00f00ce 0x220c6b180af1aa6 0x28423b82930582 0x19c00c802300ca) (w 0xc466c40af801e 0x2bc1ed825b001e 0x24f44dd831a8163 0x2c444184771ac6)) (q (w 0x26fc60e80a1077e 0x78401181c100ca 0xf6c18e800f00ce 0x1c2032c019015e) (w 0x640078c1d1a62 0x1864804806480e3 0x9a405084770cbe 0xc740f08071077e))) (q (q (w 0x19c05783db183a 0x1b0a032c019001e 0xc1403285c11436 0xefc0588a531c82) (w 0x307418e81e100e2 0x19c057801907b6 0x1c41df8fd3001e 0x7840078c1d063a)) (q (w 0x6405783db00ce 0x1b142e0865c80cb 0x640578067001e 0x37c4004824880cf) (w 0x7dc0188325051a 0x19c30d8c3f2042 0x9c05783db001e 0x640328341067e))))) (q (q (q (q (w 0x7c40588b208063 0xf6c03280630062 0x640078c1d015e 0x663ff866a801f) (w 0x1ec46b1876f1939 0x363c44940319376 0x2164089889080c7 0x19e03981aa80cb)) (q (w 0x1c642883611159 0x33d2050c355123d 0x220a057cce10462 0x5cc44f40b19fe2) (w 0x5cc45340b3918a 0x3b845508bc88177 0x3ee1aa88e881f3 0x51e4538a031171))) (q (q (w 0x57e5e490cf0375 0x1f220b0c1130e61 0x1540c74209853e 0x83e8298854831f) (w 0x8ee00380090145 0xce419b830f05e9 0x227448988b484b7 0xa9649e88211376)) (q (w 0x306a155d0331111 0xd4438042c582e6 0x2234107889e85af 0x21c2b3420f918a) (w 0x22d44588839113a 0x120446442e5859e 0xbe604988ca85eb 0x6aa185c12901e9)))) (q (q (q (w 0x14820c7c04d031e 0x3a4c148431b87ea 0xd6e257876a863b 0xd9619c899f0a4d) (w 0x175c33682df136d 0x232a1dfc6610b9e 0xdc08543f19fae 0x14244858c9e806f)) (q (w 0x65e15e81968217 0x1c4a15ec5fd1f45 0x8943728ccd04aa 0x3dc21fcc3d307a2) (w 0xffe1ba8373008e 0x100c52a8d751521 0x115e22e858e883f 0x117e7c484bd2115))) (q (w 0x225a255c5c51bb9 0x130456c44cb8f42 0x2af454b45bd9b6a 0x16f223ac5a708ea) (w 0x2d747128a9b0962 0x171673f81ea8b7b 0x2bdcdfb0af5 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(7,1581239),(12,15385566405971925458994),(14,118210050842771),(17,136905372213377),(22,8523328107792261324935),(23,69521278372098009280929806),(24,71284516767981495829335651061426675744),(27,534854177456125712586318774425),(31,389328223335042579418696527272773360549905),(49,12215058455),(50,981884784526180375),(51,66497856833785376934101137),(53,136901748514982),(55,70370891874318),(56,9150422813657874776121),(59,86446682307337513307734038),(61,515044717463179285298995609736),(65,139104395845792),(80,4722911482202137485337),(82,1094496220117393614),(83,117659959230615),(84,846820508149126327687409426454),(86,1134992876326101017),(87,1040455770481967273),(88,842268247806033966),(89,981897980947316763),(90,7969682573058819367055),(93,12482994203),(95,72543260780689007853240461),(105,562985691509030944),(111,75264598474125007253766312),(112,139104396050625),(119,136349642858551),(123,539804123670973337397513945110),(124,65892212823396703455674382),(125,9150566894760553275417),(133,1085495068377948360),(150,968358042658816138),(156,13577366650333038239821),(157,12618090910408166268998),(159,1085468127255666827),(160,1080949682677350433),(161,106114483224721),(163,1135012671697158205),(175,10552519497145680920590),(176,16624464202816157068238862),(179,14631010331),(186,1824007880823758854),(187,136905507012789),(188,7674777888649905578151),(195,105563586428961),(196,119857237680263),(197,119859250954395),(198,93698835389548385819475990),(199,4462669911486872336897757622165643),(203,1121528812326477993),(204,1085488470704095408),(205,133605092679827),(206,16712007884),(214,959370085461631116),(219,66801232157986431163744398),(220,157232310468630),(221,157232310468622),(222,157232310435854),(223,157231907782670),(232,85772108046369),(233,292766414593564689),(234,702645114417717281),(235,56825306493165181198278796),(238,85772108693537),(246,911232676960712175905661231149),(247,222104838832168),(254,31131758528153741401669642),(257,8855274904080005603375),(260,4722875425365424463904),(262,1121499123834757255),(263,539804123671144487382124445728),(268,8523413684433464967302),(284,4722830383870988599310),(285,113259563843727),(293,1134986279256711183),(296,1121529362753675410),(299,1414190210337841178),(301,6287829244992428595538186706436102),(302,515036255499018370953050669192),(307,8523391177432659263695),(310,71333560143779537324466315),(316,11142342363015744405542),(338,539799892430532591217231003670),(341,9150449853955188408377),(343,33851841631294956146851856),(344,33852284366665173325643792),(346,97318390079534),(350,1612416770911297606),(354,576510784109502506),(359,1572993),(362,1080969475833340078),(363,96718677800160054364004384),(364,1080969475564880016),(365,4462605538603907146411177665495180),(368,1318502717786347765770225310580742),(370,65894058092349051057471520),(372,11437247068317056942099),(377,986407080079843475),(378,1504315530608689166),(380,1080977167783157775),(383,136905371951218),(385,100616522227758),(387,4665414777546231610184400822984736),(389,64987511238522682488291475),(393,289712425718690018831466881034),(397,12618036865563303231567),(398,932341341542989970),(401,132504104468526),(425,11437526291494759424041),(427,96718788228419618550841369),(429,132505044082827),(433,106114751733806),(434,26297162157928486757777430),(435,36269877760486248263516184),(445,299615645461891771488432029721),(465,37480722073013039694938140),(474,1414234198319259698),(477,10551929466764516515865),(479,111834013960417611940257874),(486,7626810007715158032282968411471928),(498,30830707804499984368852998),(504,8855473096552094556231),(508,7870515857365493512154195773849632),(510,12027736552154121953286),(511,777444480735463047443700367400),(512,837765747488931879),(515,6752084824719307833370),(521,8523413693231168536710),(522,85771571175457),(527,8892299034010014261387),(528,4237642504136466491769222900821201007961079848),(531,9187568552323835101357),(533,995414828620832910),(540,1049431081818857606),(544,2878034390303264292870),(545,3320756248072293531654),(548,708171223601909577270332014624),(550,1292583676697788442),(555,4021809092317688692764),(559,136899936362641),(570,9335155995366663626897),(572,623997044361407791259945992392),(573,7018560560291902968519433935601686),(574,1504246261309063238),(575,1504246261309063182),(576,1504246261309030414),(577,1504245711217672206),(578,16913399937),(590,74961296707196870690463759),(591,83571004416057),(592,3099417838839076028432),(595,65894168840374084862853258),(597,932341340871794833),(598,116562259992721),(603,968388829588406417),(604,1121528812594897041),(607,869290946088640665),(613,986402678342099089),(617,576487143736950822),(619,869288196302815278),(623,1558296054712647739),(625,8597218666330316988586),(627,105563586494497),(633,16980582613),(636,10470228001),(637,8597020504648110669993),(645,1139547611097391308),(650,73752592536779443454320793),(656,1540279456911474758),(657,1540279456911474710),(658,1540279456911376406),(659,1540278906820018198),(671,100616656707630),(675,3506368),(676,936862535235518603),(691,576510784042172430),(697,1558296054712647754),(698,1558296054712647706),(699,1558296054712582170),(700,1558295504352788506),(701,75264524637602518908133576),(702,8855202846491604951089),(711,3431499767861029175324),(717,121510733349021),(718,8560329705972183711912),(724,139103053611165),(725,132503232192657),(727,856757874586225719177231654945),(728,4722776353871411855374),(729,7600743172038122463310),(730,10551929466763308433433),(731,309521584070553915114117136413),(732,117651435364375),(734,118208238690449),(735,981870486714064929),(738,64986847178267221757755536),(750,614090802930859809133275840656),(756,891425031574052344718489354278),(757,10469515297),(760,136905372663977),(763,11142914320168420425742),(768,36573880323514957748928556),(769,3383424),(773,576504186167099414),(774,1085489020191244448),(776,1139543212379840688),(783,86447494099214436525146126),(788,9150666051479267508390),(792,846824135369716858559388114966),(797,131957301805227),(805,111225898279994890608189457),(809,599232500292500697545736077446),(812,1085495066498539680),(819,114362900807833),(824,136903157883037),(825,106114952986769),(827,134704335896755),(828,819740904289173527),(829,113811332997265),(830,1121515067424448672),(831,73450766905738507796660374),(837,8486466127797655748697),(839,100953275899579284265820174),(840,7627107077052457967525339046019156),(841,7504798598752878630140239046606888),(848,981868287690989591),(852,869298093518168209),(853,1288072926284922897),(855,63145794043468081231188187460934246448),(878,7627097172625338603273428251639856),(881,86447346507247450219020379),(883,139104932962520),(888,12766061192959392145434),(889,86447051377359418423115798),(890,15906611389),(893,3473536),(896,11806479192865622130720),(897,1117024659453255708),(898,596758433233301089616807788576),(899,96722588789153246367678496),(900,213856219643910),(901,8486466158039661658246),(902,216055242899462),(904,218254266155014),(905,213308745809960),(906,16644055165),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,3449143),(911,3481969),(913,3547451),(914,106114617417881),(915,1085462629361762350),(916,3481873),(917,837748699420811279),(918,1117024658647949328),(920,1734183115005916004366),(921,12765849511132521971771),(922,3383583),(928,3539072),(929,56826413423925238221193362),(930,503638508511097501598698292581171825311783),(931,1040449725315334286),(932,3186983),(934,3186987),(936,30829305680793252013359110),(937,3285347),(939,2140020494574620327942),(942,1288077326143430681),(943,856730677555863171585989828686),(945,11806425149670160719904),(946,972895730972352647),(947,981870486713802769),(948,3186995),(949,114363102224523),(950,1288129554824822810),(951,100953792421997814362005518),(952,3383607),(954,139104932921557),(956,3547447),(958,3383611),(959,3416379),(962,13208332681418425950255),(963,932347939015188526),(964,11806479192865622130736),(967,118760746262673),(968,38688024556625685391785998),(969,3547457),(970,11806461178465904492561),(971,3099395317538511470598),(972,3318087),(973,27506272503542194532073478),(975,224306009833544),(976,13490135185),(977,3318099),(979,1288077325875019802),(980,96718677764131256539545629),(981,3383631),(983,3481935),(984,3514703),(986,14564294809),(987,927847086018904097),(988,8154384220769223819403),(989,186368428949510),(990,3383639),(992,3449175),(993,139104395919520),(994,3514711),(996,576496490189815840),(997,1292583126337929242),(998,104878779481598909382877239),(999,3514715),(1002,1044962122311065775),(1003,64685206127272410331078795),(1004,576493741612089370),(1005,576509136654090295),(1006,1824024375511933004),(1009,1116998272919207993),(1010,3449191),(1011,3481959),(1014,4132561606655254822952),(1015,13356163207),(1016,114363102478407),(1018,62264992588645254035669014),(1019,1040445877024571527),(1020,38688983926947801589170246),(1021,5111783788315420822729688163500215),(1022,1085488471039279257),(1023,3416435),(1024,3449203),(1027,222654258888719),(1028,76171477306276165937881288),(1030,8486466158589753491595),(1031,3449209),(1032,76171477306276165937889480),(1033,911196412064140109638250856502),(1034,132503232192558),(1035,37783396497502685851615297),(1037,563016481593065532),(1038,824256598411174023),(1040,576496490458251296),(1041,1135039612819210412),(1042,576529479565672540),(1043,3440768),(1044,11806492703664504242205),(1045,38689869442725882091987023),(1046,65289927079803932852248712),(1049,12765849529276074516567),(1063,75264524642109967430238414),(1084,74961444560407829555708056),(1087,819750799357165583),(1088,1080969473349263407),(1090,1080959577744744497),(1091,96718788444595699669467183),(1095,500916914189722934589693033385873897816104),(1098,76171514199764864320585902),(1109,309521584070549423609117614102),(1126,599232500292505204447992463560),(1133,132505916407961),(1144,74962293182698311858643142),(1151,17833426938439130822189073),(1155,981886983817371675),(1157,14832836817),(1158,113813011112078),(1159,2629919),(1160,68723839205405),(1161,1288079525166710806),(1162,105562713096214),(1163,1292565532004139034),(1164,13872496542763753201752),(1165,1035947773545725979),(1166,69520134529876093897367686),(1168,544999334170386520),(1169,1117024664621293736),(1170,9150666051479267770566),(1171,139104932790485),(1172,111610229284998),(1173,1918668573440794230794),(1174,977397681265098894),(1175,1771099123350495248398),(1177,954876934080757899),(1178,38688024570136484072529934),(1179,3547423),(1180,11142297321521979711530),(1181,11806425149669892284448),(1182,3506304),(1183,102816619585650),(1184,8855301932278463569979),(1185,114363101986887),(1186,96722109214379864847237176),(1187,12282380311),(1188,1288079525166710798),(1189,316949224232465717916732882976),(1190,8043712770668483002454),(1191,113812742217870),(1192,34456378341592113233592338),(1193,11437526296992653131814),(1194,16644964481),(1195,38690090862199362336251929),(1196,132506722082992),(1197,109962371203209),(1198,1414180314800414770),(1199,2629947),(1200,136904768675993),(1201,4722659249833927426065),(1202,842267148361449518),(1203,132505648357536),(1204,132504104542368),(1205,132505648308384),(1206,255041945181199821217651351566),(1208,8892375598502281568394),(1209,102814874558598),(1211,3121499),(1213,37783101318056363772248104),(1214,121510733422799),(1215,7896138809287613046923),(1216,1040449725382910154),(1217,139102113759385),(1218,16980353224),(1219,139103053750487),(1220,1094495120404390089),(1221,3481903),(1222,972895731106586825),(1223,1670886045396910106),(1224,9187559527530716823696),(1225,139102114029721),(1226,1288079523153321998),(1227,120960171901081),(1228,309521584070535900715876286496),(1229,2629943),(1230,316932297130984129881297854486),(1232,3210102802481504583694),(1233,544997684231667760),(1234,103371201177185291808202822),(1235,2547999),(1236,121510196551887),(1238,1414163272303001629),(1239,3547439),(1241,869290946961080477),(1242,1139516820342284448),(1243,1040432131183337622),(1244,3416445),(1245,3514655),(1246,136905573982361),(1248,132504104698031),(1249,869293696008708268),(1250,15975718123131176747030),(1251,106114953126063),(1252,100949475365900790123339790),(1253,76473487377727441545355410),(1254,18136064257745605194104854),(1255,113813212414094),(1256,842273747645841542),(1257,139104395960529),(1258,3416411),(1259,2842967),(1260,792356585258758943291015036960),(1261,9298086840439994327101),(1262,139104932995288),(1263,1441187618913386528),(1264,1288055334098911249),(1265,12886179873),(1268,1085468127255675049),(1269,1139543209829310624),(1270,118209782366232),(1271,8154433764212744593544),(1272,7674777888649368436870),(1273,1121523315976364201),(1276,113813212414112),(1277,1035948325181448397),(1278,1135012669683630113),(1279,126458401448087),(1280,10551947485560401297437),(1282,8486340029205837258813),(1283,864793938631483456),(1284,138548934615101),(1285,13208413754460270542886),(1286,599232500034115663481835536518),(1287,842269899086766219),(1288,932341341543014539),(1289,1771099121151471960078),(1290,1288055334098878481),(1291,972895731307700371),(1292,9150670557827942449320),(1293,134702658117778),(1295,1035930179346415643),(1296,70370891841550),(1297,102816619372691),(1298,544997684231733304),(1299,96718788228417968880746513),(1300,8043712772873949134986),(1301,76473708761179823231574216),(1302,76171477306276163790143656),(1303,8486484158686758821927),(1304,3039543),(1305,576527279736946744),(1306,37783396497499936803749944),(1307,8855301943827094438029),(1309,1918659564040838266886),(1310,1089990971020664967),(1311,6161428719241774940174),(1312,105561236906039),(1313,136352327213111),(1314,100615380688935),(1315,936862532081139847),(1316,13651153631026661179442),(1317,837765749099577482),(1318,1116976274834137143),(1319,12765664863547799822362),(1322,132505379938511),(1323,96718788480624496352821280),(1324,1089998118249488541),(1325,1121529914053157037),(1326,1117027414004408500),(1327,8486322008206566809616),(1328,103915594293390),(1329,96218677321870),(1330,11585073225236054728730),(1331,96768432914478),(1332,1103514963975757970),(1333,1085481323139809415),(1334,1103514961828012178),(1335,27506272499037494252404765),(1336,9298086821201158496334),(1337,120411020452000),(1338,132505916866767),(1339,1080943079768596527),(1340,1135039612752101545),(1341,1121523314097250473),(1342,8486470663288824971407),(1343,1085484072322023622),(1344,118211393167510),(1345,16913465473),(1346,1040449725315760270),(1347,9335137995265630986447),(1348,1080983769819512859),(1349,118211594215559),(1350,9150548945242827260056),(1351,936862535503896711),(1353,8855301946026721869968),(1354,9150670557827942711496),(1356,1040455773166362759),(1357,14564384972),(1358,8929206034605582499975),(1359,16711885004),(1360,1292566082363932698),(1361,14832853192),(1362,1040455772025577647),(1363,14228791503),(1364,132505044336838),(1365,1135043461982617789),(1366,1288072928499548177),(1367,15975862238317105119246),(1368,837748700830187535),(1369,16174973137),(1370,14497194144),(1371,1117010369090683032),(1372,83022926962826),(1374,14765596832),(1375,119310837670039),(1376,576511335945879578),(1377,12322933991431280402446),(1378,1504246261309030447),(1379,1288077324331466777),(1380,7626978365443625745080110658355225),(1381,120960037953681),(1382,563016481593032760),(1383,563016481593196636),(1384,27506161805062804009533446),(1385,136903627784342),(1386,2066283061724913516558),(1387,11806479192865420607517),(1389,138554371711148),(1390,1121528813870252208),(1391,106115489833113),(1392,1135039612819579088),(1393,34759827421229969580310534),(1394,1288061931168702486),(1395,1085487920612253835),(1396,1040449725517127830),(1398,114363102093451),(1399,3209985700644520198170),(1400,96218407903247),(1401,3247018808627060539418),(1402,1085494518957400233),(1403,120960776151197),(1406,3408000),(1407,100616656593031),(1408,106115422724249),(1409,4462635249165255837419295248351370),(1410,576493191252230170),(1411,576491542320398358),(1412,4722911466257004249113),(1413,6420192101313167835270),(1414,118761685926023),(1415,114363102478471),(1416,103367400792108542871592982),(1417,132505044336775),(1418,12953551001),(1419,576490992228941846),(1420,8486475169637500305608),(1421,8486466158589753508040),(1422,16712106199),(1423,136903963369680),(1424,1035928531555958952),(1425,981899081869263046),(1426,15906570445),(1427,13208413754460270772294),(1428,132504104468625),(1429,1121516718302814411),(1430,1121523315305250988),(1431,1135043455203942416),(1432,8560329705974331457736),(1433,1089998117309702279),(1434,1139547611097530599),(1436,114857140314786375599358012),(1437,1558296054712582203),(1438,9187514494833246453960),(1439,12953452605),(1440,14295892128),(1441,1040450275608510671),(1442,10552519497145680920598),(1443,1288072926284955665),(1444,96718234826095207838384153),(1445,7637789816663504404615),(1446,1135039612819472588),(1447,1842040971433844776),(1448,1121529914053157077),(1449,26297235985448724523532298),(1450,9298276038911934242894),(1452,459421589025406982),(1453,120410483171473),(1454,13758603409),(1455,544971292731113504),(1456,596758433233301074223644999712),(1458,120410483466397),(1460,900811744359817350),(1462,7932924208295196278922),(1463,118209782145162),(1465,96718530190178666863132697),(1466,827042477460455760500823244872),(1467,70370891874326),(1470,576496490458316832),(1471,40047679169253826354292815279150080143),(1473,8043712773423704948871),(1474,626472924402985975673557475504),(1475,62266542601580736218923030),(1476,1504253408134668358),(1477,792727003308638254),(1481,225331384385924658206408327174),(1482,27506272508047443628711954),(1483,824242854582960266),(1484,710650428004830577800832614425),(1485,74962256293718160435380270),(1486,106114617442449),(1487,1135039612752470235),(1488,8855306445777454497936),(1489,12765561280206010277917),(1490,1085473625619144864),(1491,936862534228623495),(1492,75264524642109967228846280),(1493,118761684885527),(1494,1558314196654506013),(1495,5050916748836174194180938469269646),(1496,1089973376687399081),(1497,118211594018951),(1498,9298244508217119465614),(1499,576524531696156754),(1500,8929206035155875692742),(1501,1085494518957547718),(1502,1666456668710273139),(1503,1085473625686147217),(1504,1288079524898250777),(1505,132506990485703),(1506,1085495067505336465),(1507,972895730301067417),(1509,138554640228553),(1510,130305953980587),(1512,74962330121229603585056975),(1513,4949509650462452844294898265284746),(1515,27112816739),(1516,1121515066753458342),(1517,127008761258150),(1518,1288061932712206361),(1519,1445703312900284454),(1520,968358042658750598),(1521,118207768879242),(1522,132505916833952),(1523,96718677800186443045756969),(1524,4612194960923368480800),(1525,225331384385924658206475477010),(1526,11437526309087952166950),(1528,37783396483980339681173563),(1529,9187568539678377894089),(1530,132505916858528),(1531,1089990971021205705),(1532,8929264583050610270409),(1533,9664208929),(1534,127005875372078),(1535,1540294300318351379),(1536,9187564032779745624237),(1537,136903762043084),(1538,1121523315976560841),(1539,8560329705974532849870),(1540,136905372786904),(1541,136905372664009),(1543,11806479192865622065184),(1544,139104932921525),(1545,4722830383871055749134),(1546,842273746773524627),(1547,1612416766616059942),(1548,108208048433055081739894822),(1549,576493741612023834),(1550,139104932995265),(1551,136903627743435),(1552,623997044361407791259610415304),(1553,136905506881717),(1554,4612095881731566329888),(1555,4464621008333423632416),(1556,1135039612752437449),(1557,2066283061724913541134),(1560,1044962122311327951),(1561,10552375365460568571926),(1562,8486479672687237652682),(1563,133056410730662),(1564,136903090479249),(1566,113809252556943),(1567,9187564044322335940742),(1568,1139547611365736648),(1569,136904768684149),(1570,69521204585161304847884436),(1571,1089990971021189321),(1572,927825091357057057),(1573,14020088512500852293692),(1574,139101174472872),(1575,1842034374364004401),(1576,1288077325875019790),(1577,819750800968704143),(1578,121510599155912),(1579,127006881923177),(1580,76171477306276164662591656),(1582,508942496047685664),(1583,13651725588179337232434),(1584,4722884429816101527578),(1585,76171514199759366292889804),(1586,10551947485560669921312),(1587,576522881690370096),(1588,851282596369686674),(1589,1135039612819472587),(1590,121510196502728),(1592,136905372786903),(1593,1040455772629557383),(1594,1044962121035997319),(1595,1089990971155439762),(1596,8523368657784717525126),(1597,1040449725315375251),(1599,100067437764751),(1600,136905574113449),(1601,1067467474789310662),(1602,1085494515534741673),(1603,12618090910408166268950),(1604,968382784086392978),(1605,111225898316026437949849648),(1606,6863013053119621095596),(1607,119861331747017),(1608,972891882144399517),(1609,10552519497144875737120),(1610,139104932790453),(1611,139104932724896),(1613,132504104632480),(1616,34758831188952051053969430),(1617,1121528813870399686),(1618,136903761993935),(1619,1139543211574493391),(1620,9187582063123053093072),(1621,76171514204262965718818976),(1623,1135044011537268916),(1624,1751941487941246982),(1625,97318457401482),(1626,10552519480646496944150),(1627,972895730905047175),(1628,2140056523923073073162),(1629,118210788794518),(1630,1116992773347090489),(1631,9297978754048064987190),(1632,86446239720610822038487062),(1633,1116971880478416921),(1634,968387729405624455),(1635,103916399558813),(1636,224854087524358),(1637,11806479223652350337056),(1639,1747432393037717551),(1640,222657211752454),(1641,14832697501),(1642,118761216082077),(1643,1819489987075645487),(1645,932356186829086859),(1646,981904030141407378),(1647,8486322025257252274310),(1649,74961518360898222146453656),(1650,9150512907648506642489),(1651,120960171901073),(1652,106114214789265),(1653,106115557032093),(1655,9335169526511208628397),(1656,8117409665079062012051),(1657,1049465169229701254),(1658,1040428282691272873),(1659,106115557187752),(1660,1139543210836074669),(1661,544755278406032920444406988938),(1662,1288079523354746894),(1663,1040448076048335047),(1664,10403111055),(1666,15975704609030874193934),(1667,113811198722191),(1668,972895730300936330),(1669,9335169526511208620205),(1670,4021768554972837380112),(1672,86446239810705904330080278),(1673,130304208887976),(1674,130870942632526845019684878),(1676,127005875363990),(1677,1135009371148263485),(1679,1085497817895248080),(1680,1040455773166624934),(1681,69823804979453883109982342),(1682,576949579437753854169768378502),(1683,111829918476942290041921591),(1684,576510784042172438),(1685,576524531696025650),(1686,9150620988537844391975),(1687,11437499272096421175334),(1689,8855486620552029077654),(1690,599232499111764944048062873743),(1691,127008760782983),(1692,986406530055807183),(1693,1859795),(1694,1288072927291637782),(1695,17833574512392270791196678),(1696,1135039611141693582),(1697,1121528813870399654),(1698,118761148645533),(1699,106115557130385),(1700,130306759286922),(1701,1540297598853333017),(1703,76473081481802727489659084),(1704,1121517268058628256),(1706,1859699),(1707,1049465171377447046),(1708,136904030486741),(1709,1035947225669755014),(1711,1540279456911474743),(1713,113259361722383),(1714,8966158070098450620623),(1715,111225898279992691517685777),(1718,927843788289327131),(1719,1080966175620202523),(1720,9187573047676252905653),(1721,927847080649941007),(1723,164378196393990),(1724,136905506873557),(1725,10805714968),(1726,995415378779332754),(1727,1089998668676251814),(1728,102815948431406),(1730,132506722140336),(1731,127558852501670),(1732,111225640025577860217970735),(1733,9187577554024525258919),(1734,576510782230208526),(1735,10200997911),(1736,11437665936069160796215),(1737,9298248963432396005392),(1738,9298140916629864972444),(1739,1121514518407086261),(1740,98967926169768),(1741,56826413423925238221193367),(1742,72846267115957694573904048),(1743,106115422920864),(1744,27506272503543844001349638),(1745,842269348727054478),(1746,58337570675922776699854991),(1747,995390085313699978),(1748,118209782390931),(1750,1135026966354985116),(1751,10738180185),(1753,1040455770549117063),(1754,14228791441),(1755,96768768532615),(1756,72844680538322124993282214),(1757,132503232192687),(1759,1121530463741853863),(1760,76171514204273412018700455),(1761,824256600223375531),(1762,837766299459616934),(1763,13577348635934797389872),(1767,132505916866772),(1770,1117024664621359272),(1771,1121523315976298665),(1772,1121524415823773900),(1773,1288061931168702478),(1775,8154442779661491069126),(1776,569519219266552935536223912070),(1777,9335151509361906786461),(1778,9150422813659485626426),(1779,1288077326546059289),(1780,8486497688185728516296),(1781,106114617516192),(1782,100617059221639),(1783,1080981022584717456),(1785,1771099123350495215630),(1787,1771099123350495215633),(1788,576509136654090262),(1789,9187564042676088807631),(1791,96768768655499),(1792,1089973376687440038),(1793,117657945956491),(1794,9335151511561802580140),(1795,6125540257300004097690147737665578),(1796,8523382168583599734931),(1797,132504641339545),(1798,132505177284623),(1800,128104850071694),(1801,981898531710288010),(1802,1135044011469701289),(1803,132504104607790),(1805,8486322025807343861928),(1806,837769596718465051),(1807,1121528813870252205),(1808,9187564042676088733903),(1809,990911229463224480),(1810,118211460300960),(1811,70370489188366),(1812,106114214731921),(1813,106114617442461),(1814,225331384349031170059056332806),(1815,1049437680969285774),(1816,128106460790951),(1818,1067455378080784550),(1820,747733617413580559899878055950),(1821,13208337187767973437478),(1822,96768767614991),(1823,27381350499),(1824,73148498426729119549341864),(1825,9298194954321929101383),(1826,69521204589668203077222534),(1827,74962293209700666021634215),(1828,12282093703),(1830,569518312424582741825109966982),(1831,9187577558970112794774),(1832,4219253764885110406635521900691482),(1833,96768768565387),(1834,1080981022718935184),(1835,990906280922316953),(1836,136904768463029),(1837,75264635322563960971206798),(1838,1121523862846480534),(1840,136354877808745),(1841,111230326025504734633918512),(1842,9298122849998177460310),(1844,9150688575523980214422),(1845,7600851288121161212048),(1846,132504104591421),(1847,8892267494516890919078),(1848,132504104591520),(1849,4612208486017445404701),(1850,128103306305670),(1851,1292580925569687590),(1853,6936818040514165268627),(1854,132504104698025),(1855,118209782366361),(1856,121510599254173),(1857,932351236476379278),(1858,846816881224440323224990384150),(1859,8117553800061904306330),(1860,74962256293718160435437736),(1861,842273747646120104),(1863,1135041812513841332),(1866,9150404784419448447030),(1867,106115489980585),(1868,12618090910408166268953),(1869,864774695634083857),(1870,113643749955257346237980728),(1871,1089998115900416169),(1872,1085463728873414798),(1873,16712007833),(1874,109413689245831),(1875,133603213631623),(1876,842273747176317063),(1877,113812406673550),(1878,127005875372207),(1879,103367622207080622914215958),(1880,16711819465),(1881,539804728908916651923290013831),(1884,864774701003046945),(1885,846779546565165203),(1887,127005875388591),(1888,12953444497),(1889,12617969311017995788313),(1890,1040437628540108969),(1891,8080516174183870578843),(1892,981898531508961418),(1894,118760209195161),(1895,62476251402708055010567876863376916520),(1896,12953452697),(1897,11437499272096421175318),(1898,9298262528113656627335),(1899,842273747377504394),(1900,1121528813870244013),(1901,8486430115490425069607),(1902,100617462005907),(1903,4722884447410435317786),(1904,119857236893723),(1905,34759827313132582266470426),(1906,12765664862997775466522),(1907,1932092074401251350),(1908,1121530463809020081),(1909,927827290380312609),(1911,139104932921533),(1912,102262299353139),(1913,117659959230487),(1914,544755279439118145865691332752),(1915,6862981525173181931655),(1917,963872585039691799),(1918,8117553797862142509210),(1919,9664061455),(1920,1396163716999208998),(1922,12953329688),(1923,132503030800430),(1924,6125438744705404038538038238920710),(1927,11806492703664571342873),(1928,1819518574713471015),(1930,1135043461982863577),(1932,11142869348493644128270),(1933,11807051219837286547504),(1935,121510598779033),(1936,1035911484024561697),(1938,12322888959833724805134),(1939,8744693534779314937998),(1940,93469830922286),(1942,1288072927291588630),(1943,837770148085809267),(1944,981903479982874762),(1945,74962256293718159898493070),(1946,842273747176325286),(1947,1040445877024596103),(1948,106114684551229),(1949,932341891634380939),(1950,30830781564451929039388678),(1951,1085497266461343889),(1952,824255500577259655),(1953,16174522521),(1954,792354168587414062539450212384),(1955,213858971246598),(1956,136905574195431),(1957,16712106137),(1959,76171514199765414411894955),(1960,132506990280849),(1961,118761148645521),(1962,118757994504337),(1963,10537345169),(1964,13577312602188029632529),(1965,1396207697397170198),(1966,127005875298350),(1968,1085494517749383337),(1969,118761484189841),(1970,213858702778378),(1972,1089987120515678387),(1973,120960776306895),(1974,136905372541104),(1975,990910679505698961),(1976,1918682085339187970058),(1977,136905372696736),(1978,14765203601),(1979,11843327642267988451354),(1980,13872496542763753201720),(1981,2176950012070290743302),(1982,1085486821167988896),(1983,139103053226129),(1984,136904030511321),(1985,2176963526717933445159),(1986,1121528812058255520),(1987,1121517817142968477),(1988,136903157612701),(1989,9335174032310597722319),(1990,11142099159290017587238),(1991,132505916383377),(1992,120960172171409),(1993,132505983983792),(1994,2029376059480614297610),(1995,132506722099376),(1996,16979796113),(1998,76171514204273412018692263),(1999,100615582834826),(2000,9335174029561080225960),(2002,1040445325121503367),(2003,10551947481162623344672),(2006,6937153602761000305435512970862614),(2007,12282282007),(2008,139103053684881),(2010,111830250545370408986271794),(2011,1932144301538803726),(2012,1445703312832987150),(2013,100063678832697),(2014,19646963250823611354791942),(2015,932341891634348167),(2016,96768164479022),(2017,3288653839),(2018,12214525975),(2019,96768433111086),(2020,1103514964244193426),(2021,1121528811319943297),(2022,195614173428622344027323498511),(2023,13824811023),(2024,27203745788116975902408719),(2025,1121528813870096557),(2026,932341341542989959),(2029,1288108114348269600),(2030,132504104697902),(2031,702640709861343247),(2032,10552240221737351307296),(2033,106114953125934),(2034,86445317365402086047965238),(2035,120411020394656),(2036,11142914363599129722894),(2037,136343804387383),(2039,1121528812259319953),(2040,842269349196734606),(2041,1040432130646196270),(2042,1020135437826175646525613670425),(2043,1085488470905446604),(2044,824254950418817166),(2045,4722830402015615115286),(2047,1080943082922696719),(2048,3431445719713805582342),(2050,9150404794861318774800),(2052,9187514494833112236232),(2054,1080983767806246939),(2055,16711999689),(2056,3408064),(2057,85766269542459),(2058,981890282352754721),(2059,15975704552955713871886),(2060,11807051219845809373232),(2061,2072690),(2063,4722884429266077171738),(2065,85770296336475),(2066,138548934844507),(2067,1288147144863383566),(2068,14361747479),(2069,981902378725490711),(2071,1544764912113598486),(2072,10469728283),(2075,119859250946183),(2076,10201727009),(2078,104580127014836859749089308),(2080,9150269686871960772624),(2081,131945757810735),(2082,1116998271174115361),(2083,9150512902143969075257),(2084,111829881506892948957519927),(2085,1121529914053157045),(2086,869297543963803801),(2087,139101912785034),(2088,2914878330061172637728),(2089,4722776342875020197913),(2090,106111194562672),(2091,93469629595694),(2092,7626800101776549144912080545464376),(2094,131951059410991),(2096,86447494243346117275418638),(2097,139102180843673),(2098,1771099121151471960081),(2099,927843781712404495),(2102,837755302261776400),(2105,869297544030847121),(2107,106114147655833),(2108,139104395731117),(2109,1117012566838542363),(2112,10201260055),(2113,981868291314892833),(2116,465519862336850895076083253388),(2117,136902620717201),(2118,119854485659731),(2119,132504104444049),(2121,139104932716704),(2122,139104932733135),(2124,1135026965348057115),(2125,1121523315305406631),(2126,72846304009446391815987376),(2131,1121523864994111639),(2132,8117553796212875042955),(2134,136903694917843),(2141,1040450275608486038),(2142,1139543212782264497),(2149,1135039612752240809),(2151,981886983817609243),(2156,75264524651119363426238638),(2159,1040455771018895529),(2162,435805674616520401644369838214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b522ebcd1f0cad 0x42c6044607814a 0x15947a9461b8c1e 0x190e0e0841509ce) (w 0x37a2324c4cd12ad 0x149a335c55312ce 0x516266813b028a 0x1a560fb83b31629)) (q (w 0x7cc3da80371309 0x2e842d1859f0b4e 0x224150896c806f 0x10c432a86248113) (w 0x2abc3d982f48dd7 0xacc44188a71ac6 0x30c0e0849515ee 0x1b1217ac5c30b8e))) (q (q (w 0x84c70046f98dd6 0xfac35381f10df2 0x22a237cc2d903ea 0x193446588bb20a2) (w 0x17f437d871f1026 0x125414986f90d8a 0x7d41f586a70382 0x1b3406182cf0946)) (q (w 0x170c36486f70b8e 0x28fa37cc26104ca 0x358c5dc85fb1de6 0x1b1444183ef0dd6) (w 0x3c0f382b305ea 0xfac25186a70df2 0x1bdc0f881f50526 0x1b242ec86cb0d9a)))) (q (q (q (w 0x170c2e380c30382 0x248a17ac26104ca 0x1be60f884311882 0x1f8c4ec8ef30319) (w 0x434619418d859e 0x7040c681db02ae 0x76c8158b448e1f 0x24dc3bc818d0e1e)) (q (w 0xe416787410f26 0x2d0c20781f90566 0xa4c49285f50b3a 0x176436586cd03e2) (w 0x144c28283e90382 0x1bdc17a86f90eea 0x171c0618def0d92 0x63613082650b86))) (q (q (w 0x1f466f80051d91 0x7040ed8c4502be 0x22f475788be8e1f 0x27647798853116a) (w 0x235c16781c10e1e 0x2c342438cde8e1f 0x24dc3e0870f0a62 0xb3c3a088270f26)) (q (w 0x1b3412c82930566 0x144c28283e90d96 0x1bdc17a86f90eea 0x171c0618def0d92) (w 0x63413082650b86 0x1b8c4d1807684b3 0x1cb203bc1c10de6 0x262c49e8f19010a))))) (q (q (q (q (w 0x3bca379c73b1376 0x1bcc03b810d0a66 0x238c57b81e7060e 0x63412c888305b2) (w 0x125436586cd0526 0x1be43ba85050382 0x171c06186f705ea 0x1de13082650b86)) (q (w 0x22e44498a5711f5 0x9660ce86a6831b 0x1be436481f500ee 0x99437b85c305ea) (w 0x7d412c407784c2 0x22dc74e88be84b3 0x180c40587c91176 0x322c45f4307859e))) (q (q (w 0x1bce16788bb116e 0xd8443b81db10bd 0x211448088a903a6 0x1c7c18386f31cc6) (w 0x1f5412c87750df6 0x1dc00782cf05b2 0x1b3414982f50df2 0x1b242ec86f70d06)) (q (w 0x171c06181c1092a 0x1de13082650b86 0x70458c80310a8d 0x4343fa40319106) (w 0x17d459881f91cd2 0x14143ba88830062 0xadc16384bb095e 0xa4c03b8dcf0caa)))) (q (q (q (w 0x1b2c36686f703ea 0x70424a86c90bb2 0x9942e185c70186 0x167c6ec403184c2) (w 0x229a03bc0310b46 0x324a0e9c1690d9a 0xacc44189370d9a 0x15d416787d103d2)) (q (w 0x172c0e081d31dbe 0x1bac2d384cd10ea 0x7c42c3859700ee 0xc42cb88e30062) (w 0x235a03bc6c911f2 0x261421680771772 0xc42cb86c90b3e 0x1dc37486be80ef))) (q (q (w 0x26ec01f40318062 0x1bec49e88210e52 0x1de2d38874807f 0x21a20e9c1c707a9) (w 0x433a12cc16502e6 0x71443a42659dc2 0x6e217ac84305b3 0xe444584307889a)) (q (w 0x15147fa444d90da 0x1bae1668f608dd3 0x1cdc3bf8b3f14c9 0x1c3e0b988e28df3) (w 0x1c8642c834f1169 0x1ca645a81cd107d 0x214a396ce111105 0x219a397c8b10b6a)))))) (q (q (q (q (q (w 0x21da39eccfd18a2 0x126c325473f838e 0x124402c8c788c97 0x22c202cc7651302) (w 0x275c5d1474b9892 0x1c4a3acc4cd190e 0xd241a68ccf1f1a 0xba608e82e88eb7)) (q (w 0x120a3b2c1c117c9 0x1e8455147758f62 0x12c425788808ef7 0x8ce11984388f3b) (w 0x10e645d81cd1089 0x1eb641c8f431d35 0x72c0e68f43105d 0x1f3426f47ad8f5a))) (q (q (w 0x391c14744df899a 0x1f3600788b88f67 0x1f4625881df1681 0x1fd626681730af1) (w 0xa74409c0851a29 0x976659825c912f 0x21ca450ca8f0689 0x228245ec8f50742)) (q (w 0x2cca469c48d0052 0x10d44b348d58da2 0x113a311c6230c4e 0x14587865b0c6e) (w 0xf9c2188eb291cf 0x8343124431800a 0x10c672484310c42 0x84401589cf175d)))) (q (q (q (w 0x3672310c06b1c92 0x188470986270462 0x1b4c00288d50862 0x9425788f0923f) (w 0x23542188621123e 0x3ed442544318da6 0x211c310c83f1092 0x212c2ff86dc908f)) (q (w 0x247e0e688491082 0x24c67c38ca50b8d 0x247c1e7496d9f12 0x1fcc3a087930f92) (w 0x2bf248fc6031016 0x5141b340198032 0xc54342839f11d2 0x23ac358813a86cf))) (q (q (w 0x208400c83671212 0x1f141958847039a 0xb3c57e87ff127a 0x247c47c88d7001e) (w 0x87c19e82df0d9a 0xa4c16e83ef0052 0xa3c035823f1d92 0x27c1088fd511ee)) (q (w 0x143e6800f059e 0xcf646a86d30da2 0xd9e46980211141 0xb3c5fd88131085) (w 0x1d043e688851106 0xcf600782cf067a 0x25c458746b1895e 0x10c436980050d62))))) (q (q (q (q (w 0x10c6258833d867a 0x23cc4778b7310b5 0xdec36683cc8d63 0x1ac4301880b06c2) (w 0x3c16787410f26 0x3a64431437b8f9a 0xf3646e890511d2 0xfcc22d86870941)) (q (w 0xa7c4d18d891232 0x218442f845b8276 0xf341bd885910ae 0x1fcc2a387c50156) (w 0x1ac419e86031016 0xb3c36987410f26 0xdee3e68477001e 0xa7c4d18d0d1b11))) (q (q (w 0x215c42f85410a7a 0x15141b08f44879b 0x17843364687879a 0x1040b68f090006) (w 0x345418a835d028a 0xa7c62e893b1bce 0x23a44318901099a 0xdec34388dd120a)) (q (w 0x1f34006832b0d62 0x1f144dd80ab06d2 0x1d044d787930a8e 0x2bf43ff86030fe6) (w 0x1b4c00782cf08ee 0x72c4314145867a 0x217c1e6845a86f7 0x3c841bd81cb10b2)))) (q (q (q (w 0x202c0a288d711f2 0x151c30187c50fe6 0x2ac3e6800f059e 0x1b4423b8883067a) (w 0x352454a41458da6 0x1b4c0028b1314d6 0x10c40a2833d0132 0xf3633d80cc828b)) (q (w 0xcc22dc4b103ca 0x51619e8099028a 0x2640a284310fed 0x3fc479a4145867a) (w 0x2640a282111ff2 0x12b42484145867a 0x1a6c6df44318132 0x16ac47346879f3a))) (q (q (w 0xbdc21886870966 0x1ac59087ef1d52 0x83419e86d31d4e 0x1b442ec420d828a) (w 0x83646a820c867b 0x514106821100d5 0x8362318b0e828b 0x1d02108c0d311f9)) (q (w 0x11a41064431912e 0x333c7a38de6841b 0xa7c10845ab86ae 0x217a343c8f70423) (w 0x1e4c62e88210b56 0x183c63a45ab8e82 0x1fbe3e285228d63 0x204e63986cf0bb1))))))) (q (q (q (q (q (q (w 0x145b7867f1539 0x1cd4649467f842e 0x6ac1c583d30f16 0x220c17d8109110a) (w 0x1f341678e4f0686 0x204c33f8145206e 0x7ac0e0820d0ab6 0x1c358800f13f2)) (q (w 0x119c79b86bd1e96 0x85c54f8ca5161e 0x1fdc0108c75081e 0x19d43614467994a) (w 0x119c6398217067e 0xd02233cc730bb2 0x1c7a58a1b0256 0x1ac60038a1a8cff))) (q (q (w 0x20723fbcaa7174d 0x1a5c35887f70042 0x119c2ea8bd28d63 0x1b0c55386b1000a) (w 0x156c36147f78d62 0x244a2adc6b10fee 0x117a358c701121e 0x99466087f783be)) (q (w 0xb3c2a38b771376 0x20760028b4a9027 0x220c007810d1025 0x42645634847903a) (w 0x3db46ce485790ca 0xe4c60785ab0526 0x1e4c2a389bb001a 0x4362430c2cf0e82)))) (q (q (q (w 0x315431986571396 0x12bc4ee8561153e 0x207400384671626 0x272c1a046578ab6) (w 0x158454f8c5508ca 0x169c81e48a1800e 0x10ec45085c30b0e 0x16ac84a8391161e)) (q (w 0x1f3c43088570cae 0xb3c00685471376 0x1f3446b8467001e 0x156c40e88830cfe) (w 0x3bec409400d908e 0x220c33f800f001a 0x25b4273400d903a 0x19fc007800d0382))) (q (q (w 0x156e2a98cb6801b 0x3d04442400d801a 0x132c27345ab8526 0x132e16783d30382) (w 0x12c426586cb1a35 0xd9a265c4b116b6 0x51400685c31656 0x1a5c3fd46578ab6)) (q (w 0x2a7c1f690950d86 0xf4a33fc4a30952 0x165c2cc8d1b082a 0x1e4c265867f0cae) (w 0x119c00687cd0e82 0x156c0a2800f059e 0x342bf836687a7 0x2a7a1b3c55b028a))))) (q (q (q (q (w 0x341b385c313f6 0xd9e2ad814508ce 0x12c42d5809f1109 0xd9e3e683d306ce) (w 0x29d44ee89fb18c5 0x51400683671bf6 0x291a006c4670ab6 0x4cc66243678042)) (q (w 0x3c167874087a7 0x119e52a88f0882b 0x132e002809d1239 0x61c0e084b70b95) (w 0x139c09784e70aaa 0x1e8427344b7801e 0x122a2adc00f030e 0x9944c745ab9bbe))) (q (q (w 0x195e16f83011492 0xd0233fc1c10b95 0x3c2738127060a 0x3d4511818a8ff7) (w 0x33c266814d0cae 0x11c42749045202a 0x1ed42ae85651546 0x235c0e0867f0ab6)) (q (w 0x19ec09384b1096e 0x61c2738f9913fa 0x1fec47c8587001e 0x3c0c384e71eea) (w 0x1b43b580608317 0x11c604b8aed088e 0x12c404c80330799 0x32c03686668067)))) (q (q (q (w 0xcc00580970cf6 0x139c0e084b10316 0x3f9a019c00f030e 0x36dc441406d8f42) (w 0xfe156803e8133 0x3cca0c5c1f31525 0x1b821e6cd37042a 0x10822adc3cf0c82)) (q (w 0x10861ac835f0d66 0x139a2aec9d70ae9 0x15d60e081870956 0x22e232bc495163d) (w 0x5e233fc843055a 0x102c6188d210caa 0x314c0138cc482f3 0xfb2359cd211a46))) (q (q (w 0x99c05247fb939e 0x29544858d6484cf 0x172a133c0a504ce 0x137458c48138aa6) (w 0x12ee2a98ab30976 0x244a423c98d1631 0x102c3fd48618226 0x30dc75284128ff7)) (q (w 0x17445db48858bb2 0x1c5c56887df0d12 0xa1c7644689887e 0x23e2450cd210816) (w 0x2047a346818d02 0x16f2469c1bd0372 0x1cc70245bd83be 0x2d746da8475035a)))))) (q (q (q (q (q (w 0x3dea039c5a70b92 0x44c6fb41ad86ae 0x171c5658a9e88eb 0x239e2b28ecc91ab) (w 0x236a482c38b07b9 0x2a8a46dce0b1546 0x24767b985951f0a 0x1cec4c58e3911fd)) (q (w 0x44c69e473b9bb6 0xa641ae87c891ff 0x25b67be8966923f 0x3e4a306c60d0b91) (w 0x7947ba8f530cf6 0x2ddc1b6833492df 0x25c63a087790226 0x3b0a4bac355066d))) (q (q (w 0x79c4cb49798a8a 0x10ae21585ca931b 0x13ea4c7c2550fd9 0x46c23d44fb83e2) (w 0x17c764447b899e 0x183c7a7499f8926 0xa3c71884909347 0x154c6ea49ab8cba)) (q (w 0x2df41b68b069363 0xdb61e182cf16ee 0x28aa333c1e70ccd 0x16642e349bf87ce) (w 0x275e0e486aa9397 0x3afc75682fb1b75 0x6540c98c4a93b3 0x65614e882e8327)))) (q (q (q (w 0x16220fc3e9083d 0xb7c75f40598816 0x26264c48aa293cb 0x34a4f3c5a70b8d) (w 0x19324fac2ad039a 0x37fa4fbc6b70796 0xe4c59c4a038426 0x26264c480a49437)) (q (w 0x1a3e043868f0d55 0xdca234c4691321 0x26461758d2f04e2 0x2232367c6cf11f1) (w 0x233a41ac835010e 0x224a50ec849010e 0x165c6a74a2b801e 0x21642a288e89473))) (q (q (w 0x14962928527099a 0x1caa51fc0050825 0x3f7c5bb8a2102c6 0x1b2c471472b9442) (w 0x29460df8173148f 0x7a464b808312a9 0x21446488430962 0x1a4c80d4a538126)) (q (w 0x1ffc10086ad11fa 0x3d1c13b81bf0e6e 0x7fc11b81fb0e26 0x3c44188931f06) (w 0x19a417f4a57859e 0x295c37f86d911ee 0x1cdc3bf87ff06ea 0x1f847a385d1037e))))) (q (q (q (q (w 0x9dc11b871b0e26 0x3e0c10081ff03f6 0xb3c00788831126 0x198460e8caa8db3) (w 0x8c2b282cf05fe 0x1c6e01185650b8e 0x16862d08ab31f11 0xe6433585b91399)) (q (w 0x168443a8dad02d2 0x217447682011ee6 0x176438d88e3112a 0x415433082eb123a) (w 0x1ab460e82ff0046 0xb3c007889304de 0x269c528439991ee 0x224c52981131da6))) (q (q (w 0x2fd22dcc2cf001e 0x16e2335c7c3130e 0xb3c007889306aa 0x26143fe45b9a036) (w 0x21740f38e0b0f86 0x23ec37e88fd0b72 0x23dc16788a70732 0x1bf47e588fa8b73)) (q (w 0x23dc2dc86cd11fa 0xd2c36c45b9859e 0x1cec5098c2b0697 0x210c82e8a530226) (w 0x7840f4885d10ea 0x224c13781c103ce 0x23f436688a7001e 0x16e431f89550dfe)))) (q (q (q (w 0xbac80d46d9859e 0x1b34453800f1126 0x16e437f88fd059e 0xce41a583348e37) (w 0x294439c871d0e36 0x224c1378a530226 0x23f436688a7001e 0x16e431f89550dfe)) (q (w 0x171a1a5c85d059e 0xd2c2b28f99006e 0x1bfc4aa88fd0db2 0x9bc16785b90c7e) (w 0xd2e30d8de8806f 0x218a2dcc6d111f1 0xb3c0f388650dfa 0x1b6651582ce8da3))) (q (q (w 0x3c33586671de5 0x1bf444c466b859e 0x37dc08986fd9136 0x70401186d1165e) (w 0x57a37fc2cf001e 0x14ca38dc265122e 0x3c37e46778cee 0x2140b046fd859e)) (q (w 0x1b4437e8b2f0402 0xb3a0b0c1c10046 0x58601b816107c2 0x19842ec889511d9) (w 0x584167800f05fe 0x25b20b0c71504de 0x2a846ed42ff895e 0x1b460428163038a)))))))) (q (q (q (q (q (q (q (w 0xf820b0c16111f9 0x58416786fd83d2 0x1c56257848e82c3 0x7dc1cc8d9f114d) (w 0xb1c166863f059e 0x58416882930dfe 0x5865418037059e 0x165c59186ed1785)) (q (w 0xb1e0b085a3130a 0x1cc414986111db5 0x7046b181131be6 0x22344c287c30f1e) (w 0xb3c3338855001e 0x3821ccc9d30b46 0x26141638399086a 0x5844e98037059e))) (q (q (w 0x58407082ce858f 0x27c469d8bb28733 0x152c30987fb0d66 0x12bc0078a870816) (w 0x29d421a82cf1f22 0x1f1c49b8cc08c23 0x2c8c47c83ef0a4a 0x58460e86cb0d92)) (q (w 0x3bcc2b483eb059e 0x10d430888d70d9a 0x12bc7c88a750382 0xe6446480831326) (w 0x3074137800f058e 0x6e2163c2cf02c2 0x1bbc1ed43998df2 0x10b42334611859e)))) (q (q (q (w 0x582233c62707d2 0x58416790bd0c22 0xb3c0f48bbe8c23 0x38432a83da8dff) (w 0x57a398c161059e 0x358c13d87611376 0x70433581be8e77 0x1d844dd815f04ca)) (q (w 0x11dc01b8d6304f6 0x5842d385a3058e 0x196c14986cb0dfe 0x18440b087310d9a) (w 0x7040f0873a8cd7 0x196c149866b0b92 0x1bfc36687310d96 0x11dc16780370c22))) (q (q (w 0x5846268161058e 0x187432f4611859e 0x167c37a89851566 0xb3c0b08611059a) (w 0x17240e080f88cbf 0x130417a80f88cd7 0xdc45380930cd6 0xee41d5838b058e)) (q (w 0x1b2c0b0865f059e 0x39f416740f982c2 0x1c6a07cc61101f2 0x994497820305d6) (w 0x11d20b0c0f9006e 0x1e3c42182a1039e 0x169c4c28a9f10ea 0x3e447b80370b46))))) (q (q (q (q (w 0x73e1678b1510ba 0xb1e15081c91bed 0xb1c42181e911a9 0x2c5442e81cf0226) (w 0x3e401b82cf11ee 0x325c7d888d4839f 0x73c36c42c783d2 0x7143658160839f)) (q (w 0xeac4348837010a 0x1b2447c86d90772 0x210a0b0c2cf039e 0xdc0b088750da2) (w 0xb3c0e783b90716 0xdc16382ce806f 0x3e424280f912aa 0xe541738374806f))) (q (q (w 0x5861668ed081f3 0x25520e7c3db059d 0xdc44181cf0582 0x321c46b41cf859e) (w 0x1f1a1cac53b0aa6 0x1b341ca81e1138a 0x7dc0e48c9507ba 0x1b646c7884310ba)) (q (w 0xafc1598e97162a 0x1b2447c80371106 0xb3c1ed81cf059e 0x99437c8bdc88eb) (w 0x224443888a310b2 0x17ea308c2cf001e 0x1ce41f7871d1eb6 0x18941328cb515e6)))) (q (q (q (w 0x154c2b081e111ae 0x32541ee86c10a76 0x176460e8e970d3a 0x1b2447c82eb00ca) (w 0x3c44886cd1146 0x2c5423a82c72106 0xb3c01b8883039e 0x78430841cf8d96)) (q (w 0x73c0fb89b50566 0x1b2436686cb11f2 0xdc4418e97162a 0x29ba0e7c475059e) (w 0x21c4e442c7899a 0xdc4e1888288eb 0xb3c0e783b3076e 0xb3c62681ce8767))) (q (q (w 0xeac27d8eee876f 0x220c1d983b7039e 0x3822ecc2cf006e 0x58c1cc40e189f6) (w 0x38416787031b1e 0x1b2447c83e10382 0x220c2ec83b71da2 0x73c1d583b9006e)) (q (w 0x3c44983b3059e 0x73c1d588a7059e 0x73e54180e1859e 0xb3a070c0e10909) (w 0x8c01b88831ce2 0x222011c1cf01c2 0x12ac42440378936 0x7040e181c510c6)))))) (q (q (q (q (q (w 0x3d5c424408990f6 0x68c6d38cf081c3 0x7d40bd83ad0202 0x68c1f081868347) (w 0x168c51c41cf8382 0xe6678a8328859f 0x22ec4a0873f1041 0x3dd21d5c0231152)) (q (w 0x15547a9806d014a 0x37e70f80de80db 0x28ca1d9ceeb1161 0x181424c864d0796) (w 0xede01186030fe6 0xd641af897b0d5d 0x1e7c6278023079e 0x8c049806e8773))) (q (q (w 0x12160cb888280df 0x220a24cc69f1e95 0x73445b4095812a 0x8c44344ab9082) (w 0x17660118c6689f7 0x182a308c023170d 0x8c49e460b8046 0x7340e5882e8cbf)) (q (w 0x1abe4fa88a28cd7 0x1b26475883f11ca 0xfa368c4cd1ce5 0x398447b403f8046) (w 0x13343428bb68db3 0xe4c1ba46f58046 0x18b441246f982e6 0x15e237fc0230b16)))) (q (q (q (w 0x11ea381c171087e 0x2e5423f447b82da 0xbac1a483fe8e37 0x166c8544731844a) (w 0x9dc58b473b8896 0x9de011901f05d6 0x23e217dc2fb11f1 0x198435146998d32)) (q (w 0x1a9e33086a68d47 0x23e233ac67511f1 0x8c1ea466f8cde 0xf3e01183ce87ab) (w 0x13ba184c6610611 0x8c35c44ef8cc2 0x1aee01186ba8d73 0x1ada35ac0230d69))) (q (q (w 0x137447c46b78046 0x138627088f889bb 0x13b2274c66109d1 0x198427844ed8cc2) (w 0x191e011864689e3 0x1b9236fc0230dbd 0x8c37046e58046 0x1b5633086d48dc3)) (q (w 0x23e2352c6610d49 0xc1447c46978d2e 0xf4601183d0860b 0x2882326c0230c99) (w 0x8c3c847618046 0x1e7e3308a688f23 0x2c1a3fec66114b9 0x8c58448258046))))) (q (q (q (q (w 0x1f6e01187da910f 0x23e248bc6611771 0x8c3fc492f96a2 0x180e01186028ff3) (w 0x209a3a0c0230e81 0x8c57e48278046 0x1bee01186fa927b 0x255a348c0230d21)) (q (w 0x8c58249558046 0x25b60118b7692af 0x2fda4c3c66117f1 0x8c41549c38cc2) (w 0x27163308bf29057 0x32aa1abc02306ad 0x8c4ce49c98cc2 0x27363308c20933b))) (q (q (w 0x37024fac6611a69 0x8c5db4a138cc2 0x28e60118d669443 0x3b52528c6611b25) (w 0x8c3ec4a538cc2 0x295e0118f0e8fb3 0x20822d8c0230b61 0x19847ce48218046)) (q (w 0x7b601181ec94bb 0x289a269c02309a5 0x8c6094a278046 0x29ae0118c1a94d3) (w 0x41624b1c02312c5 0x8c6304a838046 0x2a3e3308bd0950f 0x28ca548c6611c81)))) (q (q (q (w 0x19845d84a338046 0x2a5e3308c469527 0x23e2318c6610c61 0x19845064aa19af2) (w 0x2abe0118d28941b 0x2a7251ec6611479 0x19843294a9d8cc2 0x2aee3308e9e8ca7)) (q (w 0x8e2052c0a511f1 0x8c56042398046 0x3de01180f69583 0x2d5223cc66108f1) (w 0x19842134ad98cc2 0x2bae0118d14884f 0x223a579c0231dbd 0x19846bf488f8046))) (q (q (w 0x1f2601187c895f3 0x23e2466c6611199 0x19845364afb9846 0x2bf63308e8e94db) (w 0x24d2414c0231051 0x8c80f49358046 0x2c1e0119052960b 0x3fea4a5c0231295)) (q (w 0x8c6c64b098046 0x5de0bb88f8961b 0x37e2589c0231c4d 0x412c47c4b178046) (w 0x2cce3308cae965f 0x101a128c66104a1 0x296c47c44078046 0x2cde3308c7694b7))))))) (q (q (q (q (q (q (w 0x3f2259cc0231a55 0x35c447c4b3f8cc2 0xbe011802e9683 0x2df20e9c02303a5) (w 0x8c3254b4b8046 0x28601180a08c97 0xa922b3c0230acd 0x8c10742a58046)) (q (w 0x19260118648841f 0xfe20cdc19b11f1 0x8c16243f98046 0x636011818c858b) (w 0x247a133c26711f1 0x8c218491f8046 0x82601182088863 0x23e200cc0230031))) (q (q (w 0x8c2ad44bb8976 0x225e01188968ab7 0x1a220d6c0230359 0x19847b446898046) (w 0x2216330888496a3 0x29624b8c02312e1 0x276447c4a598cc2 0x27de01189f693b3)) (q (w 0x23e250dc0231435 0x8c39549899312 0xe6633083988047 0x23e2036c06d11f1) (w 0x401441c40df81be 0x1cae3bd8f748cc3 0x19da3bdc9411151 0x26f473f812f0ab2)))) (q (q (q (w 0x23e672a84ee8cef 0x2506301878b0319 0x1ada2dbc3510b6d 0xd3c5a54b558d0a) (w 0x26764ce885c96af 0x1f225b1c55510b9 0x258447d4b67997a 0x2216109888496d7)) (q (w 0xb046ff8cf31045 0x2c625b7c005001e 0xd8435b48cd919a 0xe747a1860110ba) (w 0x1b848128589073e 0x402447d8685159e 0x23b4315800f1172 0x209c40788e311fa))) (q (q (w 0x1b4c36686031032 0x170c29d80a08c03 0x2b3c8128f4310ba 0x238c36688fd0d0a) (w 0x402447d4b718da6 0x18ac300889316e2 0x11441f3863915b6 0x97c366863d08d6)) (q (w 0x20ac29d8b2488a3 0x18f4471845111ae 0x232412f86cd0da6 0x1b9c36a445191da) (w 0x16141f584ec8c03 0x97c3658adb0c7a 0x1fe2373c05b0012 0x150429e811b17d6))))) (q (q (q (q (w 0x2c4429d860111f6 0x1b9c471882b099a 0x97c12488d707ea 0x12da300c65f0f8a) (w 0x2c140e088930352 0x1bb40868173155e 0x238c36a86530dde 0x16c00480050353)) (q (w 0x229c12f824900a2 0x232447684510c02 0x1b8225bcbcd046a 0x2dbc34288b90726) (w 0x12dc365863911fa 0x97c12282490c56 0x114445386031032 0xf9c2359008896f))) (q (q (w 0x180412f86cb0c7a 0x2f3446488ed08a2 0x18040d484b711f6 0x14004805b00a2) (w 0x23b42288249114e 0x2f3412f82351192 0x229c11a8b0480a3 0x2f6474441a98d9a)) (q (w 0xd142968d130ca2 0x1f545528abb051e 0x91402b8d550426 0x6a4449405784be) (w 0x229c028817300ae 0x5cc0d444518d9a 0x11444428893114e 0x97c366824500a2)))) (q (q (q (w 0x2dc447d41a991c6 0x11466aa8893112a 0x24c13f89af0e81 0x220c228833f03f2) (w 0x18e41c1824308d6 0x6a436a8adb0c7a 0x14412f82350c56 0x2db444241a99192)) (q (w 0x4040d544518426 0xd4451a8a09096f 0x2c0518acb1172 0x344c6d9828f0d0a) (w 0x17f4309865111f6 0x355431585f51a86 0x18e456d837f070e 0x1b3431e847311fa))) (q (q (w 0x9241c184511126 0x1440d4825f048e 0x18064e088b8851f 0x207c40786b706a2) (w 0x1a1425b90250dbe 0x208c68988fb0bfa 0x82c10a800b1346 0x1144449828f0502)) (q (w 0x18f431c88fd08e6 0xe1c1bf838315b6 0x6a412482470d9a 0x14412f862b11c6) (w 0x1c8c73683728353 0x268c47d8a491006 0xbac47e82350582 0x21742ac8c08851f)))))) (q (q (q (q (q (w 0x1e2c5248a5711f6 0xdcc3c0877d1002 0xbac14788b90726 0x161402b84c51126) (w 0x18e447e805b0dce 0x92412288a715b6 0x8d40d486d30d96 0x1460288bcd04be)) (q (w 0x15e6a182811345 0x170a0d4c1070355 0xbec6e1428f8732 0x4fc4ec8d13145a) (w 0x18e42dc82450492 0x238a17dc25f2036 0x18021ccc0510d9e 0x170a228c38b0726))) (q (q (w 0x17f435d86018a76 0x406c31e846b15b6 0x184e405805104be 0x208c14982c12031) (w 0x16e4122878b0c26 0x14412f901b0c72 0x5cc22883768c27 0x184c3be88a711fa)) (q (w 0x97c31c8245046a 0xe6402885b92036 0x1b944bb873286ef 0xec43409025098a) (w 0x344c2f688a711fa 0x19746348aab1bfe 0xe2c5b782c10dd6 0x224c1a888b91382)))) (q (q (q (w 0x2431c82450c56 0x18f423583eb0492 0xbec2dc901b04be 0x1b3c471805106ee) (w 0x2d0217dc8fb00a2 0x344a1bbcb2f0baa 0x11ac1228197165e 0x97c31c82fb0c7a)) (q (w 0xe6602885b92036 0xe6410e8ee91c69 0xddc34c8249000a 0x16e412281971a26) (w 0x18e417d863d08d6 0x144367825f2036 0x105c56d8b1e80a3 0x29fc25283e7161e))) (q (q (w 0x97c31e83eb08ca 0x16dc449424580a2 0x23f443a88b90b1a 0x44c5cc81bc85f7) (w 0x217429d88b91126 0x39c07180fd0a66 0xf6c3b282fb0356 0x2db4471824511f6)) (q (w 0x11cc1f38adb082e 0xa1c03e83eb14fe 0x1b4c1c38b0f0016 0x9241c1837f0b72) (w 0x91c232848f0506 0x14431e84a50ed6 0x26dc39e424584be 0x33f40de886f021a))))) (q (q (q (q (w 0xe66300813a85f7 0x237c732858d0dbd 0x26e43e0839910de 0x16e417d87370e72) (w 0x4344db902a85f7 0x149407f828e8733 0xe640de87390f82 0x12dc0e782fb129a)) (q (w 0x15c53c88fb1a26 0x355412285db1142 0x1b4c2dc837f0706 0x26c141800b070e) (w 0x92412383ef00fa 0x1dac53f848f161e 0xfac252846508e6 0x97c3158adb0c7a))) (q (q (w 0xd6c124405780a2 0x14412f80570d9a 0x1b343b5824880af 0x15c31d863908d6) (w 0x363a02bc25f00a2 0x7cc7d041cf83ce 0x91e3e2865e848b 0x35542fd83ef0276)) (q (w 0x406c52388d70a76 0x6417588928493 0x1a0c34e88a71e5e 0x97e80d86cb0d9a) (w 0x197c3e28d5f1125 0x14ec80d8a47099a 0x18940f98f2f11ae 0x92412f86c1086a)))) (q (q (q (w 0x154c80d86cd11ae 0x97e17588248493 0x3bca147c091037d 0x115c37042fb83ce) (w 0x321a1adc6851896 0x32a437b4247848e 0x40c0cf8f6e8733 0x40c0a68f6e833f)) (q (w 0x395a081c03519a6 0xd46698075017a 0x1ed40cf8152817b 0x159457d414d80ea) (w 0x67e0ef8f5482a7 0xec60f08e2315ed 0x334c2d284a91c49 0x1d021d8c1e10762))) (q (q (w 0x1eac3474451926e 0x24c433844578e6a 0x1664052446b83c2 0x16de7e288d6896f) (w 0x116c25880bd0195 0x7043e1445b8cf6 0x10bc2eb86f68bdb 0x18d46f183bd086a)) (q (w 0x175a217c1f50ffa 0x14242d183ed086a 0x75445c45099216 0x2acc1f584c10f6a) (w 0x10bc28486f719f2 0x18d40fa85ed0ffa 0x75680d81c113d6 0x7047b989d3192d))))))))) (q (q (q (q (q (q (q (q (w 0xe646e741d583aa 0x169c37b869b1566 0x23321ccc3bd0c6a 0xe6421745099386) (w 0x17b65e18bba885f 0x180631a8d550b52 0x3b4c3bb89bb1225 0x229c08688b906a2)) (q (w 0x2142309c53311c6 0x24dc63246399e86 0x192431c8d271006 0x1bdc34186cd03aa) (w 0x238c31a83bd0c02 0x184c46b463b8d96 0x1b340ea86cb0c76 0x1a9c282842f20f2))) (q (q (w 0x180437b839903ea 0xe6447d8635077a 0x33bc1498940877b 0x7541959079077a) (w 0x21453441d58732 0xef615b88828733 0x3cea0eac1d52035 0xe44543442f8482)) (q (w 0x21d445c88a702d2 0x41e40ea86cb11c6 0x386a0b4d01b0d9a 0x5520eac1f1047e) (w 0x9dc589423f8a22 0x21a426f887a8a23 0x1d6442c460190e2 0x14ec30081c310a2)))) (q (q (q (w 0x70425e878f192e 0x3c4498d8f03ba 0x261427386cd11ae 0x389225ec5970b0e) (w 0x167c2d184bd1b6a 0x12f62d381c103ba 0x27ba1e4c3c91321 0x61c25e81c10866)) (q (w 0x61c4c286670b76 0x12f22cfc4bd0b46 0x321a25ec59f1efe 0x9f22aec4cd0aba) (w 0x3d9438981fb0536 0x3c44334429b8366 0x13fc51045a38ba2 0xfcc2f144c98992))) (q (q (w 0x140427444238846 0x178e342895489ff 0x4124092811d16b1 0x18061c78692823b) (w 0x224c64382eb205d 0x2d7c45c46138a76 0x18f61a883d08c77 0xf3a324c4cd1671)) (q (w 0x302a1e7c7410f26 0x1c6a328cba9109e 0x293a34ccac30936 0x1254323469b8b1a) (w 0x1a9e0fc8f008d3b 0x2a7236fc1331bd9 0xa841cc46e78266 0x1bae0ef89ca8733))))) (q (q (q (q (w 0x772376c57f0915 0x13c2377c1870cce 0x29fa278c5b90da6 0x124a20fc41f1266) (w 0x172a399c0ed187a 0x4343b081c1154e 0x1d8239ec07d0a56 0x1d9603e8759821a)) (q (w 0x1df60e081a5030d 0x3c02a804d0eca 0x1cf428185070e66 0x14ac65b80ed0016) (w 0x1cf604287608e67 0x1f2a399c7330925 0x1cf4421476582e6 0x1e063358eb88e7b))) (q (q (w 0x434097800f0e7a 0x1d963b289128f57 0x1f2e00789d52021 0x161c0d58507154d) (w 0x13142bc857304ca 0x2040d647cb8f96 0xf540de81b906ba 0xe3c3a08793126e)) (q (w 0x1f2c42c88b51146 0x3c3c0838b0712 0x3c3c082a48103 0x140c53a82dc854b) (w 0x16e41c4891714c2 0x28440298081054a 0xa4419d88430922 0x17c02e828d0526)))) (q (q (q (w 0x14ac65b800b0896 0x4bc3d5888301da 0x434399843b001e 0x14ac65b80ed1252) (w 0x25c4a740818e66 0x9944b640818102 0x32dc040800a854b 0x1272040c0ed0a56)) (q (w 0x209c3e085230962 0x235c40e88830ec2 0x4dc006814506ce 0x20407684c5021a) (w 0x6dc2e141379f3e 0x12c45ad8cdc836f 0x3b4273866b033e 0x3b43e68137172e))) (q (q (w 0x265a09bc081001e 0x704019835d8b32 0x154026877c86cf 0x14c02e81a48e67) (w 0x35f40e085c680a7 0xa921b3c36719ba 0xd9c08685c703b6 0x13c46be8cdd1c06)) (q (w 0xa9609b80ed0102 0x238a029c1db00a5 0x23f2278c8a70eca 0x1f42494765a036) (w 0xd9c086877d8ec2 0x4dc152844b1c06 0x197a040c08101da 0xfbc26281379dce)))))) (q (q (q (q (q (w 0x2aec74442a591ae 0x14bc08682a486cf 0x19843e440818102 0x12543ce80850de6) (w 0x180c3f984af0962 0xa42c18492854b 0x204076813d0042 0x1e7650a88428b07)) (q (w 0x23b410082a120c9 0xa8647b88931086 0x4f401080291705 0x160c27583eb0102) (w 0x297c12d402181da 0x220c43f8085011e 0x1de41b4803d0996 0xa63a0896d0ec2))) (q (q (w 0x124212dc0ed1a0d 0x14bc12d8ec91a72 0x2a9c0db425b8042 0x3cc424641b789b6) (w 0x70439e888289d7 0x12c455385030b8e 0x96c55c81b709d6 0x14bc29580ed021a)) (q (w 0x26a42e5425b8042 0x1d82275c1e7131a 0x220c6aa8d23054a 0x137428185c70382) (w 0x8a152c005154e 0x6da014c4ef0052 0x76c2818029122a 0x172c2e181c103ca)))) (q (q (q (w 0x14bc08682a500b2 0x1409a84eb1106 0x14ac076808104b6 0x14bc2a440298042) (w 0x137202cc02104b6 0x16455384db04a2 0xa607680210052 0x1ccc0c380530925)) (q (w 0x2a3c26584f080a7 0x26346aa8053137a 0x31b426e85070a0a 0x12a42588aa7095e) (w 0x336c0db84910876 0x1409a8029013a 0x84295852f04b6 0x3b4262810d0102))) (q (q (w 0xa60fc90568043 0x24b2029ccdf1105 0x14c202cc52d0a9e 0x175434040818042) (w 0x4d42aa813c81db 0xf8209ec00f000a 0xa244414251845e 0x4d40ec825084b7)) (q (w 0x4d483b800f000a 0x7640ad800f000a 0x4f40078005026a 0x1456f813484a3) (w 0x7642e34289801e 0x6840028135027a 0x4f6144800f04a2 0x6864418d631625))))) (q (q (q (q (w 0x28b2096c13d0259 0x2ad209eca190c6e 0x45c4ba41d983c2 0x3743dd84d884a3) (w 0xfd4584813709ea 0x1d844b680410122 0x20a44878ae48513 0x1202152c1c70246)) (q (w 0x3aa403544d98e36 0x13ae2948d5a89bb 0x42ea278c3310f91 0x300c27acb430042) (w 0x14b61278cb88a57 0x170a297c55309e9 0xe444d6454f859e 0xf5457881bc8b07))) (q (q (w 0x24b22eac793126e 0x152e20584f50a96 0x6ea340c1150f21 0x2c7a38dc08d02e2) (w 0x12479e47339b6a 0x6e448783d08e7b 0x21546f388c28f23 0x231c55688408f57)) (q (w 0xab40e687c88f77 0x6ec48783d48f97 0x1ff613082dc8ff3 0x1b1203dc43700f5) (w 0x269c62844379806 0x213e6e28882903f 0xfbc20587db11ad 0x22160988e0890df)))) (q (q (q (w 0x2b40e485bd1095 0x1d040498aea815b 0x1d1a461c29f1143 0x1922487c8d7021a) (w 0x220a188c3110632 0x17fc35d43199d7e 0x245615b8c008c93 0x15e40208b890f2d)) (q (w 0x14f456885b10ae6 0x2e722d8c4cd0a82 0x3b74797479783c6 0xcd44d381b89253) (w 0x24c654d8530925b 0x151a499ca291509 0x22ea4a6cac50f62 0x9cc6ed4955857e))) (q (q (w 0x197c1d58a6b1376 0x1cfc3bd88771152 0x1cac42243ab9176 0x50643b8141038a) (w 0x75a304c7eb0c11 0x16644c6407580ea 0x2f605e814c83af 0xf620a6c38b06e5)) (q (w 0xf22145c28b076a 0x15b418d43b58796 0x1ec43e2847d0793 0x232c47783f10cbe) (w 0x197c3d884d887e3 0x9424bac49508fb 0x3ee431e49778402 0x351478f89969347))))))) (q (q (q (q (q (q (w 0x3d5c2b18b689353 0x1c0aa81510686 0x3f609380fd060a 0x27e22b1c1db1351) (w 0x4a429949a987de 0x241e0c889068253 0xbea0d1c0090345 0x3c7f242fb801e)) (q (w 0x16862d08f72935b 0x63a4e0cef71b89 0x12bc25d418f8012 0x3de1b480f68977) (w 0x272e27a8b3715d1 0x274e45c814718b9 0x227443584511bb5 0xdbe1b7827a88a3))) (q (q (w 0x26bc0dd89eb93be 0x151c3a089bb0f26 0x2846202854893df 0x1f546ff8655091d) (w 0x217250ac213013a 0x21d446b81151e86 0xe4c4b1829d126a 0x107a50cc00f1172)) (q (w 0x28642058ae909b6 0x1c5403e8963021a 0x3c47e88b90726 0x1b3c6aa8a151106) (w 0x2b9c42188a70896 0x1eb40c3441f8da6 0x258e41088b88f5b 0x1eb40de810d13e9)))) (q (q (q (w 0x1f404e865f1376 0x2b9c367800f0012 0x112c38a441f883e 0x107e369841f142b) (w 0x3c729829312c5 0x107c62e83aa9433 0x51c50c888302ba 0x32a50cc7cd001e)) (q (w 0x61c27384b10cf6 0x1540278a190382 0x3174228404f801e 0x24d44224451801e) (w 0x114445d88a910ee 0x25c04e88831102 0x51c019841f00fa 0x3c4e94451801e))) (q (q (w 0x3c54982dc93a7 0x28868538e5c9433 0x229c514c16314d5 0x3cea51ac23510ea) (w 0x28d40308a63146e 0x23da51ac00f0896 0x107c51a888313a6 0x114400781470066)) (q (w 0x12c4247404f809e 0x13e228804f0896 0x114622580050e15 0x114427584db1ed5) (w 0x166c01083450426 0x27466d890d0e76 0x13ae027844b000a 0x1cec1f384031261))))) (q (q (q (q (w 0x166c0108a0c8b37 0x380a498c6cf000a 0x24c422889f50ac6 0x17ca228c6cf0012) (w 0x1014602848b1246 0x1f404b8fe88917 0x19ac4a588fa9247 0x220c44088b90ac6)) (q (w 0x148435f819f092a 0x124c24783ef0bde 0xd1428081f91246 0x131401084ed0f3e) (w 0x1f144d7848b0e76 0x2aec47b865f0e82 0x112c00488d71aaa 0x114444186cf001e))) (q (q (w 0x8620f804f09d6 0x26042cd8501154d 0x13ac228802109ea 0x1b2c369844b009e) (w 0x13e54388928043 0x107e44e8a871115 0x16c66f44519042 0x142258a850042)) (q (w 0x136c2c2448b813a 0x123c4868aa3154e 0x4012275c44b013a 0x1e4c41083d1055a) (w 0x122c275459b8e82 0x140428381548917 0x224c0918ca089d7 0x1b2c0bf8147114e)))) (q (q (q (w 0x1b3c02d829103f2 0x122c46b815d030a 0xce2335c09d0042 0x224c17581b9134e) (w 0x1afe46b8fc5114e 0x1afc0e0899703b9 0xa440fc866b057e 0x6142c086cf1ca6)) (q (w 0x840ae805b02fe 0x2a9a02dc48b013a 0x123c4868aa31dfa 0x160604e844b00b6) (w 0x2b9443a466b8382 0x149c45387c7126e 0x161477981e1098a 0x2434551898d0b02))) (q (q (w 0x16c3698cdb07de 0x122c46b809d0896 0x208a2c0c66b0042 0x2852335cdff1c62) (w 0x98c03046bf813a 0x298c05f473b8482 0x18604e873b00c2 0x1b0c05fc90b1d0d)) (q (w 0x38bc16e84ad0d3e 0xa042fa8f330c2e 0x1c2c247873b00c2 0x1b3c6aa848b000a) (w 0x160404e805b0896 0x3bc41b240618d7e 0x161426288930246 0x1846ff81f91546)))))) (q (q (q (q (q (w 0x235c02d86d30d9e 0x336c48683ef0916 0x16e010844b013a 0xfbc4498123026d) (w 0x131426d88d70926 0x112c01085930b0a 0x184553848e80c3 0xb5c47d40618896)) (q (w 0x23f444988b9114e 0x338a2c0c7930917 0x69457b846b0a0e 0xd742cc87810b0a) (w 0x18402680970896 0x1654333404d8382 0x61c0ee898d12fa 0x1360308097009a))) (q (q (w 0x16c551897d1421 0xd7628084ec834b 0x16644be85950ddd 0x161469c85c889db) (w 0x112c0e0804d09da 0x1df2026c061012e 0x26bc78c888105f6 0x2fc26d87410b8e)) (q (w 0x121c2578aa70432 0x16c4418021000a 0x134030809700fa 0x112c3678d550b0a) (w 0x170c294835c817f 0x161436780bf0a92 0x2fe02d844b0012 0x235c4418fc50541)))) (q (q (q (w 0x842258aa90433 0x694026809700b6 0x862150c061017e 0x18402681a5012e) (w 0x2d3405f802100b6 0x25f455182a1085a 0x13605f85970b2a 0x25f402684030dd9)) (q (w 0x6f2026c0bf1546 0x3edc32f4061821a 0x26ec4f08842817f 0x15450a41a58cbe) (w 0x6944414219809a 0x16c026815d034b 0x235c7e2896c8543 0xd76010889285f7))) (q (q (w 0x1aa41a98d3316d5 0x9cc1c588b91e12 0xbac543839101f2 0x21d442e8201160a) (w 0x46408988ed114e 0x447e288d706ba 0x1de4391810d0376 0x1d044b689bb135e)) (q (w 0x57415086cf0cbe 0x86402d888302fe 0x9ce010804d030a 0x229a150c2ed0671) (w 0x3e414d43538a22 0x3c644538875052e 0x26bc39183530366 0x224c0a086cf0e82))))) (q (q (q (q (w 0x8401e821904e6 0x5fc0ae805b1106 0x20da01ec04d030a 0x2c4c13b80850962) (w 0x220c247818502ba 0x235c449812300b6 0x154225803d150a 0x863678021009a)) (q (w 0x223a01ec07d00c1 0x20843f98227071a 0x13630185d90f92 0x209432f86630fdd) (w 0x1561aa81170142 0xd4435c86630669 0xe4c36e88ac80b7 0x180c1e787f31016))) (q (q (w 0x22ec23a883881f3 0x2abc4744117916e 0x5fe52588828283 0x1f241cf835f0e25) (w 0x180c3c58ccb1042 0x9ce61288e28433 0xa5e44f83bb10a1 0x2c4214dc115105d)) (q (w 0x228c44f88a51df6 0xfd45ff8fd086a7 0x35bc1d5435d9622 0xdcc0238374873f) (w 0x72c7ab885e86eb 0xeae45d873f0872 0xcbe3ec832f12d9 0x277a1ddc99b07a9)))) (q (q (q (w 0x10c49543cf9eee 0x112e03f8f648873 0x95e1cb82570dc9 0xe5e467835510a9) (w 0x2bca280c2c312a9 0x1dd432f45078b0e 0x109c411454987ea 0x44c49644278c1e)) (q (w 0x84c797459386aa 0x164e17585928b2f 0x1766532895f0c79 0x1d8455780910005) (w 0x185e32f89bb0e36 0x198e1498cd717f9 0x199e45a81731139 0xe341c78221055d))) (q (q (w 0x88631e8b5f12a6 0x85e10b84110bf5 0x2a1a208c1130c15 0xd5456646a9920a) (w 0x334a35fc8ad115e 0x260431146dd9386 0x154c0858c55059a 0x259c5fa860d0aa2)) (q (w 0xd545124551895e 0x1b96811881a8c47 0xd2e758834b08d1 0x33aa234c5bd09f1) (w 0x70471544f99bd6 0x1bbe23481dd0ddb 0xe2c7f4881b1a59 0x1d041a589af07ba)))))))) (q (q (q (q (q (q (q (w 0x169c712896b015a 0x334c2d28e8114b2 0x3c0e08587096e 0x77442e83b11ac6) (w 0x2b6377888308d2 0x289430281ff0e79 0xcdc06d848108fe 0x2c4c41d8845066a)) (q (w 0xd5451981c90226 0x1d043bc865f0f62 0x12546618d630a2e 0x17245fa853b0aa6) (w 0x7741d880ad0b8e 0x2174377888308d2 0x2b600788930382 0x20b447c812d0a69))) (q (q (w 0x334c25b84290866 0x16642e583b11e86 0xbd4096c5550b8e 0x41321a5c1c1015a) (w 0x419c5894429a0e6 0x10a430344698a22 0x171c7a9872b1d9a 0x171c25e84298aaa)) (q (w 0x2b42aa834b00da 0x2b41a58f570382 0x1d1c02c84f480db 0x14dc00f823280b3) (w 0x11b4062401f82b2 0x15542e340ad819a 0x33603688b8818b 0x31c065822f0075)))) (q (q (q (w 0x171c36e80a48077 0x278a063ca9b1a8a 0x1b65fd806d0b7a 0x202065c69701d9) (w 0x220a040ca810806 0xdec45f40ed8136 0xd2e34286b48467 0x1ada236c2c31105)) (q (w 0x1b4066447f8ab6 0x3360e6866080db 0x4392063c0c71c49 0x1d0216ac1f305aa) (w 0x12f614f84b795d6 0x1479b840f094d 0x8a411885f8881f 0x145e0b481f6894f))) (q (q (w 0x156e4b68bab1581 0x1de403e84010671 0x14c2200c7410ec2 0x5b44b64487890e) (w 0x169609183388a63 0x5022fcc2eb0671 0x220a0a0c545022a 0x2bcc45a460794f6)) (q (w 0xe4c5ab46618cce 0x1b7664388e88d2f 0x381a377c3931331 0xa4c1ea473b871e) (w 0xf361e688828e7b 0x17f439c880f0d75 0x1c6471f84228d77 0x16c29144239b42))))) (q (q (q (q (w 0x16e407871d0f82 0x28fa291c2471f59 0x1cc239cc40103f2 0x5d45eb4731878a) (w 0x1cfe355883682eb 0x1b72183c165060d 0x3a1402dc7c100b6 0x48c2fc46dd8f82)) (q (w 0x75615b81d48bf3 0xade47586af107d 0x22e201fc49b007d 0x1d04441888115d6) (w 0x34c39887008d5f 0x24f43bf86030f16 0x226c63288ae8eeb 0x2fa43ba477d91d6))) (q (q (w 0x6bc28385cc8f3f 0x70409d81370a76 0x141e266865f0f8a 0x11ec13286891dc9) (w 0x1f3c26687c51376 0x14ec12345cd8cbe 0x1f063c983d48d13 0x235a2c0c5810e81)) (q (w 0x39dc62840bf817e 0x203e30c8cd28fdf 0x3462416c53b1465 0x223e4b68881821a) (w 0x235a110c2eb0441 0x3e646c749058b7a 0x243644c8a1d1217 0x21c31f82211125)))) (q (q (q (w 0x886441810d1a32 0x884445890b05c9 0x1de44418d19121a 0x1d04037878b021a) (w 0x11dc3018aaf0ace 0x2992110c8a702e6 0x22fc44c89090726 0xb9c1128f70921b)) (q (w 0x257422882c51696 0xb16808877f028e 0xb144498f431b1d 0x2340b9806f155e) (w 0x76c30642c58ace 0x14046c784c1028e 0xb1444582e5083e 0x1bc08688831a32))) (q (q (w 0x229c0b98221155e 0x16ba110c4770c7e 0x27543e285870a76 0x404432f85c90b96) (w 0x1b446b87ad0982 0x122a110c2210382 0x4344418d192036 0x1e4c4538aaf1f4e)) (q (w 0x88432f87411376 0x169c6148cd28443 0x278c26085c90b96 0x88611081c10f5a) (w 0x72c162cf4310b1 0x238a20fc8b5202a 0x279437c42218442 0x114648987370efe)))))) (q (q (q (q (q (w 0x1142280c3930bb1 0x400477244519102 0x1d1c46b8af30236 0x43403e808b011e) (w 0x197c55785670f9e 0x884464477f82e6 0x16a429d8a749103 0x223c3e282650276)) (q (w 0x34841f788d70cbe 0x16a61098aa517b6 0x10c44288f99106d 0x227445686031fea) (w 0x12bc5bf854a9247 0x3b9421d87149263 0x40442b389d500fa 0x248c0b9893111ae))) (q (q (w 0xb3c04185c30a76 0x22042d48883095e 0x31fc2fd42cf9aaa 0x2c8c24886330cb6) (w 0x153c29d889310de 0xb3c6aa88c9095e 0x2342167c6d50442 0x227c467888d05ae)) (q (w 0x2b34457454f9162 0x12422d4c8ad0556 0x114444149239ca2 0x22e447e8451984a) (w 0x1f44874931914e 0x25244898c65121f 0x226448687831376 0xb3c80d478382e6)))) (q (q (q (w 0x2d82498c931121b 0x12bc7fb8aa908ca 0x14ec44e88ad0556 0x1f8c14987f8927b) (w 0x152c2aa909d00fa 0x252e0b984f5095e 0x1f8c63586bb10c1 0x12bc2aa8aa910ba)) (q (w 0x24f44a5888b117e 0x13d420582670a76 0x24c4440890d059e 0x119429d8b6084cf) (w 0x16ac5548b2314ea 0x51c3c842cf895e 0x1ef44bc446584ca 0x11947a188510dd2))) (q (q (w 0x48c25782cf07de 0x227445688890556 0x24c446b8881121a 0x11947a18864859f) (w 0x1cd41a881230dd2 0x1196484877d1136 0x224c0918a430d61 0x235c48688b908ca)) (q (w 0x12bc13382cf1262 0xeca133c8e31102 0x21e2167c74b1e86 0x88416784b312de) (w 0x99c0e0806d0f5a 0x99e44788828443 0xaa47ca446580de 0x2abc1c7838d0086))))) (q (q (q (q (w 0x1f644ab90510ace 0x5cc44c890105d6 0x1ef611088f68d77 0xe8a170c2a905c1) (w 0x1f2c3ca864b06b2 0x1ca1d1c6030fe6 0xe8c41b807383be 0xe2c4548265120e)) (q (w 0x173c1b343a38dae 0x182c30b88830cd2 0x185e232816d0656 0x220c1b38bbd136d) (w 0x185c08681b5097a 0xe8c45786851996 0x1e4c3ff870708ca 0x22b445487412022))) (q (q (w 0x11921d1c221113e 0x16f43d5461782e6 0x223c4418d631f32 0x26ec3c98707089a) (w 0x5cc32f87410ace 0x185c465845111a2 0x30ca1d1c2210746 0x21446c78eaf120a)) (q (w 0x15bc4b646179f32 0x1f747b28b75159e 0x1e9430286450c82 0x1bfc35b81ef0e26) (w 0x16a4342839d169e 0x20dc38d8617115e 0x1f1415182a91016 0x2d2c3e589bb0f62)))) (q (q (q (w 0x22a432f8b5f0c06 0x227c45688890556 0x2d7c1c782e0873b 0x18a2b7c8350b36) (w 0xb845af40639f32 0x13c1c783931136 0x234048856f00c6 0x1aec3de8567155e)) (q (w 0x8841d1839d02e6 0x76c062404f8bb6 0x215446888d70b4e 0x164c2808aef089a) (w 0x223467282eb0bb2 0xe740b9804f119e 0x13e11085db0746 0x1c1c1c98a4711d5))) (q (q (w 0x1d043c988e51146 0x1947cc883e80c7 0xb5c76987cb11d6 0x1de4031889106a2) (w 0x23a447287410f26 0x13e110804f1146 0x3ab4031c18b1e5d 0x20dc21888830426)) (q (w 0x223c3bf8882818b 0x229c027817308ee 0x112c48942e191c6 0x1a4c40189371292) (w 0x1fe21cec2eb0e26 0xd34577892d121e 0xf3c1c7838d073a 0xbac0b985db055a))))))) (q (q (q (q (w 0x24b21cec899115a 0x3e643f183a39b1e 0xbac36b839d1092 0x22b444c878302e6) (w 0xbac1d1439d9f76 0xe8e27a88930aaa 0xe8c46b8ee31125 0x235a1cec173073a)) (q (w 0x1f42a5848f0de2 0x5cc32f85670f9e 0x1ef41ce88a68747 0x13e47182e1009e) (w 0x1f7438b83f70275 0x11ec38185d10fbe 0x1f3c34286f50dfe 0x197c45789370f8a))) (q (q (w 0x20dc4288f990e82 0x4ee266889f115a 0x174437a84c90b21 0x1c2438c87d30fc2) (w 0x41147ab823285c3 0x1f4c00a8cb0873b 0x16441778137037e 0x1bd4264866d021a)) (q (w 0x24dc1b385cf077e 0x1f3c2bc84550e82 0x5cc57984cd0cbe 0x5429e83e4877f) (w 0x4dc12381bf0836 0x11543a089371e5a 0x133432f87cf0af2 0x12c17043cf95e6)))) (q (w 0x6cc090811b04f6 0xefc441829f079e 0x15e422a8843073a 0x2bcc4d787cf0ffe) (w 0x8843a0865f2022 0x4ec0b984cd038e 0x235c0e681cb0f7a 0xb862ed804f00da))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17531416866987303042629638),(6,136903090692231),(7,1581239),(12,981848498159411250),(14,118210050842771),(15,70427898954353883036696720),(16,14698537099),(17,6862891436129814577174),(20,93468018196519),(22,8523328107792261324935),(23,8486484176278274039822),(24,1139547609419358381),(25,113811735674913),(27,34155954825249060334985233),(29,515043508537341656271311437958),(30,157240297381920),(31,279801652919526560217677692945),(38,2434168957717639150335546098057248),(39,614088082995276570712923971616),(40,15906488491),(41,8486322022506594091054),(42,4464630028179209642009),(43,1941675),(44,1040449725315358862),(45,8539508527287539113596986302324758),(48,157240296472590),(49,594269254159337085621647835251),(50,981884784526180375),(51,66497856833785376934101137),(53,136901748514982),(54,1761313),(55,43433863675930),(56,9150422813657874776121),(57,1139542659737821329),(58,61964384938171274156474513),(59,16980353052),(61,4401797928711388312316342732701834),(64,118761685901513),(65,139104395845792),(68,9150517401900540690465),(74,79724190720046),(76,96767157788718),(80,544999332492271641),(82,995415378846400626),(83,117659959230615),(84,846820508149126327687409426454),(86,7563957791725995540616),(87,1040455770481967273),(88,842268247806033966),(89,981897980947316763),(90,7969682573058819367055),(93,12482994203),(94,5903665252851260727437),(95,117659958247438),(98,39881525585591116611337161991663337504),(99,981902929958273181),(101,9187514493733734596722),(102,74960485185565614680776737),(105,562985691509030944),(111,75264524642104469267742834),(112,1116979029519302672),(118,113809185431598),(119,136349642858551),(123,8043708236829399711766),(124,614074479148355678970837401648),(125,9150566894760553275417),(126,6752228993240006811762),(129,5903665252851193618569),(133,1085495068377948360),(139,827016490278177945588622549056),(142,7504776310391119793763775733227530),(148,972895731106128019),(150,7932969234394657267856),(155,47834259308566),(156,13577366650333038239821),(157,337594339379275363983559169701241495420944),(158,76171477306276165736333480),(159,1085468127255666827),(160,74961443997391345747755033),(161,106114483224721),(162,963884132261617799),(163,1135012671697158205),(166,1414234190802993194),(169,136901345615986),(175,10552519497145680920590),(176,132504104542361),(179,14631010331),(180,139104395567159),(186,3763581697431596916742),(187,136904768397426),(188,72846304045475188767637681),(191,837760799686606894),(195,105563586428961),(196,119857237680263),(197,1080969475833340048),(198,11807033205447031390240),(199,544759510679549845812714528907),(201,114852565094406978030247963),(202,5608458752491461664792),(203,1121528812326477993),(204,1085488470704095408),(205,118209782112370),(206,16712007884),(207,14496800913),(208,927837190413828118),(209,6899897523071393882256),(210,95667175555098),(212,66498779238556251163148428),(214,6490532023206920968054703158140934),(219,66196658585730722096005262),(220,157232310468630),(221,157232310468622),(222,157232310435854),(223,157231907782670),(231,106113677058071),(232,85772108046369),(233,1441187618644951069),(234,8892366574258851537069),(235,986402130800910489),(236,118761014698141),(238,85772108693537),(246,111234457600773039487164461),(247,222104838832168),(254,31131758528153741401669642),(257,8855274904080005603375),(260,508942495779250208),(262,121509928083591),(263,65894058065325254806978592),(264,9297667955645594591264),(267,1040455773166428295),(268,14315236417676849315872),(272,9150670555078358204602),(281,1116998270905679905),(284,463901001343385614),(285,113259563843727),(287,8154433775207860871318),(290,1139547611030405301),(291,517963990832963606),(292,1139547611030298790),(293,1134986279256711183),(296,11437526309087280939033),(299,114859537981668596111482906),(300,102265051111451),(301,792727004046802990),(302,62870562857093628412641416),(303,517946396499173398),(306,119859250954267),(307,1040432122323795994),(310,71333560143779537324466315),(313,8043343401828873527328),(315,34758794277445106273533967),(316,11142342363015744405542),(324,34458186293667916167774230),(325,777484681836057353645084598322),(327,1288072925882269703),(331,708163969013821061041228300335),(333,684626314036174864),(336,11437499269896189689875),(338,3210026235240592629789),(341,9150449853955188408377),(343,33851841631294956146851856),(344,33852284366665173325643792),(346,97318390079534),(347,76170370253886478483144769),(350,1612416770911297606),(354,1085487367500546072),(355,34759975013195857113907229),(359,1085480772779491361),(362,39880734544378265705939236017780392070),(363,96718677800160054364004384),(364,10469253137),(365,4462605538603907146411177665495180),(368,41210753645754959488409398390444220481),(370,65894058092349051057471520),(372,11437373171306787553299),(377,986407080079843475),(378,10470162465),(380,1080977167783157775),(381,117659958247450),(383,132505044123808),(385,100616522227758),(386,100617327632498),(387,3394610782210772672534),(388,819754100241612915),(389,64987511238522682488291475),(392,517963990765641781),(393,289712425718690018831466881034),(396,127005875388462),(397,12618036865563303231567),(398,932341341542989970),(401,132504104468526),(407,2213875032562933694490),(414,1859771),(421,13872514559911175979096),(425,56829162313820535711506753681273577530),(427,11806208973589042167833),(429,7707625170971705306018316785516572),(430,56826829551951518652948248394123624463),(433,106114751733806),(434,26297162157928486757777430),(435,614090803558139171936910303347),(438,2398342472750273396758),(439,91276150149420264703877134),(442,1414163272303001611),(443,9187564036076602826866),(445,1116976278525190177),(458,12618694462029278437398),(459,9150512885651294593079),(460,508963386433069073),(463,8855301948774091194415),(465,69823140860587848904433696),(469,131954281152545),(472,118211393101981),(473,927847086824210465),(474,6369444173129997105282663248683041),(475,36574175403863393710907425),(476,4237642536536581450522740695042061408007585844),(477,1400655221998616608),(478,132503030833198),(479,33799990982391205256190301784857959994389948751900),(484,846782120142559458392667709515),(486,9150666051479267237934),(487,299616249887921613549110247446),(488,1441187618913452064),(489,968387731620216967),(490,1441187618644951072),(504,4868347819558284376384506373529680),(508,960756330244797690802749276192),(510,12027736552154121953286),(511,777444480735463047443700367400),(512,56221507594033043469500438),(515,824191721117319194),(519,8523377660581765038215),(520,355814610286411801),(521,8523413693231168536710),(522,3539127),(527,1085487369849356321),(528,517290344743233387603466977292448157933625),(529,3991988576411953850705612070411677629077864454),(531,9298280541963484004467),(532,9298127393183109423249),(533,995409880751014030),(535,932341891634405515),(536,35737282281489),(539,136904768676044),(540,1918668573440794230799),(544,2878034390303264292870),(545,3320756248072293531654),(548,708171223601909577270332014624),(550,7600923335263932358715),(552,69822218154075798098108448),(555,124829560836968210466340881),(557,7637672708778065272974),(559,136899936362641),(562,1040432124538388506),(563,74962293196215708481609896),(564,62266542416893019322269718),(565,136903090774173),(566,132503030603822),(568,936862535705043083),(570,12322934004626561294353),(572,623997044287575774020696080499),(573,104584702257691367991533587),(574,27506272508047993652527118),(575,63145956778113885530151118148204986424),(576,1504246261309030414),(577,1504245711217672206),(578,1121528812326428718),(579,7969961829225159319695),(581,96723363845181756778397728),(588,136903493329049),(590,74961296707196870690463759),(591,83571004416057),(592,3099417838839076028432),(595,127006882013353),(597,1035933477075992609),(598,116562259992721),(603,292760367212527630),(604,1121528812594897041),(605,9187564042675820306546),(606,508942495175147534),(607,869290946088640665),(613,8486434621845811880075),(617,26391433527334),(619,869288196302815278),(620,826971452515142071626267508750),(622,1121499123834781831),(623,36574249208860685067837495),(624,117112149532786),(625,8597218666330316988586),(627,105563586494497),(628,981902380739747955),(629,959382729845317782),(630,995415928064835617),(631,981901281160478835),(632,2398324453952643661847),(633,16980582613),(634,127008090284239),(636,869298643676692637),(637,11806425149670160793647),(639,981904030141407347),(643,7674363498653939187745),(644,569518312498405754068289568883),(645,1139547611097391308),(648,4243016879570935824406),(650,73752592536779443454320793),(651,1139543208956854327),(656,1540279456911474758),(657,846820508149536170096974290966),(658,846825948315481241548315213846),(659,1540278906820018198),(661,1121523315238363340),(662,2250764014361141116938),(663,136904701567183),(664,50029926727699),(671,100616656707630),(675,3506368),(676,463918595677175822),(677,127008023109774),(679,6490995069909336106780441988153376),(680,1085485721589391520),(685,7969961764346053001242),(686,34760011924706101771321366),(689,13892821145),(691,50031738748942),(695,2765572827530997993549728895396178982533677062),(697,1558296054712647754),(698,932350687727288353),(699,1558296054712582170),(700,1558295504352788506),(701,75264524637602518908133576),(702,8855202846491604951089),(704,9298276011422801903648),(705,1414166021082071069),(711,3431499767861029175324),(715,8523233532201898729587),(718,8560329705972183711912),(719,9335047882586253582369),(720,136905372205213),(721,8195009662498524279108251458830375),(722,1396163716932059174),(725,995415378376646854),(727,856757874586225719177231654945),(728,471006293541859169428238257925715126272006),(729,7600743172038122463310),(730,10551929466763308433433),(731,14362787863),(732,1532018),(734,14429692049),(735,981870486714064929),(738,64986847178267221757755536),(742,296757131670325757373970461986175050121222),(746,130872677081342682534772758),(747,132506722214096),(750,614090802930859809133275840656),(753,37783396492984790827851801),(756,891425031574052344718489354278),(757,10469515297),(758,1085497268072366281),(760,136905372663977),(763,11142914320168420425742),(764,11437499287489785290790),(768,503638508511097501599067267999990800597032),(769,413),(771,1121523314097201198),(772,15053047625036465766440),(773,43433863675926),(774,132505111232672),(776,7600896313664087523350),(777,537320987417808517285672173590),(779,465553802980603316006865143850115099189280),(781,1121528813870358728),(783,86447494099214436525146126),(784,7505115550092362133623752429551632),(785,4464621029226359218201),(788,9150666051479267508390),(792,846820507706404471567714803734),(796,1085469775314239512),(797,864757652599996448),(798,11806461178467179749408),(801,9187410899393808179233),(803,1657386792527921232),(804,13872496541113814548536),(806,1657386792259289136),(808,9187564043226314358990),(809,569518312461471699435135221875),(811,136903963369553),(812,1085495066498539680),(815,428),(816,65893541556454353273544768),(817,14906009643680916734001),(819,981890284365807643),(821,623994624923087333194286334091),(823,16443531378),(824,136903157883037),(825,106114952986769),(826,134705409581170),(827,1121514517198987417),(828,819740904289173527),(829,113811332997265),(830,1121515067424448672),(831,105562780868657),(832,26296534905575736351072270),(835,9298239912798270644256),(836,977344347165614102),(837,8486466127797655748697),(839,827030392408698227366784401425),(840,931043344219167655751412547668),(841,7504798598752878630140239046606888),(842,1139516820140916889),(843,4611978784842451255321),(844,6774604609574808925587948934668302),(845,104576695600647841765367834),(846,1657439569421631592),(848,981868287690989591),(849,1135043461982617715),(850,1135043461982355571),(851,1396207699544703031),(852,7121163851618144673818),(853,1288072926284922897),(855,8855301942176215465998),(856,37782289463144991978422294),(857,69823804979453883109982376),(858,1693419988130267224),(859,1693419988130267192),(860,1693419988130136120),(863,623996740063354523317495586841),(868,76171182054764001603829825),(871,1794162),(872,37783212025546253091217437),(874,138553096355955),(876,136355549855849),(878,69955653855569445169670854628402978838),(879,118209782341767),(880,1711436585663037500),(881,86447346507247450219020379),(882,5755947167478973161532),(883,8043748803868984664179),(884,1020135437826175645975857856537),(885,120411020042385),(886,106114617417761),(887,309521584070535900715809177632),(889,911198831170329078187952701488),(890,4612231017210795745367),(892,11585118278275161350194),(893,424),(894,12953452689),(896,11806479192865622130720),(897,1558295504352829451),(898,596758433233301089616807788576),(899,96722588789153246367678496),(900,213856219643910),(901,8486466158039661658246),(902,216055242899462),(903,14630215707),(904,218254266155014),(905,213308745809960),(906,132505044336782),(907,222652312666118),(908,224851335921670),(909,1288079526508888075),(910,3449143),(911,3481969),(912,8043645190834743615543),(913,3547451),(914,106114617417881),(915,1085462629361762350),(916,981890281547448353),(917,14698094737),(918,128104447197230),(919,708163969235181989925675720736),(920,777461103686875206525452165166),(921,1121517267924451473),(922,3383583),(924,314458462066773806812717937445901841989654),(925,411078048215947592297046454630857218318378),(926,1441249191900151840),(927,86445058939803186887917590),(928,432),(929,56826413423925238221193362),(930,503638508511097501598698292581171825311783),(931,1040449725315334286),(932,3186983),(933,927847086555775009),(934,3186987),(936,30829305680793252013359110),(937,3285347),(939,2140020494574620327942),(940,10133700622),(941,960732746783178471124440047654),(942,1288077326143430681),(943,856730677555863171585989828686),(944,2147663886),(945,11806425149670160719904),(946,1015922),(947,981870486713802769),(948,3186995),(949,114363102224523),(950,1288129554824822810),(951,100953792421997814362005518),(952,3383607),(954,37783174906860529969905696),(956,3547447),(957,8855301948774091194429),(958,708177872841491424612241301536),(960,105563317993505),(962,13208332681418425950255),(963,932347939015188526),(964,11806479192865622130736),(967,118760746262673),(968,2398346976348357214230),(969,3547457),(971,106114617385105),(972,3318087),(973,27506272503542194532073478),(974,1288108661419540502),(975,37783175123036610887082016),(976,13490135185),(977,3318099),(979,1288077325875019802),(980,96718677764131256539545629),(981,86446092236734625036640282),(982,132504037228577),(983,3481935),(984,3514703),(985,74962293209700666021634190),(986,14564294809),(987,927847086018904097),(988,8154384220769223819403),(989,86446682532540587306393626),(990,9150625511933514039408),(992,1950094376537817120),(993,139104395919520),(994,3514711),(996,35737886392352),(997,62126769504273),(998,1499200),(999,3514715),(1000,117111881179281),(1002,1044962122311065775),(1003,64685206127272410331078795),(1004,32989308665882),(1005,48384350666807),(1006,1824024375511933004),(1009,1116998272919207993),(1010,3449191),(1011,3481959),(1014,4132561606655254822952),(1015,3209985700643714891790),(1016,114363102478407),(1018,12765664862997775466555),(1019,16711393425),(1020,2398328957551801221134),(1021,8523364152535823220878),(1022,8855301950424768381072),(1023,3416435),(1024,3449203),(1027,222654258888719),(1028,76171477306276165937881288),(1030,8486466158589753491595),(1031,1121528814004576413),(1032,76171477306276165937889480),(1033,136903627767968),(1034,132503232192558),(1035,37783396497502685851615297),(1037,563016481593065532),(1038,932347389729431687),(1039,1400667316559282190),(1040,35738154827808),(1041,1135039612819210412),(1042,30790016974870),(1043,420),(1044,1441187618846343197),(1045,4243215057748501389391),(1046,119305132638264),(1049,12765849529276074516567),(1050,927841588460568591),(1059,8486475169637500330190),(1063,837766299258241070),(1067,708177872841491408119566884896),(1079,1040445326731444279),(1084,74961444560407829555708056),(1087,819750799357165583),(1090,8523382168583600005267),(1091,544983387359035417),(1095,1040432130980839450),(1098,76171514199764864320585902),(1099,1950094375933706257),(1104,355820107911782432),(1109,309521584070549423609117614102),(1118,9298194926832661831741),(1121,508950192964624416),(1126,569518312498405754068088193139),(1129,14352854951277199802385),(1130,1121517266447630481),(1133,132505849299097),(1139,136902151053465),(1144,74962293182698311858643142),(1148,72543592907666668718784627),(1151,10551893424772149936153),(1157,139097952149527),(1160,68723839205405),(1162,9187564032779745616045),(1163,8043753311868605218931),(1164,13872496542763753201752),(1165,1035947773545725979),(1166,136905372688544),(1167,292759817054060569),(1168,544999334170386520),(1169,515045623493168444301780860954),(1170,9150666051479267770566),(1171,139104932790485),(1172,837770147146129523),(1173,1918668573440794230794),(1175,1121528813870293106),(1177,69823509831548704830636170),(1178,2398342468350481932302),(1179,3547423),(1180,11142297321521979711530),(1181,11806425149669892284448),(1183,102816619585650),(1184,1116998272918356000),(1185,114363101986887),(1186,96722109214379864847237176),(1187,12282380311),(1188,1288079525166710798),(1190,864735114222420015),(1191,113812742217870),(1192,34456378341592113233592338),(1196,132506722082992),(1197,109962371203209),(1200,136904768675993),(1201,105557143191584),(1202,842267148361449518),(1203,132505648357536),(1204,132504104542368),(1205,132505648308384),(1206,2147696662),(1207,132505043935377),(1208,2250768520160596983833),(1209,102814874558598),(1210,63169731774145141888139278),(1211,93696215596118192817561625),(1213,37783101318056363772248104),(1214,121510733422799),(1215,7896138809287613046923),(1217,139102113759385),(1218,16980353224),(1219,8523377665534265466995),(1220,995413729176305778),(1221,3481903),(1222,120960172171417),(1223,4132561606655254863912),(1224,6369444173129812637842476311650351),(1225,139102114029721),(1226,1288079523153321998),(1227,120960171901081),(1230,45941579469809861215387670),(1231,981898531509198990),(1232,3210102802481504583694),(1233,36573216069578322816008206),(1234,103371201177185291808202822),(1236,113813212102727),(1237,72845455409661261185933454),(1238,10552406893405934149686),(1239,3547439),(1240,1080992018237939880),(1241,869290946961080477),(1242,1139516820342284448),(1244,3416445),(1245,3514655),(1246,136905573982361),(1247,9335169526511208890573),(1248,837766299459616903),(1250,9187460451637516640371),(1251,106114953126063),(1252,76171514109684623221194867),(1253,69823509831548701609443443),(1254,623997044287575771271648575603),(1255,113813212414094),(1256,842273747645841542),(1258,3416411),(1259,1288072925815160849),(1260,1085494516071653490),(1261,9298086840439994327101),(1262,139104932995288),(1263,1441187618913386528),(1264,1288055334098911249),(1265,12886179873),(1267,139102717739165),(1268,1085468127255675049),(1269,6491118808599484406086204083363854),(1270,118209782366232),(1271,58030837683970552075911182),(1272,7674777888649368436870),(1273,1121523315976364201),(1275,7627097171416228316218063256559649),(1276,113813212414112),(1277,1035948325181448397),(1278,1135012669683630113),(1279,126458401448087),(1280,10551947485560401297437),(1281,1040432131049119883),(1282,8486340029205837258813),(1283,864793938631483456),(1284,138548934615101),(1285,13208413754460270542886),(1287,842269899086766219),(1289,76171514195260711850270835),(1291,972895731307700371),(1292,594267440659900176538755268723),(1293,114857140314784724117102651),(1294,1117005966950203407),(1295,1035930179346415643),(1296,9187523502031762809013),(1297,102816619372691),(1298,544997684231733304),(1299,11806208971939372072977),(1300,32989308600349),(1301,1581110),(1302,76171477306276163790143656),(1303,8486484158686758821927),(1304,3039543),(1305,66527433523256),(1308,13577312602188029493265),(1309,1918659564040838266886),(1310,981902925864427635),(1312,105561236906039),(1313,136352327213111),(1314,100615380688935),(1315,2072666),(1316,13651153631026661179442),(1317,837765749099577482),(1318,1116976274834137143),(1319,12765664863547799822362),(1320,9297807598024261525520),(1321,9298262513267900473459),(1322,132505379938511),(1323,1441187618913443865),(1325,1121528813869965426),(1326,76171514195260711783161971),(1327,8486322008206566809616),(1328,103915594293390),(1330,11585073225236054728730),(1331,96768432914478),(1332,463901001410535438),(1333,32989308600346),(1334,1103481976277581939),(1335,27506272499037494252404765),(1336,9298086821201158496334),(1337,120411020452000),(1338,132505916866767),(1339,1080943079768596527),(1340,1135039612752101545),(1342,8486470663288824971407),(1345,931005871798895159290219675704),(1347,517946946456313882),(1348,1080983769819512859),(1349,118211594215559),(1350,9150548945242827260056),(1351,74962256293718162583183475),(1352,69520097640894297032425587),(1353,837770147750289523),(1354,9150670557827942711496),(1355,981902930159935603),(1356,1040455773166362759),(1357,14564384972),(1359,16711885004),(1360,136903627808882),(1361,14832853192),(1363,14228791503),(1367,50031738748950),(1368,837748700830187535),(1369,16174973137),(1370,14497194144),(1371,1117010369090683032),(1373,1040433780786274419),(1374,14765596832),(1375,119310837670039),(1376,50583642456090),(1377,12322933991431280402446),(1379,1288077324331466777),(1380,7626978365443625745080110658355225),(1383,563016481593196636),(1385,136903627784342),(1386,2066283061724913516558),(1387,11806479192865420607517),(1388,9298276019114752237646),(1390,1121528813870252208),(1391,106115489833113),(1392,1135039612819579088),(1393,34759827421229969580310534),(1394,1288061931168702486),(1396,1040449725517127830),(1397,15975173128199684227086),(1398,114363102093451),(1401,517964540790104090),(1402,1085494518957400233),(1403,120960776151197),(1404,1044962120431878259),(1405,136903694655602),(1406,1135041810433212531),(1407,100616656593031),(1408,106115422724249),(1409,4462635249165255837419295248351370),(1410,517946396431958042),(1411,409860005374984217),(1412,463919145969901590),(1413,6420192101313167835270),(1414,50029926785038),(1416,103367400792108542871592982),(1417,1745010702),(1418,12953551001),(1419,48384350666774),(1420,8486475169637500305608),(1421,8486466158589753508040),(1422,16712106199),(1423,136903963369680),(1424,1035928531555958952),(1425,981899081869263046),(1426,15906570445),(1427,13208413754460270772294),(1428,132504104468625),(1429,1121516718302814411),(1430,1121523315305250988),(1431,1121528813870030962),(1432,8560329705974331457736),(1433,1135044010865754227),(1434,1139547611097530599),(1435,981904029939548275),(1436,63779392602162),(1437,1558296054712582203),(1438,9187514494833246453960),(1439,1103501769634365555),(1442,10552519497145680920598),(1443,1288072926284955665),(1444,96718234826095207838384153),(1445,35738154893344),(1447,1842040971433844776),(1448,950359589014364275),(1449,26297235985448724523532298),(1450,13872514559911175979064),(1453,120410483171473),(1454,13758603409),(1455,544971292731113504),(1457,14564384792),(1458,120410483466397),(1459,9150404799259365212192),(1462,7932924208295196278922),(1474,626472924402985975673557475504),(1476,1504253408134668358),(1477,792727003308638254),(1481,225331384385924658206408327174),(1485,74962256293718160435380270),(1486,106114617442449),(1487,1135039612752470235),(1488,8855306445777454497936),(1490,1085473625619144864),(1494,1558314196654506013),(1498,9298244508217119465614),(1504,1288079524898250777),(1506,1085495067505336465),(1507,972895730301067417),(1509,138554640228553),(1517,127008761258150),(1519,1445703312900284454),(1520,968358042658750598),(1521,118207768879242),(1522,132505916833952),(1523,96718677800186443045756969),(1524,4612194960923368480800),(1525,225331384385924658206475477010),(1526,11437526309087952166950),(1528,37783396483980339681173563),(1530,132505916858528),(1533,9664208929),(1534,127005875372078),(1535,1540294300318351379),(1536,9187564032779745624237),(1537,136903762043084),(1538,1121523315976560841),(1539,8560329705974532849870),(1540,136905372786904),(1541,136905372664009),(1543,11806479192865622065184),(1544,139104932921525),(1546,842273746773524627),(1547,1612416766616059942),(1548,108208048433055081739894822),(1550,139104932995265),(1551,136903627743435),(1555,4464621008333423632416),(1560,1044962122311327951),(1562,8486479672687237652682),(1564,136903090479249),(1566,113809252556943),(1567,9187564044322335940742),(1569,136904768684149),(1573,14020088512500852293692),(1576,1288077325875019790),(1579,127006881923177),(1580,76171477306276164662591656),(1582,508942496047685664),(1583,13651725588179337232434),(1586,10551947485560669921312),(1589,1135039612819472587),(1592,136905372786903),(1593,1040455772629557383),(1597,1040449725315375251),(1599,100067437764751),(1600,136905574113449),(1601,1067467474789310662),(1602,1085494515534741673),(1603,12618090910408166268950),(1604,968382784086392978),(1606,6863013053119621095596),(1607,119861331747017),(1608,972891882144399517),(1609,10552519497144875737120),(1610,139104932790453),(1611,139104932724896),(1613,132504104632480),(1617,1121528813870399686),(1619,1139543211574493391),(1629,118210788794518),(1631,9297978754048064987190),(1632,86446239720610822038487062),(1635,103916399558813),(1636,224854087524358),(1637,11806479223652350337056),(1639,1747432393037717551),(1640,222657211752454),(1641,14832697501),(1642,118761216082077),(1643,1819489987075645487),(1645,932356186829086859),(1647,8486322025257252274310),(1650,9150512907648506642489),(1651,120960171901073),(1652,106114214789265),(1653,106115557032093),(1658,1040428282691272873),(1659,106115557187752),(1661,544755278406032920444406988938),(1663,1040448076048335047),(1664,10403111055),(1666,15975704609030874193934),(1667,113811198722191),(1668,972895730300936330),(1669,9335169526511208620205),(1672,86446239810705904330080278),(1673,130304208887976),(1676,127005875363990),(1680,1040455773166624934),(1681,69823804979453883109982342),(1682,576949579437753854169768378502),(1687,11437499272096421175334),(1689,8855486620552029077654),(1691,127008760782983),(1695,17833574512392270791196678),(1696,1135039611141693582),(1697,1121528813870399654),(1698,118761148645533),(1699,106115557130385),(1701,1540297598853333017),(1704,1121517268058628256),(1706,1859699),(1707,1049465171377447046),(1708,136904030486741),(1709,1035947225669755014),(1711,1540279456911474743),(1713,113259361722383),(1718,927843788289327131),(1719,1080966175620202523),(1721,927847080649941007),(1723,164378196393990),(1725,10805714968),(1728,102815948431406),(1730,132506722140336),(1731,127558852501670),(1732,111225640025577860217970735),(1733,9187577554024525258919),(1735,10200997911),(1736,11437665936069160796215),(1738,9298140916629864972444),(1739,1121514518407086261),(1740,98967926169768),(1741,56826413423925238221193367),(1742,72846267115957694573904048),(1743,106115422920864),(1745,842269348727054478),(1746,58337570675922776699854991),(1748,118209782390931),(1751,10738180185),(1754,14228791441),(1756,72844680538322124993282214),(1759,1121530463741853863),(1762,837766299459616934),(1763,13577348635934797389872),(1767,132505916866772),(1771,1121523315976298665),(1773,1288061931168702478),(1776,569519219266552935536223912070),(1778,9150422813659485626426),(1781,106114617516192),(1782,100617059221639),(1783,1080981022584717456),(1789,9187564042676088807631),(1793,117657945956491),(1796,8523382168583599734931),(1798,132505177284623),(1802,1135044011469701289),(1803,132504104607790),(1805,8486322025807343861928),(1806,837769596718465051),(1807,1121528813870252205),(1808,9187564042676088733903),(1812,106114214731921),(1814,225331384349031170059056332806),(1821,13208337187767973437478),(1822,96768767614991),(1825,9298194954321929101383),(1826,69521204589668203077222534),(1827,74962293209700666021634215),(1830,569518312424582741825109966982),(1836,136904768463029),(1837,75264635322563960971206798),(1842,9298122849998177460310),(1845,7600851288121161212048),(1847,8892267494516890919078),(1848,132504104591520),(1849,4612208486017445404701),(1850,128103306305670),(1853,6936818040514165268627),(1855,118209782366361),(1857,932351236476379278),(1861,842273747646120104),(1866,9150404784419448447030),(1872,1085463728873414798),(1873,16712007833),(1877,113812406673550),(1878,127005875372207),(1879,103367622207080622914215958),(1880,16711819465),(1885,846779546565165203),(1888,12953444497),(1890,1040437628540108969),(1891,8080516174183870578843),(1892,981898531508961418),(1895,62476251402708055010567876863376916520),(1896,12953452697),(1897,11437499272096421175318),(1899,842273747377504394),(1900,1121528813870244013),(1901,8486430115490425069607),(1904,119857236893723),(1906,12765664862997775466522),(1912,102262299353139),(1913,117659959230487),(1914,544755279439118145865691332752),(1917,963872585039691799),(1919,9664061455),(1920,1396163716999208998),(1922,12953329688),(1923,132503030800430),(1924,6125438744705404038538038238920710),(1933,11807051219837286547504),(1936,1035911484024561697),(1938,12322888959833724805134),(1939,8744693534779314937998),(1940,93469830922286),(1942,1288072927291588630),(1945,74962256293718159898493070),(1948,106114684551229),(1951,1085497266461343889),(1953,16174522521),(1956,136905574195431),(1957,16712106137),(1960,132506990280849),(1961,118761148645521),(1963,10537345169),(1964,13577312602188029632529),(1965,1396207697397170198),(1966,127005875298350),(1969,118761484189841),(1970,213858702778378),(1973,120960776306895),(1974,136905372541104),(1977,136905372696736),(1978,14765203601),(1980,13872496542763753201720),(1981,2176950012070290743302),(1984,136904030511321),(1987,1121517817142968477),(1988,136903157612701),(1989,9335174032310597722319),(1991,132505916383377),(1992,120960172171409),(1993,132505983983792),(1995,132506722099376),(1996,16979796113),(2002,1040445325121503367),(2007,12282282007),(2013,100063678832697),(2014,19646963250823611354791942),(2015,932341891634348167),(2016,96768164479022),(2017,3288653839),(2018,12214525975),(2019,96768433111086),(2022,195614173428622344027323498511),(2023,13824811023),(2024,27203745788116975902408719),(2025,1121528813870096557),(2026,932341341542989959),(2029,1288108114348269600),(2030,132504104697902),(2032,10552240221737351307296),(2033,106114953125934),(2037,136343804387383),(2039,1121528812259319953),(2041,1040432130646196270),(2047,1080943082922696719),(2052,9187514494833112236232),(2054,1080983767806246939),(2055,16711999689),(2056,3408064),(2057,85766269542459),(2058,981890282352754721),(2059,15975704552955713871886),(2061,2072690),(2066,138548934844507),(2067,1288147144863383566),(2068,14361747479),(2072,10469728283),(2076,10201727009),(2078,104580127014836859749089308),(2080,9150269686871960772624),(2081,131945757810735),(2082,1116998271174115361),(2083,9150512902143969075257),(2084,111829881506892948957519927),(2087,139101912785034),(2088,2914878330061172637728),(2091,93469629595694),(2096,86447494243346117275418638),(2097,139102180843673),(2099,927843781712404495),(2102,837755302261776400),(2109,1117012566838542363),(2112,10201260055),(2113,981868291314892833),(2116,465519862336850895076083253388),(2117,136902620717201),(2118,119854485659731),(2119,132504104444049),(2121,139104932716704),(2122,139104932733135),(2124,1135026965348057115),(2125,1121523315305406631),(2126,72846304009446391815987376),(2134,136903694917843),(2149,1135039612752240809),(2159,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe763948f5710b1 0x72c17083e5a02a 0xf1c41242e1809e 0x5cc225c2eb150e) (w 0x48c0e581cd0276 0x97a264c06d11ae 0x132445188e906a2 0x1ef417088930246)) (q (w 0x13c03688d70bb6 0x9ec025844085c3 0xf3c0d981210236 0xefc22a8883053e) (w 0x26bc3e787ff0af2 0x1d0432f901115e6 0x235c26681c70bb6 0xd449243bf80da))) (q (q (w 0x173c05e83ef019e 0x2c37a81270a0e 0x3e6433d8097115e 0x2144258845b005a) (w 0x235c0e088ad106e 0x141a016c03300da 0xefc42484b10fe2 0x197c3e785790876)) (q (w 0x1b446b84cd08ee 0xb8447b802d02e6 0x88402781cd0396 0x20dc7ab8850805b) (w 0x3b4c5188620806b 0x7043c080cd1306 0x224c175806d11ae 0x14ec2028c90817b)))) (q (q (q (w 0x12c404d89230922 0x5cc2888883017a 0x224c0918875006a 0x235c0e084cd005a) (w 0x1b40e581c7039a 0x72c1f282e1009e 0x1192016c8b9009e 0x1cc6b1404f8176)) (q (w 0xe2c22688d11106 0x1c1c2b38451111e 0x1e4c027889f0166 0x13e11087bd0e82) (w 0x238a05dc073107d 0x242c245404f809e 0x24447d856f1126 0x1c6c4538567155e))) (q (q (w 0x2f63a089370f26 0x2514475838b0175 0xd4416b863d0f96 0x1e4c45188e91122) (w 0x8843de804f0e82 0x1f2c7cc883a8177 0x2f4672820f0a9e 0x13c3a087930176)) (q (w 0x11443b2404f8f7a 0xb6471802d114e 0x16449980090269 0x19fc04d840f0e8e) (w 0x1f410487f91106 0x5cc205854b1f76 0x1cc33f83d480b3 0x21d447e838b0f16))))) (q (q (q (q (w 0xa9435887910e6a 0x3eec449812318ca 0x1ef447d805911ae 0x13c11088a702e6) (w 0xb645c88e3005a 0x13e5fd8f5710b9 0xb601681cb13c6 0x1662a0853d0941)) (q (w 0x20dc428809b08b5 0xb601688b88177 0x2f6103804704fd 0x1d8415182a91f99) (w 0xfbc4a640cda0a2 0x21541b08680819f 0xa7449a886d1e86 0x49e70684c11076))) (q (q (w 0x172209ac2ed1fa1 0x81e0e087ad0982 0x187a110c2e71d9d 0x23ec40d88d10126) (w 0x26ec1498ead1106 0xa960a3865f1042 0x122a16bc6cb0059 0x180c3c5802d0d96)) (q (w 0x84442800a85c3 0x24a400542e798e6 0x20a2109c213077f 0x1e2c0b18391065e) (w 0x47c0de43e58c06 0xdc61b88338881f 0x220c38b81110c15 0x34c1498ead0cc6)))) (q (q (q (w 0x1b2c431890906ae 0x5bc0b5887b1e86 0x22b4467846502c6 0xa921abc6030f16) (w 0xa9601685870b32 0x170c29984db1565 0x220a220c555025e 0x6f4706800b1406)) (q (w 0x373c26d8533021a 0x2b22179c5c305e6 0x2fd4179853b0b82 0x21741b087c90526) (w 0x1e2c6aa82170882 0x197c4dd86031016 0x38343d98882842f 0x49c44142f380fa))) (q (q (w 0x43428e8d190902 0x195445382f30ec2 0x14ec2e184950c9e 0x21f2093c65f0f62) (w 0x21942328f4302c6 0xd843428ad9115e 0x202c0938a330d6a 0x235c59885fd0c06)) (q (w 0xb5c5e582a5042e 0x49e0168d5506ae 0x85e45490670979 0x6f430885bd1ac5) (w 0x358a152c65f1376 0x26ec0de86110dd6 0x2fa446842f38cbe 0x27aa17cc2f90126)))))) (q (q (q (q (q (w 0xb5c17c81bb2086 0x49c1b38883042e 0x1d043c589bb135e 0x22e46aa86030cbe) (w 0x81a093c02d0d9e 0x3f3c2fb4357973e 0x18a2220c741135e 0x220c22081f91576)) (q (w 0xd5c45c8d5506ce 0x1b3c093802d0d96 0x841094127805a 0x49c0168d5518e6) (w 0x15a458587148883 0x111601083eb088a 0x23ec47e83610ddd 0x11143da885d114e))) (q (q (w 0x35541738c730882 0x29d429d84af0b92 0xb416b8bcb1546 0x312220c8b9024e) (w 0x12c45ad42118422 0xb5c62e81470422 0xd9c441802d11ee 0x22e422081271aaa)) (q (w 0x172425888428423 0x7040198599039a 0x49c01682111172 0x227a093c02d0d9e) (w 0x20943b0896d026a 0xb8209ac19104be 0x2b944354211824e 0x1e2c405847e84bf)))) (q (q (q (w 0x1dc434283931372 0x229c76988fd0ee6 0x48c7f588f711f6 0x49c449806d11ae) (w 0xb410886cb06ae 0xb601686cf1172 0x7042b18ce70f01 0x8466f68882824f)) (q (w 0x2d2a16bc3911451 0x39fc46b42e19486 0x21cc7a1885a86af 0x1c5c03f81ba86cf) (w 0x234c088810f035a 0x1fe0f78713055e 0x3d0c04386cb02bd 0x100c57988d6821f))) (q (q (w 0x26142d5887104ca 0x1ed453a8ca70b0e 0x43c43684af137e 0x43e7a18f991062) (w 0xb432f89bb10ba 0x6b67cc88308223 0xe44088c3610221 0x13040c780a2855f)) (q (w 0x15c32e8f97051a 0xfa408386cb0c4e 0x18cc0f985a70332 0x32344e08dc51c8e) (w 0x1c746c888751126 0x342c3e48293104e 0x41e32f89bb021e 0x21d42d38f8f1085))))) (q (q (q (q (w 0x1f240838883053a 0x23ec1c58391055e 0x28ea083c8a7005a 0x934021801105de) (w 0xb5c5728ddb0b06 0x1c8c32f89bb10ea 0xd7c1ac88210e82 0x644088410f9696)) (q (w 0x229c0838b4b021e 0x6b2083c8fd11f6 0x376a087c77b0f96 0x197c4dd82d70872) (w 0x63e315869c8223 0x3e642b181730f75 0xfc457941ad91c2 0xabe54488e50ac6))) (q (q (w 0x6b415785ff0c99 0x125429d855511ae 0x76c83186cb0b8e 0xf1442e88750b4e) (w 0x26ec30187f306c2 0x1fa177c3910cbe 0x1cc53b8845054e 0x1cc420407f90be)) (q (w 0x170c0c786f680e7 0x28947bc853b0d06 0x1fc3e580730bfe 0x1fcc3c588750b4e) (w 0x197c4dd86031016 0xe3c1c683910716 0x235a039c2ef0f92 0x14ec2aa8a25055e)))) (q (q (q (w 0x1b2c2e38495035a 0x43c2d381db20c6 0x26ec1c882ef00e6 0x5cc20340738cbe) (w 0x1cc31e8893148e 0x1e2c08388fb114e 0x1ce47e802d0c06 0x263a03fc55511ad)) (q (w 0x8941ac86e108ba 0x34c5a5881b1032 0xe4c342863f0c06 0x41e03988fb114e) (w 0x13145058a451491 0x4bc5e3853307de 0x18bc0f787dd11ae 0xaac038835f0c5a))) (q (q (w 0x200435b88171996 0x14ec3c5880b0fca 0x248430188270bfe 0x1c634288a51152) (w 0x1ad416f87dd06ad 0x2fa432081ef07fe 0x43e12a839311de 0x13f416f8ecf06ad)) (q (w 0x1fb45f4891907fe 0x1c8c4058893021e 0xd641a882250e82 0x95440d845d1696) (w 0xe4c30188190dc2 0x217406988fb0d0a 0x1c41c98b4b06c2 0x1cc016810711f6))))))) (q (q (q (q (q (q (w 0x159c45a40719172 0x41e52a849080e7 0x406a087c12306d9 0x220a0c7c8fd00e2) (w 0x30f422d41ad903a 0x76c54480fd056e 0x202438a40fd9e86 0x2a2408182b684ab)) (q (w 0x3d0c0ed815502b2 0x216409782650aaa 0x5cc4748b4b06c2 0xe4c20383930dae) (w 0x952081c18f114e 0x2a2212ac4af1a82 0x4847bd8f430546 0x99406982250512))) (q (q (w 0xd8442c8ccb11c2 0x5cc301878b0e02 0xa2407e80b28513 0x5cc474836110b2) (w 0x180c3c5870104ca 0x229c1c984070dae 0x1c4016810311ae 0x63c36b8581031e)) (q (w 0x1c2466b821881fb 0x1e2c665808b100e 0x12422141038c06 0x126792848308a6) (w 0x1c607e80710d9d 0x22e207ec2c31e7d 0x4842d8407180e2 0x20ac1fa847b1622)))) (q (q (q (w 0x1f3c3e287b11376 0x2c44474418f8cbe 0xe4c1ad421991e6 0x14f448d8b111146) (w 0x279c84c82190a82 0x99405980a90a76 0x71c46b81c1035e 0x197c3e286031032)) (q (w 0x6cc4ba428980da 0x11ec415850709fa 0x233c1fa8af31622 0x26ec46b88f311d2) (w 0x1b432f87cf0f8a 0xaae01688ec854f 0x1504157c53d0841 0x23ac34289211ef2))) (q (q (w 0x1ca442c88e51f32 0x235c155818f083e 0x206440587f30396 0xa24153806d0c06) (w 0x88215bc02d00e2 0x16242ff881717ce 0x232c53888d11492 0xb3c7cc84cd15e6)) (q (w 0x1edc44f88c5118e 0xa2415382b70e96 0x180c405878b11ae 0x1c403688271002) (w 0x178437a4221805a 0xa7c84c850704fa 0x22a44418f990962 0x2ec41b88511146))))) (q (q (q (q (w 0x1b446b81c10c72 0x9940d881cb039a 0x27dc31680588513 0xe4c34286e11242) (w 0x3e642ff909900b3 0x107c394885911ca 0x246c83d828902e6 0x1fcc0e581cd11ae)) (q (w 0x26bc30188191016 0x1c4036802d0e82 0x8ca144c22108ee 0x3c8215bd0450ac6) (w 0x12ac43982c39eae 0x49c0e842ef838e 0x2bcc2c381c1132e 0x23aa0e8c06d11ae))) (q (q (w 0x23947cc85ff00b2 0x228c20f872910b2 0xa2415b82ef03a2 0x202c40c822108ee) (w 0x1b446b86030fe6 0x1c40e581cd005a 0x2c242a0879a80b3 0x15240d98091011a)) (q (w 0x74603688d70af2 0xc6c09b854117d5 0x162c2c481d10ada 0x1f3c4dd87c508f6) (w 0x1b446b83f50cbe 0x10f43ee86908443 0x202c5608577098e 0x1f7c32f87cf0c06)))) (q (q (q (w 0xf22144c753100a 0xa245c481d10fba 0x1f3c3e287b10fbe 0x1b446b83f50cbe) (w 0x124403e81be83a3 0x282a144c3ef0a3e 0x14640df879b0026 0x371a15bc51b0a82)) (q (w 0x246451286db0796 0x235c2a083b685df 0x1a3423f431b80da 0xb0c255435786b2) (w 0xb0e03889e3005a 0xfd42a485710a4d 0x18bc1ac81fc86b7 0xa7c6c4827d01f2))) (q (q (w 0xd6c05980bb1106 0x22a47cc85ff2132 0x5b431c883710a2 0x6bc0d8817302e2) (w 0x72c0e688d70382 0x180c3f982c313c6 0x1d044d7865f0f8a 0x2ee47d807100da)) (q (w 0x6cc09084231e49 0x197c3d88b09087e 0x235c26788270fca 0x30d416740f980da) (w 0x2b042bb843b01f2 0x3e3c2e585870a76 0x278c0e087ad0982 0x6be036865f0f9e)))))) (q (q (q (q (q (w 0x20dc4288f99115d 0x28941e5864c8367 0x279c2e4853b092a 0xd7e2ff81c10b4e) (w 0x390c59381d10ba5 0xeac2ff835f11a2 0x1fcc4f1806d11ae 0x74641387e50c06)) (q (w 0xb0c05d81af0755 0xdb6016807100b2 0x4e421f82b701f1 0x180c3f9806d11ae) (w 0x209c3f285ff1376 0x197c3e785771582 0x1edc7ab87aa81f3 0x197c4dd89e301f2))) (q (q (w 0x23ec05d81af03a2 0x1c403680590586 0xee207cc36d005a 0x227c2a0839306ae) (w 0x162c2c4822105de 0x1fcc3c588d701f2 0x74430188191016 0xdb402c80bb035e)) (q (w 0x1c403682c311f6 0xd7c47e40f9805a 0x180c3f989e30756 0xb0c47d80bb035e) (w 0x746016807100b2 0xfcc2a087db12a1 0x1be45f8825706ae 0x133c01a839317ce)))) (q (q (q (w 0x2064405878b1582 0xd63a087230c06 0x128432386db13ed 0x162c2c482ef0a82) (w 0x72c0e688d7006a 0x1b4301880b0fe6 0x74447b85ff08ee 0x23ec05d81af01f2)) (q (w 0x1c4161805913c6 0x13f41774035805a 0xc6c09c8bf10b1e 0x17fc301880b0fe6) (w 0x72c01a839c80b3 0x8ca01ac07113c6 0x3d5c43240bb81c2 0x7344f186cb1096))) (q (q (w 0x38603880350396 0x71c43a81cd0175 0xabc49040bb80e2 0x1fcc4548a830636) (w 0x235c30188191016 0x16447b40f980da 0x1664103856b01f2 0xd403881c710ea)) (q (w 0x2ec0708685005a 0x14f44bd402d8556 0x248440b83590a82 0x227c5f385ff1ef2) (w 0x1a14155802d1196 0x180c405878b11ae 0x21d42cc820700da 0x38401a8071038e))))) (q (q (q (q (w 0x49c01a86cf0176 0x1c40e388750b32 0x7da016c8b9006a 0x17c406f40359822) (w 0x1c66aa87d480b3 0x232205dcc950b2d 0xf5206fc29f1142 0x103a070c34d0552)) (q (w 0x24540fb40f98122 0x15c32d4139832e 0x6be5108b32832f 0x23da0e8c293084d) (w 0x153458c4207897a 0x155c605422189b6 0x95e3ba88fc8467 0x21746c88b0701f5))) (q (q (w 0xaae413871d0aaa 0x171c57b81cf1689 0xade4c38985055f 0x228c4eb8617106d) (w 0xaac42e8d8f115a 0x1f144dd82b70aaa 0x140c2d642c38cbe 0x14cc2e38ab5018e)) (q (w 0x31a177c10d039e 0xbbc5a281e103b2 0xaac35f885c818f 0x26ec063853b0aaa) (w 0xaac44f41d98cbe 0x26ec0ec82b70586 0x3b0407b41d98cbe 0x20dc344819e8557)))) (q (q (q (w 0x220c35582ab1146 0x1e9c6888b450166 0x26ec0ec88d70246 0x76600788930cbe) (w 0x20da161c5bd01ed 0x220c0f082c3173a 0x363c47f89d7168a 0xabc2aa885d041e)) (q (w 0x294007865f1376 0x3dc41b41d983b2 0x7843558883173a 0xb0e13280b31a22) (w 0x48c32f896d1376 0x3c44981d911ae 0x171c2048aa283b3 0x4340e78d8f1976))) (q (q (w 0xd5e11187508637 0x3b4c19c808d02d6 0xc6c152876112da 0x209c38e82eb0bb6) (w 0x23632f89bb01f2 0x275c4418ec12081 0x21746c78d910822 0x26ec0ec808d0aaa)) (q (w 0xd7e413871d0cbe 0x25b46b6859915ed 0xe5c6c8436d8636 0x1c741af836d0aaa) (w 0x20da1afc1d9104e 0x220c043839d9d82 0xeae44f82a50ec2 0xede1af81d90636)))))))) (q (q (q (q (q (q (q (w 0xedc2aa8d8f0755 0x1cac1cb435f86be 0x1d3c102860b1ac6 0x17e400982230e1a) (w 0x25b438e804102d6 0xbac41288270ec2 0x379402a42058246 0x21c41b872b10a2)) (q (w 0x227c45681230ec2 0x176c1af88d7040a 0x1e3c551420583b2 0x814449435f8b8e) (w 0x7a41af4205801e 0x76410286ce86bf 0x154c15b80c683b3 0xaac22f8836840b))) (q (q (w 0x2cc0f088830d56 0x48c3d38b451a22 0x197c4dd820511ae 0x31a102ca2b03b2) (w 0x1e9a063c5532036 0x31c46b81230586 0x8140ec865f1376 0x1b3c063c00f1126)) (q (w 0xdb404683aa840b 0x31c0ec85530636 0x1584845408d840a 0xaae17986111ac6) (w 0x1c7417587390bf1 0x355446b8123104e 0x227c355839c856f 0x31441558883056e)))) (q (q (q (w 0x26ec04688d70246 0x81406381d90cbe 0xce2046c00f1126 0xbac769816b06ae) (w 0x26ec1d8815e818f 0x235c3a3807d0cbe 0x766046810d0246 0x2c102cd551a6d)) (q (w 0x1d1c0ec80211c12 0x234086812311ae 0x154063885083b3 0x3514292853b002a) (w 0x197c3e281e10ac6 0x99402088270e3a 0xfbc4a74015a0f6 0x542b18cc10a4a))) (q (q (w 0x1f4132854b11ae 0x1d844b689bb0f8a 0x76404685db0cbe 0x1d8403e854a802b) (w 0x10aa15bc08d0557 0x21440f3899712fa 0xbac0fc88ad04a2 0x1c7403e84011496)) (q (w 0x235c01088270ec2 0x76400a82b7011a 0x29cc0f3849c8587 0x210a179c53b06be) (w 0xbcc18dc86f129e 0x2343b0807d010a 0x220c0ec8015056e 0x252442840158586))))) (q (q (q (q (w 0x1d1c2ac807d00ca 0x48c08988d709ea 0x11ac5a242b7821a 0x26ec046800f056e) (w 0x1fea15bc0150cbe 0x1002161c4f50a9a 0x3e4401188831de2 0x3014010846b1546)) (q (w 0x540ec82b71aaa 0x79c5394015811a 0x5600a8a2a83b3 0x315c51942b78d9e) (w 0x9441aa886f03f2 0x9942b188590a8a 0x23a4413896d0e3a 0x48c15b808d155e))) (q (q (w 0x942179ca2b11ae 0x379444380a10626 0x10412c856310a2 0x209c3b0896d0e3a) (w 0x48c17988ad1146 0x28ac00a808d11ae 0x44c5b14015856e 0x28ac15584f504b3)) (q (w 0x99200ac08d002a 0x235c091896d08d6 0xadc00a8a2b011a 0xaac29780148557) (w 0x79c46d4015811a 0xaae2d988ce811b 0x12bc7a181e110f1 0x96612c82ee856f)))) (q (q (q (w 0x17ec539853b10dd 0x35540e085f903f2 0x1b446b88270e3a 0x229c00780151126) (w 0x17e40fc85fa85df 0x423409b42f39aaa 0x235c09183ef0627 0xd56007889300da)) (q (w 0x9941abc53b1a89 0x22b445183cf048e 0x1c74177835505e6 0x48c0e085db104e) (w 0x1b446b800f1126 0x3542179c883002a 0x7048078a731546 0x21a21aac2f3002a))) (q (q (w 0x9dc45188af0d36 0x48c32f8b130f9e 0xd54849846b04ca 0x235c0e0888305e6) (w 0x3c00a889300da 0xbce04d8e8284ef 0x420c41f856305b1 0xc54127892a85b3)) (q (w 0xde43fa80450446 0x27540df8ed314ca 0x1efc49b87790e46 0x14ec3098c870f8e) (w 0xbac03688d70246 0x3512022c1731126 0x137c04441bf8382 0x1142e381bf0b0e)))))) (q (q (q (q (q (w 0x224c03688d70382 0x21a2044c26f001e 0x7240e288510ac6 0x22416c4355906e) (w 0x9dc179835505de 0x1d9a044c0150382 0x27221b6c83f08d6 0x1142e381bf0b3e)) (q (w 0xbcc1aa808906da 0x70413b826f05de 0x9ea022c015001e 0x2263a089af1a7e) (w 0xa4c138814d07b1 0x174418b8668829b 0x33243f0814d0112 0x1c8c2fc81ff03f6))) (q (q (w 0x6c40b5871d1002 0x11a44138741104a 0x48c0e085db05d6 0x1b446b800f1126) (w 0x2142044c045002a 0xd7c395853b00aa 0x3c449806d11ae 0x17f41f78af8837f)) (q (w 0x9f451c8ac303f2 0x6fc0fdc203106e 0x22483388a9113e 0x197c3d886030fe6) (w 0x11400a8741135e 0x14f434c813a837f 0x228c1238eaf02da 0x197c3d887c5037e)))) (q (q (q (w 0x224c09185db08d2 0x5403688d7001e 0x11483388a9113e 0x235209dc089115a) (w 0x22a20dfc35f1f02 0x6fc13241fb83f6 0x1ec44d781fb08be 0x180c32f87410fe6)) (q (w 0x227c833813b08d2 0x224c09181c10112 0x5403688d7001e 0x33ac4364089808a) (w 0x14ec2e584950902 0xf7400d82b9162e 0x5bc2fc80c707c2 0x1ec438e81b102c6))) (q (q (w 0x70432f88270d52 0x220c03688d70246 0x130a00dc00f1126 0x6a063c5c9157a) (w 0x22402280150bb6 0x214425f88688037 0x1160e081c9038a 0x224441801b073a)) (q (w 0x1f842d1401b802a 0x5ac66482370e2e 0xbac543837506e6 0x1d0439188271002) (w 0x6c41b7408983fe 0x7040a680890a22 0x20943a08723135e 0x1c742fc82eb0246))))) (q (q (q (q (w 0x224c03688d7104e 0xb041454089801e 0x7e4044813b9106 0x1d0438e87230bf2) (w 0x1b446b81c1104e 0x176c007889305d6 0x2d6a0a6c01b002a 0x70c41b88690982)) (q (w 0x5ae04688510392 0x334c45783f70b99 0x25ac2e387c3113e 0x4dc29d841b12ce) (w 0x48c0e085db048e 0x228c266800f1126 0x235c0a6801b02d6 0x2c8a00dc01500da))) (q (q (w 0x5362598f3f1906 0xc6c421853b1ea5 0x1c3c589807d010a 0x235c44981230382) (w 0x54367888300da 0x1b3a0b7c00f0036 0x3cb4464401b8036 0x197c4dd81230e1e)) (q (w 0x6c0dfc06d11ae 0x54449888302de 0x70427c401b801e 0x7265ce82f482df) (w 0x7ee00a81c1097e 0x772101c6ed0029 0x6c0fd8203173a 0x5645380150382)))) (q (q (q (w 0x224c04482010bf1 0x6e007806d11ae 0xce200fc01f12c1 0x8e2044c60b1db6) (w 0x29aa0fdc20106e2 0x80e14682351e72 0x26e259809b1355 0x1c743b08e3d0671)) (q (w 0x9343ab4271904e 0x6d411c8a69008e 0x7a08fc119023e 0x365200fc7970ab2) (w 0x1554539823f847e 0x235c4c98563131a 0x4340918d8f039e 0x9ee007888904ef))) (q (q (w 0x41ec42c81410c45 0x25b45578a891236 0x235c2aa81d88283 0x5620ecc1231b1e) (w 0x172c55a84c30866 0x73c46b872b0aaa 0x56608681231b1e 0x78443686ab1061)) (q (w 0x8d41b9838b07ba 0xce415f81f90522 0x197c4dd82eb04e2 0x1d0439188270e3a) (w 0x1d8403e896d02c6 0xe5c155864884e3 0xa2e46588c7119e 0x11d429d835f106d))))))) (q (q (q (q (q (q (w 0x2294454889f1612 0x1ec444988d70246 0x54007806d0cbe 0x228c588889e851b) (w 0x7e409d4291914a 0x1de439185f90036 0x1b446b81c10e82 0x4ee007889305d6)) (q (w 0x2cea022c045106d 0x161c1478ac11c5a 0x31c0b9847b0832 0x2adc841828b0bba) (w 0x1b446b81230382 0x197c3e787c51376 0x20da147c6031016 0xde452889f006e))) (q (q (w 0x14344b6815d19f5 0xbcc13b84a305df 0x17242e38aa70042 0x1b3a18bc1e10b32) (w 0xc5c138c15904e2 0xc5e453800f1126 0x1b3a18dc1e905e5 0x9dc200835585d6)) (q (w 0x229c00788930042 0xd7c13888a686bf 0x376c760883484e3 0xc5c1af827110ce) (w 0x3c32f89bb114e 0x14340b78ef484e3 0x17240ee8aa71366 0x29cc4fd84ed0f6a)))) (q (q (q (w 0x5be03681c10636 0x1614367815d0d51 0x131476080c708c2 0x171c2e4853b1abe) (w 0x722063c65f0f8a 0x5bc14680c70b32 0x70403688d71126 0x31e00a800f04e2)) (q (w 0x3e4455b82ef0ad1 0x35141d881d9157a 0x7842cc81d708d6 0x5be010800f1126) (w 0x1d84011807d1d05 0x75e0ec88928393 0x7260b7800f0392 0x7240f481d70045))) (q (q (w 0x31c441800f02de 0x7ec4bb88508393 0xa2403e88fb143e 0x40e4258894f16b6) (w 0x2a7c3ed8d5f07de 0x27ec091853b0f6a 0x1b446b889314e6 0x1f144dd81c90382)) (q (w 0x3c3a087790cbe 0x7260638883002a 0x1d84044835520cd 0x3c3a0877902b2) (w 0x7240638883002a 0x1b3a044c00f1126 0x724044828d0036 0x1d043bc80c71106))))) (q (q (q (q (w 0x165403d8aa28037 0x7a42588f531f22 0x843b0802300fa 0x10d4570402382de) (w 0x247436585c9151a 0x12bc046855114e6 0x26ac14384e280f7 0x3c1608e6f1f2e)) (q (w 0x376a044c4af002a 0x9ec0ec886710fe 0x7a42578b650046 0x197c4dd888300f6) (w 0x774007801b0112 0x12bc5b2807b03d2 0x4d2011c01b011a 0x4ec0b5407b81de))) (q (q (w 0x16846c786cf00f6 0x3c2b5889303c2 0x1ee011801b011a 0x358c6c78e1d0375) (w 0x2ca473888830c22 0x197c4dd801b011a 0x22603d800f0046 0x25b46b686ab20d9)) (q (w 0x2232063c65f1376 0x31c0e78889135a 0x197c4dd808903d2 0x8e03d800f0046) (w 0x8c0e08b2903b9 0x6e00d808d00f6 0x22a442886231159 0x12c443c4023914a)))) (q (q (q (w 0x1466f407b83c2 0x160078ec9133e 0x21452f9041066d 0x2c4c03e80051106) (w 0x50403d82d902e6 0x1f6c3bc83ef0046 0x363c29d88d70e82 0x11ac2b18d450762)) (q (w 0x6c007889303c2 0x48c03f4005802a 0x9dc4b6407b9b1e 0x6c132800f1126) (w 0x70c42c407f800a 0x118c2bb903d0f6a 0x1f6c1f7848d0876 0x3d4c7c8853b0b0e))) (q (q (w 0x2c4c03e81c10962 0x224c091801b04ca 0x1b432f87cf11ae 0x1403f82f5001e) (w 0x14ec0a08022800b 0x117c0cf88d71de6 0x78400d85bd1eae 0x8e00a800f1126)) (q (w 0x363c091812d11ad 0x1fe0f0800f1126 0x6e407b873f0165 0x1400d802300fe) (w 0x23b2011c65f1376 0x67c145853b1612 0x7840028f5708be 0x48c00a86031016)))))) (q (q (q (q (q (w 0x224c011806d11ae 0xdc441407f801e 0x235c00a88a9008a 0x7ec48d403780da) (w 0x1de444181a11ac6 0x2bec0fb40898e82 0x18940bb40c78cfa 0x158410182b9138e)) (q (w 0x2c4c354807d018e 0x1c94841828f02e6 0x1fc01b80891366 0x8c03688d70246) (w 0x6c007889303c2 0x235a011c005002a 0x363c0918f990852 0x6c011826512da))) (q (q (w 0x1a5201bc00f1126 0x37ac6f785ad136a 0x69415785cb156a 0x25b44dd8d8f00f6) (w 0x8c13280050cbe 0x3c44980370036 0x224c0e7896c806f 0x994007803700ff)) (q (w 0x419a01bc01b0046 0x2c4c7608883037e 0x1b413288d70246 0x220a044c00f1126) (w 0x1404440c79d82 0xbd401b801b0046 0xada002c023006e 0x8e0f085a10762)))) (q (q (q (w 0x83c3b080f71561 0x246c1ad80b2806f 0x22603688d70362 0x220c16082030089) (w 0x2c4c03e80459ac6 0x1f1401b90830112 0x363c84780230cbe 0x5444981e11e86)) (q (w 0xde002801b001e 0x16ac21584891869 0x12bc2a889670b92 0xabc3e1823e8113) (w 0x43403d8d8f1376 0xdc132896d0cbe 0x3c449801b000a 0x1f4594804480f7))) (q (q (w 0x235c44981231626 0x54044807b00da 0xdc1328005001e 0x3c03f40058036) (w 0x70400d803704ca 0x5d48244005800a 0x7dc72c83dc802b 0x6e4b4860f0cb2)) (q (w 0x15201bc4e50251 0xafc44140458a8a 0x170c30c8ae080ab 0x1ee2578dfb0af6) (w 0x220a03fc09f1105 0x9bc1694089842a 0x3be1218882813f 0x220a094c2871105))))) (q (q (q (q (w 0x274441412d850a 0x4d61418882813b 0x220a09dc20b1105 0xa0444141418576) (w 0x5ae159888282b3 0x27c20b7c2411105 0x9bc10d417584de 0x67e3eb888282ef)) (q (w 0x2e820d0ca611105 0x9bc69141a584de 0x6fe67a88828373 0x220a0e4cda31105) (w 0x341c44141d79b4a 0x7ee723888283b3 0x220a101c26f187d 0x9bc73d420b9d42))) (q (q (w 0x8566928882841f 0x167210dc26f1641 0x3b1c441423f84de 0x90e7ea88828483) (w 0x220a138c26f1521 0x27a4441427799b6 0x4fe09f888284f7 0x220a140c26f1129)) (q (w 0x375c44142839cde 0xa1e54c8882850b 0x220a144cb6d1105 0x3b5c441428b89c6) (w 0xa3e6f58882851b 0x220a157ce1b1105 0x3e9444142b3990a 0xaee4bf88828573)))) (q (q (q (w 0x220a15fcc8d1105 0x283c44142c19b72 0xb6618e888285a7 0x1aca057c0af1105) (w 0x132c44142ef84de 0x976137825c85eb 0x220a18bcfbf1105 0x3ccc441431b93b2)) (q (w 0x7560ea8882863b 0x220a1aac42f1105 0x2864441435b8baa 0xdbe2ba888286bf) (w 0x1aba1b8c66b1105 0x3b14441437984de 0x9be13782d4872f 0x220a00fc01f1105))) (q (q (w 0x26c441407180e2 0xb5668c88828137 0x220a1ceca931105 0x39ac44140bb8176) (w 0x84e10988828757 0x220a1dbc6df1105 0x3f444142f385e6 0x4e609c888281fb)) (q (w 0xd921dcc06d11ad 0x279c4f14365899a 0x10ac2e443c98382 0xba40928f08879f) (w 0xdac1ecc2010672 0x24e4021852c87e3 0x1a4a1f9c8a514d2 0xfcc175838f07b2))))))))) (q (q (q (q (q (q (q (q (w 0x31740708209062a 0x26bc301878b053e 0x209c40087410ef2 0x8f406b8d7687b3) (w 0xcdc0218011049e 0x29a449c8d2f0666 0xe343a243f38402 0x2294175838f1a5e)) (q (w 0xffe14f84fb07e6 0xfce14f83f309f5 0x3dea200c49b0d1d 0x31442fc87a70026) (w 0xd243988821071e 0x1c8c3bc8937021e 0x4e087834d0e82 0x2a7c3c08b5d09cd))) (q (q (w 0x1c22087c3c90aca 0x29a417483390022 0x8dc34987130402 0xd341a4837506e6) (w 0xee414f83ff078e 0x17f4621423785d6 0xfbc26285e71672 0xce408685370a66)) (q (w 0x209c3f287410ef2 0x235c1e3c55906e7 0xf6443283ff8402 0x1ab45f48b4911ea) (w 0x100e17586030f16 0x154c2de84011071 0x102675884788803 0x103e2a988130b8e)))) (q (q (q (w 0x2b4c58e85051399 0x7047c381268823 0x4941ba87088833 0x106e3ad833905d2) (w 0xd6a210c41913c5 0xfc21adc34f0226 0x1f2449c8315069a 0x1d043bc89af1042)) (q (w 0x108e21d849287e3 0x1b1204dc46d0135 0xfb2215c1eb101e 0x8866018c0b0442) (w 0x21941a7897114ad 0x14ca217c6030f16 0x26443c444338aaa 0xe4c3c987790e46))) (q (q (w 0x21ac7a18852886b 0x4940ff83388873 0x10f64c285c283ff 0x268221fc10d0a65) (w 0xd243004441899a 0x110e1048c5d01c2 0xdba222c0051171 0x14016436f8832)) (q (w 0x114e12b88b888a3 0x3daa12bc2570889 0x4c46b8553124e 0x363a009c005005a) (w 0x33443a867f1eae 0x33646483e520a2 0x111400983e500ed 0x4e4538257114e))))) (q (q (q (q (w 0x4c45c80cd11ed 0x23ea009c005114e 0x1de301878b0c7a 0x336002810f0059) (w 0x210a016c36f0059 0x7044f181cd08be 0x114412bc8b9021f 0x95a009c0050026)) (q (w 0x11762288455800a 0x23b442e83d907fd 0x229c45c82eb11ee 0x23ec35680050026) (w 0x1e2c47b8c271692 0x1400988b90c06 0xd441f943d98dae 0x1e2c47b88ed046e))) (q (q (w 0x1c8c3bc89af0c06 0x4c41388010e82 0xf6445386d7088a 0x23dc201848a846f) (w 0x180c3c5832b000a 0x229c11b84450026 0x80420d83b887b3 0x23b41ec84350726)) (q (w 0x8dc45382eb11fa 0x1de43918013088a 0x47211bc741135e 0x2c142258ee50096) (w 0x20041dc865f0f9e 0x158c42e404b904e 0x73422f884a823b 0x6321ecc1c113fa)))) (q (q (q (w 0x1e2c19588f7053e 0x110c47b43f38c06 0x200417586030f16 0x176c1f986ad104e) (w 0x8dc00284450dae 0x23f21f9c8a70026 0xfcc22288f70f3e 0x5402543f3914e)) (q (w 0xee4413880111c6 0x1de417581ff0d96 0x111445383b90e82 0xfcc00982370bb6) (w 0x3c6c0878fea802b 0xfcc301878b000a 0xed44538445002a 0x1c8c1f98445114e))) (q (q (w 0x4e00987410ef2 0x1df446b4015a036 0x161c4c485991436 0x158c0ed8f890b8e) (w 0xcac1f288750aca 0x114422288a70026 0x1d0449b86031032 0x1a5c42e4013802a)) (q (w 0x111400a8013085e 0x1a1c2224013914e 0x4e22e8012802b 0x12e0fc8293109d) (w 0x3e3a11bc78b0e79 0x12c3e443b58b4e 0x1d043bc81691a5e 0xf141ba404b8026)))))) (q (q (q (q (q (w 0x49417483f10e12 0x21743ad83c711ae 0x1de44d782010672 0xd3c17587410e46) (w 0x11120b4c8ed024b 0x2812025c8a70096 0x8045a58841076a 0x34bc02588b9144e)) (q (w 0x180c3c58013000a 0x12e45387410ef2 0x21744108f432025 0xd3c3a087230e62) (w 0x229c02588b90026 0x12c45c8169000a 0x406c2288005114e 0x12c3078b348097))) (q (q (w 0x12e06684510026 0x1e2c19580050915 0x229a066c04b0c06 0x5a6002804b08a6) (w 0x23f447681250869 0x3340b488a71172 0x33602580050e82 0x1be422f891d0b7d)) (q (w 0x1422883d90f5a 0x12c3a087230026 0xbac0b481c1088a 0xba43844125914e) (w 0xe4c100875b06ea 0x7fc47e88ed086a 0xee445382eb1172 0x1de43918125019a)))) (q (q (q (w 0x12c0028741135e 0x4961de8c00819b 0x5a62428197055d 0x123c1f78c1718d5) (w 0x21f2083ca55020e 0x1b3a0ffc42f1e86 0xb1443840cd819a 0x1c041978173019a)) (q (w 0xf940ff83930d2e 0x12c301878b0026 0x1142066c8a7088a 0x70400289e30b42) (w 0x1832066c013019a 0x18220b9c4c108da 0x34c43241ff969e 0x1f242b2834f10a2))) (q (q (w 0x109c1498c09058b 0x12c066844508a2 0xb1402c42e98026 0x24bc4118ab30526) (w 0x183c02582e914b6 0x111400980cd08a2 0x70430d8f72858b 0x12c2288bcb058a)) (q (w 0x123a009c013019a 0x183c56e8c6b18fe 0x355463886508097 0xb160098892819b) (w 0x1f407685670d91 0x23f433f80d285d3 0xafe1aa82be85d7 0x304061855f02b5))))) (q (q (q (q (w 0x36641af84ad020a 0x3f040b7876b1c06 0xe7416a8ff302fe 0x3067ae8d551a42) (w 0x34060809d0425 0xf9c16140c1858a 0xc1418c40c38a56 0xaa41878110820b)) (q (w 0x20843ec8b4b049a 0x4460b1839105ae 0x154c4e28a171399 0x14174807282b7) (w 0xc415f407380fa 0x105a018ca9f209e 0x123c01883e7183e 0x91484a81f70922))) (q (q (w 0x13945694031835a 0x18940ce41318262 0x2cac2bf85c31d62 0x2c098870b13f6) (w 0x6b401886d50042 0x2c7c77d4031873a 0x1d8443481db0b4e 0x4c68499095161a)) (q (w 0x154c4e290950879 0x291c2b381308427 0xb14228803100fa 0x229c17584448263) (w 0xc4076813111ee 0xc6162800508a2 0x2a9c1f6876b0f71 0x2a84040800b1ed6)))) (q (q (q (w 0xc40d685530336 0x3b22040c451058a 0x8540ce41319c9a 0x1c2c098805f088e) (w 0x114436781ad0102 0x2a040c2c50062 0x2740d6819b8336 0x57c2b18efa8553)) (q (w 0x1cc3a089370ec2 0x1b3c040807d0552 0xb416280312036 0x2524350402d800a) (w 0x3042284031837a 0x15945964073805a 0x5fc701816f02a6 0x2067ae82d51fe6))) (q (q (w 0x20404e81050015 0xb4228852f00e6 0x365a016c2c5035a 0x85401a40738466) (w 0x1c2c098805f0e4e 0xd601686cb035a 0x7dc2238da90015 0x15342528125091e)) (q (w 0x6b401680350a16 0x203409683be806b 0x12bc1098035170a 0x6b44ee86cb191e) (w 0xb14228839d005a 0x17e6ed884c806b 0x114401a807b0da9 0xef415f4035805a))))))) (q (q (q (q (q (q (w 0x206016813f03ee 0x32a060c19b0261 0x295409c40cb89c2 0x1b3c1bb83050196) (w 0xddc04080c103b2 0xd4228800d0d9e 0x350a01ac2c5005a 0x3d7401684511aaa)) (q (w 0xd418d82c5006a 0xf3a016c02d058a 0xe3439d4035895e 0x1d0462e8209135e) (w 0x12a42484081853e 0x30e40a340c1924a 0x225c41080cb906e 0x2274454829f082a))) (q (q (w 0xb422882c5000a 0x10c40658c5c820b 0x22a4228802d000a 0x30e408a8b448197) (w 0x197c06281b31376 0xb1401680050862 0x1114228852f11ae 0x34410f8a3a818b)) (q (w 0x23c045800b04e2 0x31744f7838d071e 0x3447b829f000a 0xb14122802d0042) (w 0x49622288a708a2 0x12b4248847119fd 0x324c61c88748273 0x26ec1c88451005a)))) (q (q (q (w 0x494453865f18ba 0x291a092c02d088a 0x2a9c36580c50746 0x1b5c228812509e6) (w 0x41400a802c818b 0x32a00ac8f7018a 0x5480d802d0d0e 0x10640194015888a)) (q (w 0x5422882c5000a 0x31620c8642802b 0x387c7e98f8b0ded 0x35544f981f70c6a) (w 0x30443658c8f0216 0x3882065c60f13ba 0x2dc04f4105895e 0x355486f8715013f))) (q (q (w 0x3b6456e80cb18d6 0x12bc48e81050c1e 0x273c05b81748217 0x84c5c28a9f1ab6) (w 0x20e25789dd0106 0x23f4092c2730889 0x3400a810b0106 0xb40028451058a)) (q (w 0x27c7b94083914e 0x2b846aa90df0e2a 0x3b6456e80cb18d6 0xb1400280830c1e) (w 0x542578451005a 0x229c092802c8107 0x114480d807b11fa 0x3202016c083002a))))) (q (q (q (q (w 0x2cbc0fb8af50cde 0xb14041802d1db2 0x111200ac01508a2 0x11440028015018a) (w 0xb6223848e802b 0x18c203dc0151191 0x2a2041c8c50556 0x20c1fa82190d16)) (q (w 0x34cc362409f8a4a 0x100412f40c58aa6 0x54002889d1162 0x1d0449b86fb0f5e) (w 0x42e08888748197 0x1aac42141118b7a 0x229c03d8111024b 0x4343a089370196))) (q (q (w 0x1144162839d018a 0x21ac29d86ea818b 0x214c08a875d1612 0x227445881170e56) (w 0x22ba065c015000a 0x1b2c5c4814707f2 0x150c57181910e12 0x4dc1ae80410122)) (q (w 0x21444b687611612 0x20dc5ff872b1df6 0x1444f803f07ea 0x1bec3d788d7002a) (w 0x180c40c87410f26 0xfe2b5865f0f8a 0x210a085c7f70215 0x42c088c8c908ea)))) (q (q (q (w 0x1ebc46b80cb007e 0x3143a089370df6 0x112201fc451002a 0x132065c7f70e56) (w 0x126c7ac8ac3083a 0x32c42082ad010e 0xfc45b88a5118e 0x1ebc38f86ad000a)) (q (w 0x3143a089370df6 0xd1201fc01508a2 0x20dc7cc834114ba 0xa4423a810d1df6) (w 0x1bec3d788d7113e 0x13600a865f0f8a 0x2b1c2c38f7510a5 0x42e00286670cc2))) (q (q (w 0x51c1c88f991099 0x2d147708115080e 0x1d0449b80050fee 0x235c162810b022f) (w 0x11440628741126e 0x54088410b807e 0x13408586fb0f5e 0x114406288d7058a)) (q (w 0x45c3dd404d807e 0x13445b88a51236 0x235c3a08937007e 0x5400282c5018a) (w 0x1b3c01fc8f708a2 0x2a840528732809b 0x303c22b878a818b 0x229c4648843055a)))))) (q (q (q (q (q (w 0x406c32b88fd088a 0x542a980a5018a 0x45a052c04d007e 0x111445382c5009a) (w 0x13622880a511ae 0x406c02682eb114d 0x23dc01f8005088a 0xfc6b18378807f)) (q (w 0x85a026c015000a 0x1fdc02640a5802a 0x376c435404d88a2 0x54002889d1ae6) (w 0x3174461844c818b 0x1341cf80c5014a 0x54002865f1376 0x13cc6da403f807e))) (q (q (w 0x1462e8147192e 0x92405d404d8fee 0x143fb81472036 0xeaa05dc03f1eba) (w 0x5400282d500c6 0x18e01f82c51eba 0xe4c468824b20c1 0x18c80d86cf114e)) (q (w 0x26ec3c587070176 0x1f3400a865f0c06 0x2ee01f8451058a 0x35bc36787f700c5) (w 0xb1401f82671512 0x2132031c0bb08a2 0x358c3fb804d03ca 0x5448f822304fa)))) (q (q (q (w 0x82414f86fb1316 0x406c17c84bc809b 0xe3c1b5804d0d26 0x34c040838d0722) (w 0x111414f80a518ba 0x1ab401f85db0026 0x18c22888271002 0x17a01fc8f7002a)) (q (w 0x842026c5b50126 0x143c7b1405f8256 0x139c2b28f4b1eea 0x11440e0800508be) (w 0x2ad41f64063807e 0x3e242b28def1d62 0x5400281870f02 0x18c01f84510382))) (q (q (w 0x18e2c385c6807f 0x58c4ee8147080d 0x1444e888b10d6 0x159401f8f430026) (w 0x3f0c3ac83448103 0x38ec45240a583f2 0x287a05dc015113e 0x2ec2038d6d1c76)) (q (w 0x1bec41087e7014a 0x17f40a388d7002a 0xb1475189dd0cee 0x159401f8f43000a) (w 0x1a3a040c4510102 0xb9441c85990cae 0x1d0449b88b10fee 0x1400a86fb0f5e))))) (q (q (q (q (w 0x4022052c4510aa6 0x20e423684c11eda 0x2944358163168e 0x24dc458889d007e) (w 0x114400280150e82 0x21ac3fb8838814b 0x235c08a875d0d56 0x11443a08937014a)) (q (w 0x20442988b1113a 0x4022052c005002a 0x154c01f80151816 0x3dc08686528177) (w 0x136c50b83b7106e 0x2acc25d88470d1e 0x543fb80bb092a 0x1d0449b8553007e))) (q (q (w 0x3d42062c6fb0f5e 0x7ac110846d164a 0xfc00a8005123a 0x3d42069c4510aa6) (w 0x82c64a846d1a26 0x1f40a383911062 0x9940af8407168e 0x1d0449b88a701a6)) (q (w 0x1ec062803f0be2 0xb140528081000a 0x1aaa062c4510aa6 0x1d0449b88432102) (w 0xaf414140d391ae 0x32c260865d07ea 0x1bec3f380d308da 0x235c3a0893700f6)))) (q (q (q (w 0x541a940cb807e 0xa6c07b40d391ae 0x11b40288f5081ef 0x1f404380f70416) (w 0x1ec06580d30062 0x24dc32f87c5002a 0x14601f88d70e82 0x2ce00a80b30f55)) (q (w 0x101c07b87f704c9 0x229c0188393010e 0x406c36788570166 0x1d0449b82c500a2) (w 0x2940408451002a 0x2ea018c0c511ae 0x1403d894d092a 0xa94086853707de))) (q (q (w 0x11442a98031002a 0x54002872e80a3 0x27bc3fb8194814b 0x26ec049804d0b6a) (w 0x29414b807b0a8e 0x5400285471376 0x235c018800588a2 0x672018c08100a2)) (q (w 0x1c4449404d92b2 0x4e01f860f0026 0x11440188c71007d 0x14400288d680a3) (w 0xc43078ea30026 0xd0a002c451007e 0x8a42538675157e 0xb1459781f71e92)))))))) (q (q (q (q (q (q (w 0x361402c8553180e 0x144978a5b1566 0xc4228860f002a 0x162288455007e) (w 0x149405483f50d15 0x2c4442d40138106 0x148a00ac85510b2 0x12018c65f0f8a)) (q (w 0x1b34002403f86d2 0x166369800480a3 0x23f436c8a4316a9 0x180c405889311f6) (w 0x1ee17b800480e3 0x12040c2fd0009 0xeb40024083874a 0x2a61c28004814b))) (q (q (w 0x12059c1850009 0x60400240bb8306 0x32e1c08004818b 0x12069c17d0009) (w 0xea400240f7870e 0x4460bd80048217 0x8f208bc3890009 0xfc178412b807e)) (q (w 0x51e2dc8004827f 0x120a9c37f0009 0x3604002415f927e 0x3be077800482c7) (w 0x120b7c3a70009 0xc0400241758706 0x5f61be800482f7 0x120bfc3af0009)))) (q (q (q (w 0x1e1c00241819446 0x61650380048307 0x120c8cba50009 0x3054002419599ee) (w 0x6760e480048337 0x120d6cc890009 0x1d0c00241b39b36 0x7666c380048393)) (q (w 0x120ebc1d70009 0x83c00242119d16 0x84e5808004841f 0x1210bcebb0009) (w 0x2c4002421f8482 0x8864b980048163 0x12111ccc70009 0xa34002401d803a))) (q (q (w 0x1ae03580048453 0x1211ec2c10009 0xbd4002424185a6 0xe01f8002848b) (w 0x120a2c1450009 0x367c00241a38346 0x92e4b280048493 0x120eac1d50009)) (q (w 0x1374002425f93a2 0x1619e800484cb 0x7da01fc03f023d 0x464449411f9e52) (w 0x9c64ef88b884cf 0x9ce0a2807f07a5 0x24dc141c07d0375 0x14fc035428d8e82))))) (q (q (q (q (w 0xa5e52e806a8523 0x1fe214dce171459 0xac76442a586a2 0xaae03f83170553) (w 0xac6848b371515 0xaf60038a3d1f82 0x208a15fc05100e1 0x3f72145c1d50516)) (q (w 0x385c70a82c1832a 0xb1634f86c68587 0x3962169cfdb1125 0x3bc15d8117042a) (w 0x2c40fb81310422 0x856006829101da 0x299a058c0ed0161 0x11b407680fd00ae))) (q (q (w 0x1cc252802c81fb 0x274148872703ee 0x1ce094806a805b 0x9960b182650495) (w 0x63216ac28f03ed 0x3ec19b418d8526 0x19207dc1cf1782 0x197c4dd81bd161a)) (q (w 0x25b412c889280cb 0xb5e1d8887502ca 0x26ec46b82d30261 0xb5c03842d38cbe) (w 0x1f458642d791c6 0x3bc16b82d285cb 0x1492169c05900a2 0x2c5216bc8d71de6)))) (q (q (q (w 0xbae7f182e98106 0xfbc20682d700e2 0xb4c03f82ab133e 0x3bc02c865f0f8a) (w 0x4d40cb42ab80a2 0x14415584af04aa 0x26ec12c8124832f 0x232406388930cbe)) (q (w 0x31e02c8051032e 0x2b7c10c8eaf0029 0x224c43a81230216 0x31c46b876d02ca) (w 0x232432f87c51376 0x1c402c88e3032e 0x28c39640c780a2 0x385c14d81e91046))) (q (q (w 0x8b47e042198646 0x2c9214dc823145a 0x79440887e3105a 0x8ec2608f5102e6) (w 0xa6c2fe861d11f6 0x8640c68823145a 0x3bc0b1824b018e 0x65c301878b00a2)) (q (w 0x63607782bc818f 0xbac4498d8f0249 0x197c4dd818d00aa 0x63c476418d9192) (w 0x238c0c688d711f6 0x19e20c6c0711192 0x197c4dd81bd00ca 0x78414d807d00cb)))))) (q (q (w 0x63e1918e1703ce 0x940de81ad0b6d 0xa4c14d809900fa 0x1c0c6818f1282) (w 0x65c32f89bb018e 0x9602c816300a2 0x3b441f081e100c9 0x31e029807d0133)) (q (w 0x31c0c6c1d70015 0x90a063c24500a6 0x31c03f818f8552 0x87482b40c7848a) (w 0xcbca6706c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1992482575180009390086),(2,227),(6,136903090692231),(7,1581239),(9,465547488681207165792101196847952131973142),(10,6937153602761000472082443011293206),(12,981848498159411250),(13,1121528813870129312),(14,14429905043),(15,75263565240245060514267182),(16,14698537099),(17,1085487370856833181),(18,74961887138130063369027616),(20,93468018196519),(22,616566985277783455742236385326),(23,8486484176278274039822),(24,69521278336062065973321750),(25,113811735674913),(26,132505043992718),(27,986407080079597715),(29,515043508537341656271311437958),(30,157240297381920),(31,463901001343262743),(34,544998782669348889),(36,55497358135064917938633509464619204614),(37,623997044324473758620312846503),(38,136905372795056),(39,86316025126936),(40,253),(41,8486322022506594091054),(42,106114751537198),(43,1941675),(44,219),(45,8539508527287539113596986302324758),(47,100615582703662),(48,157240296472590),(49,14496825437),(50,8043600157041653710862),(51,66497856833785376934101137),(53,16711606438),(54,1761313),(55,43433863675930),(56,76171477301772565236596851),(57,1121496924005982254),(58,61964384938171274156474513),(59,1116928445742768160),(61,12282405043),(63,113809051148334),(64,12148170899),(65,12953559221),(68,127004801294382),(70,132505849569433),(74,79724190720046),(76,8043649710932816560142),(77,1085481321864765486),(78,113809051181102),(79,56829527426905171605481103130450649110),(80,544999332492271641),(82,12685058205),(83,117659959230615),(84,1466523),(86,7563957791725995540616),(87,1040455770146414638),(88,113811064496174),(89,14698111115),(90,7969682573058819367055),(93,14698111123),(94,50184320121860138040179832348880232454),(95,117659958247438),(96,74962256293718162046238862),(97,1121523315238363278),(98,14698127515),(99,4665494013266045051325836496846880),(101,1548443),(102,1121528813870235763),(103,896321884332351535),(105,10537361547),(111,927803650007752736),(112,11806425149669825126432),(118,113809185431598),(119,11476754478),(123,1400987),(124,1288072927828508679),(125,51513386219896287516649708370731966489),(126,132505043869742),(129,309521582225676827615438168070),(130,1121528813803233487),(131,886441239347253518923769634854),(133,12953559197),(135,136902083092513),(136,10537361555),(139,103366039781530),(142,13892821016),(143,810742502336348206),(146,1288108663567024150),(147,990905730361172001),(148,94019452526638),(149,163830185680906),(150,97317987409966),(152,69521278372141444151459974),(154,97318255845422),(155,47834259308566),(156,8523350638984000815243),(157,127004935774254),(158,76171477306276165736333480),(159,1378131176279400466),(160,97318121644078),(161,106114483224721),(162,117661637206151),(163,114),(166,8892312542059513118865),(169,1548459),(172,97318256042030),(173,41875732781496899397764662262511067251),(175,12282388594),(176,132504104542361),(177,11611234350),(179,14631010331),(180,75264524637596469849096238),(181,106114751766574),(183,12953559213),(185,132501889753134),(186,1466539),(187,1035920284480225327),(188,72846304045475188767637681),(189,12282388627),(190,1548467),(191,12684992669),(192,12282175635),(193,113811265773614),(194,105558955417664),(195,105563586428961),(196,119857237680263),(197,1080969475833340048),(198,58337201637440917819408430),(199,65894094886733817016541230),(200,132504104575136),(201,114852565094406978030247963),(202,12953559208),(203,69520355890802229632876590),(204,1085488470704095408),(205,100616455241875),(206,91269868142638),(207,64685206127272410330783790),(208,103915459821614),(209,815239504021577872),(210,8855306442478382612527),(212,66498779238556251163148428),(214,118210788769938),(215,76171514159223669769298035),(217,6936795525814429106327),(219,66196658585730722096005262),(220,69823804979453883109654575),(221,157232310468622),(222,157232310435854),(223,1040428282355720238),(228,6936795525814429106322),(231,106113677058071),(232,9298280541963483504689),(233,1441187618644951069),(234,1085493966248714286),(235,7121240434258193014830),(236,15571148966),(238,85772108693537),(246,111234457600773039487164461),(247,222104838832168),(253,74962293209700666021568558),(254,31131758528153741401669642),(255,309518863618569940569451634728),(257,9187564044321865908271),(258,127003190681715),(259,1080899647851200526),(260,508942495779250208),(261,1085460978416599086),(262,121509928083591),(263,846771298080284719),(264,100617327837352),(265,12953297049),(266,616563660842491518346666844206),(267,103366375325843),(269,1035928531555909679),(271,986385086827159598),(272,10537361542),(273,12684951709),(276,100615381401646),(281,136905372655817),(283,1855580357618237472),(284,463901001343385614),(285,113259563843727),(286,8892154900677513232430),(287,8560329705972183662639),(288,96766755168302),(290,1035941725963640878),(291,517963990832963606),(292,12953493664),(293,94018043166766),(296,11437526309087280939033),(298,9298276038363789779086),(299,16711680033),(300,9298140916078833229847),(301,792727004046802990),(302,62870452059533946307805231),(303,100617327558790),(306,1121496924006006830),(307,12214001683),(310,71333560143779537324466315),(311,39880734544374034170391152789522792495),(312,1441257437901750304),(313,113811735502894),(315,932356186828791854),(316,11142342363015744405542),(317,1085468126920122414),(320,76171514199764864320585775),(321,157239759601690),(322,1121523315976249390),(323,1040455773166034990),(324,7932924208294592069678),(325,76171219002293147676262446),(326,9596829722),(327,106114214789166),(328,136901479964718),(331,76171514195260712051695731),(336,11437499269896189689875),(338,36572404367796484708712462),(339,614087780763884681166529503258),(343,8486322025807008301102),(344,33852284366665173325643792),(345,1085494515199189038),(346,97318390079534),(347,74962293128652917239718045),(348,1040445324785672238),(349,7896138809286270738478),(351,9150666050927230107763),(352,132504104534062),(353,1135044011469840430),(354,1121523865061335221),(355,34759975013195857113907229),(359,1085480772779491361),(362,869293695673040942),(364,932338592495321134),(365,4462605538603907146411177665495180),(368,9150449787426547621920),(370,78621188554781),(371,8523413695980551921847),(372,12953493657),(373,106114751602734),(375,69823804979453883109933103),(377,932351236476379182),(381,117659958247450),(383,132505044123808),(385,100616522227758),(387,3394610782210772672534),(388,819754100241612915),(389,64987511238522682488291475),(392,517963990765641781),(393,981847946524409878),(396,127005875388462),(398,74962256293718159294316590),(401,132504104468526),(421,13872514559911175979096),(427,113810192179289),(429,130872344585080295169196057),(433,106114751733806),(434,284753715308082447079826571286),(435,1085493960878817304),(438,75263675983778038892150817),(439,1121510119554007073),(440,623994624923087333194084737070),(441,616559429490996489155993026598),(445,1116976278525190177),(458,12618694462029278437398),(459,1040437628204556334),(460,508963386433069073),(473,927847086824210465),(476,704545),(477,1400655221998616608),(478,132503030833198),(484,139102718001185),(486,9150666051479267237934),(487,114363102134414),(488,1441187618913452064),(490,1441187618644951072),(510,12027736552154121953286),(516,623997044287575774020696154227),(519,76171514195260714199023731),(520,5111783786803820718258994399068275),(521,8523413693231168536710),(527,1085487369849356321),(528,136903090765857),(529,113812742193227),(532,9298127393183109423249),(533,616566985499184921970595790992),(536,35737282281489),(537,118211594100886),(539,136904768676044),(540,1085473067607752728),(543,118761685925911),(544,34759975013193658090651662),(557,7637672708778065272974),(563,74962293196215708481609896),(565,136903090774173),(566,132503030603822),(572,623997044287575774020696080499),(573,104584702257691367991533587),(574,27506272508047993652527118),(578,1121528812326428718),(579,7969961829225159319695),(588,136903493329049),(591,83571004416057),(603,292760367212527630),(604,1121528812594897041),(606,508942495175147534),(617,26391433527334),(619,869288196302815278),(620,826971452515142071626267508750),(628,981902380739747955),(629,959382729845317782),(630,995415928064835617),(631,981901281160478835),(632,2398324453952643661847),(634,127008090284239),(639,981904030141407347),(643,7674363498653939187745),(644,569518312498405754068289568883),(650,73752592536779443454320793),(651,1139543208956854327),(656,1540279456911474758),(658,846825948315481241548315213846),(659,1540278906820018198),(663,136904701567183),(664,50029926727699),(671,100616656707630),(677,127008023109774),(685,7969961764346053001242),(686,34760011924706101771321366),(689,13892821145),(697,1558296054712647754),(700,1558295504352788506),(702,8855202846491604951089),(722,1396163716932059174),(727,856757874586225719177231654945),(734,14429692049),(738,64986847178267221757755536),(747,132506722214096),(753,37783396492984790827851801),(756,891425031574052344718489354278),(757,10469515297),(758,1085497268072366281),(769,413),(771,1121523314097201198),(773,43433863675926),(774,132505111232672),(784,7505115550092362133623752429551632),(788,9150666051479267508390),(797,864757652599996448),(798,11806461178467179749408),(806,1657386792259289136),(808,9187564043226314358990),(809,569518312461471699435135221875),(815,428),(824,136903157883037),(825,106114952986769),(831,105562780868657),(836,977344347165614102),(845,104576695600647841765367834),(849,1135043461982617715),(850,1135043461982355571),(851,1396207699544703031),(858,1693419988130267224),(859,1693419988130267192),(860,1693419988130136120),(872,37783212025546253091217437),(878,69955653855569445169670854628402978838),(881,86447346507247450219020379),(882,5755947167478973161532),(883,8043748803868984664179),(884,1020135437826175645975857856537),(889,911198831170329078187952701488),(893,424),(894,12953452689),(897,1558295504352829451),(898,596758433233301089616807788576),(904,218254266155014),(905,213308745809960),(906,132505044336782),(907,222652312666118),(908,224851335921670),(909,1288079526508888075),(910,3449143),(912,8043645190834743615543),(915,1085462629361762350),(917,14698094737),(928,432),(932,3186983),(934,3186987),(943,856730677555863171585989828686),(944,2147663886),(945,11806425149670160719904),(948,3186995),(950,1288129554824822810),(951,100953792421997814362005518),(952,3383607),(956,3547447),(960,105563317993505),(962,13208332681418425950255),(969,3547457),(972,3318087),(974,1288108661419540502),(976,13490135185),(977,3318099),(979,1288077325875019802),(980,96718677764131256539545629),(982,132504037228577),(984,3514703),(992,1950094376537817120),(994,3514711),(996,35737886392352),(998,1499200),(999,3514715),(1000,117111881179281),(1009,1116998272919207993),(1011,3481959),(1014,4132561606655254822952),(1015,3209985700643714891790),(1019,16711393425),(1020,2398328957551801221134),(1022,8855301950424768381072),(1023,3416435),(1024,3449203),(1027,222654258888719),(1032,76171477306276165937889480),(1033,136903627767968),(1034,132503232192558),(1039,1400667316559282190),(1040,35738154827808),(1043,420),(1049,12765849529276074516567),(1050,927841588460568591),(1059,8486475169637500330190),(1084,74961444560407829555708056),(1109,309521584070549423609117614102),(1118,9298194926832661831741),(1126,569518312498405754068088193139),(1139,136902151053465),(1144,74962293182698311858643142),(1148,72543592907666668718784627),(1160,68723839205405),(1163,8043753311868605218931),(1170,9150666051479267770566),(1179,3547423),(1180,11142297321521979711530),(1181,11806425149669892284448),(1185,114363101986887),(1187,12282380311),(1191,113812742217870),(1197,109962371203209),(1201,105557143191584),(1203,132505648357536),(1206,2147696662),(1207,132505043935377),(1221,3481903),(1222,120960172171417),(1226,1288079523153321998),(1230,45941579469809861215387670),(1231,981898531509198990),(1233,36573216069578322816008206),(1234,103371201177185291808202822),(1236,113813212102727),(1239,3547439),(1240,1080992018237939880),(1244,3416445),(1245,3514655),(1246,136905573982361),(1250,9187460451637516640371),(1252,76171514109684623221194867),(1253,69823509831548701609443443),(1254,623997044287575771271648575603),(1258,3416411),(1261,9298086840439994327101),(1264,1288055334098911249),(1265,12886179873),(1270,118209782366232),(1276,113813212414112),(1278,1135012669683630113),(1279,126458401448087),(1280,10551947485560401297437),(1284,138548934615101),(1285,13208413754460270542886),(1289,76171514195260711850270835),(1294,1117005966950203407),(1303,8486484158686758821927),(1305,66527433523256),(1308,13577312602188029493265),(1310,981902925864427635),(1312,105561236906039),(1313,136352327213111),(1316,13651153631026661179442),(1318,1116976274834137143),(1319,12765664863547799822362),(1320,9297807598024261525520),(1321,9298262513267900473459),(1326,76171514195260711783161971),(1331,96768432914478),(1332,463901001410535438),(1334,1103481976277581939),(1335,27506272499037494252404765),(1338,132505916866767),(1340,1135039612752101545),(1342,8486470663288824971407),(1351,74962256293718162583183475),(1354,9150670557827942711496),(1355,981902930159935603),(1357,14564384972),(1359,16711885004),(1363,14228791503),(1369,16174973137),(1370,14497194144),(1375,119310837670039),(1383,563016481593196636),(1385,136903627784342),(1386,2066283061724913516558),(1387,11806479192865420607517),(1388,9298276019114752237646),(1396,1040449725517127830),(1397,15975173128199684227086),(1398,114363102093451),(1401,517964540790104090),(1402,1085494518957400233),(1403,120960776151197),(1406,1135041810433212531),(1407,100616656593031),(1409,4462635249165255837419295248351370),(1414,50029926785038),(1416,103367400792108542871592982),(1417,1745010702),(1418,12953551001),(1419,48384350666774),(1421,8486466158589753508040),(1422,16712106199),(1423,136903963369680),(1425,981899081869263046),(1426,15906570445),(1428,132504104468625),(1433,1135044010865754227),(1436,63779392602162),(1438,9187514494833246453960),(1439,1103501769634365555),(1443,1288072926284955665),(1445,35738154893344),(1448,950359589014364275),(1449,26297235985448724523532298),(1455,544971292731113504),(1457,14564384792),(1459,9150404799259365212192),(1477,792727003308638254),(1481,225331384385924658206408327174),(1485,74962256293718160435380270),(1494,1558314196654506013),(1498,9298244508217119465614),(1504,1288079524898250777),(1506,1085495067505336465),(1517,127008761258150),(1519,1445703312900284454),(1520,968358042658750598),(1521,118207768879242),(1522,132505916833952),(1526,11437526309087952166950),(1534,127005875372078),(1535,1540294300318351379),(1537,136903762043084),(1538,1121523315976560841),(1539,8560329705974532849870),(1540,136905372786904),(1541,136905372664009),(1548,108208048433055081739894822),(1550,139104932995265),(1555,4464621008333423632416),(1560,1044962122311327951),(1573,14020088512500852293692),(1576,1288077325875019790),(1580,76171477306276164662591656),(1582,508942496047685664),(1583,13651725588179337232434),(1593,1040455772629557383),(1597,1040449725315375251),(1613,132504104632480),(1617,1121528813870399686),(1631,9297978754048064987190),(1637,11806479223652350337056),(1639,1747432393037717551),(1640,222657211752454),(1641,14832697501),(1642,118761216082077),(1643,1819489987075645487),(1650,9150512907648506642489),(1651,120960171901073),(1652,106114214789265),(1664,10403111055),(1666,15975704609030874193934),(1668,972895730300936330),(1673,130304208887976),(1680,1040455773166624934),(1691,127008760782983),(1696,1135039611141693582),(1698,118761148645533),(1699,106115557130385),(1701,1540297598853333017),(1706,1859699),(1707,1049465171377447046),(1708,136904030486741),(1709,1035947225669755014),(1711,1540279456911474743),(1713,113259361722383),(1721,927847080649941007),(1725,10805714968),(1733,9187577554024525258919),(1735,10200997911),(1742,72846267115957694573904048),(1748,118209782390931),(1751,10738180185),(1759,1121530463741853863),(1776,569519219266552935536223912070),(1798,132505177284623),(1802,1135044011469701289),(1803,132504104607790),(1812,106114214731921),(1826,69521204589668203077222534),(1837,75264635322563960971206798),(1842,9298122849998177460310),(1849,4612208486017445404701),(1850,128103306305670),(1866,9150404784419448447030),(1877,113812406673550),(1880,16711819465),(1892,981898531508961418),(1901,8486430115490425069607),(1906,12765664862997775466522),(1913,117659959230487),(1919,9664061455),(1920,1396163716999208998),(1922,12953329688),(1923,132503030800430),(1924,6125438744705404038538038238920710),(1939,8744693534779314937998),(1942,1288072927291588630),(1953,16174522521),(1957,16712106137),(1965,1396207697397170198),(1966,127005875298350),(1970,213858702778378),(1974,136905372541104),(1991,132505916383377),(1993,132505983983792),(2007,12282282007),(2013,100063678832697),(2014,19646963250823611354791942),(2016,96768164479022),(2018,12214525975),(2019,96768433111086),(2023,13824811023),(2030,132504104697902),(2032,10552240221737351307296),(2039,1121528812259319953),(2047,1080943082922696719),(2052,9187514494833112236232),(2054,1080983767806246939),(2056,3408064),(2058,981890282352754721),(2059,15975704552955713871886),(2066,138548934844507),(2067,1288147144863383566),(2068,14361747479),(2072,10469728283),(2081,131945757810735),(2082,1116998271174115361),(2083,9150512902143969075257),(2091,93469629595694),(2113,981868291314892833),(2116,465519862336850895076083253388),(2117,136902620717201),(2118,119854485659731),(2119,132504104444049),(2125,1121523315305406631),(2126,72846304009446391815987376),(2134,136903694917843),(2149,1135039612752240809),(2159,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29f40fb82e91de5 0x5ac1b1805511f2 0x6f4086809903ae 0x197c4dd819700fa) (w 0x235c779801282d7 0x9c01582eb035a 0x4e003905714ce 0x6f404c82eb1de5)) (q (w 0x5ac009807d147a 0x26ec01288fb018e 0xafc02c865f0f8a 0x14470b828a8027) (w 0xa4c31d8892804f 0x4c01380510516 0x4e0a3802511f6 0x155420681b70a69))) (q (q (w 0x4343d38d8f11ae 0x224c32f89bb12da 0xae07b8012804b 0x26603f840d0921) (w 0x2d1c6c7872b1085 0x232432f89bb12da 0x2cfa063c15d1126 0x624722419781e2)) (q (w 0x6de2aa85bd0f42 0x6ec03e802500a5 0xac0ae865f1376 0x9600980c70026) (w 0x14e122818f00a5 0xac009815d051a 0x15f431d40c7804a 0x6dc50e82591172)))) (q (q (q (w 0x235c0868d8f00fa 0x1db4449896d0376 0x26ec015801302ba 0x14401280c70cbe) (w 0x8747a18188831f 0x299c41a8f071b1e 0x6ec03e820b20ae 0x197c4dd815d12da)) (q (w 0xac01280c7031e 0x8ac7e340138026 0xfbc7644025845e 0x133409a802b8a4e) (w 0x54c47183df0246 0x212a063c65f0f8a 0x420a0c4c1c50326 0x21d42b18d450d12))) (q (q (w 0xee40918b130312 0x20640e082f300a2 0x23ec029807d0c06 0x224c1dc81c1018e) (w 0x31e0098059048a 0x12bc30681350069 0x4c02881c100e2 0x158c3c04189818e)) (q (w 0x14c0768187031f 0x4c02c80c70312 0x158c2dd8878818f 0x1b40e081271a8a) (w 0x31e0638146824f 0x238c3b781b115e5 0x12541dc806d1192 0x14ec2e385cb0b0e))))) (q (q (q (q (w 0x70409180590062 0x1ec400988930772 0x1eb2009c0c70cbe 0x278a063c1c102e6) (w 0x4c0a340c5818a 0x5ce17581dc8027 0x58c0c3c24905a9 0x73c818896c8313)) (q (w 0x78447188930327 0x1fc0c641b18312 0x1fe1228053055e 0x1c0fb816f0391) (w 0x924147807f02d6 0x297408b407f804e 0x1f4533905707ae 0x7840f3805100ca))) (q (q (w 0x1640d8802700fe 0x3d6c12d40278026 0x1de43b0807d106a 0x224c6c7807f8e82) (w 0x9e013814682d7 0x7a0c6cc1d0585 0xbec0868d8f039e 0x9c0ae889312da)) (q (w 0x1f4015401f8026 0x224c26680bf0246 0x91432f87c511c6 0x2c0c0f5402791ae) (w 0x2c7c125830b0962 0x144c52983eb0a0a 0x2c744e684790d3e 0x9c2a989c5081e)))) (q (q (q (w 0x9140b1817502a6 0x4c02c801f00a2 0x271408684108057 0x1f405f87610aa6) (w 0x4c028802b00a6 0x141458e402b80b2 0x6c62a988470a12 0xfa4362842d122d)) (q (w 0x6c62a981b12012 0x238c4648b1111d9 0x1f144498123036f 0xac0d888d70cbe) (w 0x14a015c0590026 0x3dc0cb8b1f090e 0x154c4e28b1d08f2 0x6c417d4027804e))) (q (q (w 0xac0ae8051004e 0x55a013c0590026 0x14cc28184ef01ce 0x10ac01c824517c2) (w 0x271458f88130132 0x26c02c801f0aa6 0x9c00984af090a 0x2c6c106844e8057)) (q (w 0x12bc6058a751bc2 0xd3c3e087c68073 0x238c45c885d072a 0x224c2b288d70246) (w 0x7c0b482930072 0x12bc009824500b2 0x2332015c02b004e 0x154c6058b3d215a)))))) (q (q (q (q (q (w 0x195416281f680a7 0xd3c78040999e0e 0x3f0424c81f9002a 0x22e404c8e1503ee) (w 0x197c3e281d51566 0xc429d87410ef2 0x11b4092875e802b 0x302c00a816919aa)) (q (w 0x2754449865f1376 0x14ec03e801f2022 0x2fc17d81b50062 0x9c028805311ae) (w 0x51c015801300b2 0x172c0288408802b 0x31a00fc1c10b8e 0x4c00a801f031a))) (q (q (w 0xc44d48b16804f 0x14ec2b28a9f1de6 0x704009802700b2 0x51c00a806d0772) (w 0x568128af28027 0x23ac438872115ad 0x14fc12f833e804f 0x208414981f70306)) (q (w 0xe2c052817f1172 0x92a015c273001e 0x4c1398031803a 0x6f4086819a80a7) (w 0x14c098807d0252 0x26ec02c80ef0496 0x14e00982730cbe 0x60c149849f07a9)))) (q (q (q (w 0x23ec08b825f1172 0x3c015856300a6 0x4c3a0879304e6 0x1f400e81308057) (w 0x3bc12588e3161a 0xac43a805904e6 0xd844f640538026 0x45c1c588b91696)) (q (w 0xf45334099801e 0xf641082930682 0x3c08b838b1172 0x208204dc65f1376) (w 0x22e40c182931412 0x144029809b04be 0x4c139800f0056 0x1cc0ad81308057))) (q (q (w 0x51c13980ef0496 0x1b12029c01300a2 0x51c2a989c50c4a 0x434114409b8522) (w 0x9cc098807d037a 0x16404d865f1376 0x60a092c0130056 0x3c08b81250ffa)) (q (w 0x26c10a80530522 0x26e009802b00b2 0x26c0bd8a5d05b1 0x51c015805100a6) (w 0xca015c0590026 0x164015836f024e 0x952015c013001e 0x97c14480510252))))) (q (q (q (q (w 0xce009827301de 0x4c46ab81350cb9 0x4c13980ef0066 0xd1a019c4af11e2) (w 0x95453a812d13fe 0xef410880510bae 0xcc13d84670cba 0x12bc009805911e2)) (q (w 0x7dc6d481308067 0x58c077824b00e6 0x14e009829104e6 0x204c66a825f0b89) (w 0x3c2a989c5005a 0x14c07e84af04e6 0xb60098147020a 0x15846ce812d00d5))) (q (q (w 0x41413981310072 0x35040cf40398026 0x1440168039013a 0x4c01584af0066) (w 0x4c09982288057 0xb600980ef0062 0xba018c6211079 0x235a019c0870936)) (q (w 0x51c114810d013e 0xe6009865f0f8a 0x2a029c0130302 0xcfc02980738606) (w 0xac02c802d01de 0x2bfc01c40538026 0xb4029821104be 0x4c015816301de)))) (q (q (q (w 0x4bc329402d80b2 0xe61b0885d00be 0x3f1c181833b0ca5 0x5ec01c87c90526) (w 0x22e447d806d0132 0x21d201cc00f028e 0xa4c1118a6705ca 0xe2c19f88210a7e)) (q (w 0x7dc29f833e80a7 0x71c43a80a502fe 0x3c45c811700a6 0x50415a821080a7) (w 0x3f1c181825e80bf 0xcc018805f0482 0x238c02982df1192 0x209c40080510072))) (q (q (w 0xac02c802d028e 0x235a019c01311ee 0x43402c87c5036e 0x51c6d483410cbe) (w 0x58c13281f70422 0x284a01cc0130522 0x14e19f8dbf064a 0x1594417908b1099)) (q (w 0x72c0e381cd0ac2 0x14c08b401f803e 0x51c0288297028e 0xac00980330072) (w 0x20841498c588067 0x2b3c47e40398716 0x20441f481990b0e 0x1f4464802f092a))))))) (q (q (q (q (q (q (w 0x4f453386530c56 0x2054181833b03f6 0x45c03d817b047a 0x14402c88b90072) (w 0xac01688fb04f6 0xcc0a3800f018e 0x1a7c559402b8026 0x564071865b0652)) (q (w 0x5d40a9806b0682 0x58c13281f700ae 0xf2016c0130522 0xe2c32f88b91376) (w 0x4c00780c7022e 0xbe019802b005a 0x2a7c1f68d590b85 0x2c13686370c9e))) (q (q (w 0xc0c7b68a67009a 0x8f440a821102fa 0xb4017807b02f6 0x4c019802b0522) (w 0x6ec008896c8057 0xaa008c65f1376 0xa0c533402d81ee 0x26ec45c88210526)) (q (w 0x34040ce402f8cbe 0x282c45e4033868e 0x9dc24a83ef0de6 0x2c02e80d315da) (w 0x23dc0078b8b0526 0x7e447d801304e6 0x5744a3896c8073 0x136009802b007b)))) (q (q (q (w 0x44406980730065 0x22e402681c710ea 0xce009802b001e 0xe415d806d005d) (w 0x3c13982d904be 0x144016802b02ba 0x1bec3f386030fe6 0xbe009803302f6)) (q (w 0xe61818faf12d9 0x194c471801511ad 0xe412f80b301a6 0x5ec0ae896d021a) (w 0x144019802f0056 0x317c15340398026 0xe41dc80c5211a 0x200401982df005e))) (q (q (w 0x574009800f104e 0xbe0a380510056 0x1ec0bd88151715 0x4c016802f0066) (w 0x2cc005402d8056 0x7c45c402f8176 0xb4009800f009a 0x14414b401f828e)) (q (w 0x4c016801f02be 0x31c054803c803f 0x4c007802b003e 0x21740f381868027) (w 0x238c47e84cd0bc6 0x14402c889311f6 0x4c54788d702c6 0x18f4474401f9aaa))))) (q (q (q (q (w 0xae44988b91402 0xb64458a011169 0xe8444d8a0111d5 0xae43a802b005a) (w 0x39cc455811d10e9 0x133402888fd0d0a 0x3f1447188b906a2 0x7c02c889311f6)) (q (w 0x35540098a8f11ae 0x7040a983dc803f 0x7e00f8146805b 0x355400983cd0495) (w 0xc740ac83da8067 0x235a01cc76100fa 0x224c01c812304b2 0x1446aa815300b2))) (q (q (w 0x22e2016c02d0026 0x1c6c38b403985c2 0xe6c07c88eb03de 0x16f443a89db15ae) (w 0xd445af82530cfe 0x22e4070865f1376 0x104a01ec7410f26 0xd4401e88d70d4e)) (q (w 0x224c01c88b911f6 0x4c47b805100b2 0x7c3a087791aaa 0xb401980d1000e) (w 0x23ec0fc8bec8073 0xee444984131172 0x1c016803900da 0x35543a087790066)))) (q (q (q (w 0x7e0a3801f0026 0x22e403b82230bd5 0xe2c0578893032a 0x4c00f8117000a) (w 0x238c2208892803f 0xce0ba801e805b 0x224a01cc1510f01 0x78443a8f0501f6)) (q (w 0x1de432f89bb07ba 0x7c0be80590e82 0xe5c6aa862903f2 0xf7201ec0330026) (w 0xd94471404d8382 0x24941f788931f8a 0x2740c5813907d2 0xb7c00583090306))) (q (q (w 0x35540098a8f11ae 0x158c156899c80a7 0x1e2c01580311172 0x1dcc3b889bb0ffe) (w 0x235c09183390eee 0x23dc4498d55151e 0x14c04081f70162 0x164057862903f2)) (q (w 0xb7c00982b900a2 0x355401e8033003e 0x7942aa81548057 0xccc19c87e3021a) (w 0x43421940539126 0x62c03f88f902d6 0xb7c184831f00a6 0x18a40fc87410ef2)))))) (q (q (q (q (q (w 0x1f8a029cd550026 0x14cc44983330aaa 0xb7c02980f301d6 0x18a40fc87410ef2) (w 0x224a029cd550026 0x14c46b805d8b4a 0xb7c009862903f2 0x1646aa803d003e)) (q (w 0xac3a087790066 0x415c0a0823a80a7 0x7cc09d81bf0612 0x7c009802b00a6) (w 0x7e42d2402b8066 0x35543a087790c52 0xee400f82df0026 0xe2029c02b1126))) (q (q (w 0xc240a080e501d6 0x14c0f981bf004a 0x4c01e802b0382 0x7e0a38033003e) (w 0x4c02890cb0581 0x2f7c1e84025803e 0x3484094899e8057 0x17bc4cf40338816)) (q (w 0x3c1c53c40399f82 0x23f48128c4a807b 0x18f43c689b911c6 0x17e50480539172) (w 0x1e40d440739172 0x22e438284b51566 0x1f8c7c788fd0d0a 0x224a03bcf4319a6)))) (q (q (q (w 0x23ec03b88b900be 0x16402b81530bda 0x4c028803d03ee 0x35540778163003e) (w 0xc8c0634025804a 0x9402bc1c1007b 0x14c4494025803e 0x65447d838b0446)) (q (w 0xc1a029c0130566 0x21ac45a81850b1a 0xa203bc0591182 0xd444d1802b00fa) (w 0x1b42014c12300ee 0x226c44888671d2a 0xa602c80291116 0x14408b805900a5))) (q (q (w 0xb02015c025003e 0x4c00f80538566 0x12bc84e4079804a 0x19a03fc01302f2) (w 0x1c9c29980a31f26 0x20540d9800901ca 0xacc1848b5103ee 0x43456a40678026)) (q (w 0x299c1b8807d035a 0xa4c1dd88b8810f 0x1f8c6c78087066a 0x2040058f431126) (w 0xb7c028806703ea 0x16403f828702fa 0xac009802500f2 0x23ea033c01f1aaa))))) (q (q (q (q (w 0x17e45c889300be 0x1e402c805100ce 0x1fe1a887ee80cf 0x1de445812300ed) (w 0x1f43b8823714cd 0x48c1a88ad5066a 0xa403b8cbf010f 0x22e404388928053)) (q (w 0x1e403388d711f6 0x15c012802b05be 0x1a6a00fc147003e 0x23f4471802593aa) (w 0x224c015c7a70e6e 0x7a02bc05110ea 0xd6c449406781ee 0x14e203cc7411172))) (q (q (w 0x2a043c0e901e2 0xf3400540998572 0x7c00980bb0166 0x34c04c409b9aaa) (w 0x2a3c46b80570222 0x19c00f815d0026 0x20d202bc09b1aaa 0x242204cc05504b2)) (q (w 0x22e40e983511222 0x264110889310ea 0x1f41438a670526 0x25b43b681bb11ae) (w 0x19c00f815d0026 0x197c4dd809b1aaa 0x14402b87410f26 0x4c15c802e80af)))) (q (q (q (w 0x224401288668133 0x6ec3f787371136 0x947dd8076804b 0x3f74012c8d711f6) (w 0x7e403e8c7b0196 0x3f1c5338b8b0442 0x26400982b902ba 0x7c033805700a2)) (q (w 0x12442f78bb48137 0xcb4449409fa0ae 0xa403b80250ff2 0x27c03e88d711f6) (w 0x385c0bc8221095e 0x264028809b0526 0x15c00f815d0572 0x966aa801300ce))) (q (q (w 0x1cc19180b91789 0x299c7e380870bde 0xa60098b8b0222 0x235c029807f1171) (w 0x23ec11d88930052 0x299c5c581f900fa 0x19c00f80131f8e 0x14402c802500ae)) (q (w 0x23ec1528892804b 0x22482b88b900fa 0x17c08880d30016 0x14401282931c2e) (w 0x574009805700b2 0x882012c067003e 0x135a014c013079a 0x54589883f00fa)))))))) (q (q (q (q (q (q (q (w 0xee40ae8123038a 0x1540b940539126 0xa443a8053043e 0x940288d5500ce) (w 0xbc80a4029803e 0x88443a89fd0d36 0x1f3c02883b902ba 0x355401483cd0cbe)) (q (w 0xf4012801f0026 0x7e0a380250382 0x145cd90df17f9 0xc62012c013003e) (w 0x58c6aa8af50422 0xa6009801f004a 0x3d74014823d0631 0x51c009801f004a))) (q (q (w 0x238c0d18fe0803f 0x52c0a48937015a 0x269407a87c7014e 0x14ec44984ff07da) (w 0x1b04362869f064e 0x3b241f788d70102 0xa140fb80ef0072 0x301402c803302c6)) (q (w 0x966aa8013003e 0xca407a869f09d1 0xfbc01640298102 0x9403e81290bf6) (w 0x355402c803311ae 0x39c19440258026 0x20429b85390d7a 0x1e4c1ca8026805b)))) (q (q (q (w 0x224c77986c30f8a 0x3fc193865f0e82 0xb401488b90202 0xa140fb80510be6) (w 0x54c02c81631aaa 0x3d2013c013003e 0x1b141938c070a52 0x20401385ef0d82)) (q (w 0x7c6aa828503ee 0x68a013c1630026 0x258a016c07503b6 0x1fac0f781ed0546) (w 0x1d7c04887190e2e 0xcdc1a6802d201a 0x1f3c3bc87f30082 0x180c449896d0ec2))) (q (q (w 0x29c45c865f0e82 0x185435e83ed122e 0xc3435685db0be6 0xf6c02c805101a2) (w 0x38c086802502a6 0x355414281f70d3e 0xb600f81630026 0xb42f78abf0d89)) (q (w 0x20401380e30652 0xa140fb815307b6 0x7c0b180131aaa 0x7a013c1f9004a) (w 0x2d4016c0650fee 0xa140fb86c3064e 0x7c02c81631aaa 0xb2019c07d0026))))) (q (q (q (q (w 0x164077803317c6 0x104c05189b100fa 0x9401385f51f82 0x3554142824b01de) (w 0x62a012c013003e 0x1a7c10983ed00ea 0x2040148329014e 0x9e0a980590202)) (q (w 0x238c43a81650055 0x164014c8d71126 0x7dc1258051004e 0x5645ed8163050a) (w 0x4d400f80c31aaa 0xb72013c013004a 0xae2de8cd315ee 0x3c144188bc1107d))) (q (q (w 0x1e46bd402d80aa 0x204c51c802d0316 0x1fcc32684951192 0x197c30188931376) (w 0x23dc2a9802b0526 0x17f4013841300b2 0x940ac85f517b6 0x7c6aa828503ee)) (q (w 0xc4a012c1630026 0x235c1f788930246 0x22414385fb00b2 0x95a013cd550026) (w 0x9c01281c10312 0x2a012c0f7003e 0x7240fb81a1013a 0x4c0128005015e)))) (q (q (q (w 0x45c5368e5a804f 0xae82b82490106 0x1a7c4a78a9f1b15 0xac16e813907d6) (w 0x2c0c1809d20ae 0x14057802703ea 0x9e0128013003e 0x45c0d98b5115d1)) (q (w 0x102c30381f702fe 0x1f440f83388057 0x98c7e38a6703f2 0x224c6698ef30356) (w 0x45c16f80e50ac6 0x2bc60281f70446 0x7c01588d71aaa 0xae01380250026))) (q (q (w 0xa4009852f003d 0x1640158051005b 0x45c052802c8057 0x144013802b0102) (w 0x7a013c059004a 0x1de402e402b95a6 0x235c20981f90e82 0x6cc16f8b510056)) (q (w 0x2bc0fb817f022e 0x9c01280131aaa 0x23e421f87608057 0x2c0d0809500fa) (w 0x154c02881950782 0x426c684402d803e 0x240fb82611f8e 0x4c6aa80af005a)))))) (q (q (q (q (q (w 0x2b4a016c01f0aa6 0xb408b81b316a2 0x9c02c8025003e 0x16401580290056) (w 0xb7c02e402980a2 0x1f42a990268057 0x1b0c410829314ce 0xe2c04183251172)) (q (w 0xb632f89bb1126 0x3d2c2098ef31eb5 0xb7c19086c30aa6 0x1d043bc802d022e) (w 0x9c01480051126 0x160128013003e 0x2b4c42e81971379 0x5744b6810d0226))) (q (q (w 0x197c4dd87a711ae 0x14017815d1126 0x81482b4005803e 0x3b408f40278112) (w 0x15944e440298162 0xdbc23581dd131a 0x70400f80510052 0x88c01581168053)) (q (w 0xee43a0877903f2 0x65458a81dc8057 0x95c016c1c10286 0xa420981f70056) (w 0x140368d55015e 0x4c00f8025004e 0x5401690148053 0x355405781f70442)))) (q (q (q (w 0x144014815d005e 0x9401380050772 0x92412b40158026 0x9c00281c1002a) (w 0x51c00f8013004a 0x334257804a800b 0x140a3860f03b2 0x16009801f00a2)) (q (w 0x7c0028f5d00d5 0x1b8c47440058026 0x7040f081928027 0x54c02c83dd11c6) (w 0x1b9447140159126 0x23cc1cc8848803f 0x4c7148194804b 0x23f2009c10b00b2))) (q (q (w 0x42c009801f803e 0x16432f89bb0716 0x4c0f483dc8027 0x7c012401380a2) (w 0x23944ca8844803f 0x224c43a801f1ffe 0x197c4dd838b0216 0x1a140128e94803f)) (q (w 0x14ec0508b62804b 0x224c47d88d70a66 0x23dc47e80250032 0x45c0d982df16a2) (w 0x14402c8013003e 0x1e72009c005002a 0x3bfc05f40199de6 0x9616583da803f))))) (q (q (q (q (w 0x940fb81e90285 0x154c27f40259a8e 0x1e72013cafd0d86 0xa632f89bb021a) (w 0x9c0148ad30031 0x5bc0fb88e703ba 0x6632f89bb0216 0x9e1ed82311665)) (q (w 0x7a014c1e10349 0xa458a81dd15a6 0x45c0d98b51004e 0x4c02c80250032) (w 0x4e002801500a2 0x6ea00ac05100e2 0x22e200cc761007e 0x24e4476401f8026))) (q (q (w 0xa7c37d898b046a 0x8040f64025800a 0x1c5c78487e903de 0x38401281c901a2) (w 0xe2c3c580150d5a 0x23c62e8209062a 0x262c3a08aeb0116 0x180c3f9829f0df6)) (q (w 0x23dc4498005003e 0x963a6812a803f 0x9e17183490665 0x540098257003d) (w 0x197c4dd80188027 0x333c7b28336802b 0x35cc672802716be 0x22c04988270e3a)))) (q (q (q (w 0x1ae421281fe8033 0x1e2c405863d0d6e 0x954464401f86a2 0x1400a807d0126) (w 0x40c45c402991da 0xae00a808f04ce 0xcda016c4b31285 0x1c7447e8a410056)) (q (w 0xae47d8201104e 0x14400980291125 0x235c60183728053 0x1c7410083390246) (w 0x3c02017c005104e 0x17a420e83fb044e 0xce10087850bca 0x14dc57e83ef1831))) (q (q (w 0x48c46b8c030a66 0xe60028201021a 0x4dc2fe843711ad 0xf637d87e70bce) (w 0x2144638fef1081 0xb401e403f8126 0x1e9401986651086 0xbb440387190fd2)) (q (w 0x41c1f58039005e 0x1bec3f386ad0c7e 0x1f410088270e3a 0x2140458093011e) (w 0x24c464802d800a 0x1b0a017c005002a 0x216c2ac853315fa 0x3144086811311ae))))))) (q (q (q (q (q (q (w 0xbc32f89bb0ec2 0x105c01b844e8067 0x1c0048e75029e 0x9ac79381c90192) (w 0x196c1f582691a26 0x12e42478491176a 0x7dc6a084b30592 0x21401f88c71082)) (q (w 0xbc019807d0126 0x4c0148051000a 0x93415840299126 0x29a411c83cb044a) (w 0x71c0e583668067 0x2ac0194037916e 0x29a414983e10f5a 0x145a019c1c10c7e))) (q (q (w 0xb3c521802d1fde 0xcc0498c9b0f5a 0x80419b833905c6 0xee444981230382) (w 0xb600288270e3a 0x4c0168c9b006d 0x1c4a009c0290382 0xa4c37e4025804a)) (q (w 0xce2014c9391086 0x45c16f83dd039e 0x262c1cc8029046a 0x20c413871d0df6) (w 0xa647688f70402 0x54127808b0049 0x317449d834d04f2 0x262c301878b1172)))) (q (q (q (w 0x23dc012c2010df6 0x224c01488ed061a 0x134a014c013000a 0x464150402d8402) (w 0xe604183da8067 0x93c138403d85a2 0x1d54421812b007a 0xcc04780850e22)) (q (w 0x29a401ec0430402 0x180c3c58013005a 0x1447688270e3a 0x3ef445c40298052) (w 0xcc00a808f0116 0x804413871d061a 0xa41498039002b 0x224c00288ed0026))) (q (q (w 0xce0e082488053 0x2c4403e8035059d 0x48c01b841f14d2 0x197c3e283b90382) (w 0x4c0198059000a 0x22e201cc0291126 0xdc1008f010796 0x14413871d0772)) (q (w 0x224c00980390066 0x95c03840338052 0xa400981c10492 0x7da009c0510066) (w 0x1a1400f40298286 0x2140818848803f 0xd241988f08806f 0x24ec3b1829f01c2))))) (q (q (q (q (w 0x10a201cc8ef116e 0x2784421885d03c6 0x1e9c46b896d0226 0x4c0ae865f1376) (w 0x25bc42d403f800a 0x1e2c46380391082 0x1bc37d898b0c06 0x26ec00289e10022)) (q (w 0x5744b681130cbe 0x5401e802c8023 0x180c3c5802b005e 0xfc00881bb0e3a) (w 0x25b4133865f1376 0x4c002882702ba 0x22e40138024802b 0x44100801511ee))) (q (q (w 0x5744b68267007e 0x14413871d0026 0x2a3a008c89300a2 0x7b40f740158186) (w 0x9d45af40258fd2 0x24c45888cf0032 0x9e13a83368033 0x1400a8d370371)) (q (w 0xae278827c802b 0x13445ff83fd1abd 0x1fcc0128799100e 0x180c1a683490f8a) (w 0x23c1048c5d0cbe 0x1de40134025984e 0x9e526874116ce 0xb6022808d10a9)))) (q (q (q (w 0x962017d0430055 0xbc01cc8b900b2 0x197c4dd8c5111ae 0x1443a089af0ec2) (w 0x924339402f800a 0x147e7802e807b 0xa6400f88fa805f 0x1d8430185db0056)) (q (w 0xe43a089af000a 0x14140863f11fa 0x26ec62888d70ec2 0x156a00fcd550cbe) (w 0x231429d81650b1a 0x8fc2fe80590d6a 0x1d7a015c6031016 0x21b401588d7005a))) (q (q (w 0x234456c88cf2196 0x358c0498019211e 0x440178281003e 0x197c3e78d5500a2) (w 0x40a43b04019800a 0x22e200fcd55002a 0x23dc0028477004a 0x7c6aa801511ae)) (q (w 0x5600880190bb6 0x1f40428eab1085 0x640028015003e 0x77c43540158022) (w 0x22d441c84cd14de 0x30c411682ee803f 0x79477f40259a42 0xd421d801f004e)))))) (q (q (q (q (q (w 0x1f404280590e2a 0x14400a82810ec2 0x355401288d70246 0x7e00280110032) (w 0x275447e883311c5 0x20fa013cc510e6e 0x3aac418843b058e 0x9c03e80850e2a)) (q (w 0x235c00f80590046 0x1400a8d55004a 0x224c008801900a2 0x1d0480b860a8023) (w 0x1f3400840158126 0x24dc0308d048033 0x4406f87cc803f 0x1942011c8f7000a))) (q (q (w 0x1443078ca3035e 0x9601180111aaa 0x402429b8495019d 0x21d2013c2330aa6) (w 0x4843fb8049161a 0x1ec446b884307ea 0x182c03780d50cbe 0x23b401380050126)) (q (w 0x182c00a810d053a 0x232400287cd001e 0x960118011004a 0x333c38b87490179) (w 0x23f2013c29919ae 0x4ac13f402b80a2 0x1d340008017005b 0xa5406a8ccf004e)))) (q (q (q (w 0x5e01288fa8003 0x5c0158ccb0001 0x1bc00a8793135e 0x176c19587410c16) (w 0x6400880050126 0x37406d8a488003 0x25b43b0808f0206 0x2ce200ac8271002)) (q (w 0x40a00bc0d701b2 0x4464402f811e 0x13dc3f68ace8003 0x4fc52484d507c6) (w 0x335c66787a30ed2 0x332c57582950532 0x1d3401640358f26 0x2bac14a8ccf03fa))) (q (q (w 0x177c35a402d935e 0x4fc52486690a36 0x11c3b4803504fe 0x2bac0168ccf02e2) (w 0x26bc32f89bb0376 0x209c40086031016 0x5c3a087931996 0x23b4016c685002a)) (q (w 0xba01ac09311f6 0x2b640168015002e 0x1b5c01a88c7119e 0x9400080190056) (w 0x18fc008832b000a 0x81c00240018046 0x9608d85308047 0x317450487f71085))))) (q (q (q (q (w 0x2eb443b402b800a 0x236447284cd0fee 0x23f402c802b108a 0x10c4011807d0186) (w 0x8e32f87cf000a 0x2ed2015c1d1003d 0x183c015807d1c1a 0x43a080050046)) (q (w 0x8e00c80510022 0x1ac0bb81f31425 0x1aa015c00d000a 0x7c1498e1502ee) (w 0x1aa00fc741000a 0x1f47068bb50406 0x144011802b003e 0x44000800d000a))) (q (q (w 0xd641888b4a801b 0xa640908cd103de 0x240446c88e5052a 0x16445c84bd096e) (w 0x197c4dd87610376 0x3b9200fc005001e 0xfbc21d8137036a 0x1334258894f091e)) (q (w 0x1f3c45988b51072 0x40a011c07d0cbe 0x237c7328015002e 0x972015c08f11ba) (w 0x60410b833f12b6 0xb6002800b04be 0x1ea4292811510c9 0x1f441e7887503ca)))) (q (q (q (w 0xc4258802d0272 0x317418a838b0006 0x22c3c9832b0412 0xfbc5ff8405011e) (w 0x197c3e2807d0182 0x21401180510056 0x7c413880100b2 0x2a3c007874118e6)) (q (w 0x240a001c0051aaa 0x2ffc00189010206 0x14401580c107de 0x23c04280590046) (w 0x197c3e2801f00fa 0x3c0028d55151e 0xe00680110002 0x77c034845b0075))) (q (q (w 0x5c298401f8962 0xdc424883f14a2 0x23f43d48875003e 0x1f4047800b00a2) (w 0x10c400e8793097a 0x16400287cd152e 0x83a00bc8f70e82 0x2c1a0821b03e2)) (q (w 0x422200fc00504be 0x77c034845b04de 0x260698009000a 0x23c01b8025107d) (w 0x8c004801e8047 0xe2c47e87a910ea 0x12f462e807d0056 0x3c02884310f26))))))))) (q (q (q (q (q (q (w 0x143a08059002e 0x34001801911ee 0x6b2001c0110002 0x1e0998007081a) (w 0x440008003028a 0x6ec01384b68007 0x5408d81210206 0x332c4d7865f1376)) (q (w 0x2302004c7410f26 0x272a00ac8bf0696 0xd8400e8865025e 0x202c35a8a330d0a) (w 0x5e27a853b0c06 0x21240a680b713f1 0x5c218854b1536 0x30c429d85fd002a))) (q (q (w 0x1420584f505ce 0x202c6aa8051001e 0x352c21c40158c06 0x16445a84cd175a) (w 0x3c45f88c11166 0x197c3e787c500a2 0x2446b4017802a 0x1ba44b788648013)) (q (w 0x2425788df1096 0x5400b88fb0862 0x176c19580050c06 0xc006801100a2) (w 0x1c00540098002 0xb6a003c01d0042 0x1ec0be80970212 0x15540ae83410016)))) (q (q (q (w 0x2c940dd8be513fe 0x1f41f5846f08e6 0x2a5c40888f1152a 0x1b9c02884af04aa) (w 0xc007801d000e 0x34004865f1376 0x29d2003c0110002 0x23c46ab8d5b0bae)) (q (w 0x1c0a28059095e 0x400880030012 0x125c5a94001801a 0x11ec0b8847d026e) (w 0x22d4796853d099a 0x35cc45f88bb0dba 0x1f144dd81231162 0xe413865f0f9e))) (q (q (w 0x14f45a9849708f9 0x11ec04981370e06 0x242446884cd048e 0x1f144dd88eb1206) (w 0x3cb2003c65f0f9e 0x26ec036875f02ce 0x2ad2004c65f0f9e 0x3ac484184c3072a)) (q (w 0x2433882130fee 0x48c0e088b900a2 0xee432f87c51126 0x2e02c80050002) (w 0x224c036804d0005 0x144004810b0772 0x1b402c800b0006 0x41dc88930246))))) (q (q (q (q (w 0xf0c0874003800a 0x17f40ec40098002 0x1a1478086b703f2 0xf2447d800706a2) (w 0x164004805b0a76 0x1de440580030786 0x143a08603104e 0x41dc88930246)) (q (w 0x1e17481f68007 0x7040c881dd02c2 0x2e08583dc8013 0x70445c8b290012) (w 0x15ca004c0030002 0x2d4c5c984d908b2 0x3d0c822400d87ee 0x3024006853d06f6))) (q (q (w 0x5b40b881370a76 0x133412387b10f9e 0x16420f865f1626 0x241e182cf0126) (w 0x224c09180050006 0x2c4a001c0010772 0x358a004c1231ae6 0x48c0e08b13007a)) (q (w 0x1400083b91126 0x36001801302ba 0xecc78087f7208d 0x1de46b180931db6) (w 0x48c00487411626 0x1400083b91126 0x34001801302ba 0x17ac00040038f9a)))) (q (q (q (w 0x240e5804e8013 0x2001c0010006 0x1f4211400993c6 0x197c3e78b130af2) (w 0x209c1ab86dc801b 0x224c091806d0382 0xc21080590772 0x1452008c0090002)) (q (w 0x12c4553878109d6 0x141c669810d0a76 0xfbc20281370a42 0x197c3e280030382) (w 0x5600083b9099a 0x1a9428980a5034d 0x101400a8cd30d46 0xc21080510382))) (q (q (w 0x12a459140158002 0x5200bc92507ce 0x355447180170442 0x514004842100b2) (w 0x44000806d0006 0x924014836c8023 0x38a401440158382 0x5e42c883f05d2)) (q (w 0x59409b83ef0019 0x70c0e28017099a 0x3c44981230382 0x2c43a400d8772) (w 0xc02c81c1001a 0x339a005c0010022 0x351429d85af0b0e 0x197c3e787c50382)))))) (q (q (q (w 0x24471818f0772 0x2602c80010006 0x7041b68ce90029 0x293c1ca8062801b) (w 0x224c09181c1001a 0x5a006c3b9001e 0x70451788e904a2 0x4600788930772)) (q (w 0x441238daf149d 0x5745898085001a 0x3c44980130246 0x1f143e787790012) (w 0x164005865f0e82 0x41dc81c1000a 0x1c0ee40058006 0x1b400d82b6800f))) (q (q (w 0x574019400b8382 0x3d0c841855d0016 0x14ec2c384ed000e 0x2ca42e48123059a) (w 0x224c17f84af12ce 0x14004800f0322 0x41dc81c10006 0x28e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h31 h53 h55 h59 h61 h79 h92 h95 h112 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,Z935,(R Z1772 u33 33),Z2655⟩,⟨⟨(R u15 Z305 15),Z4019,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1156,(R Z1983 u55 55),(R Z2962 u123 123)⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,Z1273,(R u98 Z2145 98),(R u63 Z3268 63)⟩,⟨Z654,(R u125 Z1483 125),(R u125 Z2312 125),Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u34 Z1810 34),(R Z2694 u114 114)⟩,⟨⟨(R Z347 u79 79),Z4054,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1192,(R Z2033 u48 48),Z3010⟩,⟨(R u15 Z530 15),(R u82 Z1323 82),(R Z2191 u59 59),Z3337⟩,⟨Z716,Z1516,(R u112 Z2368 112),Z3644⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3912,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1052,(R (R Z1875 u33 33) u53 53),Z2872⟩,⟨⟨Z398,Z4078,Z398,Z398⟩,Z1217,(R u112 Z2057 112),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z573,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2231,Z3488⟩,⟨Z777,Z1552,(R u112 Z2479 112),Z3719⟩⟩,⟨⟨⟨Z244,Z3937,Z244,Z244⟩,(R u82 Z1113 82),(R u98 Z1932 98),Z2912⟩,⟨⟨Z429,Z4127,Z429,Z429⟩,Z1236,Z2100,(R Z3199 u61 61)⟩,⟨(R u15 Z620 15),Z1413,(R u112 Z2266 112),Z3542⟩,⟨(R u112 Z819 112),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2610,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,Z1780,(R Z2670 u50 50)⟩,⟨⟨Z310,Z4034,Z310,Z310⟩,(R Z1176 u95 95),Z1997,Z2971⟩,⟨⟨(R Z509 u66 66),Z4167,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1285 u81 81),(R u98 Z2154 98),Z3317⟩,⟨(R Z666 u79 79),(R Z1494 u95 95),Z2335,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),(R u98 Z1826 98),(R Z2699 u114 114)⟩,⟨⟨(R Z352 u79 79),Z4061,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1200,(R u112 Z2042 112),(R Z3016 u114 114)⟩,⟨Z542,(R Z1337 u92 92),Z2198,Z3395⟩,⟨Z721,Z1529,Z2374,Z3670⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3916,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1074 u81 81) u117 117),Z1887,(R Z2881 u55 55)⟩,⟨⟨Z402,(R (R Z4109 u53 53) u117 117),Z402,Z402⟩,Z1224,Z2067,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z598,Z1395,Z2243,Z3495⟩,⟨(R u15 Z782 15),Z1620,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3733⟩⟩,⟨⟨⟨Z275,Z3945,Z275,Z275⟩,(R u82 Z1120 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,(R Z2111 u97 97),(R u125 Z3209 125)⟩,⟨Z628,Z1447,Z2273,Z3553⟩,⟨(R u112 Z823 112),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,Z1792,Z2679⟩,⟨⟨(R u15 Z318 15),Z4040,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R Z2990 u50 50)⟩,⟨(R u15 Z517 15),(R u18 Z1293 18),(R u98 Z2161 98),Z3321⟩,⟨Z671,Z1503,(R Z2355 u48 48),Z3618⟩⟩,⟨⟨⟨Z159,Z3896,Z159,Z159⟩,(R u82 Z1009 82),(R u98 Z1837 98),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z378,Z4067,Z378,Z378⟩,Z1208,(R u112 Z2046 112),Z3087⟩,⟨Z554,Z1349,(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨(R u15 Z726 15),Z1538,(R u63 Z2396 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3924,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),Z1905,Z2898⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,Z1228,Z2080,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z612 u92 92),Z1401,(R u112 Z2254 112),Z3505⟩,⟨Z789,(R Z1629 u31 31),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3741⟩⟩,⟨⟨⟨Z282,Z3951,Z282,Z282⟩,Z1130,(R u98 Z1949 98),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1256 u17 17),(R Z2116 u97 97),Z3220⟩,⟨(R u15 Z633 15),Z1464,Z2294,Z3572⟩,⟨(R u82 Z906 82),Z1751,Z2636,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z964 u81 81),Z1799,Z2690⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,Z1187,Z2017,Z2995⟩,⟨(R u15 Z524 15),(R u18 Z1306 18),Z2172,Z3327⟩,⟨Z694,Z1510,(R u112 Z2359 112),Z3633⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3903,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u98 Z1841 98),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z388,(R (R Z4074 u53 53) u117 117),Z388,Z388⟩,Z1213,Z2053,(R Z3094 u59 59)⟩,⟨(R Z561 u79 79),(R (R Z1367 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨(R (R u15 Z747 15) u31 31),Z1542,(R u63 (R u15 Z2402 15) 63),Z3704⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3930,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4120,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1232,(R Z2089 u33 33),Z3190⟩,⟨(R Z616 u92 92),Z1407,Z2259,Z3525⟩,⟨Z815,(R (R Z1653 u92 92) u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3763⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3958,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z1962,(R u125 Z2955 125)⟩,⟨⟨Z460,(R (R Z4159 u53 53) u117 117),Z460,Z460⟩,Z1264,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),(R Z2302 u61 61),Z3579⟩,⟨Z917,Z1765,(R (R Z2645 u119 119) u123 123),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3841,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z936,Z1777,Z2656⟩,⟨⟨Z306,(R (R Z4029 u53 53) u117 117),Z306,Z306⟩,Z1158,(R Z1984 u55 55),Z2965⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,Z1274,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨Z663,(R u125 Z1491 125),(R u125 Z2319 125),Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R u34 Z1811 34),(R Z2695 u114 114)⟩,⟨⟨(R Z348 u79 79),Z4055,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1197,(R u112 Z2039 112),(R Z3012 u114 114)⟩,⟨(R u15 Z531 15),(R u82 Z1331 82),(R Z2193 u59 59),Z3339⟩,⟨Z718,Z1525,(R u112 Z2369 112),Z3649⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3913 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1063,(R (R Z1877 u33 33) u53 53),Z2877⟩,⟨⟨Z399,Z4103,Z399,Z399⟩,Z1218,Z2060,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z574,(R (R Z1391 u92 92) u123 123),Z2232,Z3489⟩,⟨(R u15 Z778 15),Z1606,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3721⟩⟩,⟨⟨⟨Z249,Z3938,Z249,Z249⟩,(R u82 Z1114 82),(R u98 Z1936 98),Z2922⟩,⟨⟨(R u65 Z434 65),(R (R Z4128 u53 53) u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1239,Z2102,(R Z3200 u61 61)⟩,⟨(R u15 Z621 15),Z1414,(R u112 Z2267 112),Z3543⟩,⟨Z820,(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3858,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z950,Z1789,(R Z2671 u50 50)⟩,⟨⟨(R u15 Z314 15),Z4035,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),Z2977⟩,⟨(R Z510 u66 66),(R Z1286 u81 81),(R u98 Z2157 98),Z3318⟩,⟨(R Z667 u79 79),Z1500,Z2337,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),(R u98 Z1827 98),Z2753⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,Z1201,Z2043,(R Z3017 u114 114)⟩,⟨Z546,Z1341,Z2200,Z3399⟩,⟨Z722,Z1530,Z2375,Z3680⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3917,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1075 u81 81) u117 117),Z1893,(R Z2883 u55 55)⟩,⟨⟨Z403,Z4110,Z403,Z403⟩,Z1225,Z2070,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z600,Z1397,(R u112 Z2250 112),Z3496⟩,⟨(R u15 Z783 15),Z1623,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3735⟩⟩,⟨⟨⟨Z276,Z3946,Z276,Z276⟩,(R u82 Z1121 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,(R Z2112 u97 97),(R u125 Z3210 125)⟩,⟨(R u15 Z630 15),Z1452,Z2276,Z3559⟩,⟨(R Z824 u79 79),(R u98 Z1739 98),Z2623,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,Z961,(R Z1794 u97 97),Z2680⟩,⟨⟨(R u15 Z320 15),(R (R Z4045 u53 53) u117 117),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1182,(R (R Z2010 u111 111) u119 119),(R Z2991 u50 50)⟩,⟨(R u15 Z518 15),(R u18 Z1297 18),(R u98 Z2163 98),Z3323⟩,⟨Z674,Z1504,(R u112 Z2356 112),Z3619⟩⟩,⟨⟨⟨Z172,Z3900,Z172,Z172⟩,(R u82 Z1012 82),(R u98 Z1838 98),Z2793⟩,⟨⟨Z381,Z4068,Z381,Z381⟩,Z1210,Z2047,Z3091⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨(R u15 Z729 15),Z1539,(R u63 (R u15 Z2398 15) 63),Z3688⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3925,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R u34 Z1906 34),Z2901⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1229,Z2083,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z613,Z1403,(R u112 Z2255 112),Z3517⟩,⟨Z791,(R Z1630 u31 31),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3742⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,Z1132,(R u98 Z1950 98),(R u125 Z2945 125)⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1259 u17 17),Z2117,Z3222⟩,⟨(R u15 Z634 15),(R (R Z1469 u31 31) u61 61),(R Z2297 u61 61),Z3574⟩,⟨(R u82 Z907 82),Z1754,(R (R Z2641 u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z966 u81 81),(R u34 Z1801 34),Z2691⟩,⟨⟨Z336,Z4049,Z336,Z336⟩,Z1189,Z2021,Z3003⟩,⟨(R u15 Z525 15),(R u18 Z1308 18),Z2174,Z3328⟩,⟨Z695,Z1512,Z2362,Z3635⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3906,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1046 u17 17) u53 53),Z1852,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z389,Z4075,Z389,Z389⟩,Z1214,(R u112 Z2054 112),(R Z3096 u59 59)⟩,⟨(R Z563 u79 79),Z1381,Z2223,Z3464⟩,⟨(R (R u15 Z748 15) u31 31),Z1545,(R u112 Z2472 112),Z3706⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3934,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4121,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1233,Z2091,Z3194⟩,⟨(R Z617 u92 92),Z1410,(R u112 Z2261 112),Z3536⟩,⟨(R u112 Z816 112),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2594,Z3765⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3959,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z1971,(R u125 Z2956 125)⟩,⟨⟨Z471,(R (R Z4160 u53 53) u117 117),Z471,Z471⟩,Z1265,(R u34 Z2126 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z650,Z1478,Z2307,Z3582⟩,⟨Z922,(R Z1768 u33 33),(R (R Z2646 u119 119) u123 123),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u17 17),Z1778,Z2664⟩,⟨⟨(R u15 Z308 15),Z4030,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1161,Z1985,Z2966⟩,⟨⟨Z501,Z4165,Z501,Z501⟩,Z1277,(R u98 Z2151 98),(R u63 Z3271 63)⟩,⟨Z664,(R u125 Z1492 125),(R Z2324 u111 111),Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u34 Z1813 34),(R Z2696 u114 114)⟩,⟨⟨(R Z350 u79 79),Z4059,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1198,Z2040,(R Z3013 u114 114)⟩,⟨Z532,(R u82 Z1332 82),(R Z2195 u59 59),Z3341⟩,⟨Z719,Z1527,(R u112 Z2370 112),Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3914,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1071 u81 81) u117 117),Z1880,Z2878⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,Z1222,Z2064,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z575,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2233,Z3491⟩,⟨(R u15 Z779 15),Z1617,(R u112 (R Z2483 u111 111) 112),Z3722⟩⟩,⟨⟨⟨Z261,Z3939,Z261,Z261⟩,(R u82 Z1115 82),(R u98 Z1937 98),Z2932⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1241,Z2103,(R Z3201 u61 61)⟩,⟨(R u15 Z622 15),Z1416,(R u112 Z2268 112),Z3546⟩,⟨(R u112 Z821 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2616 u55 55) u59 59),Z3787⟩⟩⟩,⟨⟨⟨⟨Z88,Z3859,Z88,Z88⟩,Z951,Z1790,(R Z2673 u50 50)⟩,⟨⟨(R u15 Z315 15),Z4038,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1179 u95 95) u119 119),(R Z2006 u111 111),Z2978⟩,⟨Z512,Z1288,(R u98 Z2158 98),Z3319⟩,⟨(R Z668 u79 79),Z1501,Z2339,Z3615⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,(R u82 Z1000 82),(R u98 Z1828 98),Z2767⟩,⟨⟨Z374,Z4063,Z374,Z374⟩,Z1202,Z2044,Z3071⟩,⟨Z547,Z1343,Z2205,Z3403⟩,⟨Z723,Z1532,Z2380,Z3683⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),(R (R Z1901 u97 97) u117 117),(R Z2884 u55 55)⟩,⟨⟨Z404,Z4111,Z404,Z404⟩,Z1226,Z2076,(R u127 (R u125 Z3154 125) 127)⟩,⟨Z606,Z1399,Z2252,Z3498⟩,⟨(R u15 Z785 15),(R Z1627 u31 31),(R (R u112 Z2487 112) u128 128),Z3737⟩⟩,⟨⟨⟨Z277,Z3949,Z277,Z277⟩,Z1126,(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),(R (R Z4153 u53 53) u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,(R Z2114 u97 97),(R u125 Z3211 125)⟩,⟨(R u15 Z631 15),Z1453,Z2281,Z3560⟩,⟨(R u18 Z890 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R Z1795 u97 97),Z2681⟩,⟨⟨Z329,Z4046,Z329,Z329⟩,Z1184,Z2011,Z2992⟩,⟨(R u15 Z519 15),(R u18 Z1299 18),Z2166,Z3324⟩,⟨Z675,Z1506,(R u112 Z2357 112),Z3620⟩⟩,⟨⟨⟨Z185,Z3901,Z185,Z185⟩,Z1023,(R u98 Z1839 98),Z2794⟩,⟨⟨Z384,Z4069,Z384,Z384⟩,Z1211,(R u112 Z2051 112),(R Z3092 u59 59)⟩,⟨(R Z559 u79 79),(R (R Z1364 u31 31) u59 59),(R Z2220 u123 123),Z3460⟩,⟨(R u15 Z735 15),Z1540,(R u63 Z2399 63),Z3691⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3928,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),(R u34 Z1910 34),Z2904⟩,⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1230,(R Z2086 u33 33),(R u125 (R Z3175 u117 117) 125)⟩,⟨(R Z614 u92 92),Z1404,(R u112 Z2256 112),Z3521⟩,⟨Z794,(R Z1631 u31 31),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3745⟩⟩,⟨⟨⟨Z288,(R (R Z3956 u53 53) u117 117),Z288,Z288⟩,Z1135,Z1955,Z2947⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,(R Z1260 u17 17),(R u34 Z2119 34),Z3223⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R Z2299 u61 61),Z3575⟩,⟨(R u82 Z910 82),Z1763,(R (R Z2642 u119 119) u123 123),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z967 u81 81),(R u34 Z1802 34),Z2692⟩,⟨⟨Z342,Z4050,Z342,Z342⟩,Z1190,Z2027,Z3004⟩,⟨Z528,(R u82 Z1319 82),Z2179,Z3333⟩,⟨Z699,Z1513,Z2364,Z3639⟩⟩,⟨⟨⟨Z194,Z3907,Z194,Z194⟩,(R (R Z1048 u17 17) u53 53),Z1854,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z392,Z4076,Z392,Z392⟩,Z1215,(R u112 Z2055 112),Z3111⟩,⟨(R Z564 u79 79),(R (R Z1388 u92 92) u95 95),Z2226,Z3465⟩,⟨(R (R u15 Z749 15) u31 31),Z1546,(R u112 Z2474 112),Z3716⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3935 u53 53) u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1108 82),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4122,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,Z2093,Z3195⟩,⟨Z618,Z1411,(R u112 Z2262 112),Z3538⟩,⟨Z817,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2597,Z3771⟩⟩,⟨⟨⟨Z300,Z3960,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R Z1979 u55 55),(R u125 Z2957 125)⟩,⟨⟨Z486,(R (R Z4161 u53 53) u117 117),Z486,Z486⟩,Z1267,(R u34 Z2128 34),(R u63 Z3265 63)⟩,⟨Z652,(R u125 Z1480 125),(R u125 Z2308 125),Z3589⟩,⟨Z924,(R Z1769 u33 33),Z2647,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z941 u17 17),Z1779,Z2665⟩,⟨⟨(R u15 Z309 15),Z4032,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1167,Z1991,Z2968⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,(R Z1282 u81 81),(R u98 Z2152 98),(R u63 Z3273 63)⟩,⟨(R Z665 u79 79),(R u125 Z1493 125),Z2329,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),Z1824,(R Z2697 u114 114)⟩,⟨⟨(R Z351 u79 79),(R (R Z4060 u53 53) u117 117),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1199,Z2041,(R Z3015 u114 114)⟩,⟨Z541,(R u82 Z1334 82),(R Z2196 u59 59),Z3392⟩,⟨Z720,Z1528,(R u112 Z2371 112),Z3654⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3915,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1072 u81 81) u117 117),Z1882,(R Z2880 u55 55)⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,Z1223,Z2065,(R (R Z3123 u92 92) u128 128)⟩,⟨Z588,(R (R Z1393 u95 95) u123 123),Z2239,Z3493⟩,⟨(R u15 Z780 15),Z1618,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3724⟩⟩,⟨⟨⟨Z262,Z3944,Z262,Z262⟩,(R u82 Z1119 82),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1242,Z2106,(R u125 Z3208 125)⟩,⟨Z625,Z1418,Z2269,Z3547⟩,⟨(R u112 Z822 112),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,Z952,Z1791,Z2678⟩,⟨⟨(R u15 Z317 15),Z4039,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),(R Z2989 u50 50)⟩,⟨(R u15 Z513 15),(R u18 Z1290 18),(R u98 Z2160 98),Z3320⟩,⟨(R Z670 u79 79),Z1502,(R Z2351 u48 48),Z3616⟩⟩,⟨⟨⟨Z158,Z3895,Z158,Z158⟩,(R u82 Z1008 82),(R u98 Z1836 98),Z2768⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,Z1205,(R u112 Z2045 112),Z3086⟩,⟨Z548,Z1344,Z2211,Z3434⟩,⟨(R u15 Z725 15),Z1534,(R u63 Z2394 63),Z3684⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3923,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),(R (R Z1903 u97 97) u117 117),Z2897⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,Z1227,Z2077,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z609,Z1400,Z2253,Z3500⟩,⟨Z788,(R Z1628 u31 31),Z2488,Z3739⟩⟩,⟨⟨⟨Z281,Z3950,Z281,Z281⟩,Z1129,(R u98 Z1948 98),(R u125 Z2943 125)⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1254,(R Z2115 u97 97),(R u125 Z3212 125)⟩,⟨(R u15 Z632 15),Z1455,Z2285,Z3561⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,Z2630,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,(R Z1796 u97 97),Z2682⟩,⟨⟨Z330,Z4047,Z330,Z330⟩,Z1186,Z2014,Z2994⟩,⟨Z522,(R u18 Z1303 18),Z2170,Z3325⟩,⟨Z679,Z1509,(R u112 Z2358 112),Z3632⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,Z1025,(R u98 Z1840 98),Z2795⟩,⟨⟨Z387,Z4073,Z387,Z387⟩,Z1212,(R u112 Z2052 112),(R Z3093 u59 59)⟩,⟨(R Z560 u79 79),(R (R Z1366 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨(R (R u15 Z745 15) u31 31),Z1541,(R u63 (R u15 Z2401 15) 63),Z3703⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3929,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4119 u53 53) u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R Z2088 u33 33),Z3177⟩,⟨(R Z615 u92 92),Z1406,Z2257,Z3524⟩,⟨Z814,Z1646,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3957,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1141,Z1958,Z2948⟩,⟨⟨Z459,(R (R Z4158 u53 53) u117 117),Z459,Z459⟩,Z1262,(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R Z2300 u61 61),Z3578⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1764,(R Z2644 u123 123),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u34 Z1803 34),Z2693⟩,⟨⟨Z345,Z4053,Z345,Z345⟩,Z1191,Z2030,Z3007⟩,⟨(R u15 Z529 15),(R u82 Z1322 82),Z2185,Z3335⟩,⟨Z715,Z1515,(R u112 Z2367 112),Z3641⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3908,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1051,Z1867,Z2859⟩,⟨⟨Z395,Z4077,Z395,Z395⟩,Z1216,Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨Z565,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2227,Z3467⟩,⟨(R (R u15 Z750 15) u31 31),Z1551,(R u112 Z2476 112),Z3718⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3936,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),(R u34 Z1924 34),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4123,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2094,(R Z3198 u61 61)⟩,⟨(R u15 Z619 15),Z1412,Z2265,Z3540⟩,⟨(R u112 Z818 112),(R (R Z1656 u95 95) u128 128),Z2598,Z3773⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4017,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1155 u31 31) u55 55),(R Z1982 u55 55),Z2958⟩,⟨⟨Z488,Z4162,Z488,Z488⟩,Z1271,(R u34 Z2134 34),(R u63 Z3266 63)⟩,⟨Z653,(R u125 Z1482 125),(R u125 Z2310 125),Z3591⟩,⟨Z934,(R Z1770 u33 33),Z2652,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
