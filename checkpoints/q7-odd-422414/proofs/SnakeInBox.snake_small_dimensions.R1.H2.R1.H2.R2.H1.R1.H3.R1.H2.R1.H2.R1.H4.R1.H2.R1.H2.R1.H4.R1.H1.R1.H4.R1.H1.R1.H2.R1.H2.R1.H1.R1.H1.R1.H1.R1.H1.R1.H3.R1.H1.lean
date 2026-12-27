import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2076578 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218677297294) (lf 16443416725) (lf 3441009)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 136904835670185) (lf 128655746220096)) (node (lf 10537361555) (lf 103366643826858) (lf 1675403390463148084) (lf 10537361555)) (node (lf 1035927981128999046) (lf 14027399367) (lf 3457327) (lf 1035927981128999046))) (node (node (lf 13356032135) (lf 132503030849705) (lf 136903761928345) (lf 3187075)) (node (lf 12013756563) (lf 101167352135830) (lf 1941613) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 13872528070710125199416) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 1679437) (lf 3522875) (lf 32438747504683))) (node (node (lf 10403029131) (lf 1466419) (lf 194620672491619) (lf 131951059927056)) (node (lf 3691175955) (lf 106115288719529) (lf 62129722695761) (lf 3691175955)) (node (lf 1297054836503805968) (lf 70922862534705) (lf 16376365244) (lf 1297054836503805968)) (node (lf 1053937981860438154) (lf 183623811153990) (lf 3408215) (lf 1053937981860438154))) (node (node (lf 1171471) (lf 837769598330101906) (lf 127558852591782) (lf 128654538260526)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 1666395641519816786) (lf 84628054252200188107210772)) (node (lf 30239724216359) (lf 1679561) (lf 3514795) (lf 30239724216359)) (node (lf 1433647) (lf 679955) (lf 3408231) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 35737416622121) (lf 188022394601542) (lf 3391859)) (node (lf 7674638256168252833928) (lf 1499191) (lf 1925227) (lf 1917034)) (node (lf 102814874558603) (lf 1548349) (lf 136905641320629) (lf 102814874558603)) (node (lf 11879653543) (lf 15638077641) (lf 3359031) (lf 11879653543))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 136354006106264) (lf 3383707)) (node (lf 15944596496403) (lf 35737953558581) (lf 132507057873101) (lf 15944596496403)) (node (lf 10805764239) (lf 12953559197) (lf 136905641238713) (lf 10805764239)) (node (lf 58827831861259) (lf 6241787981) (lf 3522881) (lf 58827831861259))) (node (node (lf 13624270987) (lf 63225878470707) (lf 16242229475) (lf 1245208)) (node (lf 10268893319) (lf 136901614297257) (lf 13577380161132188991536) (lf 10268893319)) (node (lf 10805780625) (lf 96718788228421268288176160) (lf 8658034801) (lf 10805780625)) (node (lf 7315365933) (lf 1712209) (lf 3539287) (lf 7315365933))) (node (node (lf 3154239495) (lf 1482805) (lf 66527500755017) (lf 105565330604086)) (node (lf 119307280507017) (lf 33539064487979) (lf 134706483716275) (lf 119307280507017)) (node (lf 56628540137479) (lf 1630279) (lf 3391763) (lf 56628540137479)) (node (lf 11142112670088899674150) (lf 7852433491) (lf 3539303) (lf 11142112670088899674150)))) (node (node (node (lf 79187223900077411688054791) (lf 62125695688721) (lf 1777753) (lf 3539315)) (node (lf 3422773267) (lf 11437260579666835947542) (lf 1630362445917470762) (lf 128658296356966)) (node (lf 33537051025429) (lf 106115557187765) (lf 16712114357) (lf 33537051025429)) (node (lf 12416589993) (lf 15638012041) (lf 3506487) (lf 12416589993))) (node (node (lf 900803498022609030) (lf 132504104607913) (lf 190221686226970) (lf 3506559)) (node (lf 954848893111279762) (lf 66524816023607) (lf 130307900154029) (lf 954848893111279762)) (node (lf 1269903) (lf 4362592315) (lf 136905573990584) (lf 1269903)) (node (lf 129204361732267) (lf 15906480331) (lf 3293509) (lf 129204361732267))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 1612345848116297798) (lf 126454307012636)) (node (lf 12282159239) (lf 136901614280857) (lf 132507057856689) (lf 12282159239)) (node (lf 106113677861009) (lf 106115557105825) (lf 3162371) (lf 106113677861009)) (node (lf 15906218155) (lf 12396716465226405969936) (lf 3473755) (lf 15906218155))) (node (node (lf 96216999387271) (lf 7852236853) (lf 13282196226605859799080) (lf 131953610063926)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 134156727894194) (lf 7969714099905612644488)) (node (lf 100616656707719) (lf 6912794631) (lf 3195173) (lf 100616656707719)) (node (lf 97318524510375) (lf 14564368595) (lf 3391851) (lf 97318524510375)))) (node (node (node (lf 11208351879) (lf 97318524526737) (lf 5973286937) (lf 3252619)) (node (lf 12013707411) (lf 101717107957911) (lf 129758144512202) (lf 133057014022256)) (node (lf 121506840682637) (lf 12685107381) (lf 70926621122617) (lf 121506840682637)) (node (lf 15637881001) (lf 614411) (lf 3391803) (lf 15637881001))) (node (node (lf 1812062219) (lf 8855234388183685070992) (lf 14832738461) (lf 100065222246416)) (node (lf 30238247673875) (lf 94300641436780481642561560) (lf 15906480301) (lf 30238247673875)) (node (lf 18143888220177) (lf 4228341807) (lf 16443613373) (lf 18143888220177)) (node (lf 129205167055019) (lf 14027432077) (lf 3440975) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 128108608643239) (lf 102266258800686)) (node (lf 48930482233367) (lf 136901614182553) (lf 132506722107568) (lf 48930482233367)) (node (lf 1482921) (lf 106115490054304) (lf 3326211) (lf 1482921)) (node (lf 12684992653) (lf 1728595) (lf 3514795) (lf 12684992653))) (node (node (lf 44532435656719) (lf 16443154611) (lf 136904835915977) (lf 128655343566906)) (node (lf 1269787) (lf 103916399648939) (lf 133605831098546) (lf 1269787)) (node (lf 127005338427527) (lf 5973352521) (lf 3309867) (lf 127005338427527)) (node (lf 792729753094504590) (lf 16443449557) (lf 3539307) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 5973368903) (lf 3457393)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 1080992019110232232) (lf 131954281152576)) (node (lf 10537361547) (lf 103366643826842) (lf 1675405039931916340) (lf 10537361547)) (node (lf 1384489) (lf 14564270279) (lf 3506479) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 136354006204616) (lf 3219847)) (node (lf 14161240211) (lf 101167352037526) (lf 62129722712109) (lf 14161240211)) (node (lf 8117414157133615890572) (lf 12953559221) (lf 13872528070710125068344) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 5436448843) (lf 3350935) (lf 58827831877675))) (node (node (lf 11476770955) (lf 32439284441139) (lf 194621209395299) (lf 100065759117336)) (node (lf 3691175943) (lf 106115288719513) (lf 70926084186161) (lf 3691175943)) (node (lf 10805813401) (lf 96716463925156082222497824) (lf 15839494332) (lf 10805813401)) (node (lf 1053944578930204810) (lf 183623811153934) (lf 3424599) (lf 1053944578930204810))) (node (node (lf 25839664226315) (lf 1089973376620331187) (lf 127008761233574) (lf 131953073193006)) (node (lf 101715094462613) (lf 9150449853405433495704) (lf 1666395641519816754) (lf 101715094462613)) (node (lf 56628540153895) (lf 1745097) (lf 3547567) (lf 56628540153895)) (node (lf 26941189349415) (lf 7718199315) (lf 3424615) (lf 26941189349415)))) (node (node (node (lf 1105927) (lf 62125695688745) (lf 188022394601494) (lf 3424627)) (node (lf 1204243) (lf 31339772796951) (lf 59930565173291) (lf 1966192)) (node (lf 12550627475) (lf 35738222026805) (lf 16443662549) (lf 12550627475)) (node (lf 12416524455) (lf 14027399305) (lf 3408183) (lf 12416524455))) (node (node (lf 92919001325703) (lf 132504104607917) (lf 5570650139) (lf 3408255)) (node (lf 86321931657363) (lf 31339772813337) (lf 132507057873069) (lf 86321931657363)) (node (lf 1319063) (lf 12685058205) (lf 136904835801273) (lf 1319063)) (node (lf 10994520702001000833034) (lf 7315529805) (lf 3547567) (lf 10994520702001000833034))) (node (node (lf 11476885643) (lf 63225610002451) (lf 16242262243) (lf 131951596797976)) (node (lf 12282175639) (lf 136901614297241) (lf 13577380161132188794928) (lf 12282175639)) (node (lf 12953329817) (lf 96718788228421268019740704) (lf 8658034753) (lf 12953329817)) (node (lf 11879686315) (lf 7583965261) (lf 3178841) (lf 11879686315))) (node (node (lf 9731956875) (lf 4094074931) (lf 66528037642281) (lf 1490998)) (node (lf 119309428072601) (lf 33539064487963) (lf 134706483585203) (lf 119309428072601)) (node (lf 100617059377319) (lf 598087) (lf 3490073) (lf 100617059377319)) (node (lf 11142112670088899674126) (lf 6241853525) (lf 3309929) (lf 11142112670088899674126)))) (node (node (node (lf 11208302727) (lf 35737416572945) (lf 8120901717) (lf 3178869)) (node (lf 82814444134824463330082835) (lf 11437260579666835849238) (lf 1630362445917274154) (lf 131956831289446)) (node (lf 121506840682651) (lf 106115557187757) (lf 16443416757) (lf 121506840682651)) (node (lf 11879653513) (lf 1663051) (lf 3522871) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 132503030800529) (lf 190221015138330) (lf 3539327)) (node (lf 954862087250813074) (lf 66524279136297) (lf 16175177933) (lf 954862087250813074)) (node (lf 1237135) (lf 4362592311) (lf 136904768684216) (lf 1237135)) (node (lf 102815948431499) (lf 13758980237) (lf 3342661) (lf 102815948431499))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 1612345848116297766) (lf 128653330300956)) (node (lf 819738705199775878) (lf 106115288604825) (lf 132506990739664) (lf 819738705199775878)) (node (lf 864779649611399312) (lf 106115288670369) (lf 3187075) (lf 864779649611399312)) (node (lf 12685025453) (lf 132505178579089) (lf 3490139) (lf 12685025453))) (node (node (lf 11745239183) (lf 12416622771) (lf 136905372803303) (lf 136351656640566)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 134156727763122) (lf 7969822190145161576596)) (node (lf 127005875314855) (lf 15436677319) (lf 3260709) (lf 127005875314855)) (node (lf 97318524510351) (lf 14832804051) (lf 3441003) (lf 97318524510351)))) (node (node (node (lf 13355835527) (lf 132503030849709) (lf 8120901657) (lf 3375481)) (node (lf 10403111059) (lf 101717107859607) (lf 129758144512170) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 70926621024313) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 7181262859) (lf 3440955) (lf 15637749897))) (node (node (lf 2885804043) (lf 8855301943827497320592) (lf 121510263619740) (lf 105562780467216)) (node (lf 1677910035) (lf 106115288719541) (lf 1080994218401956012) (lf 1677910035)) (node (lf 35736342732825) (lf 4228309039) (lf 16443482301) (lf 35736342732825)) (node (lf 129204361715851) (lf 15906611405) (lf 3457359) (lf 129204361715851))) (node (node (lf 918820095555379338) (lf 133603213631667) (lf 127558852821190) (lf 105564793733166)) (node (lf 31337759301641) (lf 7084382990303170461848) (lf 1085497268139327664) (lf 31337759301641)) (node (lf 1482925) (lf 106115489988768) (lf 3350935) (lf 1482925)) (node (lf 15906349229) (lf 696403) (lf 3162467) (lf 15906349229))) (node (node (lf 44533509398543) (lf 12685090997) (lf 136904835915945) (lf 131953878499386)) (node (lf 3959660571) (lf 103916399583387) (lf 2007157) (lf 3959660571)) (node (lf 127005875298439) (lf 7047094345) (lf 3359023) (lf 127005875298439)) (node (lf 96768768688294) (lf 14564368533) (lf 3342701) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 35737416622125) (lf 5973368855) (lf 3482023)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 1117020816129196200) (lf 136352327729216)) (node (lf 12550643867) (lf 103366643761306) (lf 16712114419) (lf 12550643867)) (node (lf 3288670247) (lf 15638012103) (lf 3522863) (lf 3288670247))) (node (node (lf 1122313) (lf 132504104607919) (lf 119311240331416) (lf 3416479)) (node (lf 14161436819) (lf 100617260679318) (lf 1639371844329504812) (lf 14161436819)) (node (lf 10805797007) (lf 106115557073053) (lf 13872528070709319761976) (lf 10805797007)) (node (lf 32438747488267) (lf 6241755211) (lf 3375425) (lf 32438747488267))) (node (node (lf 10403045515) (lf 63225878454323) (lf 133606435250403) (lf 102264782405656)) (node (lf 10268893331) (lf 136902151184567) (lf 62129722499121) (lf 10268893331)) (node (lf 10805813393) (lf 96718788228421268288241712) (lf 1056831) (lf 10805813393)) (node (lf 7315234859) (lf 183623811121166) (lf 3473751) (lf 7315234859))) (node (node (lf 3154255887) (lf 1089971177462849682) (lf 1908841) (lf 133052584837166)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 1666395641519685682) (lf 119307817394327)) (node (lf 30239724199943) (lf 1745101) (lf 3383707) (lf 30239724199943)) (node (lf 26941189349391) (lf 16242082003) (lf 3457383) (lf 26941189349391)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 188022394503190) (lf 3473779)) (node (lf 3422740499) (lf 31339772698647) (lf 59930564976683) (lf 1982578)) (node (lf 12550627467) (lf 35738222026797) (lf 16443662517) (lf 12550627467)) (node (lf 11342766217) (lf 15638143177) (lf 3424567) (lf 11342766217))) (node (node (lf 110511187370119) (lf 132503030833297) (lf 190221686292554) (lf 3441023)) (node (lf 99516339658901) (lf 35737953558569) (lf 15906726093) (lf 99516339658901)) (node (lf 1319055) (lf 12684992669) (lf 136905574121688) (lf 1319055)) (node (lf 102816082665643) (lf 14027432139) (lf 3178821) (lf 102816082665643))) (node (node (lf 13624369291) (lf 11289668611578937106450) (lf 1892455) (lf 136349643374616)) (node (lf 100615582834823) (lf 106115288703129) (lf 13577380161131920359472) (lf 100615582834823)) (node (lf 12953329809) (lf 106115557171377) (lf 8657969217) (lf 12953329809)) (node (lf 12684992683) (lf 7583965257) (lf 3391835) (lf 12684992683))) (node (node (lf 96216999387275) (lf 7852171315) (lf 13282160193960348811304) (lf 126456051843126)) (node (lf 119309428007049) (lf 33539064422427) (lf 133605898215603) (lf 119309428007049)) (node (lf 96218610196615) (lf 843847) (lf 3293473) (lf 96218610196615)) (node (lf 11142112670088899641358) (lf 7852466261) (lf 3342697) (lf 11142112670088899641358)))) (node (node (node (lf 13355786375) (lf 62126769446929) (lf 5973385241) (lf 3309941)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 1630361895557480490) (lf 133056342933606)) (node (lf 121506572230805) (lf 12953559227) (lf 1117027414004367540) (lf 121506572230805)) (node (lf 15637815465) (lf 630859) (lf 3211577) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 132504104607889) (lf 1810525) (lf 3277185)) (node (lf 954862087519248530) (lf 66524279136281) (lf 16175177901) (lf 954862087519248530)) (node (lf 87971266216078) (lf 4362592303) (lf 1121530463204868280) (lf 87971266216078)) (node (lf 129205167038635) (lf 14832771277) (lf 3490121) (lf 129205167038635))) (node (node (lf 95118293049483) (lf 102816485367955) (lf 1612345848116068390) (lf 136349911810076)) (node (lf 1253401) (lf 136902151184553) (lf 132506990739632) (lf 1253401)) (node (lf 160532187676712) (lf 869298094524989600) (lf 3260675) (lf 160532187676712)) (node (lf 11879686285) (lf 132505178546321) (lf 3539291) (lf 11879686285))) (node (node (lf 11745222795) (lf 12685058227) (lf 132506789404873) (lf 105565599039546)) (node (lf 7969822190145161576584) (lf 11584834534455803985946) (lf 1099011914909499570) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 13423403142) (lf 3309861) (lf 100617059360903)) (node (lf 97318524477583) (lf 16443416787) (lf 3457387) (lf 97318524477583)))) (node (node (node (lf 11208417415) (lf 106114751783081) (lf 12691900403601361141784) (lf 3424633)) (node (lf 12013723795) (lf 100617327796375) (lf 129758144315562) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 12685107373) (lf 70926620893241) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 15705145547) (lf 3473723) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 8855301943827497287824) (lf 1859683) (lf 1179664)) (node (lf 1677910023) (lf 101717107974297) (lf 1974385) (lf 1677910023)) (node (lf 35736342732817) (lf 1581121) (lf 16376496348) (lf 35736342732817)) (node (lf 129205167022219) (lf 14832738445) (lf 3490127) (lf 129205167022219))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 127558852821158) (lf 1425454)) (node (lf 48932092846103) (lf 9150449853405433594024) (lf 1990771) (lf 48932092846103)) (node (lf 12081004712) (lf 106115221553312) (lf 3449251) (lf 12081004712)) (node (lf 15906218125) (lf 7718215763) (lf 3309923) (lf 15906218125))) (node (node (lf 88520417992845) (lf 12416622741) (lf 136905372803273) (lf 1572928)) (node (lf 3959644179) (lf 102816351084699) (lf 66528306159701) (lf 3959644179)) (node (lf 819750800968704134) (lf 7047159881) (lf 3408175) (lf 819750800968704134)) (node (lf 96768768688270) (lf 16443482325) (lf 3285391) (lf 96768768688270))))) (node (node (node (node (lf 1204363) (lf 26941189365777) (lf 5973270551) (lf 3359091)) (node (lf 7674638256168252850312) (lf 9002857885867424759956) (lf 1117024664621220008) (lf 1884262)) (node (lf 102814874558611) (lf 102816283967642) (lf 136905641320661) (lf 102814874558611)) (node (lf 7046832169) (lf 14564335817) (lf 3277107) (lf 7046832169))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 136354006204568) (lf 3359103)) (node (lf 7748434236364146507923) (lf 1515577) (lf 16175177963) (lf 7748434236364146507923)) (node (lf 1319067) (lf 12953559213) (lf 136905641238745) (lf 1319067)) (node (lf 58827831894059) (lf 7315497035) (lf 3473729) (lf 58827831894059))) (node (node (lf 11476787339) (lf 32439284424723) (lf 15705358563) (lf 105563317338136)) (node (lf 100615582834835) (lf 101717107875993) (lf 13577380161132188991568) (lf 100615582834835)) (node (lf 12953329821) (lf 96718788228421268288241696) (lf 25636634686) (lf 12953329821)) (node (lf 4094042157) (lf 183623408467982) (lf 3490135) (lf 4094042157))) (node (node (lf 3154239499) (lf 1089973376486105234) (lf 66528037642343) (lf 102266795671606)) (node (lf 101715094462601) (lf 1531963) (lf 1666395090623021106) (lf 101715094462601)) (node (lf 56628540203047) (lf 14228750536) (lf 3424519) (lf 56628540203047)) (node (lf 26941189316623) (lf 14228807826) (lf 3506535) (lf 26941189316623)))) (node (node (node (lf 4764917767) (lf 62126769446959) (lf 188021991850006) (lf 3506547)) (node (lf 5570224147) (lf 11437260579666835947558) (lf 1630362445917470794) (lf 2031736)) (node (lf 837755303000948874) (lf 35738222026781) (lf 16712114389) (lf 837755303000948874)) (node (lf 15637749927) (lf 14564270217) (lf 3473719) (lf 15637749927))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 190221686292506) (lf 3473791)) (node (lf 117110136316053) (lf 35737953558553) (lf 15906726061) (lf 117110136316053)) (node (lf 1269911) (lf 7084401006900703232156) (lf 136905574121656) (lf 1269911)) (node (lf 96218878664843) (lf 14832738507) (lf 3227973) (lf 96218878664843))) (node (node (lf 13624500363) (lf 102816619602099) (lf 57731273252903) (lf 1277980)) (node (lf 12282159251) (lf 136902151184565) (lf 132507057856721) (lf 12282159251)) (node (lf 106113677893785) (lf 106115557171361) (lf 1729453183464243264) (lf 106113677893785)) (node (lf 11611234445) (lf 7583965201) (lf 3440987) (lf 11611234445))) (node (node (lf 9731956871) (lf 7852204085) (lf 13282196222757367775272) (lf 128655075131446)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 134156727894226) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 581639) (lf 3178789) (lf 127005338443943)) (node (lf 11142112669538808283150) (lf 7852499029) (lf 3359083) (lf 11142112669538808283150)))) (node (node (node (lf 10134610055) (lf 106114751783085) (lf 8120901705) (lf 3342709)) (node (lf 10403094675) (lf 101717107957927) (lf 130307900334251) (lf 131957099724906)) (node (lf 121506572230797) (lf 103916399665309) (lf 2039929) (lf 121506572230797)) (node (lf 12416524425) (lf 876619) (lf 3359035) (lf 12416524425))) (node (node (lf 1138699) (lf 7084346957107568115856) (lf 14832803997) (lf 95667175669776)) (node (lf 1237015) (lf 66524816023577) (lf 132507057627309) (lf 1237015)) (node (lf 1318945) (lf 4228341815) (lf 16443613405) (lf 1318945)) (node (lf 102816082649227) (lf 15906513101) (lf 3408207) (lf 102816082649227))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 1612345298024710182) (lf 100067235512366)) (node (lf 31338296188951) (lf 136902151184537) (lf 132506990543024) (lf 31338296188951)) (node (lf 1417385) (lf 106115490054320) (lf 3293443) (lf 1417385)) (node (lf 15906250925) (lf 114912656949392) (lf 3318163) (lf 15906250925))) (node (node (lf 11745222791) (lf 12148170901) (lf 132506789404841) (lf 1523770)) (node (lf 7969822190145161560200) (lf 11584834533905444192282) (lf 1099011914909499570) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 7047028807) (lf 3326245) (lf 127005875364007)) (node (lf 96218744414351) (lf 14832836821) (lf 3506539) (lf 96218744414351)))) (node (node (node (lf 13355901063) (lf 97318524493969) (lf 136903762026649) (lf 3449251)) (node (lf 14161207443) (lf 101167352135846) (lf 129207784521898) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 13872528070710125199448) (lf 8117414157133615939732)) (node (lf 1400875) (lf 13691871370) (lf 3506491) (lf 1400875))) (node (node (lf 2885902347) (lf 8855301943827363070096) (lf 63229100089443) (lf 126453501706256)) (node (lf 3691192343) (lf 136901614297269) (lf 70926084186217) (lf 3691192343)) (node (lf 35736342700049) (lf 35738222010401) (lf 16376496316) (lf 35736342700049)) (node (lf 837765199746654346) (lf 15906480269) (lf 3244369) (lf 837765199746654346))) (node (node (lf 918828892453707914) (lf 133603213598867) (lf 1044962122311188646) (lf 126455514972206)) (node (lf 48932092911641) (lf 9150449853405433594008) (lf 64329148555315) (lf 48932092911641)) (node (lf 1368103) (lf 178126521466952) (lf 3482023) (lf 1368103)) (node (lf 8707709976289488486540) (lf 942163) (lf 3359079) (lf 8707709976289488486540))) (node (node (lf 97316510998665) (lf 16443187381) (lf 136905372803241) (lf 126456722931776)) (node (lf 3959644171) (lf 846779546229620890) (lf 66528306159669) (lf 3959644171)) (node (lf 1035923583082487942) (lf 99135754527527676485877768) (lf 3440943) (lf 1035923583082487942)) (node (lf 96768768655502) (lf 14832803989) (lf 3375473) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6e31e82110cb9 0x1a7610882150cb5 0x1a7431b820f0c75 0x1a761c383668c6f) (w 0x15fa34fc6290bbd 0x1a3a350c5e30c3e 0x1692351c68708ce 0x26c18146a58c52)) (q (w 0x16a62b185a88137 0x1802353c61f0c39 0x116a300c61d0c3e 0x18a42bd461d888a) (w 0xcd419986568d53 0x159431385468d57 0x1ab631486268acb 0x165a357c69f0c35))) (q (q (w 0x157c2f245978c52 0x186a359c4570d63 0x1ad62a386ad8d5a 0x1a722bdc6a50af5) (w 0x18a42ff46b7875a 0x80235dc6270d73 0x59c0f446bd8372 0x1b0612d83008d7f)) (q (w 0x18ca361c6310a8d 0xa92362c5470ac6 0x196a363c45702be 0xccc33346c98672) (w 0x69c0f546cb8662 0xcd419886588d9b 0x1b4612f80088d9f 0x1322369c2b1051d)))) (q (q (q (w 0xd2105c20b08d6 0x1ae42ef46d58026 0x7f4024849c8bbf 0x6c410d84ab0daf) (w 0x1b6e13982608db3 0x1b760e681d10a7d 0x117236fc4a709a5 0x141427946e182ee)) (q (w 0x1b9625384988dc7 0x22373c2cd02b9 0xd22374c65700ea 0x18142dd46eb8662) (w 0x1bb6118835c8b77 0x160c2dec5d90b79 0x15762ae858c8ddf 0x16622c6c5610b3d))) (q (q (w 0x16342e946f18c4a 0x1bce08180088b1b 0x18b42a346f58202 0x1b1636285928c5b) (w 0xc9c2a181d706b5 0x1b9e16986e68def 0x160237cc17703f5 0x18a42c446fb8abe)) (q (w 0x15862b085908b13 0x18ba2e1c61f0b85 0x7b42a385810c0a 0x16162b185848b03) (w 0xd6a37ec5c30b71 0x1c0619386ff842e 0x1a3a381c1770549 0x1c16335867d0562))))) (q (q (q (q (w 0x5542ca86230ae1 0x165610e815c8ae3 0x1962311c21702b9 0x199c373833b042e) (w 0x1c1e2d6835e8cb3 0x574384c32706b5 0x5542ad85768e17 0x15de28285308ab7)) (q (w 0xc0a311c21d0c45 0x12c180470d862a 0x6dc004470f8606 0x22389c65d0e23) (w 0x1c5e08687158216 0x196a38cc1b903f5 0xccc335465b8676 0x8941ab471b8cfa))) (q (q (w 0x1c7e378858a8e3b 0x13c2390c29505e6 0x18942e647238a0a 0x14b2392c5c10b9b) (w 0x152434747278a0a 0x1cae25984d68e53 0x1cb633e854b0d1d 0x1cbe0b7847708c1)) (q (w 0x1c260ae86230e11 0x1154398c6b10b89 0x8ac1ad4733881a 0x118239bc3270e6b) (w 0x5dc100473982ee 0x1cf61ef86948e77 0x151c1a486a50c4d 0x1a9623384548c4f)))) (q (q (q (w 0x25c1ff81150169 0x1cfe2dd83c4822b 0x2d23a0c43f0d11 0x6dc0fe474384ee) (w 0x13541c484848e8b 0x8740ff474789ae 0x1764318474982d6 0x1d2e394868a8c63)) (q (w 0x31c3a6c2590541 0xe1c1c684d88e9f 0x180e2af86028ea3 0x1d4e0e681db0939) (w 0xb7a300c6010a49 0xb8216fc2e302b2 0xd2a171c15702b6 0x187c3054755841a))) (q (q (w 0x2023acc59b0eaf 0x17ba3adc043008e 0x18a430345ef8d72 0x55c0ad82dc8c0f) (w 0x67c12083008c53 0x132c2f784928d73 0x9cc13d83028bdf 0x1d7e0c8815c8ebb)) (q (w 0x15bc3b0c6210aa1 0x148a3b1c1550002 0x1894304476589fa 0x182431285e08ecf) (w 0x1dae27384570ed3 0xca3b6c3fb0169 0x15ec1a4476f871e 0x1544000457b83d6)))))) (q (q (q (q (q (w 0x72c0e145518aa6 0x1dc6312857c8aa7 0xac432645998b32 0x158c2d0464d855e) (w 0x16860b384568ac7 0x19da2afc55f0b1d 0x1dce1208249060e 0x136025804d093d)) (q (w 0x1c1415a814b0c91 0x127a3bac68f0512 0x126a3bbc0470092 0xff421d4779894e) (w 0x13ec18485408ef7 0x180630084cc8efb 0x14f238fc71f051d 0x9e42a0477f894e))) (q (q (w 0x18263b886088f03 0x10d43c1c4fb0a81 0x17d630285f48f0b 0x18162a182830a79) (w 0x1e1e0e681d303f9 0x17923c4c18903f9 0x924179455f8abe 0x1e2e0d384928bcb)) (q (w 0x162c3c6c6250be1 0x182c30f85f28f1f 0x182e2b182f08be7 0x150a2f8c7710be1) (w 0x2fc324477187fa 0x1e4e18a85408f23 0x18dc331820d0c81 0x198e0af82928c6f)))) (q (q (q (w 0x178a342c2b50d09 0xfdc1b345e38c3e 0x1e5e0ad823e8f2b 0x134c26b81950909) (w 0xfe41c783668f33 0x1e7612082a48f37 0x8ea172c15705c9 0xc1a11dc23d02ae)) (q (w 0x157c149423d8482 0x6ec100455f88aa 0x1e862fa84928f3f 0x1e8e1ae827b06b5) (w 0xd7c00087610b59 0x90c12387628b5b 0xd640c882e08487 0x96c152476186b6))) (q (q (w 0x1e9e232852e8f4b 0xc123d4c25b060d 0xfe429e47ab8626 0x1ebe1c183748f5b) (w 0x14c23d8c3fd09dd 0x13e23d9c52d0332 0x94415047b584b6 0x151c356852284a3)) (q (w 0x1ede2e6862a8d5b 0x16b23dcc547085a 0x11823ddc3950732 0x5723dec3890702) (w 0x1f0613d87bf83b6 0x13623e1c23109a9 0x53c1ac47c588e6 0xf841ed85ac8f8f))))) (q (q (q (q (w 0x1f2e23284d88f93 0xc023e6c1af02b9 0x8023e7c2790506 0x176430747898f12) (w 0xa423e8c5d309c2 0x52409a46c58d8a 0x171a3eac06b0fa7 0x5722b0c2910ac2)) (q (w 0x11dc22e47d785aa 0x8bc1ae47d982e6 0x151c31885c68fb7 0x18ae31585468c63) (w 0xa8a3eec1d1037d 0x16cc1af47df858e 0x1f8619487c68b67 0x171a3f1c4cf0a59))) (q (q (w 0x158c31945c78bb2 0x1f9e2a382f70fcb 0x1b122c9c5ab0b25 0xd722d5c0bf056a) (w 0x8c41ab47e9854e 0xa8400e817e8fd7 0x1aec2a347ed853e 0x1fbe23384508d77)) (q (w 0xa923f8c09f0541 0x14ca3f9c463003e 0x11ec22e87f58316 0x1fe60b9845c8fef) (w 0x1fee284825309e1 0xdd22d7c5af06bd 0x116c3fec45d0042 0x2006239852c8fff)))) (q (q (q (w 0x14f2401c50509dd 0xe4c24e48058a0a 0x63c2414807833e 0x142412984f29013) (w 0x203621e84509017 0x13ba1afc5b106bd 0xf4c26b45b1887a 0x174e2ec85d2901f)) (q (w 0xe7a3f2c7e50a8d 0x204624d8499009e 0x10ba3f2c7e505e5 0x13523dbc5470f6e) (w 0xdb41e0481388ca 0xbe40e681be902b 0x20661d78542902f 0xd2a40dc47309a5))) (q (q (w 0x7414f481d855e 0xb14298481f8542 0x1b560c686d49043 0x18da3a1c0990e85) (w 0x1d43cf4637867a 0x82e2a4820a8f3f 0x1962369c3330da5 0xcdc39046598586)) (q (w 0x155e2ab80008e43 0x22acc5590001 0x159c00840018aaa 0x24e2b480928023) (w 0x5522aac56f02a9 0x15d40aa45678ae6 0xdfe2da837e82ab 0x151a2b4c6330a8d))))))) (q (q (q (q (q (q (w 0x18d42a745478c5e 0x24e31280928a9f 0x15aa008c61f0021 0x17641bf456b8bb2) (w 0x15be31085da86ff 0x22b9c6190b5d 0x17f42b340018bfa 0x15b62eb856c8acf)) (q (w 0xd7a2abc5d70aad 0x168c2ac435f8bae 0x105c209835e8ab3 0x168e1cb88148aeb) (w 0xd1a2d7c5cd0b6d 0xeec26b45b5861e 0x176602581c08baf 0x1ec22edc5650b49))) (q (q (w 0xfd427c45fd87e6 0x76c25d43f589e2 0x41418146198a82 0x188606780088c3f) (w 0xf642d8462581a2 0x18be21e848e8b63 0xf9a319c09f07cd 0x176c1a54635814a)) (q (w 0x2056115815c8f63 0x43a411c15f08c1 0x33c1504825800a 0x1e34247482784ba) (w 0x20ae18a85429053 0x16da416c5af0859 0x174c2f345b79052 0xe5c1b68451085a)))) (q (q (q (w 0x1f5e16787d69053 0xd623f4c2030fd1 0x64004482f8dce 0x20ce1b587ba9063) (w 0x20d621e84fb09c1 0x20422f5c35f0bd5 0x17d42e24837894e 0xdb421f8409091e)) (q (w 0x8e241cc3df072e 0x20ee1ae835903a6 0x20f6115831306b5 0x143c30cc6190a79) (w 0x210625584d4907f 0x10b2421c2830a85 0xebc24c47d18fa2 0x18be250862e908b))) (q (q (w 0xd9a3dcc3970f71 0x17ea21bc4370872 0x5cc3ef45fb8ab6 0x1eb61fb87ac8fbf) (w 0x1352423c2790605 0xf1a424c4d70712 0x212e1b7840d001a 0x20da426c4450931)) (q (w 0x1434278484f888a 0xd62429c25310a3 0xe941e04855828e 0x342ac43a58752) (w 0xf61e283c1007a 0x20a1d4c32910a9 0x156c2f645598766 0x118c1c2845c90ab))))) (q (q (q (q (w 0x215e18a8304870b 0x111442683af1021 0x2166274853e909b 0xc1c182827504c9) (w 0xe1c1c686de90b7 0x143412b84f090bb 0x426084830490bf 0xc12430c36d0811)) (q (w 0xdbc3dd4863836a 0x219e12d829e90cb 0x3d407b80950169 0x1ab43be834690d3) (w 0x21b60cf82f090d7 0x5f2437c2c506ad 0x21c622e845b0042 0xa94151827304cd))) (q (q (w 0x21d6068817b10e7 0xd9a43bc4110a61 0xe0c3ff487988fa 0x107c1b3487b88b6) (w 0xb5c1ae487d8842 0xfdc1da869c90ff 0x220613d815c8d3b 0x220e28882bf0a5d)) (q (w 0x2216257831d0a85 0x221e28883190a81 0x222618280a104c9 0x964152488b8602) (w 0x223e15f8530911b 0x11ec448c2c90a65 0x13540c885329127 0x3d244ac4a708fe)))) (q (q (q (w 0x14440ae4897805e 0x226e25c85429133 0x155244ec4590545 0x3e409a489f861a) (w 0x18c41ef88609143 0x228e1e484d68c63 0x21c2447c509111d 0x76c2a048a58fee)) (q (w 0x22a61da8366914f 0x13ca455c25b0605 0xa3a456c50904ae 0x12d429f48af8482) (w 0x13bc31a84f09163 0xd5a459c43d0c6b 0x30436248b58626 0x120e0ca8482916f))) (q (q (w 0x5fe23f847302fd 0x135a45cc4af0a7d 0x22f625588bb845a 0x229629982cb1149) (w 0x108a41fc83f06cd 0x22fe253885d0f5a 0xc9c460c32302b9 0x23161b1843a9187)) (q (w 0x1e52463c2c506b1 0x174c21848c9875e 0xfcc40248cb8d86 0x233e1f88424919b) (w 0x129c42e87ad06cd 0xd841b2842290bb 0x234e13a826091a3 0xa8246ac14706b5)))))) (q (q (q (q (q (w 0x11dc3e148d78196 0x236e12f830691b3 0x93235ac6b50a49 0x11cc452424d8b0e) (w 0x22962e3860e8b0f 0x237623d82d90a65 0x102a46fc3650975 0xf7c20448e187be)) (q (w 0x2396368830291c7 0x239e2168725081d 0xa7a474c58d05e9 0x144429848eb8482) (w 0x23be288854091db 0x23c629e869d0a59 0x20b61cb882d0b45 0x17da479c50d0a7d))) (q (q (w 0x158c17a48f58b7a 0x23e616a853291ef 0x10ba47dc1d70a7d 0x5e422348fd81f6) (w 0xc1247fc1b903fe 0xadc3394901836e 0x240e0dc83068ce7 0xc1a482c19f03f9)) (q (w 0xf4c3954907837a 0x81410481548e57 0xc1413a83069213 0xfe41f884ee9217) (w 0x243e03881fe921b 0x2432488c1b90609 0x86c0fe4913888a 0x245e1f883e6922b)))) (q (q (q (w 0x154e0ff85530401 0x7fa48cc32b0a81 0x5bc22e491b844e 0x18ce1f88632923b) (w 0xe7a48fc2570601 0x248624f849b0762 0x109e21383630851 0x8bc214c2d306b9)) (q (w 0x249616683589247 0x97c18149278642 0xc8619083589253 0x1abe29286af08a9) (w 0x244c43d838d06cd 0x5341ae4913888a 0x24b60b781fa9257 0x28618280a10601))) (q (q (w 0x572497c1d309ad 0x1b9c1ae493185a6 0x131a499c35b064e 0x16f41e583c1074e) (w 0x131e34f85ff0bce 0x138a49ac15f0401 0x1da427049378492 0x24e613c82648ed3)) (q (w 0x24ee04e80170011 0x24f60ab821b0e8d 0x2249fc3ad07ad 0x9e41304941813a) (w 0x216a4a1c4f909de 0x5dc1514945836e 0x54e1128152928f 0x1a224a4c59905e9))))) (q (q (q (q (w 0x4f4375494b834e 0x252c33b46eb861e 0x1c7e38f82f29297 0x12624a6c59905e1) (w 0x11823eec49f0fba 0xeec21d494f871a 0x13924a8c5410a7e 0x67c11e49538492)) (q (w 0x25563b384e4847b 0x67c4abc58503d1 0x256e124828e92b3 0xbc240ec20f1039) (w 0x9d43c0495d83c6 0x257e0b386868f03 0x118a4a6c94d03dd 0x34a4b0c0190036))) (q (q (w 0x23aa4b1c003000e 0x158c0f482f102be 0x3444a048eb8b0a 0x13c24b2c2a3053e) (w 0x13cc3464967888e 0x25ae064800892d3 0x134a3e5c3c90f95 0x141431a496d88fa)) (q (w 0x14fa4b8c90d12df 0x9cc0ae84af063a 0x25c429887b30db6 0x141427884ef014a) (w 0x126c1d8849e92e7 0x25d61b683c48763 0x19a24bbc3cf0999 0x19aa32dc6ab0cb6)))) (q (q (q (w 0x644297495f92be 0x182e305856892f3 0x6ae0d585570af1 0x10c42bcc5af0785) (w 0x7ec02288308b5f 0xc4c0ae404583fa 0x25ee0a589329063 0xce437382170cad)) (q (w 0x1b9a4bec2c3066e 0x150a4bfc97b042e 0x12743374981886a 0x1942d78393072e) (w 0x3e44c083cf0676 0x8a43388639060a 0x1b9c0e581d7107a 0x19644bf865d0676))) (q (q (w 0x25ec1a9834d12fa 0x43418245af8586 0xc1405080448c73 0x145241ec1ad0cb3) (w 0x150c4bdc53f07fa 0x25fe0d6815c92fb 0x26060ba80cd0549 0x1d44c1c0770011)) (q (w 0x7fc0d78982930b 0xc0a4c3c21b03f6 0x19d24c4c307039a 0xe141ba46c98d92) (w 0x2636222845c9317 0x13ca4c7c27b0601 0x16bc33e49918146 0x6440c581fa9327)))))))) (q (q (q (q (q (q (q (w 0x12bc4bd8884932b 0xda42314885863a 0x7fc0c8897e92f7 0xc7444549978402) (w 0x266e1f983e69333 0x14f23b8c7710a29 0xcc433b48a7914e 0x6c42a9499d9326)) (q (w 0x9644ce499f8402 0x26240ae49a1854a 0xb1c15e89930d9e 0xc1a4d1c9a1052e) (w 0x12d449e49a592fe 0x269e257849a927b 0x26944ce49a98362 0xaf44d082971346))) (q (q (w 0x1e1c182499d858e 0xaf40ae89a1835a 0xcc433b8985058e 0x19724cec99d1326) (w 0x26964c989a3866a 0x264c199866b133a 0x1d744d0875e933b 0x1ba400481b703fa)) (q (w 0x32406286ab0cce 0xcd4198899d0196 0x263a355c9930666 0x16bc38d46e984e6) (w 0x32c3d2897c8b5f 0x7e40e981d70cee 0xaf44c9833102ea 0x19da0fcc5af0596)))) (q (q (q (w 0xcc40fc875f8e2e 0x1d7a0fcc6ab1326 0x264c19881f900ee 0x5720fcc9a50d56) (w 0x572355c2c7057a 0x16bc16382bd03f2 0x5740d689a283f3 0x16bc15e82c703f2)) (q (w 0x264c19886771326 0x16be36786c883f3 0x1152364c0730c79 0xce432e46cf8d62) (w 0x264e13982a4931f 0x1b2c33a83370cd1 0x1b2e19b866a8ceb 0xf024cec4a709a9))) (q (q (w 0x53431e49a3872e 0x26ae18d815c934b 0x19744d6c3350cf9 0x26c63ae815c935f) (w 0x19aa4d9c2cf02b9 0xc0a4dac65d0676 0x5724dbc75d04ca 0x5724dcc2c10576)) (q (w 0x26f60c889bb8396 0x17a4dfc5050a7d 0xee604080870772 0x1db607a876d01dd) (w 0x1f224e0c0c90056 0x12ea1cac399072a 0x14fc0dc84bb8776 0x9fc37489c38a82))))) (q (q (q (q (w 0x234646880f2938b 0x5724e3c19301dd 0xc1c0c489c984ea 0x42c06281349397) (w 0x273e4c289b4939b 0x574188825505fd 0xbfe0f98217043a 0x42c09a809d0e19)) (q (w 0x26843ae859493a3 0x274e4da835906b6 0x1d400482ff06b5 0x6e449042ff80ee) (w 0x273c18a89d293ab 0xccc33e49cf8e36 0xc44374835893a7 0x127e0dc849e93af))) (q (q (w 0x6e402289d70c45 0x1c6c4e789b50d12 0xe5c1e785ee93b3 0x18f429f84a10a8a) (w 0x9fc4eb819f0d16 0x2764311831106b2 0x1c6c11282230406 0xbec1ad45ef936a)) (q (w 0x1c6c4e785ef008a 0x1c6c4e885ef936a 0x26d418a82fe939f 0x1c6c4e785ef0216) (w 0x17be0dc899485ff 0x24a24e7c2d506b9 0x12ec2a049299322 0x264613f84bb8a7e)))) (q (q (q (w 0x271618889c506b1 0x27464b0817903fd 0x250400b801d03fd 0x2766151829f13af) (w 0x1b74454c3fd1151 0x276e0e681d10a86 0x14bc298838d1011 0x27761b283d69013)) (q (w 0xa0c3e7804b0605 0x75c0fd49df84f2 0x11c0e149e183a2 0x55c4ca89e383fe) (w 0x13224f2c1910316 0x27a610789e788ce 0xf024f5c4e90891 0xd5a37ec4090dfa))) (q (q (w 0x210c3bf49ed862a 0xed421d4843894e 0x14fc454854293df 0x27c623984d49153) (w 0x27ce36185bd0785 0x27d628883190a7d 0x14fa4fbc2d513d9 0xb5429749f9894e)) (q (w 0x27f61cb843093f7 0x11424ffc3d506cd 0xe3424347698ed2 0x1242500c52b0332) (w 0x11ec22e4a03834e 0x281e37781ec940b 0x1ace21f86b30a8d 0x232e19c80fb1195)))))) (q (q (q (q (q (w 0x572504c1f901e5 0xd641ae828303a6 0x1922505c2c50a62 0x2836347841b8836) (w 0x282e36584111416 0x874507c2c106b9 0xcc433e86cb1416 0x2846198867c9417)) (q (w 0x572509c2c51419 0x9e414f4a15864e 0x28661938356942f 0x9e40ae8a1b842e) (w 0x4b409587490542 0x10445098a0d1042 0x20865088a0b0d96 0x99a023c04703f5))) (q (q (w 0x282e151829f013a 0x208619c88210cb9 0x74c140819302b9 0x282407a835906ba) (w 0x16bc32b814b0196 0x57232bc1f90822 0x32c50482a104ee 0xd7410b821d0822)) (q (w 0x19f433581f90296 0xce419882e70cae 0x1b5a19bc821066e 0x11c0ff46578376) (w 0x1041df805c808f 0x10608f81230a86 0xf7c47088a509cd 0x6540c781fe8247)))) (q (q (q (w 0x20860fb83068daf 0x1d123a6c0cf0e99 0x95418148a580ea 0x4344804a098216) (w 0xd5c0f883049203 0x10442998a0c9427 0x287e0b7815c943b 0xc545094a21888e)) (q (w 0x2292509c0090216 0x434480813506a2 0xa5c50f818086a3 0x49c4d083030eba) (w 0xd44509834f0316 0x284c38a81349427 0x1c5c09a435186a2 0x243a6871a9427))) (q (q (w 0x272c452435186a2 0x26841a881b71202 0x26c21a8ca13024e 0xd444d088a58316) (w 0x8c440a43518e2e 0x24062568542902b 0x26c6114822f02b9 0x109207bc0ad01ed)) (q (w 0x249a4e5c36106ca 0x5444914927829e 0x22160ad888482a3 0x21d24f4c54913d1) (w 0xccc40e4875800a 0x27160ad89c4903b 0x15ea4e0c1591381 0xce4475457b866a))))) (q (q (q (q (w 0x97e12f892891d7 0x2072494c0071289 0x144e0481d8a9a 0x21ce0ba8872928b) (w 0x1ff24e0c32306b1 0x114a30ec61d088a 0xc41247fd887e 0x284e1718356904b)) (q (w 0x287e15d832306ad 0x7ec02381d10385 0x289615d83569447 0x942513c36d08a9) (w 0xeb41cf4a29819e 0x28b6095835c9457 0x9d41504a2f8536 0x26e40ae83571463))) (q (q (w 0x1e1c43787469467 0x5dc3a481fd03a2 0x28bc5194a3583fe 0x1b2c0ff8749146a) (w 0x1b2a517c98f1422 0xd72519ca11143e 0x12141628a35825a 0x7ec26a884902ee)) (q (w 0x28bc36581cd03b6 0x12165088a3302ba 0x1214519c12d06b5 0xa8a242ca2f1422) (w 0xb040b5835d0252 0x284451786cb090a 0x1d1a19cc3390cba 0xa8a242c17702d6)))) (q (q (q (w 0x14142974a2f802e 0x28e62828808946f 0x28ee15f82c902b9 0xa8a51ec1771011) (w 0x230c0c78a3f8256 0x2844162852f06ba 0x1f32520c6cb0a0a 0x5d451e80090a12)) (q (w 0x26140ff81fd02d6 0x97415247cd904e 0x7fc4c28a43819e 0xf6421e84f4948b) (w 0x170c2f1840908ae 0xdb41e783c50b72 0xcdc03080730c76 0x13d617385af0662))) (q (q (w 0x13d40fe81b112cd 0xb240ae82970a0a 0xce434187cd057e 0x29140bb867f02be) (w 0x290443782e70b5e 0x57227ac3310d96 0x9d440b81cd0e92 0x7f44c7463b800e)) (q (w 0xa8413a82670c76 0x13d436582e70256 0x1b2c162835d10de 0xb141ae812d1422) (w 0xa8a133c6cb1422 0x12c02244f5947a 0x11741c28486808b 0x112c12e89828c77))))))) (q (q (q (q (q (q (w 0xb0431d89b90362 0x99c19c82a3054a 0x11c0fd86cb1422 0x5c310468383fe) (w 0x1b2c0ff80470d06 0xa8c49d829e802f 0x7fc22381b11372 0x13e2310c04703f6)) (q (w 0x260c12e82a5013e 0x5c310804703fe 0x284200bc6cb1422 0x7ec0ff81cd1466) (w 0x188650886cb1372 0x282c13a812906a9 0x5c31082a3053e 0x7fc50886cb05ce))) (q (q (w 0x4a619c868a802f 0x28421aaca2902b9 0x12c09a462186ba 0x1c2a341c07503fa) (w 0x1b2c0b586210576 0x1aba310ca11002e 0xf3c31e46af8a8a 0x1884508814d0e93)) (q (w 0x16ca19cc3390d16 0x1a3401e840907ba 0x209c2de85c706fe 0xa9c2f384c701b6) (w 0xdb435784550e66 0x1a3c35186870c92 0x22c36583370a8a 0x5c0bb815f04ce)))) (q (q (q (w 0x1884508814b0d96 0x1c1a01ec1290672 0xdfc204851f07d2 0x36c2e3861b0aa2) (w 0x1a7c26380bb017a 0x1a9439986af0bce 0x1924004836d006e 0xcdc2a286a30d0e)) (q (w 0x4a419c815f006f 0x18840a58267007a 0x5c0ba81771422 0x263c133868f0d96) (w 0x126402781be802f 0x2154237403d8936 0x36e0a38320809f 0x4a64b281750011))) (q (q (w 0xcc43a482230cf9 0xa820dfc98f002e 0x220a133c52f04f2 0x94c14f432188ca) (w 0x142451e829e8673 0x1514300437f84a6 0x6fc00b8203066e 0x11be15d862287bb)) (q (w 0x262c23144c78cfe 0x1b2c2378a108a3f 0x1a32237c98f002e 0xc84266460191c2) (w 0x151430085c50c06 0x2dc0df8203066e 0x57436584bd06fe 0x5c4c7821d042e))))) (q (q (q (q (w 0xc863478a1108de 0x28f419bc27902b9 0xc8415182a10d1e 0x11bc5088217043a) (w 0x12f44c780170d96 0x145c0df80368643 0x9d41ac814b0642 0x251c15182a102be)) (q (w 0x1c00186cb0576 0x87410b815d131e 0x263a01bc017131e 0x4a20dfc0170c46) (w 0xdc0df82bb1452 0xde508898f0d96 0xc8c0dfc12b06b1 0x263c00b8a110c46))) (q (q (w 0xdfe01b86cb0536 0xdc237c275037d 0xf74153829f1422 0x5741bf86cb0642) (w 0x263c508821d042e 0x11bc0ae43dd802e 0xa7c508821d042e 0xdfc1988017098e)) (q (w 0x119c365898f006e 0x112a198c32107ba 0x5743cf82bb0672 0xdfc198863b0012) (w 0x3445088217043a 0xc8428b8037019e 0x263c00b86cb097a 0xc861cb8494806f)))) (q (q (q (w 0x284411280370d15 0xc0a00bc017131e 0x129c41540378bb2 0xce624b84d48663) (w 0xdfe26b850b13dd 0x22c21eec4b50a85 0xc02237c4b50ee2 0x93c0ae44c783a2)) (q (w 0xb5410e83568c43 0x1abe23385208d3f 0x7f2365c1730891 0x1c41004707844e) (w 0x1cce00f82a280e3 0x96c433801d0541 0x5c431082a08f9b 0x56c4c84171803a))) (q (q (w 0x25f446f8514902f 0x6451745158976 0xe241c3853290ab 0x14540eb897c870f) (w 0xa8c0b9862091bf 0x924148493b8542 0x14bc4fd89b292cf 0x262e18c83029307)) (q (w 0x1b0c4c7c5bd078d 0xb1c0b582a29323 0x9ec0c5815c9367 0x27ee15282a113df) (w 0x2846297853909a9 0x7b2514c8a909ad 0x13442974a2f8d42 0x138a519c3570a7e)))))) (q (q (q (q (q (w 0x17ce21f8a030be6 0x1826271860903d1 0x8ac3f588991465 0x226646187eb86ae) (w 0x11fc29785390f85 0x199a3f5c8990fd6 0x57244cc0170676 0xb541678a33896a)) (q (w 0x1e3c1474a3d8fd6 0xcec21f81671406 0xfa42f5478f8492 0xddc0c38471074e) (w 0x115c24a84e709c6 0x69c3c781e908a6 0x17d435886fb087e 0xa3c2c587670b1e))) (q (q (w 0xdde19d81670492 0x14fa238c7d70fd5 0x67c0fd45eb862a 0x14a4458478f82be) (w 0xc9c11587eb09aa 0x157a238ca3d08e2 0x5c4ad455f82ce 0x256e0e181fc8fd7)) (q (w 0x1bbe0f586ef0785 0xd6a4abc9570ad1 0x5c3f24a3d829a 0x269e0da89a68fcb) (w 0xd22520c1b50d81 0x5c41514a45841e 0x23e623d88f882e3 0x4a2523c5110e59)))) (q (q (q (w 0x197415089df019e 0x5c19a871b0cee 0x277e33e827f04f2 0x1b0a524c50d0d19) (w 0x1a324efc9df148e 0x14443a54a4b8a12 0xa0c0df89de949b 0x6fe13f82790542)) (q (w 0x14340658a0d0c01 0x9fc13c82a1016e 0x6fe0df85c70a22 0x1444346870512cd) (w 0x277e2b485930a1a 0xa0c0958359148e 0x6fc4da866b04fe 0x4bc1814a4f816e))) (q (q (w 0xa0c13c8a4f0cee 0xf840548092949f 0x5940aa8557048e 0x7b40d281a102c2) (w 0x15a4315858503d6 0x19dc03280bf01f6 0xc0c31e86490c9e 0x49c0a6814b01b6)) (q (w 0x26d432e827904d2 0x80c1ac81bf0cd6 0x2946141827f06ae 0xa44205851d0a9d) (w 0x2a4049858b0b82 0x159c2ab824707c2 0x2fc0b0816502aa 0x24e0d081a501f6))))) (q (q (q (q (w 0xa543ba82491495 0x7b42bf855d0526 0xbdc1248a488153 0x24c0f5857d0de2) (w 0x19dc05f80fb0152 0xc0c324864f00ca 0x18f4093814b01b6 0x294452684bd046a)) (q (w 0xcf41ac83570406 0x9fc141827904d2 0x6fc33589b50cba 0x14841be846c8127) (w 0x144434787050a46 0x83c0b3855b0bda 0x7ac0f78185040a 0x19f432e84fb04d2))) (q (q (w 0x18b435385690b0a 0x19ac4da8093148e 0x26d44ef40a9837e 0x24c52381bf0cd6) (w 0x4dc0798a0c830b 0x104414981e70696 0x2a435685a90b26 0x13ec34787050ad2)) (q (w 0x26d432e827f050a 0x19f452781bf0cd6 0x1f3c0cf8093148e 0x61628881850cee) (w 0x3bc01380650c79 0x67c093875f0152 0x92433b87cf0606 0x1924316875709ca)))) (q (q (q (w 0x143434680bf07be 0x293c0498a47030a 0x19740df866b136a 0xa14141827909f6) (w 0x1bac327409384fe 0x2a60a581430cfa 0x21da0c2c3df12a5 0xe5c34841bf89f6)) (q (w 0x91e1e283c306da 0x572158c2b10f61 0x4a21f0c2d105b2 0x1cc383446d8e9a) (w 0xb960ad82e4897b 0x278228ec8e90861 0x10d4090452382ee 0x1dc06481348a9f))) (q (q (w 0x86410f815c8acf 0x5ec06682a28bdb 0x23a626e8a0a90ef 0x254e22e86d70c75) (w 0x7f24efc16708a5 0x29363bb8a478376 0x147a036c06d0e89 0x11cc297474592c2)) (q (w 0x29460b78a04949f 0x23dc2b44a53888a 0x295610d815c91ef 0x4d252bc21512ed) (w 0xf9a52cc0c50202 0x24b227cc4f907ea 0xb3c2984a5b93c6 0xe041ba4a5d8a12))))))))) (q (q (q (q (q (q (q (q (w 0x9d4139871c94bf 0x298e23b899c94c3 0x12d42a18849086d 0xe441c584d894cb) (w 0x3bc009876e94cf 0x29a613d828101e6 0x29ae43e84ad088d 0x14ca536c3e90a05)) (q (w 0xb64259847f10fa 0x29c600b856494df 0x4d2539c5db068d 0x5c2f24a75816e) (w 0x29de28285408bcb 0x179253cc2490fc9 0x27922cbc5a50b2e 0x10a253dc199133a))) (q (q (w 0x152435744298296 0x29f64248a288d5f 0x182a53fc43d1405 0x29d2305c017034e) (w 0x2a060f6829500c2 0x139a38fc0170e3d 0x25ca536c4e314da 0xa9c1d44a83888a)) (q (w 0x260e23d8982950b 0x135a543c0a504c1 0x111428f4a89894e 0x72c0eb849c9517) (w 0x136425b8878951b 0xf4c4ff487989ae 0xbc2547c87913ff 0x8b40ae4a91834e)))) (q (q (q (w 0x11c4eb4a938466 0x275e0bb8947053e 0x14fa450c0611141 0x88453d4a9584f6) (w 0x2a5613f8a9494f7 0x139a4ecc04713b1 0x21244544a97887e 0x28dc1c684829533)) (q (w 0xe3421b44838aee 0x2a6e2bb8a3714ee 0x1402429c44510a5 0x1496290852507da) (w 0x1362252c5fb0949 0x12ea2fdc47507aa 0x1aec2664a9d8a22 0x3e43ce82f68d77))) (q (q (w 0x7a4030815f026a 0x158c0d380170d9a 0x1084299479d8b0a 0x125254fc2cb08f2) (w 0xe5c3c54aa18f1a 0x2a8e0b58a0a8f17 0x25260d389490d99 0x422552c3171355)) (q (w 0x7441824109836e 0x11fc3384aa783b6 0x7fc32e4aa982ba 0x80c030815f03ce) (w 0xab4109834a83cf 0xab6258849c8427 0x1c2258c36d0b41 0x13b44b940718372))))) (q (q (q (q (w 0x168643e853089db 0x2aae0ed81d313e1 0x1392556c1b50559 0x171c3ab840b037e) (w 0x1b14361862d054e 0x2abe1068626837f 0x1eaa558c3910065 0x118245ac8b50396)) (q (w 0xe342124ab388f6 0x2ad6298852f07ee 0x7f255bc4250a65 0x2aee0d68ab98432) (w 0x190e32686730c85 0x191e32686850c8d 0x14c2326c20f0c4d 0x21f2339c51105a2))) (q (q (w 0xc640ae4685895a 0x6244384abd863a 0x131e18e84c6957f 0x2222355c6ab0541) (w 0x282444c15b03a2 0x144413280070382 0x1aca444c8890976 0xc02560c16706da)) (q (w 0x8cc26a4037806e 0xc744314ac388fe 0x11ec535863490c7 0xb643d98a37083e) (w 0x29ae282825702ba 0x1c43e867304c9 0xc1444481c10966 0x21f43d94889954e)))) (q (q (q (w 0x141424e815d075e 0x1942bd4ac5900a 0xf7c3dc457b841a 0x26fc34484350d1a) (w 0xc744318aa70a86 0x14fc1848aae90c7 0x7b2563c50514d6 0x16a42c2834b051a)) (q (w 0x1a341ef81bf0ad2 0x8343358241158e 0x67c2bd41bf80ca 0x6fc18183070612) (w 0x52433e863d10c6 0x6fe32e8137024e 0x72c2878a9910f1 0xc7455383051162))) (q (q (w 0x57418c88888af7 0x15ec5358a6f094e 0x16ec24e824690f3 0x1ebc30682f908c2) (w 0xf7c00284e51152 0xf241c3893f0312 0x14cc346826509f6 0x28dc29784d309aa)) (q (w 0x27d40ae82d908fe 0x21e62bd824110f2 0x1394300828b0685 0x1d9c2e185a507be) (w 0x1aa434684fb0822 0x14bc299857d0afe 0xb6423f81eb146e 0xc1c1848abd033e)))))) (q (q (q (q (q (w 0x19434588790606 0x19ac31e854d041a 0x4dc09381490cfa 0xf720dfc1bf0cba) (w 0x29bc56143dd863a 0x1aa610682b08aff 0x19f4347866b0c7a 0x1cb432e81370292)) (q (w 0x3340b841bf837e 0x1942c041718596 0x160633e863d041a 0x135243cc15f0cba) (w 0x5740bf818914de 0x1534345857b02e2 0xa8c12788790cfa 0x49c09581490542))) (q (q (w 0x25f20b8c1bf0596 0xc0c0ae825b154e 0xaf40ae857b863a 0x57c2c04879858e) (w 0x4ac0a488790546 0x1cb40df865d024e 0x55c2bd417182e2 0x5c64d78170837f)) (q (w 0x2d604b84010169 0x28ca2bdc317108d 0xf4c21d458194de 0x12d41ee83fd09ae) (w 0x1aaa423c22d1162 0x188435544c7898e 0x8342ed80a890f3 0x19742d786770c7a)))) (q (q (q (w 0x28bc22a40a982e2 0x1194343836d02ce 0x222625386df1036 0x281e0b38a0712e9) (w 0x1d662f287590309 0x2a0c478868d09f6 0xf24503868708e6 0x252434484a71112)) (q (w 0x194106830f01f6 0x19ac31e868b0c9e 0x2a433b854d0286 0x5240b885af0cba) (w 0x18f4354868e8153 0x16bc32e866b026e 0x524054872d02e2 0x166417940a98cfa))) (q (q (w 0x834032859983da 0x8de0ca82368d53 0x2aba444c1731415 0x524327863d061e) (w 0x197409b86770286 0x5724a4c1710b5e 0x14ca45dc5811176 0xa7c40f80e502fe)) (q (w 0x1aa2072c2cb0542 0xa8c31e80fb02be 0x193c0958149061e 0x1a2c07282410286) (w 0x1cb433b854d0596 0x5c42d7865d1292 0x1b2c50540a98152 0x2a24424893e81cb))))) (q (q (q (q (w 0x19f20b8c4a7093a 0xa9c15140a98152 0x16be0f6834b02be 0x7ba354c4730a65) (w 0x6d444546cb833e 0x1d0a4a4ca8302ba 0x1d0e07a80ef07f6 0x18860ae86211315)) (q (w 0x207c15180130e85 0x8b44204743819a 0xd9c23e85329083 0x11fc299447d90fa) (w 0x135c11b84d2945f 0x28ce05680ee846f 0xe443f6829d01e9 0x14c42878367153e))) (q (q (w 0xe46165887d0a66 0x1fb619684391135 0x1fb454d83911415 0xb2c0ad8157065a) (w 0x15dc0c78a0a8723 0x634151489b8a66 0x21e4163893a94df 0x1aac18e8a409277)) (q (w 0x29944234a9b84b6 0x225e1638896908f 0x1a4a355c25b0d55 0xcb44df4aaf9506) (w 0x24c3b84ac3895e 0x13943c2842e8ee3 0x1534326478587be 0x2b1e21e897a8c9b)))) (q (q (q (w 0x572564c7bd1151 0x15fc3398abd108e 0x2b2e1cf849c908f 0x2b360cc818b08b9) (w 0x22ea567c84d0a85 0x19cc2bf85811532 0x161e43d85869177 0x12bc24b8a6b0601)) (q (w 0x19ca535c9bf12e6 0x2402342c9f50d0a 0x2406210887d086e 0x10ec01583f701e1) (w 0x12bc1dd811502ba 0x24274853f0a82 0x4bc082810d1242 0xc0418280a104ae))) (q (q (w 0xfdc0168366822b 0x3cc07780090776 0x1f3c374853f0a82 0x222c097810d04ee) (w 0xb618083050142 0x10d424785b10f71 0x14144df8a770942 0xdb43f744e9872e)) (q (w 0x27d63a180088b63 0x90421a84c70a85 0x131e1ef8785085e 0x13e4223817b0011) (w 0x1e94181870f0216 0x4344fa4a9984b6 0x1aaa4fac74f020a 0x1ae44ab46ab9482))))))) (q (q (q (q (q (q (w 0xcd42b485930da6 0x2906550857c8d73 0x14c2517c2d9145d 0x203a550c2d10a12) (w 0x59c513480f8952 0x289c3e585a2944f 0x129c1c488a88f97 0x7ba568c99d1512)) (q (w 0x10040794ad380c2 0xb2c43e847d0a62 0x255c11e8a808803 0x8f62b485930b0a) (w 0x57423f82d91421 0x69c190447d8406 0x2a061ef84e69423 0xba41474ad58492))) (q (q (w 0x2b5e2b4859312ae 0x9040f688a10fc9 0xa9c15182a102be 0x2a7c45448a1868a) (w 0x16a44504a9f9036 0x228619a85690b0a 0xa9409a815f15a5 0x182c47b824101f2)) (q (w 0x2b4e2b48585034e 0x168256cca270d21 0x1a5a56dc539095a 0xf842d04add8f16) (w 0x76c29c8add0966 0x10f439143e18942 0x90412484950d32 0x19c40d3860b072e)))) (q (q (q (w 0x2b6433745a18d2e 0x168c121866c8cdf 0x19c03482f10cde 0x11941e4824703ca) (w 0x168426a84d713e2 0x16f4101830907c2 0x1ac42b485630d86 0x232a033c5470bea)) (q (w 0x1d4c21a86510726 0x112423e8805065a 0x203c43e88110ce6 0x80c4f8820d0c7e) (w 0x79c22a4069894e 0xf24034836d12ea 0x80c4ce8a8908ca 0x12c4557869880d3))) (q (q (w 0xf21f0c67115aa 0x1faa23ec49b039a 0x2b6c17882a703c6 0x25cc34c847d0492) (w 0x1a433883e1087a 0x16f4107830905ce 0x15a42b185930d86 0x18b43ab85470d62)) (q (w 0x83c19a8067066a 0x1faa033c209040a 0x1b6a034c24912ba 0x78e27784f1014a) (w 0x8162778a8709e1 0x21241fe84370875 0x1a32104c53f0a86 0x90412483e18dc6))))) (q (q (q (q (w 0x59c29e871f07e6 0x193c343850f01f6 0xcb44f88a8f0682 0x16040ae830900ce) (w 0x15fc43e86731176 0x18f4107868b0e56 0x19ac101865d041a 0xd0607f855680cf)) (q (w 0x1e1448481650182 0x13fc3f589670612 0x61456a806909be 0x1a24232899c80d3) (w 0x14f226fc7cb144e 0x1254250843d0bfa 0x142c1cb81a70f16 0x13fc427868889ff))) (q (q (w 0x137c34385fb06ce 0x17d43ab80690d1a 0x174c2c985630d62 0x15a42a3862d0b7a) (w 0x1cb434787050d86 0x1cac4d7866b00ce 0x83431e820f0d16 0x1a22033c2030cba)) (q (w 0x1a625084a70f16 0x9042228a810d19 0x11f421e8459054a 0x2b4c44b86890e8e) (w 0x8241b383090f5a 0x1d5c03484d51092 0x1cb42a3862d0bea 0x1cac03380cb0802)))) (q (q (q (w 0x83c106868b0c7a 0x19744d780a90406 0x182c344406785ce 0x14fc184847d09bf) (w 0x14b22d0c2e70cba 0x1324256846510fa 0x1a43c5868b0d12 0x13ec21e85a10942)) (q (w 0x19740c28ad50492 0x11940f18a368b43 0x14142588a27087a 0x13fc45984948ca3) (w 0x2a0c3448397034e 0x1a3428286510d0e 0x1ac42fa87570b42 0x15942a3862d0bfe))) (q (q (w 0x13fe33582e70cba 0x69c21f8a4103d1 0x206424c45a1872e 0x129c23e88110cdb) (w 0x11240b385a10d12 0x1a34173865d0d0e 0x161e23985868cdf 0x22a424e830910d9)) (q (w 0x143c29983870d6e 0x2aac564469991e2 0xb643f5815d02be 0x158c0498699054e) (w 0x1b7c30888f10b26 0x10f42258ad5094e 0x92433784730b0e 0x22f40ae466f8d1a)))))) (q (q (q (q (q (w 0xf0443e83c90ce6 0x12742bf8393075e 0x19440286890c7a 0x7b4034819f034e) (w 0x16142de878d03d2 0x19442f485e70bc2 0x19ac173836d02ce 0x12cc478881a8ca3)) (q (w 0x1a1c239880110fa 0x1a2c33785050ca2 0x19ac32e84ff0a9a 0xba445b855689ff) (w 0x50403281eb034a 0x5940b081550ada 0xc3c186830b15ae 0xac42d48585068a))) (q (q (w 0x1cb434787050ad2 0x26bc06a866b09fe 0x5720a0c0670cba 0xe4448086731136) (w 0x1dc429f41618596 0x110427e84e0834b 0xf341e5856f06be 0x27a426581550aaa)) (q (w 0x1284034868b0416 0x197434683df034a 0x27ac363420b8d1e 0x1a1c408836d087a) (w 0x14fc2a1884d0872 0x244c44b815c86bf 0x132c343874910a6 0x12b4257868b13d2)))) (q (q (q (w 0x82c1af84a100d2 0x1a2432781610d1e 0xc24187830d0616 0x17fc35885f50eae) (w 0x151c31688a10f3a 0xb9c32e85690aca 0x161c34340698196 0x1974344844b0b42)) (q (w 0x11f433641618d1a 0xc2e555815c8417 0x11cc54f81731106 0xc3606582cb0546) (w 0xb9c0b084490415 0x10dc3a141618966 0x58451b880502fe 0x57c1b084b3061a))) (q (q (w 0xb2c34582a30802 0x32c034872d0a9a 0x26bc05480670282 0x1cac43e884680cf) (w 0x83c106868b0c7a 0x43449040698406 0x255c11e8689033e 0x1a1c22481671582)) (q (w 0x57c50241418d1a 0x221c431823d02ba 0x1ee4219843501f2 0xf7c344844b072e) (w 0x50434686c30ba6 0x5fe55e894882c3 0x11ec43d88350a5d 0x1a140bf82d911ba))))) (q (q (q (q (w 0x18b43ab814102c2 0x586335868d07be 0x119423d8a270d0d 0x13a455e82d9146e) (w 0x82e2a386b10bea 0x2b6c2f489591589 0x10f416c81670962 0x25cc55e831d0d0e)) (q (w 0x1a243428a6b1506 0x19ac03481610416 0x210449f881a82c3 0x21f40ae84b7155a) (w 0x200416882d90842 0x1972105c473149e 0x3e43b9416182c2 0x7a421984e7033e))) (q (q (w 0x17842c285d30ece 0x10fc25885e90bce 0x233211ec16707be 0x217c27786350b02) (w 0x111c11e868d0a0a 0x14fa11ec6890d0e 0xb4416c8581157a 0x11cc2258a370a0a)) (q (w 0x1a241cb823d0b0e 0x15fc11b423d8cba 0x12640da83ad02ba 0x129c34287791022) (w 0xb6423f8a36846f 0x1cfa186ca6b157a 0x1184306806506d2 0x6241e484e10c7a)))) (q (q (q (w 0x27c440d84fb0afe 0xf7c239820b02fe 0x10f4186868d0892 0x8f434284a7046e) (w 0x5842a680690d16 0x19dc32e89af0152 0x1e0a034c66b00ce 0x11dc21a8521157a)) (q (w 0xf7c3ff87b908ca 0x586344868d0896 0x217c23b83dd02b9 0xf0a0bfc7ff0bfa) (w 0x123c0f284a11146 0x5840bf843d092a 0x1b0c2de872b06ce 0x151c2fa85650c36))) (q (q (w 0x1a1c10185fb0d12 0x151c2de86b10f96 0x80c34483970d86 0x83431e820f0d16) (w 0xdb405b855e83cb 0x298c017868701ea 0x8242328abd0332 0x203c45f84a7133a)) (q (w 0x834345863d03ca 0x7963478203041e 0x217c21182dd01e9 0x5fc064801508ee) (w 0x147c231845d02c2 0x1c14347872d070a 0x128442c830082c3 0x112c24a848f033e)))))))) (q (q (q (q (q (q (q (w 0x6644a2417f887a 0x32409a8487020a 0x147c3a2845d02c2 0x1a241cb817f070a) (w 0x1ae40af81670d0e 0x186c2fa83450612 0x15a42b285470b52 0x1cb438281e50d1e)) (q (w 0xeb43cc41618cd6 0x5fe408849906c2 0x7a4184819f0229 0x4562d48585068a) (w 0x1a8c34584a702fd 0x17a42588a27087a 0x1a1c0a08167022a 0x2b3c0d2411583ca))) (q (q (w 0x111424b802c8283 0x1a2c264846508ba 0x57c0a084a1094e 0x17fc1a283090d72) (w 0x1a3c2b485650b52 0x1974335811503ca 0x1cb438281610cee 0x19744d780a900d2)) (q (w 0x1daa016c0670cee 0x218a034c36d087e 0x21dc345875f0a9a 0x1a4343893b0b0e) (w 0x57c12086890896 0x96c34683df0546 0x19dc06582cb0542 0x1124553893a80d3)))) (q (q (q (w 0x6f43bb8049093a 0x27d409a88550012 0x1d3c150825b00d2 0x1a606586770596) (w 0xf641ef87b50d19 0x18409a80f90866 0x1a1c223836d078e 0x3e4263868c822b)) (q (w 0x32c18e81bf1532 0x1d5c08a893b02b6 0x1b0c31685bd0ba6 0x32c33b8689072e) (w 0x19c01680690e5a 0x3d208ac0a9135e 0x21e420882c714de 0x2a6c34688850c62))) (q (q (w 0x1aaa0a0c0cb0d0e 0x50449d8885063a 0x32c034872d022a 0x26bc0338677005a) (w 0x3f41a0402d8152 0xb6016867c80cf 0x14fa034c5710571 0x25ea054c4fb0612)) (q (w 0x76c26a411582be 0x5860a583588283 0x1ff20bfc1951375 0xc9c23741e582ce) (w 0x82e41883028413 0xb34373846f11bd 0xc541ad835905ae 0xb5c0d2420d8296))))) (q (q (q (q (w 0x3ec250864f0f8e 0x182c3f383090f16 0xb433b81a70492 0x1974344862b0f1a) (w 0xb4106868d0cd6 0x8de1ef8432834b 0x3ec17b859f0ba6 0x1f8432781a7072e)) (q (w 0x24c211ec24905ae 0x249c19483a908de 0xbdc2c684328573 0xf7c15c864f01f6) (w 0x1d2c0d383970d1a 0x19dc3468249047a 0x197401686890cd6 0x696016820d034a))) (q (q (w 0xdd43d7836310d1 0x64c0ca818908c2 0xd7419188c3128a 0x230a0c9c14b06b2) (w 0x8361ac835d0462 0xb34461873502b9 0x83610682d3047b 0x13c200ec01d01e1)) (q (w 0x208a15cc2750506 0x69c34b430d88e6 0x118434843418cf6 0x13342468465089e) (w 0xf141b483410996 0x7b40f5815f0786 0x151c2ff85850b76 0x24921afc5650ad2)))) (q (q (q (w 0xf2e0ae83918646 0xd7e032874b06bd 0x65431e8749146e 0x80c34582d3045e) (w 0xd7a1e6c14b1266 0x75c31e8749137e 0xf340ae83270452 0x52c49982030722)) (q (w 0xb40a5820d0d16 0x27ca0d2c1a50cba 0x18f43a48065072e 0xb5c373874b0452) (w 0x83418a868b06b2 0x1a2432e802d1266 0x696016814b034a 0xf2a1afc0cb0545))) (q (q (w 0xf2e1618359064e 0xd741e5818906bd 0x8e21e6c2c30797 0xf321eec15902b6) (w 0x69601681a50296 0x20ec1e6c1890545 0xb0c0a580cb06ba 0x10e60d3894c8803)) (q (w 0x1106161814b06b9 0xbfc227c8990cb9 0xf2a258c14b091b 0x69425881f90296) (w 0x83401641a5805a 0x64e3f0819283f3 0x80c0c98a070d0d 0x248c31e80650cd6)))))) (q (q (q (q (q (w 0xd640e9832302ba 0x1a2c491874906ba 0xd640e9832302ba 0x12c432e81f906ba) (w 0x64e016814b005a 0xb34169814b0e15 0x4d20fcc02d0326 0x40c024811b01c6)) (q (w 0x38c3f6839e81c7 0x2a340ea834d06a6 0x64c16982cd02ba 0x38e0d281f9005a) (w 0x1bdc29f83af0ef5 0x5740eb8a8d01c6 0xd4c16682d3034a 0xb40c981f9069a))) (q (q (w 0xa840e989c881c7 0x52c065835d06b2 0x64e01680e30586 0x54421482310801) (w 0xb601680e30326 0x38e0ad850d0975 0x15020c9c22b06ad 0x7e628881a5956a)) (q (w 0x5cc23d8a371415 0xd3625388d8841b 0x150a1e5c2bf11d9 0x8a451e437f86fe) (w 0xd5c09583cc8803 0x1f6a1e6c2c106b2 0xc9c20044b1829a 0x131e16086ec896f)))) (q (q (q (w 0x46c09083ff0165 0x2434240842489d3 0x82227eca370aee 0x129c01e420982b6) (w 0x3960ac80e489ff 0x64a2aac1591111 0x23ec25d4193864e 0x15b619388b88aaf)) (q (w 0x1eba2b7c4670d69 0x75c11c4571803e 0x31e06382508aff 0xd6a128c0ab01dd) (w 0xd20a0c22b0282 0xd604080850716 0xbca040c2850169 0x5c17a40b5802e))) (q (q (w 0xbd600b82f685e7 0x1b32178c01705e1 0x9ec40b42f7802e 0x16062a68a568717) (w 0x8222c3c14314b1 0xafc133420988e2 0x26e04e809a84cf 0x29a22c6c54913cd)) (q (w 0x56c0df45a182b2 0x186e19a8754837f 0x28c2109c3330425 0x56c237465184f6) (w 0x19b60e689fa88df 0x83228ec0170a39 0x5c3f3420d8592 0x157e19d855e8cdf))))) (q (q (q (q (w 0x23da158c3330561 0x5c4b34333802e 0x1a1600b8a908cf7 0xac2106c1590419) (w 0xcb453242b18a96 0x1a5e19d8a068d23 0x57234cc36313b9 0xf7451246ab83a2)) (q (w 0x72c0e043dd8646 0x1ae61178a0e8d6f 0x572363c2bb1381 0x48a35cc4b70d72) (w 0xc4c20046cd887e 0x1b9e1e789748803 0xc5436089bb06b5 0x5ac38c46ed8d8e))) (q (q (w 0x1c2e12c80088def 0x19da38cc1770c75 0x4126472b802e 0xce53380328003) (w 0x2a8a126c3250dfd 0x278c0fd432582b2 0x1cd610e835c8dff 0xd6446f82c10dd9)) (q (w 0x1bb6363831506b6 0x73e0fe81cf0069 0x1cfe182831d0c41 0x6ce39f81b30c41) (w 0x188618f870b0605 0x1cfe079876f01dd 0x176e19a85db0c35 0x1a5230dc3df152d)))) (q (q (q (w 0x1a56470840d06da 0x1d0e110816b03f5 0x1d1e2b285a510d5 0x13fe3bc81cd09fd) (w 0xc823a7c0a50fe1 0x10fc3b44755887e 0x1dae239887a8ed3 0xe72323c6470cd1)) (q (w 0x1424400439d875e 0x192409f863c8a13 0x175e1da85d6827f 0x1dbe1da83bb0f31) (w 0xa4a3b8c47f1121 0x273a3b9c2b302c6 0xb4c39a477b843a 0x3ec187851c85a7))) (q (q (w 0x1a243278397034e 0x1cd607d864e8a3b 0x21222fdc2270bf5 0xd844624783894e) (w 0x1e7610783448f0b 0x19f23e3c13f0cf9 0xcd452247cb8a3a 0x1f8612b897e8fb7)) (q (w 0xc0a3f3c10911c9 0x243a3f0c3050fc2 0x5bc55947f182f2 0x1f9c0838008901f) (w 0x59c33841078212 0x52c41741098d26 0x205e0c884828fcf 0x15e61cb85790859))))))) (q (q (q (q (q (q (w 0x2066455804b0d81 0x1032411c5d30d85 0x1584205482f8b8e 0x8439945618a8a) (w 0x17f42f1880c8043 0x16e61c983c10b72 0x13a00cc0190301 0x13e26684cb0392)) (q (w 0xb6a0e4c50f1001 0x69c377473384fe 0x12cc4f8480d872e 0x80c4eb865c9063) (w 0xd243ed8347054e 0xafc50b85308693 0x147c0d8844a906b 0x210610c87f103f6))) (q (q (w 0x1f12423c4b5125d 0x27c2426c81b03ae 0x16142d7484f8956 0x45c04145af8b52) (w 0x45e03a89148107 0x11242ac10d120d 0x40c08e4045800e 0xcd4326485980a6)) (q (w 0xa840ba870a8c9b 0x1e240ae48638546 0xa82434c1b71342 0x5dc231486b8592) (w 0x21de0bc835090db 0x22ac15081cd13dd 0x1e9612d87a50f52 0x1fca3dbc3df0f6d)))) (q (q (q (w 0x45420747f382f6 0x4562ae85c3052a 0x9ec302869d0a61 0x9ec46b48838506) (w 0xf7c4b4488984ea 0xa2c205489787b2 0x158c2e18343016a 0x23f42ea85cf0b52)) (q (w 0x4f4444866b112e 0x2ad401682270c7a 0x80c2a6868b0a8a 0x3ec13a84350612) (w 0x9ec29884110c9e 0x211c21b867702ba 0x135c29f853d157a 0x1a2c269847f12da))) (q (q (w 0xd0e396867d0a9a 0x10d421f83df1051 0x74c1d885430d12 0xd9c224868d0396) (w 0x1444287850502ba 0x1a1c232847f0686 0x135c40d84d312da 0x19f42a6868b0e5a)) (q (w 0x12742dc84488687 0x12f432e851d09fe 0x1534345869906da 0x22a41da843b0792) (w 0x1b7433b86870f0a 0x1ecc0ae8465157a 0x724287888311e2 0x1cb43c2843b1152))))) (q (q (q (q (w 0x1a741da854d0d16 0x1f420e4c3430cfa 0x12743bc8393087a 0x197403285790d12) (w 0x1a340e5821b07be 0x18f427d850502ba 0xf544788191152a 0xf244248389070e)) (q (w 0x1de441686888713 0x2014346844907be 0xcb44ed86870392 0xe2445483c91556) (w 0x19f4396854d0d16 0xb455b41c98686 0x23c411081910a1e 0x7240ae847f09aa))) (q (q (w 0x1cb41c488a91106 0x19f41a1854d0d16 0x14cc1c384248393 0x13541108191005a) (w 0x1da4344438988fe 0x1a1c0b8846506da 0x74c55581cd09aa 0xf7c4ff838902ba)) (q (w 0x14f434684fb0a1e 0x10d440285430c0a 0x1534345872d0392 0x1a1a0b8c67d0686) (w 0x7261b4836d08c2 0x10342e285bb1345 0xf2425386890392 0x19ac05f818b0822)))) (q (q (q (w 0x150413d815d0592 0x133c29784b50d3a 0x12cc3f1887d0c92 0x5c433e854d0d16) (w 0x16dc2d141cd8e5a 0x116c343843f072e 0xd9c346844b0702 0x133c0e6850f0a0a)) (q (w 0x12cc250872d0792 0x153434584a70d12 0x1a1a0e6c1710cfa 0x117450e83439072) (w 0x11fc26c81890322 0x14140ae868d0896 0x13621c4c6890a22 0xa4a1dac47f12f2))) (q (q (w 0xdb42c98687061a 0x10b447385d506d2 0x225c3358435017e 0x9ec13982bf0a82) (w 0x1a32186c545054e 0x150441c82b98572 0x2ad42088687088e 0x5741868531149e)) (q (w 0x1a2c06a8389076a 0xc3634483970a9a 0x21f4517867302b9 0x129c250830c8713) (w 0x12cc1c48649039a 0x19f42a6868b096a 0x15020b8c72d02e2 0x2a5429841cd84f6)))))) (q (q (q (q (q (w 0x764044430d8a22 0xebc1cf408983a6 0xe26374888a83b3 0x18221dac9710d19) (w 0xf562a281670492 0x1582267c6430c8d 0x194377451d8492 0x15e601c85508ac3)) (q (w 0x1c9c3fb88950895 0x4340d945b788fe 0x16e61ef840e8367 0x19f433b85b50c9d) (w 0xeb440845c582e2 0x86c41e45d58932 0x190e0b589d88c13 0xe0422d46478592))) (q (q (w 0x85426546738ffe 0x10f43a282008997 0x1d1436b845c8ddf 0x6c455c472d8c76) (w 0x1f4631181fe8ed3 0x10ba3f1c5c7081d 0x83c3d847f7886a 0x20a64aa862a9037)) (q (w 0xa0e141827509e5 0x189a416c36908c1 0x1e842a3483982e2 0x211e23b84d88f43) (w 0x1962441c96b0269 0x22260d68313042e 0x109200dc01b06e9 0x1ccc2994375805a)))) (q (q (q (w 0x21f455a47338a5a 0x1f4244ac5050aee 0x28c1f3489b825a 0x228e51c81fa9143) (w 0x660fe801903f5 0xe2240dc54d1035 0xe260e581d7137e 0x1172454c15b1539)) (q (w 0xe0400d48b389a2 0x5bc42381ff08be 0x21dc0ff401b88ee 0x22e62de86c2916f) (w 0x150c4be869d0b6d 0x11dc36f8159094e 0x176245dc44b0892 0x2a54374875d094e))) (q (q (w 0x95c4cd84f28bb3 0xe5c3d0425f84be 0x22861f988a08f43 0x199a166c2cd0e39) (w 0x168a333c01705fe 0x26f41ac45a39172 0x1e240c048bd86b6 0xc3c41c41818402)) (q (w 0x1b0a41cc33d027a 0x1292417c36d105e 0x258439d43a7874e 0xe2e1c58514894b) (w 0x14560b882090e95 0x19ba237c4dd08dd 0x83c0f4466f8492 0x232e110892c918b))))) (q (q (q (q (w 0x1562466c0cf1119 0x65436f43ad875a 0x1d7445e45599512 0xc7c18281470752) (w 0x62435e46df820a 0xc1246bc1b903fa 0x187a46fc31f020a 0x6f431c461f863e)) (q (w 0x20405789508c73 0x20e08980828103 0x93c3a18a5503f5 0x44e3a08686815f) (w 0x16e23a0c0d10e15 0xf4c26d45b986da 0x3a43cd80310966 0x2ba018c19d071e))) (q (q (w 0x1b3432f40af836e 0x18fa074c6650cc2 0x1cf420543d3905e 0x26b431685c3105e) (w 0x1de426dc17101d2 0x2dc2b884610892 0xf4a31fc41108e2 0x15a42c281eb00ca)) (q (w 0x22ec3ec80e9135a 0x18fc0cf82f9037a 0x104401882030466 0x11fc3b881710a5e) (w 0x90405781b308e2 0xa7414c80b704b6 0x1802018c7410006 0x1b0a057c62d0b86)))) (q (q (q (w 0x1cf2074c171135a 0x1a3427184e5087e 0xbe60d987408467 0xbe617c83150799) (w 0xf4e0ca8a1d09b5 0x6741fc838f0849 0x20fa0cec5330a5e 0x149c1ba8ab506ca)) (q (w 0x18b43ab823288ff 0x14c427d8689135e 0xf4c0ce848108fe 0x112c001851f02e2) (w 0x2dc09988690366 0x90417c810d0196 0xa7414c824f04b6 0x13920cec7410062))) (q (q (w 0x37c300423387be 0x16942e383450c92 0x83c326856501d2 0x18e4184865d135a) (w 0x215c345867d02e2 0x96c0ce81bd0f3e 0x32c018829d016e 0x1a2a018c741021a)) (q (w 0x1edc346419d8e92 0xa6609388b4837b 0x22140df81270dd9 0xa6446341bf8412) (w 0x96c18981bf058a 0xa661e6815c837f 0x6fe0df824f062a 0x1c3c127c09b0011)))))))))) (q (q (q (w 0xc540df881f0542 0xf3609388bc85f3 0xc0416082bb0416 0xbe40df89b90626) (w 0x82e2fe8634837f 0x8740b582c113b1 0x9e409582a08583 0xc4e1628a1a85f3)) (q (w 0x1f440fe81d10909 0x5c20d856e87a7 0x11fe34786770d0e 0xd6c23f81771135) (w 0x286c15382c3064e 0x85c0ad874b0d16 0xf4a161c313037e 0x22c21e9c21702b6))) (q (w 0xc9c34884b506fe 0x119435a437f8a2a 0x4b420d82a70282 0x19dc00b84411436) (w 0xdfc1e9868f037e 0x50610b83130586 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(8,127242025229758921382625287),(11,516155),(12,8486322025807343861928),(13,8892371099298552996009),(14,65288156192370657376403591),(16,109413756493959),(22,1425561),(24,1121499123834839191),(25,8892123369431062618246),(26,435805674616520401644369838214),(27,8633923006042299809964),(30,8707921672960638042284),(32,66497856829283426775498896),(34,96768768565387),(35,96768768655499),(38,129207784136843),(39,500916914189722934589693033385873897816104),(51,222655064268806),(52,36270136028414079079350296),(54,842269899086766219),(56,8670811983992216232071),(64,6936791009019655561365),(65,66800826086393288456257672),(68,7674696810111240904840),(73,16443154606),(77,103366643605651),(80,103366643761299),(84,15838650429),(87,1089941484473925654),(90,1414163272303001626),(99,828762948898070675),(109,106115221594269),(113,1094506666551378101),(114,8929246551057766998185),(116,28724166703),(123,65288783476248604570755208),(131,8965964399368870273158),(132,8855473083357954695207),(137,128658296430691),(138,1042415336882670586874615447574),(139,1085463729074946187),(145,517967839123357718),(148,828762948495360138),(159,83572547919905),(160,106115154436269),(168,106114214731921),(169,72844311567401956903420048),(170,222104838832168),(176,106115490054297),(184,1572993),(191,128105185681579),(192,8486322025257252274310),(194,1666395641519497271),(201,132504104665261),(206,16107307089),(210,1121530460251816088),(213,17531121683048928624328710),(217,102816619495563),(222,1089941484742361114),(223,12953542839),(228,15570616391),(230,134155184054453),(231,3570137421548684402711922130141318),(236,14832722058),(241,9003105606937009922230),(242,108203104088588605979025455),(243,3288653839),(252,1121499673657778328),(258,9003105606937009897652),(260,133057081778349),(261,134156727894237),(262,1121523313292009641),(265,96718788228417418722279441),(281,203417436708914),(283,190223229730842),(285,1080969475564880016),(286,8892199939972187553945),(289,17833685210871661313736710),(291,1504330933837889550),(294,869290946961080477),(295,846779544417419398),(296,55616491367525793297227912),(303,9003105604188365086901),(307,1121523862846480534),(321,133604757184693),(332,869298094457913516),(342,1058458625931321514),(344,544971292731113504),(348,124257498996850),(352,106115154436265),(358,8892199941622327533721),(361,869290946692645017),(367,1116998273120780440),(369,1116994424628682904),(370,1116998273120706712),(376,1414163272303001642),(377,1414163272302936090),(378,1414162721943142426),(379,11142315338119512449038),(380,1103483076057931937),(383,102816552321087),(389,9187564043223831052456),(390,136905037119669),(400,199018786078762),(402,8929061902373466005673),(408,1085496717578084539),(409,576493741612023834),(411,134702188298408),(412,8892389116999019921579),(416,8855491099955487432747),(417,1035891143462445144),(420,6490943056779763504144774376947744),(422,1085496718316282025),(424,56523739179593322934091839),(426,828762948294213779),(431,101167352037529),(442,119311240331438),(443,2434173912501107104681488659439663),(450,127008761258150),(451,136903225057464),(452,75262569089057228275982509),(453,74962330121231250302116012),(456,106115020095641),(458,45634766307334),(462,15705284811),(466,183624683593798),(467,4132561606105499009064),(468,12953518237),(470,7564079388915934544008),(472,129207784546474),(474,136904366039154),(476,435806883542358030672054009992),(485,136903694672053),(486,869298094256513179),(490,21436154476303134535663187721095340074),(494,8855306450726129352848),(496,136903291977842),(506,133605831123122),(512,106115422855313),(531,16644776088),(532,106114684625049),(539,14832697501),(540,264937908971150434294726705166),(551,102266796621887),(566,842274297670393994),(567,1117025211356913779),(568,16712081601),(574,8707921672960839467182),(577,9187573055373639614641),(582,100067236380735),(591,1058470170803527855),(594,8523413676186657964167),(600,106115221495953),(603,12953428113),(605,1099010266178748588),(606,132502896590993),(611,1085473625350676640),(613,111225898279994890608189457),(615,1116998272919207993),(623,8633652720237682245679),(628,465519862336850895076083253388),(630,9187573052623585460403),(634,75264635363083714307678358),(636,133605830836370),(638,9187573047673971089560),(639,8892389113697934983342),(644,9187573055923462799541),(654,319423289999938316094423883798),(655,127008760971398),(657,1067480117562171565),(658,931043344366741608341088698420),(675,28455206974),(679,6936696433977169379421),(680,213856219643910),(681,8633913992245169733770),(682,8929264565456276480169),(683,1099010266178748593),(684,132506923434153),(685,224853617901608),(686,3449143),(687,31435871654542306642878486),(688,24181246789665060838260753),(689,3547451),(690,27717009470),(691,788217906056077447),(692,28992077886),(693,3514649),(694,134156190752941),(695,38690090848697359949873208),(696,14564253847),(697,218258695880776),(698,222659225526348),(699,136905506881720),(700,1751915099662180358),(701,1103484725190959258),(703,8855504605810728960144),(704,1657386792259166225),(706,3547439),(707,86321931640974),(708,3383607),(710,13577348635934797389872),(713,3547447),(714,869293696008708268),(715,11843327642267988451354),(716,1257657966064618541839491944103950),(720,57128423450335020332531856),(721,576519583088377918),(724,3547457),(725,4722911452513108901913),(726,3099395317538511470598),(727,71948177324236739686803869238558982158),(728,1612355194636263522),(729,224306009833544),(730,792320313167227029267520159773),(731,1121528813870317737),(732,188024206712854),(733,3481935),(734,3514703),(737,3449175),(738,96721149956649935203401760),(739,3514711),(742,3416411),(745,3514715),(746,129758144512209),(747,132505983885488),(748,8892172918375295860908),(749,4722659247634904252433),(751,3023207),(753,3449191),(754,11585073225236054728730),(757,134156257861819),(758,98967926202513),(759,1058448729185837225),(760,2973999),(761,287236849716500806075570077743),(762,3481963),(765,1085494517279613073),(768,188032729415702),(769,3481969),(770,15839494325),(771,3383667),(772,1085470876840091821),(773,4722848401019082522671),(780,1099010266179010764),(781,1666395091227172914),(782,1094503917638443208),(783,12550815901),(784,6899906528621179781254),(785,106114953126063),(786,12282159242),(787,4722659250934311682080),(788,1116998273120780461),(789,27918336062),(790,28186771518),(791,1630433372470599754),(792,576523981134954558),(793,14564352151),(794,134156727894228),(795,1080959577744744497),(796,129205234262155),(797,9150666051479267508390),(801,828762948562706601),(803,1121496924341788841),(806,508942496047685664),(808,103916131229846),(811,1062978716488294539),(812,846779546095444138),(813,105565331505215),(817,11437733460926311882774),(819,100066296062006),(822,851280946833744022),(823,4722884429266077171738),(825,127558852821201),(826,105565600006207),(829,11437499272096421175318),(833,792729752423284875),(834,11585037196439035723823),(842,1540364128903430166),(843,3800389597394148646926),(844,14295900304),(845,95667176218673),(846,14832836817),(847,1121502422705234089),(848,2941231),(849,136354877808745),(850,13208413754460270542886),(851,3449209),(852,1121528813870317752),(853,130304208887976),(854,4722911482202137542712),(855,13872496542763753201720),(856,3481959),(857,38689869460746876463071270),(858,4722911475605067776056),(859,1053939631262097546),(860,869295345477353617),(861,4722875446807511941168),(862,1058448728514674830),(863,91277699689437103546294314),(864,1094478076094898346),(865,28723642430),(866,4722645736836559159318),(867,106115154485408),(868,11745222672),(869,11142603570144864419854),(871,1914087023149891622),(872,1094477525801844870),(873,11437526296992653131814),(874,109962371203209),(875,128104850071694),(876,1085496714558021771),(877,837771247731761298),(878,16375980203),(879,12953542813),(880,1044962122311065775),(881,136905506832562),(882,132506923581642),(883,1504264404861067278),(884,102816753819818),(885,96718788228419618215272465),(887,1040427732599881827),(888,3416379),(889,86322065850502),(890,10537361542),(891,8670811988390934077609),(892,1040432131049119914),(893,3481903),(894,396361852554657862),(895,8633913992795529773222),(896,106114617548960),(897,1040432131183337622),(898,136352328237113),(899,1085463728873414798),(900,869293695874433184),(901,842273747645841542),(902,106115422896282),(904,842269349062525062),(905,842267148361449518),(906,102814740201606),(907,12550627462),(908,74962256293718160435437736),(909,12886392895),(910,1085473625686343855),(911,18136064262251954405949466),(912,18136064257745605194104854),(913,136905506963634),(914,2842967),(915,136905507012824),(916,16644055153),(917,1523775),(918,9150666051479267565734),(919,1085494517078286505),(920,2941271),(921,75264192533143952200892568),(922,10469466139),(923,132504104575136),(924,1044962120432017583),(925,1040432130981970062),(927,455612715245090992391564951686),(929,1085468127255675049),(930,127008760971407),(931,544732307376303407432414461984),(932,9664602193),(933,16644964481),(934,102816686727315),(935,116010826260627),(936,132505715417264),(937,129206173802669),(938,1630366294208208938),(939,3449203),(940,4280162572047072288794),(941,6494024117452704669832),(942,102816753819802),(943,10402971706),(944,74960522106096258303393944),(945,1918659564040838266886),(946,113643749955256794804297784),(947,3416435),(948,1058442131310518414),(949,1121528813870399705),(950,455616342022563348727372857480),(951,9150670554528803823816),(953,93696215596104448922165270),(954,136350246838327),(955,129207784038539),(956,132506923581610),(957,1121502421832769696),(958,14764908605),(959,134156593750236),(960,14765433011),(961,132506923376816),(962,14832705692),(963,103915594293390),(964,96218677321870),(965,1630362445917151279),(966,3416427),(967,96768767647783),(968,10200997911),(969,134155184119995),(970,121510599164104),(971,8855301946026721869968),(972,9150670557827942711496),(974,792320314938127972792055300143),(975,129204361674891),(976,576520133112479786),(977,106115020226720),(978,1094477526070411414),(979,136905573728361),(980,1094477526070542490),(981,869297544030929050),(982,15839469781),(983,14564253830),(984,4722659250934043246624),(985,136905573990569),(986,1094498968359362743),(987,576523980396544026),(988,576519582350196798),(989,378343605217148934),(990,127007620407462),(991,130304812941480),(992,130304812982440),(993,1085497268139204777),(994,1121528813870252208),(995,105563317993505),(996,373840555345526790),(997,8633941003392606756911),(998,1094477526137757831),(999,134702725243050),(1001,693638465322098830),(1002,693638465322098827),(1003,136902151184556),(1005,96718788444595699669393440),(1006,8670987639222433071242),(1007,1040432130579177622),(1008,8965964399368870363290),(1009,235850747658262),(1010,576493741612089370),(1011,106115489955993),(1012,106113609965617),(1013,11437499272096421175334),(1014,13758734493),(1015,13208413754460270772294),(1016,1040428282691068039),(1017,1040455771018903687),(1018,1121523865060974759),(1019,190230343335962),(1020,1044962122311065769),(1021,1121529913046130869),(1022,13208386729564038815782),(1023,127558852821192),(1024,1121530463808970968),(1025,136905506963666),(1026,136905507045596),(1027,129758143275051),(1028,9187577558973266985127),(1029,1121529911972389045),(1030,32341717432998739663249422),(1031,1121523314097250473),(1032,129758144512204),(1033,132506990280809),(1034,132504104632497),(1035,9187573055373639557289),(1036,1094478076094898315),(1037,4169256928722756689952),(1038,96718234826095207838384153),(1040,6899884020519520125071),(1041,23287824446),(1042,102265051635847),(1043,133603012305043),(1044,4722888963653842223154),(1045,129757137608891),(1046,127558852329543),(1047,576517383058341910),(1048,1121528813870227632),(1049,378343605150040070),(1050,1121515066753458342),(1051,132506923581644),(1052,2398355985197953163281),(1053,72542670448848202592682128),(1054,846779546095444141),(1056,8929264559408224190609),(1057,132506923532469),(1058,1062978719844114637),(1059,1085494517749383337),(1060,132506990485680),(1061,1540414696908734471),(1062,1121528813870252205),(1063,9187564045425672847533),(1064,133605830860978),(1065,1094503917570941109),(1066,129205167079563),(1068,8117288054694178070667),(1069,8929066404872709161106),(1070,132506923507916),(1071,133605830910133),(1072,188023401283666),(1073,6899911046515867697290),(1074,378343605217583122),(1075,1094477526137757862),(1076,6899893027717902352523),(1077,1121496924475957398),(1078,1040455772025577647),(1079,1121502422705299632),(1080,8560329705972183711912),(1081,73146875099735434166681735),(1082,1089998115900416135),(1083,69822365953250156289835071),(1084,6899906536868456636566),(1085,127558852821209),(1086,136903761952921),(1087,1121502421899804825),(1088,103916265373864),(1089,5903651742052110155914),(1091,136903963140277),(1092,106115422871725),(1093,8929070911221921120426),(1094,842273746773524627),(1095,1121529912375042229),(1096,1121523865061089449),(1097,1121523315305275561),(1098,1121529912710758584),(1099,16376021075),(1100,102266795712559),(1102,8597223194669492920470),(1103,14314966168713455632424),(1104,14832787611),(1105,616567590663134050083889602730),(1106,842274846687944858),(1107,16376365229),(1108,1121528264315601077),(1109,1094478076094898330),(1110,1121529911972421813),(1111,11437787504121840328742),(1113,8892398123648451748006),(1115,69822365957758153963716671),(1116,22482518078),(1119,136355617005785),(1120,106115557064872),(1121,12953559208),(1122,91278068637833224842985510),(1124,121510599155912),(1125,1085494515534741673),(1126,102816619479187),(1127,119311173222552),(1128,74960964809927532383223956),(1129,851282596369686674),(1130,106115489988765),(1131,1058448728514699406),(1132,1085497268072095913),(1133,1094477525197996179),(1134,1121523315305160857),(1135,12550750365),(1136,188024206589974),(1137,188024206590022),(1140,6863017558368784269427),(1141,1072111691360620170398830813226),(1142,136903694680245),(1143,136903963148469),(1144,1121530463473434833),(1145,133606502006965),(1146,2974031),(1148,1121523315305357481),(1150,1558296054108479517),(1151,68613440138143526198296711),(1153,1058448728716075162),(1154,96768768458795),(1156,1819489987075645487),(1157,102816485294234),(1158,133605831155925),(1160,1058449279075868826),(1161,1094503917571219660),(1162,1085463729074946190),(1163,14564352146),(1164,134155184021661),(1165,1085463728604979342),(1166,1044962122311000233),(1167,1094478076094881962),(1168,129207784259722),(1171,106115020071065),(1172,8929066404873044705419),(1173,106115221553297),(1174,1040428282691272873),(1178,96218677100583),(1179,13651113095330338922551),(1180,1103514961828012178),(1182,1117025214175502509),(1183,114912589840528),(1184,98416425255046),(1185,8966135548799832473746),(1187,1040432681274695830),(1189,128655343083563),(1191,1040450824424702118),(1192,134154647208092),(1193,74962256293718159898493070),(1195,4722645732437975711782),(1197,70729023428980979902038154),(1199,126456051392551),(1200,127008760782983),(1201,100065759912075),(1202,101167352037514),(1204,134154512908402),(1207,136905506963668),(1209,1121529913650462902),(1210,183625354706958),(1211,13577380161131920097297),(1213,127008760971335),(1214,1117025764334076084),(1215,842272098110234792),(1216,824256600088977543),(1217,9187577554022981533865),(1218,11745247375),(1219,1085463729074913426),(1220,102816283992218),(1221,102816485359770),(1222,1094503917638443174),(1223,235850210787342),(1224,576501438931779598),(1225,833266548525547670),(1226,101716571013289),(1227,6899915548466227757198),(1228,8929066404873380405418),(1229,14832787602),(1230,132506923630768),(1231,6862977020473640075402),(1232,842269349196808334),(1233,183625623142470),(1234,12953329680),(1235,129207784399021),(1236,129207784300717),(1237,851283145991192733),(1238,12885418031),(1239,12886327359),(1240,106114953126033),(1241,824254950418882710),(1242,12215238719),(1243,73146948904731627220058258),(1244,106115288719532),(1245,98967926169768),(1246,101716906614955),(1247,136905507045564),(1249,73753330280427306270163115),(1250,8855306452925152616608),(1251,55617118610871343442477204),(1253,14564303000),(1254,842261101517365390),(1255,1121502421899878560),(1256,1040455770549117063),(1257,12885418039),(1258,1058470169796796554),(1259,1040432681274704047),(1263,13208337187768711438383),(1264,130303873360038),(1266,1053944579802652841),(1270,106115422945456),(1275,1121502422638133417),(1276,134156593750204),(1278,190222693007386),(1279,132505379938449),(1280,131957033476281),(1281,13355929156955920621615),(1284,103366643851411),(1285,8929061902373466046630),(1286,16644243545),(1288,1630361895557357615),(1289,74960522106096258035064984),(1290,106115557130408),(1292,106115221553325),(1293,106115221545133),(1294,127555698098265),(1295,106115154485424),(1296,8634098642579275219111),(1297,8744810635517526139046),(1298,869298094457921712),(1299,1612345848115945519),(1300,1085497265991680176),(1301,14027415690),(1302,106115221553303),(1305,55617266144289887205113992),(1306,106115221553295),(1307,136905507012792),(1308,9187573055373639614631),(1309,136901614297260),(1310,106115489988753),(1311,101167352037537),(1313,133602945056915),(1315,1058442681200525451),(1316,16443154546),(1317,136905640812658),(1318,1058470169058599051),(1319,1121530463808970936),(1320,1121523315976298665),(1321,9187573052624927580329),(1325,579425760714622238660811366566),(1326,1121529912375124149),(1327,14027382918),(1328,1085473625216540847),(1334,112443752355270242096021554),(1336,27717009467),(1337,4722659250934311747616),(1338,87971266150423),(1339,136905506914492),(1340,4722884429816101527578),(1341,1085469777194246313),(1342,132506990379184),(1343,13356465085861937504303),(1345,1121529913650503862),(1346,12953296953),(1349,1094503917570801798),(1350,129206173704365),(1353,132503232192657),(1354,15839207605),(1360,1121529912375025817),(1362,103916399558813),(1364,75264229273503114548084790),(1365,1121528813870096557),(1368,1049431081818857606),(1370,1121530462466408600),(1371,9187523500382562484376),(1373,842269349196734606),(1374,12685107368),(1375,70126220951324129169359015),(1377,1121529913650028701),(1379,127004733890631),(1381,1062978718367301770),(1382,127008761127081),(1384,132506923270320),(1386,1666395090622832695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076578,get4 s2076578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50419182c102b9 0xd6417c853e8587 0xb040ae82bb0586 0x1b1c0ae42c38282) (w 0x1632189c1410582 0x1ca41018a710bfe 0x1a2c27a8a250d1e 0x298413c82750d0e)) (q (w 0xc4c09582a1128e 0x1284160815d0576 0x5040df86770586 0x62440b8a0a8283) (w 0x28fc1ae42c1841a 0x6fc0ae84710582 0xb1451642c3858a 0x130c47586108627))) (q (q (w 0x44c27181a70c16 0x1a1c34686890be6 0x50432e86770d16 0xc4c4358241037e) (w 0xd5c184820d08e2 0x39423e81bf058a 0x202451c84fb0a72 0x83416083570586)) (q (w 0x6fc0a0815d08e2 0x8a450c40e5858a 0x3ec0af8598841b 0x4ac032864f0546) (w 0x20ec31e869b028e 0x5c0ab82c5041a 0x50432e868b0cee 0x143c21d42c1837e)))) (q (q (q (w 0x2a342b68543075e 0x1d24032880d0d12 0x80c1848017028e 0x21bc114863d03ae) (w 0xb1432e830906b2 0x5040df867701ca 0x4ac41d42298d16 0xb0412082a1041a)) (q (w 0x55c16281410452 0x394162819301ca 0x150c2eb83d681cb 0x28f425a884909ae) (w 0x19da106c3270456 0x19421c422989be 0x151433b863d0d12 0x63c120899d0452))) (q (q (w 0x4ac15182a102be 0x57411884c70962 0x26e40df865d0612 0x83414c8141041a) (w 0x11940af81c8841b 0x1944bb83c503da 0x7b634d863d0e92 0x180c0f6814d0d71)) (q (w 0x1b0c2a385850b7a 0x19dc34580170ad2 0x50432e820d0e96 0x1a32072c0e5037e) (w 0x13443ff86890686 0x14fc22587850942 0x283413c82530f02 0x11c409581470542))))) (q (q (q (q (w 0xb43638323143e 0x6fe07282bb0282 0x1b1c19182f913f1 0x6fe0df80e50576) (w 0x10920f6c32303f1 0x293c35483f90ea2 0x83643b86bc83f3 0xa8a114c5050aad)) (q (w 0x56c4cc40318062 0xc6018829e8533 0x31a127c819049d 0x15343ed40c7857a) (w 0x45e0d781168577 0x1afa160c14510b1 0x5c21c42c38676 0xbe600b85b4858b))) (q (q (w 0x1dba189c3351189 0x5c41c434386c2 0xf4e0ad85d886ff 0xd221c4c1d30711) (w 0x43443443498a9a 0x6e110801a87f3 0x16ba0e7c157039d 0x152c3a34335866a)) (q (w 0x10e623d87f88837 0x15ba220c1b903f9 0x1d41fc447d8a92 0x73e10c81ce87f3) (w 0x13ca23fc47b088d 0xc5418187931142 0x15041dd89be890b 0x11ec23c8abd06ce)))) (q (q (q (w 0x2af42a044b18a0a 0x124c2f881ee8987 0xf740a686c6898f 0x3960df814101ca) (w 0x50610b878706b5 0x10cc21680f90a9d 0xf760da8920837f 0x8ca26dc8b90dcd)) (q (w 0x1ddc46b42338ece 0x26a40ae44df93aa 0x28ac24e44e5888a 0x6c436c821b09ae) (w 0x1b5c4ce44f58956 0x135c0bf84d28a2b 0x20dc1d884a90baa 0x53e0a7824c82ff))) (q (q (w 0x24b2083c31f020d 0x62126c91d032a 0x1262254c15d0362 0x20121d9c3bf0766) (w 0xf5a1dfca770f7e 0x136425989ff0702 0x76c402438189aa 0x1d241e141db94ee)) (q (w 0xf0e47a83c289a7 0x6444334527891e 0x296a2a5c16b0dee 0x15360ab84471442) (w 0x7322a7c50d1231 0x214c54141cd84fe 0x1666398840e8adf 0x193c33e813d0c79)))))) (q (q (q (q (q (w 0xb2044c089027b 0x1fec4b945af8032 0x32403b80228b6b 0x16342ef87ee8047) (w 0x176611086428baf 0xf7c47180dd081d 0x194108869681bb 0x177e41189fc8423)) (q (w 0x17ce1b6843f0fdd 0x1eca024c04903b1 0x8c442345fd8a0a 0x17943be81848c17) (w 0x91a31fc7670de2 0x17f40ae42479172 0x132e1e784ca8c87 0xdc61b8816908ad))) (q (q (w 0xf7c470872511f9 0x3ec18783328cbf 0x19964d988788cc3 0xe8e1d183ab091d) (w 0x29dc2bb85fd1101 0x1a5e0f185308d23 0x192433e813b0c9d 0x1a460ed86908277)) (q (w 0x1ae62538845106d 0x27da188c311123d 0x1afe188815d102e 0x3c2363c19b1561) (w 0x9c00e46cd8156 0x2cc1408120803b 0x19f2029c00700a6 0x185c28140b381ca)))) (q (q (q (w 0x23400045038ab6 0x8cc315408d84da 0x9b62e3840a8467 0xdfa36cc00510e5) (w 0x27c3d2437f842a 0x96c3da84f90146 0x28e0ac8796813f 0x254a255c4ab0939)) (q (w 0x1b62373c96102f2 0x101c35240cd819a 0xacc3b981630d6a 0x15242b4859308ce) (w 0x14761ef851c8567 0x129436b82731375 0x1d144e887f30042 0x5dc43686e10a3e))) (q (q (w 0x118c00f851e8043 0x116c2b88732803f 0x862258020894b 0xc1c100829d06a1) (w 0xa760db80750006 0x5d403b89970251 0x5d438b4549800a 0x43414e4175854a)) (q (w 0x32441281348ae3 0x20b41e246a580ee 0x1a220fac06103ea 0x189415245df8bbe) (w 0x7fc48d8152854b 0x1ba43e7852e82a7 0x6e43e746d98372 0x1bb628985408dc3))))) (q (q (q (q (w 0x1bde0ab818f0dfd 0x6c46584770671 0x213423986728673 0xce611083388e1f) (w 0x251a392c2730e05 0x41448847298196 0x9544c54731862e 0x1c60bc80708e7b)) (q (w 0x16ec266846503e9 0xf3c53885470bfe 0xfcc27941f58406 0x22e44d143cf87fa) (w 0x1fac3c782f0899b 0x9242c985630e83 0x26e18b809a8e8f 0x1d2620887331419))) (q (q (w 0x40c16083fb00a5 0x1dc368870c80a7 0x143424242c1824a 0x22940c582fd02ba) (w 0x1b4416081fe8da3 0xd5c4448659036e 0x270a160c31506b6 0x85c0ae83110a1a)) (q (w 0xc541608225043a 0x1340ec849e8583 0xc463c983151222 0x127e18a810d1221) (w 0x240bc81250d79 0x2841888449093e 0xc5425d89110372 0x8740ae89c50582)))) (q (q (q (w 0x49c4e24125844a 0x89418a82790606 0x49610e815d024a 0x7fa10ec1270eb9) (w 0x8740ae818b025a 0xc54092835706b6 0x4940d68298824b 0x138a092c0e50582)) (q (w 0xa442c587670226 0x19ac3c880e50cd6 0x8ca10ec0e50a8a 0x904438821d136a) (w 0x112c34681570e1a 0x25f416b852909f6 0x72c1ab82a702b6 0x6d436e81d1062a))) (q (q (w 0x87609280e50532 0x6f607c89b50379 0x1a2c34d83970ac1 0x19740ce86890c7a) (w 0x10040de85450583 0x6d40cf8209024a 0x744415821d086a 0x284a0dec0e50532)) (q (w 0x39436e81cb0a0a 0xe243b041d1862a 0xc54072835906b6 0x494016421d82b6) (w 0xe262d586488623 0x74410e81270f55 0x1afa0dec1bd0622 0x12ec5418973092e))))))) (q (q (q (q (q (q (w 0xc540728505137e 0x2c20e8c471037a 0xa1a058c3ff012e 0xfdc29a421d859e) (w 0x25444fb8191032a 0x2c410e831182ba 0x2c618a86df0606 0x87618a86df0621)) (q (w 0x27b41ac814d0afd 0x2c410e815904e6 0x2c623883150bd6 0x6541fe8785156d) (w 0x14440ae89f70322 0x6f409286df0162 0x222c1e683028163 0x74407280b1110e))) (q (q (w 0x844345421d862a 0x1974343866b0c7a 0x70424b845d033a 0x8bc10e8939000e) (w 0x222c4fb81950312 0x1e4c415888702ba 0x39423881d10162 0x2c60de8125062a)) (q (w 0x84628682570909 0x87632580bf0ce1 0x19aa188c0e51369 0x10321e6c0e50f22) (w 0xa4c2c885c706da 0x1a1c3358649056a 0xc4432e868f12be 0x49407280b1141a)))) (q (q (q (w 0x3943354311879a 0x3e43fb8330879b 0xa441208303006e 0x17041ef85930b9a) (w 0x26d43ba86010b92 0x3940de8125062a 0x1a340588a0d079a 0x1ef41eb43318422)) (q (w 0x23641ab83b70316 0xcc40ae82310c16 0xc440a681bd062a 0x1802198c3cd0f22) (w 0x171c1dbc649017e 0x197419d86c287af 0x1a3c4da83888677 0xf5c19d43898482))) (q (q (w 0x1d2c50683cd024a 0x263219dc3310162 0x2b344f68189032a 0xe2401b4189888a) (w 0xcec108815d0312 0x3940de8125062a 0x2c43a583cd0622 0x255c32e40378662)) (q (w 0x18ea0c4c35b0406 0xc443a5818902be 0xf4c0cf819105fe 0xd6c09286b7092e) (w 0x2a54374875d0096 0xd6405880e50ec2 0x6f43f38315006e 0x11c40b84037862a))))) (q (q (q (q (w 0x49601b81708163 0x8d431e41899296 0x84605f8294837b 0x79616186a103c9) (w 0x58432442358f4e 0x5c4072866b017e 0x8c4115815d04e6 0x44417a416182e2)) (q (w 0x15ac37880e10d0a 0x283414885910b16 0x52c3ba864f0c92 0x19dc1ac813701b6) (w 0x19ac1208545006e 0x11c40ae827301ca 0x8c411581890d12 0x1ada06dc16102e2))) (q (q (w 0x22a44458939000e 0x8a40b880e50aae 0x384454826281c3 0x5c4072874b0452) (w 0x28a206dc0db03c2 0x2692070c3610966 0xdb4343411180ca 0x103421e836908be)) (q (w 0x12842fa85c70922 0xa4426a858f0b22 0x283405f81990316 0x15140a5864905c2) (w 0x5c407282a70cd6 0xd6c120818908e2 0x36c0b8835704e6 0x2fc14841618d12)))) (q (q (q (w 0x10f424885f90b26 0x49436d80a51006 0x9042a289bf0942 0x3943358689054e) (w 0x5c43a582d70c92 0x8a401b82628453 0x9cc0c480e502c2 0x36e06d817106ae)) (q (w 0x586223898302b9 0x98c05285051006 0x1d2c18a832711a6 0x29613a817101ca) (w 0x128429c8a7f0409 0x5c418a80e511b2 0x1a1c0b382108453 0x166c2fa855d0452))) (q (q (w 0x10a417886490b3a 0x57433586770462 0x151418a832704c6 0x9d4184824101ca) (w 0x36c34480a502e2 0x1fa43f540db8312 0x166c37d855d0586 0x5c412482f10b3a)) (q (w 0xc8c376421182ce 0x12d4259815d06ce 0x9fc1ab422982e2 0x52c11e835884eb) (w 0xad428e423d82e2 0x19ac3248a0d017e 0x2302148c17101ca 0x5c40a5823d0e6e)))))) (q (q (q (q (q (w 0xb864618170847b 0x197c28e8a850ca9 0x192405f8a0d0522 0xa460b880e50cd6) (w 0x29f2188c4dd12f9 0x25d2198c1710462 0x1940f785830b7a 0x15141e489ff0c7a)) (q (w 0x5c4072866b02ce 0x36c1fa84d70677 0x236434384470462 0xb121c4c1710312) (w 0x59c10882490222 0x4460b880e50cd6 0x1a1c08883890d19 0xc5433b830911b2))) (q (q (w 0x5c40c486890662 0x17843c6878a8223 0x19ac26c8465144e 0xb160b8823101ca) (w 0x28341ec83970df9 0x1a64285815109ee 0xdb416283c90676 0x5c423880db0312)) (q (w 0x111c08884a10d12 0x28f431e42c5889a 0x131a198c17100ca 0x1514198833b872e) (w 0x128411886890312 0x39433581670222 0xb1433b438982e2 0xb160b88389062a)))) (q (q (q (w 0x18f4230818b1255 0x149c1e0806506d2 0x12442fb85bd072e 0x62429c84f1087a) (w 0x444250868901b6 0x8c442383c908ee 0xe260b882c50d0e 0xf0e1cb83c30925)) (q (w 0x128434481890662 0x1a1c42383c90222 0xe240b88231058a 0x16742fa878a858b) (w 0xc5433b824905e2 0x5c4072866b0612 0xe0451e86988713 0x12421c0c1710462))) (q (q (w 0x59c21f81ef0be2 0xe0422d43d38a8a 0xf4c3438477108e 0x1a3422583890662) (w 0x8c408884a1058a 0x39433586890312 0xf241e1411182e2 0xcea162c6890312)) (q (w 0x6242a2868702ce 0x5c4072866b0d12 0x124421e88708677 0x80c0f5857d0f1a) (w 0x7842a2847509b2 0x44407286890312 0xe0619d82c502e2 0x57c2de897b078d))))) (q (q (q (q (w 0xe5c24984c70bee 0x62426e844b0a8a 0x38219dc33b0d12 0x21441b3815d0456) (w 0xe260b882e107ea 0x38411483cf06cd 0x16140f5820309ae 0xe2421e84910bf2)) (q (w 0xb141c0833b0d1a 0x1a2406d81890a8a 0xcc20f5c11105c2 0x6f60b88065037a) (w 0x8ac0ae80930a7d 0x12840f0817105c2 0x44417081bd03d6 0x14fc13a815c8453))) (q (q (w 0x13740b882e10412 0x64c11e82e28413 0x82434688f302ba 0x6f40f584a10452) (w 0x11c4072811105c2 0x26c40b8411182e2 0xa9c27d82348327 0x124425f837707aa)) (q (w 0x10fc0f2857d0f1a 0x11720dec5170586 0x4442ab41e5957e 0x14440c982c083d7) (w 0x4440c4854503d6 0x3ec17a41eb83c2 0x92433d858b0de2 0xfcc4a84209817e)))) (q (q (q (w 0x1a3428286e314ee 0x5c40a3864f0412 0x192409286770413 0xd6c1ab82a705ae) (w 0x36c0c4817103d6 0x7ae0b880e50cd6 0x582114c3cd02e1 0x1d8a0b0c7230a0a)) (q (w 0xaac00680b900c6 0x1fac14a81ef040e 0x11ec22e815f03d2 0x60c12481890a8a) (w 0x81c15583a6801b 0x6f41bb84950922 0x19040068687087e 0x1a2428b81110312))) (q (q (w 0x3434340638306 0x18c34d863d037a 0x36344818903c2 0x1a1c0de82030851) (w 0x18e344818902e2 0x18c23d81e50851 0x17d42ae800d0c92 0xbc42ce859b0df6)) (q (w 0x112c33b815d0492 0x78407281610d1a 0xc9c18480db0312 0x5c40f583150646) (w 0xb54495400d8452 0xc8c193815d0326 0x1d2c006817103d6 0xf64136400d8222)))))))) (q (q (q (q (q (q (q (w 0xe34256879480c7 0x1444297853f0a82 0x2e60b882cf0646 0x57206dc7d702e1) (w 0x36c4768533032a 0x23540e5849c8223 0x23f4216864f0726 0xf7c0c2860f0ba6)) (q (w 0x14142a1868d086a 0xc9c2b684af09f6 0x19dc072800d0cd6 0x197a0c4c171006e) (w 0x28dc3468435143a 0x170450e88e08327 0x28dc34681930c7e 0x192407d8195017e))) (q (q (w 0x5340a5864f0472 0x39433581e10752 0x36c0b880370cee 0x120a0c9c0b10312) (w 0x60c03441bd9506 0x57405f826f0342 0x1c8438f87590422 0xd6407d83090646)) (q (w 0x59c1d481930c9e 0x1a341248517067a 0x340c480db037a 0x2c433580370cee) (w 0x792034c17101ca 0x2fc0ca8123087a 0x104405c864902ba 0x1a43438111005a)))) (q (q (q (w 0x7840de868d0492 0x19dc072800d0cd6 0x62406d8171006e 0x23e44af40698162) (w 0xedc05f84110e42 0x167c2e3814b0c92 0x19ac26e82490bca 0x5741ae830901ca)) (q (w 0xca432780fb0646 0x62406d806906ae 0x2c60b880370cee 0x9040a588cf09e5) (w 0x114c2f48563016a 0x10f4232838d02ce 0x14143218a370d0e 0x2c43468a8312e6))) (q (q (w 0xca4191864f01f6 0x1a41ab835d0612 0x19dc072800d0cd6 0x62406d8171006e) (w 0xdc148867680d3 0x1a342a18435047a 0x2b44115815d11e6 0x1d2c1a682e1094e)) (q (w 0x2c60348171001a 0x1c342e680f90861 0xb0c19b803d0afa 0x10d4101822b0462) (w 0x7842a18ad113f2 0x129c0b880e50cd6 0x1de40cf80b10d0e 0x1a43a586e50726))))) (q (q (q (q (w 0xc5427f403d801a 0x340f08171007a 0x10c201ec0690e96 0x10d407d82f3100e) (w 0x158c18481250cee 0x114c2f385d30bd2 0x129c46187c308ca 0x19ac0b3874b001a)) (q (w 0x1a1c01e843d01ca 0x1a4194864f0162 0x1b2c24e40b582e2 0x27fc31e893f00ca) (w 0x161405a877f0a16 0x1e0c23284530bd2 0x230c11885590f86 0x1d2c00684a70a8a))) (q (q (w 0x1a4335868702ce 0x112421e817101ca 0x205205ac0b1007a 0x112405a8ad111e6) (w 0x1d2c25380b1007a 0x360b8800d00d2 0x19743a5822514f9 0x1a3201ec171001a)) (q (w 0x13cc05f86770a3a 0x3943358037141a 0xd9c1f9864902e2 0x9fc53084b3054e) (w 0x12d40ae82cd0e3a 0x1d2c006865d02e2 0x23543c24069807a 0x3432e8171044a)))) (q (q (q (w 0x9fc2a080690e96 0xf425a815d0e3a 0x1d2c006865d02e2 0xf40928a7a807b) (w 0x3432e874b0e3a 0x22a40ae403d82e2 0x2c605f867a80d3 0x85c380812d03f9)) (q (w 0x2d60b8800d0cba 0x192450d82a70411 0x3432e87010296 0x5c4072803d0cd6) (w 0x67c35589bf04c6 0x197434f815b016a 0xf433b80e5001a 0x197434f806902e2))) (q (q (w 0x5c401e8471001a 0x36c01e4069824a 0xf405c88ec816b 0x1a7c0ae80b500d2) (w 0x3432e8171007a 0x1f41d7805a807b 0x195c24e85430232 0x6c425781fd03be)) (q (w 0x1a401e8701042e 0xf60b8800d0cba 0xc9c0ae85150e95 0x19740b8803d0646) (w 0x29ec51a405b801a 0x57418a805b0e96 0xc8c006865d064e 0x192202dc171007a)))))) (q (q (q (q (q (w 0x1a52034c1710852 0x2fc0b78a1d146e 0x10a409681ff0dae 0x19ac4e785c700d2) (w 0x5c4006865d01ca 0x67c54188a280fb 0x167c2f282f30d1a 0x19dc32780fb00fa)) (q (w 0x16c23887d70cd6 0xc9c18480e502ba 0xf418a83230652 0x1654006865d02e2) (w 0xc8c193800d0cba 0x197202dc171007a 0xc8c193800d0b2a 0x1d8a03ec171007a))) (q (q (w 0x6a40d1808f04de 0x124427384e3001e 0x1ac42fa875708ae 0x1c7c390859d0b36) (w 0x12840c183090bca 0x1a2421f824902be 0x1354511816f0d0e 0x5c418a874b0dee)) (q (w 0x3432e807d00b6 0x1a3a007c03d05c2 0x23e35887fd0a36 0xfa428c826f0a05) (w 0xbc427384e30346 0xc24047859d0c1a 0x139a047c43f007a 0x17e4308848f0856)))) (q (q (q (w 0x10fc007808f0e8e 0x60c34483090492 0x5bc343815f0942 0x1d2c37b84d51446) (w 0x1f402d8171062a 0xf4170800d0cba 0x3c102868c801f 0x13545118a210a72)) (q (w 0x1f43a582e10dee 0x16c006865d064e 0xf40728323062a 0xe6c24a400f82e2) (w 0x184c2a8808f8352 0x2fc33d82ab14da 0x139c034837107c6 0x1ac42fa855d0eae))) (q (q (w 0xc242f2859d0b36 0x10fc124807d0a2e 0x19742258a510d0e 0x5843468689001a) (w 0x11c4052832702ba 0x16c01e8323001e 0xca432780fb02e2 0x19dc1148171007a)) (q (w 0x360b8803d062a 0xf62c9800f8ad2 0x236c346405b852a 0xd94268881080d3) (w 0x263427683e70dce 0x27440bc84f91286 0x21ea03ec445000a 0x82c34883bf08f6))))) (q (q (q (q (w 0xb416d40a58a0a 0x75c25c883d112a 0x57455e84c30a7e 0x343ce40b583a2) (w 0x36e00686ba8173 0x1b12088c2c70bb1 0x19bc12480f914ea 0x1a3208cc00d002e)) (q (w 0x95c346412584a6 0x59e278868c82c3 0x1a320b8c4ef0d19 0x13742254183888a) (w 0x64e006834a8313 0x9920d0c00d0689 0x141434641d189ba 0x7a6006852083cb))) (q (q (w 0x1a320f5c4dd07c9 0x3426441ef89d6 0x81e12d868c840b 0x1a32104c5070d19) (w 0x341a3421184ba 0x8a626e8448844b 0x1b12115c00d0ec9 0x202c3464231801a)) (q (w 0x8e60068564846b 0x18b211ec00d0d59 0x343154253801a 0x96e00686c284af) (w 0x1ee212ec00d0a8d 0x209c3464263801a 0x9b626e887484cb 0x1a32137c6350d19)))) (q (q (q (w 0x343184275911e 0xa560068a708523 0x24a2155c90d0d19 0x3437542c389ba) (w 0xb3600686b2858b 0x25da170c4dd136d 0x187434642e3801a 0xbce3e6868c85e3)) (q (w 0x1a3218ac6c10d19 0x21443464329937e 0xcee51b868c8663 0x1a3219ec8ad0d19) (w 0x343f243459286 0xd2e0068990868f 0x1a321a6c00d0c4d 0x15dc346435b94ee))) (q (q (w 0xdde27c868c86e3 0x14921c0ca830d19 0x294c3464389801a 0xcce00683328737) (w 0x1a32109c00d0425 0x3453c41e383c6 0x38e071868c874f 0x1a321d4c4fd0d19)) (q (w 0x3435a43bf9472 0xf3626e85548787 0x176a192c4dd0649 0x206434643cf801a) (w 0xf563f0868c87a7 0x1a321f1cac30d19 0x205c34643e58a12 0xfd600687b687d3))))))) (q (q (q (q (q (q (w 0x1a32027c00d009d 0x343d843fd8f52 0xcd600683348803 0x1a32206c96f0d19) (w 0x2974346442b8e4e 0x111626e88408863 0x1a32224c4dd1271 0x34337444b90be)) (q (w 0xbe600682f888a7 0x1a3222fc00d105d 0x22ac346425f84be 0x11de00687a088eb) (w 0x168a141c2830d19 0x82c3464483801a 0x1216258868c8417 0x216a127c24f0d19))) (q (q (w 0x34414449189ba 0x125600684da8927 0x1a3214cc4dd0531 0x3412341db83b6) (w 0x41e083868c848f 0x1a3224fc6430d19 0x16d434644b18a9e 0x12e6272868c8967)) (q (w 0x29ca25fc00d0cc1 0x3426544c7801a 0x132e2fe868c8993 0x1a3226dc54b0d19) (w 0x244c34644e3912a 0x8626e802089cb 0x8ca275c00d0bbd 0x13740664233801a)))) (q (q (q (w 0x13b6348868c819b 0x1a32277c6970d19 0x1374057409f813e 0x290c34640af801a) (w 0x7d600681f489e3 0x1332279ca8b0d19 0x13741c5400d801a 0xede26e83b68717)) (q (w 0x1a321ebc4dd07ad 0x6f434644cd91e6 0x1376550868c837b 0x1a3203ec07d0d19) (w 0x2d434640a5814a 0x13de2b7868c816b 0x17413e812d0235 0x11bc53d80e102ba))) (q (q (w 0xc242e2868b0202 0x131c2d48203042a 0x39433e800f0802 0x1dc03a80090c7a) (w 0x17633b8017054e 0x91c0ae893d0339 0x1c0c0b584470662 0x5c02e821109e2)) (q (w 0x2406780610cee 0xc1a02ec07700ea 0x96408583030cda 0x1dc03a8009019e) (w 0x774424868a81c3 0x46c269843703aa 0x97419685bb023e 0x2ac080839702ba))))) (q (q (q (q (w 0x4fc09e82bd058e 0x19f4344805d026e 0x1d4004806101ca 0x38433b801700ee) (w 0x12bc0d88aca80bb 0xb1c0ae82118fda 0x39409f813d057a 0x1a1c23e868a848f)) (q (w 0x9ec3818a0d13f2 0x1a3c13982bd04fe 0xdfc327446f854e 0x57427a82110d16) (w 0x33c072867d08de 0x5c03b80750012 0x18f402e80e10cee 0x64c14a85a48423))) (q (q (w 0x84453d868b042a 0x19dc00b805d048e 0x39433e82a701c2 0xd5202ec0750c7a) (w 0x99411489a9064a 0x243a680cf128e 0x1602070c07700ea 0x1d0c1aa42118d46)) (q (w 0x844345893d0386 0x19dc14a85ff01c2 0x19f402e89470e9a 0x24067863d01ca) (w 0x57202ec07700ea 0x223416482bf133e 0x33e06780070546 0x3861b686cf04b9)))) (q (q (q (w 0x8c2123c5cd04ad 0x198c2314265855e 0xd361a6867c86ab 0xc03a81bb0301) (w 0x6ec0c4851e86ff 0xc39d817708df 0x28841bb447d80ea 0x42c39e44f984c2)) (q (w 0x16a409d85c489fb 0x3ec1fa44ff801e 0x5740d682988a07 0x14162e182528533) (w 0x5bc10f807303fd 0x1e8c0a0815c8a0f 0xb40a8822300e6 0x54612089688283))) (q (q (w 0x972111c1830415 0xc3c2cb45098d62 0x1a0433c80fb05f2 0xf7c13140fb8ca6) (w 0x142e18783a685f3 0x10aa286c7050b89 0xe0c4a7442b88f2 0x2a1433d86768a2b)) (q (w 0x2fc395800f0b26 0x192407280370cd6 0x19ec06f80ae8a33 0x5c3c8803d002e) (w 0x10b407e8864807b 0x171c2e9840f085e 0x106420a83df04b6 0x2bc21a8649002e)))))) (q (q (q (q (q (w 0x24240d040fd802e 0x1d5c273824505d6 0xa5412980670b4a 0x19743ee83f5087a) (w 0x764080813500e6 0x76600b84350012 0x76403581030269 0x98c343868904da)) (q (w 0x19f41ef813f0522 0x2dc06b80bd01b2 0x5c01e866b01fa 0x10d432481370cee) (w 0x1e44132403d8a32 0x1cc310848d0cd6 0x41409b806f00d6 0x1ae09f861f0482))) (q (q (w 0x26bc31c82630d11 0x1be04e87111282 0x141455a8a0d11c1 0x34417f82e10892) (w 0x4d405b809d00de 0x41430f813700d6 0x14641ef88df063e 0x19f421a8649007a)) (q (w 0x1ae09d803d8a32 0xd64037c2a70461 0x1bc49540d78646 0x35c0ae406f845e) (w 0x19dc00b824900de 0x19ac09b8037017e 0x192403584b701ca 0x192409c864e80d7)))) (q (q (q (w 0xf601e806b0c7a 0x5640be8985148d 0x180c102406b8012 0x1be15d820f0b4e) (w 0xa3a06bc4fb02a1 0x114c19f819f126a 0x1bc4129855d0bca 0x74207ec24904ae)) (q (w 0xc0c08f82770132 0x52c16781ec8273 0x229c23d815c827f 0x19da0a8cab50a5e) (w 0x5f6227864f0a06 0x14fc21a86ab03fa 0xd4c1a782d50a82 0x74601b80e502a2))) (q (q (w 0x6240ef81b102f9 0x10ec3ff83bd02ba 0x5f621a87850a6e 0x21c40ae84af0311) (w 0x5f42a186ab03fa 0xd4c1a7852905aa 0x744287803701ca 0xd5c311857e82fb)) (q (w 0x28542a141d98a72 0x183c49b41df83b2 0x21ec1eb8677087a 0x23e423d84110cd6) (w 0xd0416041ed81ca 0x113c32e849d01b6 0x80c31189bb08ca 0x10941ab83af0a66))))) (q (q (q (q (w 0x77c3c2853b0876 0x143c0be81ed03b2 0x11c40ce81d109f6 0x52c0a680e5027e) (w 0x36e01b8147025a 0x170c09fc3b70cd5 0x2834072814784a6 0xdc06d872b0296)) (q (w 0x6240a9872c81b7 0x4ac096820d10ee 0xe441698708829b 0x5720a9c649005a) (w 0x36c0a9414f829e 0x65450e813e82fb 0xd641ae832702ba 0x4fe07282530b86))) (q (q (w 0x74633580bf015d 0xa9c33580b10ced 0xdc06d813f0163 0x94c2ae817d01aa) (w 0x2c41ac413f81ca 0x94c2ae813f0646 0xdc06d80e502fa 0x94a058c0370e56)) (q (w 0x62433940db8eae 0x4fe2398ad10f8a 0x7ec3a281b10311 0x1fac335417d83fe) (w 0x15740be815f03b3 0xb400b815d04a6 0x94c2ae81d883bf 0x2a340c441d9802e)))) (q (q (q (w 0x57c100845d0092 0x14fc2a1852903b2 0x77c4dd802d03ae 0xb6416882a70596) (w 0xb64168815d0612 0x16940d0867c83bf 0x80c0f6c0170472 0x9243a0422f8162)) (q (w 0x95c2ae86f10cd6 0xa9c0ef822f04a6 0x77e165802d002e 0x192209fc30b027d) (w 0x7620efc67703be 0x13440c4845d02be 0x9ec13f8a9513f2 0xa9c10d815d057a))) (q (q (w 0x19aa0ecc191005a 0x7b41fa82ed0232 0x28c21a814900e6 0x5c15382bd039a) (w 0xc4208cc203005a 0xb740ae852303a6 0x2c40c881d90232 0x5f40ae4119805a)) (q (w 0xb1c0ecc17702fb 0x279424b831083db 0x7b416e8acd125a 0x243d786cc845f) (w 0x11c23080770266 0x6640cb814303fe 0x18a416e832f0316 0x2c411781ed005a))))))))) (q (q (q (q (q (q (q (q (w 0x125c3964197805a 0xfcc0f541ed83f6 0x125c24387fe83d7 0x4c408081fd0f0a) (w 0x5e403580c5014e 0x56401684bb03da 0x4c40fe406b82b6 0x1c06280a70386)) (q (w 0x1144ad40a7805a 0xbe407d40458262 0x4dc0a180fb8cd6 0x5c05881f7026a) (w 0x26140fe41ed805a 0x56c022843503da 0x4f407d41ed805a 0x70c3ad80430236))) (q (q (w 0x4cc09580e703fa 0x288c053804503da 0x10d40f5806b15a2 0x9fc1398a9504fa) (w 0x56c15e827b039a 0x2c40168119032e 0x77c3248017054e 0x6e40c440438cee)) (q (w 0x1160c88acd125a 0x1ffc38884d113a1 0xe2c0e68a950f0a 0x1d74085827b02b6) (w 0x41437481b90312 0x1ae01682d10eba 0x29e38182fd0e75 0x11409781310532)))) (q (q (q (w 0xc12073c06b005a 0xb402280fb957a 0x114035897f01ce 0x28ac2554045805a) (w 0x2aac0c48639036a 0x1922035c84d0e1e 0x572021c043008a 0x62436c80458672)) (q (w 0x1ac35484730ed6 0x466016868b01cf 0x1d7c0bc80270045 0x46e01680730fa6) (w 0x10041a682a9009d 0x67431e82150426 0x238c1b4836b0236 0x170c2d285ff016e))) (q (q (w 0x19ac1298239015e 0x2c4226871b0cfa 0x39c28b872905ce 0xa62027c119005a) (w 0x104429888dd0a22 0x13e0168729009e 0x1ebc0c4807711ad 0xb446e880f14a2)) (q (w 0xce40c4801a81cf 0x3cc1c784228233 0x262c093812f01de 0x56c19b82850a26) (w 0xa1c1ff89508237 0x65e18c85410c3e 0x27420dac10d0585 0x95400481791166))))) (q (q (q (q (w 0xc6408d853f032e 0x4640278729036a 0x261a08dc189005a 0x65e002815d02f2) (w 0x2624248809901dd 0xcc098812d0266 0x6b410d84bd122a 0x1ca408d819702ba)) (q (w 0x1af208dc02d0232 0x4c4085800902f2 0x13d40dc815d1216 0x1ca40da81190236) (w 0x1af40c4411b805a 0x73603b86e702f2 0x4b40e989c7047d 0x6e435e81fb00e6))) (q (q (w 0x4b446841df805a 0x5743a989a1073e 0xc1c04c81df02de 0x42c06280a11216) (w 0x26601681b90012 0x7dc0efcabd0141 0x13f40ae41eb805a 0x2408581eb1342)) (q (w 0x2640c4872d02de 0x2c4027811b039a 0x13e0168729036a 0xb40da89cd0011) (w 0x2a94050411b826e 0x1cc0fb8985027a 0x2c40b781790236 0xbec04040a1805a)))) (q (q (q (w 0x4d44dd80ef020a 0x7fc10080e7002a 0x1cb4231801f0a3e 0x1ca40c480a10e8a) (w 0x560278137005a 0x28c48880e71355 0x1cc0988099027a 0x2c435e81fb00ee)) (q (w 0x6d400a81b9009e 0x22040c02d0e52 0x2040b7817903be 0x1ca40da80150372) (w 0x1cc409e4015805a 0x13d40dc815d097a 0x242c4d583048103 0x26625e813d020a))) (q (q (w 0xa1c12a89851105 0x4142bd80ad062e 0x1c4a050c137005a 0x1cc11389cd13a2) (w 0x6b40ae80a1027a 0x46404081890132 0x6d40278137002a 0x192401681e10e52)) (q (w 0x193a00ac0430162 0x19f433b804f897e 0x54058819f0103 0x2860a1809981aa) (w 0x1cd418785970589 0x19ac31e80e78c9e 0x7f4101867d0cee 0x2c409681430142)))))) (q (q (q (q (q (w 0x10c0168729002a 0x119417140a181aa 0x13ec527852f0d16 0x80c11c84930bfe) (w 0x57c37741198c7a 0x162430386d315aa 0x1a3c38281a10b4a 0x9241ef802d0232)) (q (w 0x46e101867d0cd6 0x11dc11f89f90d11 0x73629f84a103ae 0x7340efc4fb0925) (w 0x36c56a41cd849a 0x19dc33a866b087a 0x10c0168729002a 0x10206dc0b101aa))) (q (q (w 0x57427580ad086a 0x3f2020c21b0ef2 0xbb4020868b03ea 0x64c06d824d039a) (w 0x39c12483df0e0a 0x169418482030c7a 0x19d4050811b052a 0x10c394866b0cfa)) (q (w 0xb406a80150cee 0x19ac12481190162 0xb439486750cee 0x541ef80b10086) (w 0x11bc004404181aa 0x35400a867681b7 0x2b401589ba81cf 0x139a015c0f301ea)))) (q (q (q (w 0x172430888e3158e 0x19ac12482f50ac6 0x36a07ec3df0822 0x3cc04b810f0056) (w 0x4d407c804b01fa 0x35400a80430e52 0xb40f981f1033e 0x31406480da81fb)) (q (w 0x1040f880e701fa 0x16a020c0a1005a 0x2c433a866b0492 0x10c3948015016e) (w 0x32406d815f01aa 0x5433b802d018a 0x2ac040405b81aa 0x10407986830012))) (q (q (w 0x10c01680b10142 0x39e0cf80d5002a 0x1040a4802701e9 0xb403b817903fe) (w 0x39c07ec0d50086 0x25c00440e780b6 0x1cc3e980f30096 0xb407e80e70292)) (q (w 0x25e02d80d50086 0x12c00481010101 0x1b1c230404b833e 0x2ac03981f701de) (w 0x20601681430b0e 0x22073c0730fa5 0x10404c86830102 0x1ebc02580e70142))))) (q (q (q (q (w 0x25c02d80150162 0x12e06a8043005a 0x5240138a330d49 0x5e40ff80410bda) (w 0xb402d804b00ee 0x9e06a80150086 0x12e03b81790401 0x193a02dc5870de5)) (q (w 0x19f433b866b0a16 0x1f4c07c805b0103 0x19dc39a808080b7 0x25e20880ae8103) (w 0xe4c21a82470859 0x1fc0048051023a 0x5241ef809701ee 0x204056802d03fa))) (q (q (w 0x16c05b80c5025e 0x19d40fe80410bda 0x5405880430e52 0xb4013804b01aa) (w 0x1d4055800880b7 0x1cc09681330e7e 0x20c41b3407f805a 0x1fc04040978846)) (q (w 0x16c0398041125a 0x5439480270096 0x2c406a802d0086 0x11cc2db8748804f) (w 0xafc09f4041941a 0x287202dc8930d52 0x16042008465054e 0x1fe11c85ff042a)))) (q (q (q (w 0x26bc0bb883502f9 0x16c345863d00fe 0x2cc3e38a0d1126 0x11c13982a48133) (w 0xf3a023c17713ae 0x192431e868f056e 0xcd2050c0b30f8e 0x2bc31e80b700ca)) (q (w 0x2b60f08637001e 0x26b4056805b0141 0x16e04c80b30f8e 0x7fa023c04703b1) (w 0x17632e817700ba 0x17444980470cb9 0x16e058802700b6 0xbfc096812b116d))) (q (q (w 0x1fc345405d8cea 0x19f431e81470082 0x2c401387c700ba 0xabc1e7404180b6) (w 0x19f4324866b0c7a 0x16c020865d0f8e 0x51a020c0b1004e 0x1044058866b13a6)) (q (w 0x25a02dc0270082 0x2663a887c50d32 0x11e4eb82c9008d 0x11c32e89af0159) (w 0x109c02d80b30132 0x9c3e380410822 0x2dc19a40418162 0x51c032800f015e))))))) (q (q (q (q (q (q (w 0x11e3e3867d0c7a 0x1aa415383cf0cf9 0x11c2088a0d0c7a 0x9c3e381e10476) (w 0x11e02082030162 0x1aa4400827f02b9 0x19f202dc2210436 0x1a2c3e3863d00fe)) (q (w 0x2c42088a0d00b6 0x11c32e8041004e 0x5dc23e896480b7 0x194153840080cb) (w 0x9c3e381470166 0x197402d82030162 0x150a023c041008e 0x148c0e98a8d0092))) (q (q (w 0x9cc4dd815d0e76 0x25940c886250e06 0x10401081770f3e 0x19ac0588047135e) (w 0x86058804713a6 0x89c55e88a90299 0x17410681450bda 0x2c44e986750cce)) (q (w 0x842838073004e 0x11e03880088083 0x62445486e70011 0x6d418c8a09008e) (w 0x11e01082270bda 0x57c2ae87eb0c89 0x624396825303a2 0x202024ca0d0cd6)))) (q (q (q (w 0xa4041405b828a 0x125c30284370f7a 0x240bc804b0dce 0x1cc2f684cf0092) (w 0x89c04081010206 0xa605880270042 0x17600484970095 0x24840f88385086d)) (q (w 0x1444477853f00ba 0x40c08080291152 0x16c09a80810656 0x17b402080b1008e) (w 0xa6010822700e6 0x57418c8a090011 0x1cc040806d1576 0x51437a81348083))) (q (q (w 0xa43f8804100e6 0xa601085070162 0xee402f83610da9 0x1fc40ff81cf006a) (w 0x7e0c4801e8083 0x20448581f10372 0x1cc05880410bda 0x4bc09580210a0e)) (q (w 0x106013802912c6 0x48a00fc731003d 0x1044023c66b0492 0x19dc506804680b7) (w 0x125c02d830d008f 0x23ba02ec677087a 0x196195805f886e 0x70c02e872d070a))))) (q (q (q (q (w 0x258c05b8201003e 0x17b402080270052 0x8410c822700e6 0x10f402d8732803f) (w 0x22a421b892108f2 0x2dc19585110a82 0x7c411385ed12c6 0x12421e892080b7)) (q (w 0x19dc02d84cf008e 0x7c0f8890b0cea 0x141c05885ed044e 0x258c09780b70042) (w 0x7e02080270052 0xcac08f8537050d 0x4bc05b805d0932 0x1641cf809d012a))) (q (q (w 0x57404d81c3006a 0x73c06980410a0e 0x7c0fe812b0fe2 0xa44b1802100e6) (w 0xd6058802705be 0x1294195847900bd 0x26c0e1805d006a 0x7f406981cf02ba)) (q (w 0x258c020801f0fe2 0x141c01480b70256 0x8401380b100e6 0xa63c88230803f) (w 0x2b5421e87910229 0x1d5c33b824907be 0x7c32d866b04a6 0x19f201ac0270162)))) (q (q (q (w 0x10d409c4041855e 0x4dc09d830901f2 0x207405c8237085a 0x106420a868b0f76) (w 0x3a42e983df015e 0x8c4125800f0b52 0x157405f829302ca 0x10433e866b04a6)) (q (w 0x9c33580350c92 0x2c400f865b0cba 0x103c0c581c8806b 0x2bc2e38749143a) (w 0x197405f83df01d2 0x77a020c4730cb6 0x191452783df0492 0x9c0208043002a))) (q (q (w 0xd4058801f0cb6 0x283405740158cd6 0x192201ac66b017e 0x196c00a8035004e) (w 0x5601380b1003e 0x11943bf818908b5 0x1a3c11e83c309f6 0x1a3c1158832803f)) (q (w 0xda400f8435085a 0x2bc47180bd0176 0x7e12986a707be 0x1a3c05c877d0479) (w 0xd600785a90d16 0xd401e881b0d15 0x3a42e985c7003e 0x7c15b868e803f)))))) (q (q (q (q (q (w 0x67c07d401f941a 0x55c345875f0626 0x5ec007858505ce 0x7c035803102be) (w 0x2c401380150166 0x10611681f8806b 0x124c27d8ab5114d 0x2dc06f88e08087)) (q (w 0xba415083490172 0x19dc18980430482 0x171c2d485850d16 0x57c02080e9001e) (w 0xf7c0ad803511d2 0x2cc0138021003e 0x150a01ac0b1002a 0x2e418484af007a))) (q (q (w 0xf6427868b1036 0x69c345815f0625 0x624344870f0a3e 0x9c1368677007a) (w 0x16142d480150166 0x964274403d801e 0xc2408280571312 0x206c05c81370276)) (q (w 0x16a401e806b0d16 0x2cc0108027001e 0x7c0ad80b1002a 0x2c400a80b3004e) (w 0x1a2201ec035054e 0x6fc1c98397093a 0x10042e981370276 0x26ec0eb81d501d2)))) (q (q (q (w 0xa9c01e820303a6 0x56c0ab83df006a 0x2c401380150166 0xf601883cc806b) (w 0x10620880930a61 0xa8432883370349 0x57402088e1016e 0x3a42e381e10872)) (q (w 0x2cc00f80351476 0x10e00a80b1004e 0x238405b889d04cd 0x5cc01e40418082) (w 0x28ec021804102ba 0x7c01a80e90b8e 0x54059802703c2 0xc06d401f8162))) (q (q (w 0x11140678a3b0252 0x1cc00a81770402 0x189439240358042 0x1c640c481bb12ca) (w 0x246c100815d006a 0x5dc0398507088a 0x192200ac0150042 0x54013865d003e)) (q (w 0x560588015135e 0x7e00785a90341 0x134a010c7e304b5 0x16f40308073072e) (w 0x19dc00b868904b6 0xd62428446804f 0xa9c16c813b098d 0x2af418f847b0676))))) (q (q (q (q (w 0xf638d867d0612 0x90420583d907c1 0x2fc12d82310b8e 0x138c32482a70083) (w 0xd6c19483bb10fa 0x19ac01b871b007a 0x2143e3403d8822 0xbdc0c98061026e)) (q (w 0x17e410785a90b0a 0x12d40ee8a030d16 0x28ec33e865d03ae 0x10433580e50e72) (w 0xd9c324843d0706 0xfdc34e887d081a 0xcec29682a70822 0x128400b868903ca))) (q (q (w 0x10e1ad83290776 0x10dc023c73509d5 0x19dc00b804308f2 0x131a021c35b086a) (w 0x19f4478832d0112 0xb5c07687c102ba 0x10432482d901d6 0x19ac0f2852d0822)) (q (w 0x9ec1848017054e 0xcb421a80468093 0x11ec500815d09da 0x5c13d804908e6) (w 0x78a023c2e70086 0xb9c0238049888e 0x249c0a7404783ca 0x16628487ee80af)))) (q (q (q (w 0x9ba02dc22103fd 0x15c4431405d8556 0x16e0b7805a80bf 0xcea035c6d70675) (w 0xb541ae806d832a 0x1043354071826e 0xcec03fc2a70592 0xe342088649135a)) (q (w 0x20632e807106ea 0x1a1c4b2895f01c1 0x1194041c47b031e 0x20a03fc07f0676) (w 0x1fa041c4650a56 0x2041fb80530822 0x26b43e3813b026e 0x127c03886490cba))) (q (q (w 0x1092029c15702b2 0x21c29783870412 0x1b5c0ff818d0316 0x4dc3e3821f00e6) (w 0x7fa03fc05300e2 0x87c03986d70fea 0x1c4029807f0f8e 0xb64039806a80a7)) (q (w 0x942035c053005a 0xb409b89850266 0x240dd84f880e3 0x1e242c3816d0e22) (w 0x1fe0ab815903fe 0x1dc03886c70675 0x1ac09e864700fe 0x4dc016877b05b2)))))))) (q (q (q (q (q (q (w 0x14c16c806d00a6 0x4c4034800880a7 0x1104035c1b900ee 0x52403f83b880db) (w 0x1c60ab802f00e6 0xcba040c16b06bd 0x24077853f0156 0x8c099812d095a)) (q (w 0xdcc43e842900da 0x66c0ca818f0dae 0x132c0f2833b0842 0x55c0ac839b06fe) (w 0x8e16c802d0102 0x9bc0ca80350ded 0x132c0f2833b083e 0x8e016802305b2))) (q (q (w 0xf8413080070105 0x120444c842507e2 0x132c19d81bd13da 0x11c416a80e502b2) (w 0x125c0fd40358046 0x6f455a865d0a7a 0x7941d48381077e 0xd423882d501ca)) (q (w 0x2ad430c40358046 0xd426581e51396 0xd601182d508e2 0x1b61d4847f0675) (w 0x1ebc002803d0db5 0x145421283f107c2 0x66416484cb08c2 0x111c011806d0316)))) (q (q (q (w 0x19a2002c4cb076a 0x196c014c4c70052 0x14c15382c9132a 0x1eb424b8023006a) (w 0xd6c18483b5000a 0xfc41f0824107ee 0x277c334403d8996 0xabc554406d8cfe)) (q (w 0x178c036864d0c96 0x55c0ac802904a6 0x1a4a014c9ad08ca 0x19f405b806f08be) (w 0x19744d680290546 0xcec1df846503f6 0x125c1848241007a 0x1eb41ad83e10942))) (q (q (w 0xd402983f707e2 0xfa41da843d0822 0x272c002885d09ca 0xa4a014c4cb0046) (w 0x15740848671043a 0x26b433e82531036 0x1694112867c807b 0x19d429f83090472)) (q (w 0x19744ca85ef092e 0xcec15382c9007a 0x13940148425071a 0x272c1da800510ba) (w 0x8c02984cb03ca 0x137c0ae4005806a 0x8ca011c44b134e 0xe42014c26b04e2))))) (q (q (q (q (w 0xdc39540358296 0xe3446482ac807b 0xdc436e84e3088e 0x7940ed820b0676) (w 0x1b635c884280a7 0x17c037c03d135d 0x11b4037405f8e56 0x34438b40818e56)) (q (w 0x17e395805f0107 0x1cac02f829d0101 0x20c395405f80de 0x20e38b872a8103) (w 0xf1c270803b0119 0xe5c21f83210c36 0xdb401e89d3002e 0x16ec2fa875707be))) (q (q (w 0xe5c11b85d10b9e 0x20c00580f90d12 0x434226822913aa 0xe5c344400b8e56) (w 0x16e42e085cd0866 0x275407c83df0016 0x1cac086844d0452 0x2c10381748017)) (q (w 0x2e037872b0102 0x34403b80a70d0d 0x2c03780830e56 0xc3ae85488017) (w 0xe005805f0e56 0xc00488cd0e55 0x5e037872b036e 0x5c18385710e15)))) (q (q (q (w 0x1bc001800b0e56 0xc4108350802f 0x17c00b829b052e 0xe037800b0e56) (w 0xe001803d0e35 0x12a40e981d70651 0x2e1c0800502ba 0x9cc22888970b31)) (q (w 0x10f42988465017e 0x12cc52587330c92 0x2c002866b09ba 0x2e1c0868706da) (w 0x86c48a86ab09ad 0x2aec0f284ee802f 0x140ae8017033a 0x13ba00bc3c9088e))) (q (q (w 0x18400b8a4b0896 0x1a1c1b68483078e 0x16ec3448397088e 0x22a200bc00304ba) (w 0x292c1f2853104f6 0x16043648200807b 0x200423284590d16 0xc840cf81e50a5a)) (q (w 0xf40528689087a 0x9743c68603002e 0xc33e800b04ae 0x67407c80e68017) (w 0x101c202800d0866 0x1cb40af8293016e 0x5e0018397141a 0x7a412084fb02cd)))))) (q (q (w 0x1ffc0af8465051e 0x1a9c03985fb1236 0x64a01ec0030aba 0x341e3807900f6) (w 0x16a412e85bb072e 0xd5202fc003001e 0x18f402f8369080e 0x1a243478017007a)) (q (w 0x94c2ae82570b9a 0xbbc0d540178006 0x8c42198091007e 0x17341b784070806) (w 0x1ec00304ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,63),(2,16711491698),(5,9187451431792200245362),(6,58829241368638),(7,3539006),(8,127242025229758921382625287),(10,1892467),(11,41210814525176255466425021165751173175),(12,8486322025807343861928),(13,1085494518957334697),(14,65288156192370657376477319),(15,292768064666533936),(16,45084674867222),(17,1058470169796796530),(19,1053944579131302001),(20,63226079846453),(21,4381456089824494856596581113839751),(22,1425561),(24,1121499123901980838),(25,8892123369431062618246),(26,12953493657),(27,1581243),(30,220375694740150449857322385451),(32,75259838525010327730839577),(33,9187532518026372399218),(34,8892389116446109982892),(35,9187532492737201717307),(36,73753109108649057020461170),(37,127005338452103),(38,129207784136843),(39,85766269526058),(41,1121522763401896050),(43,869290946625511577),(44,4464621029227030429758),(45,1085494515534733454),(46,134155586969714),(47,481923647398150161),(49,235859404849174),(50,136902620913821),(51,222655064268806),(52,842266599142613106),(53,8670811983990672670834),(54,132506923581621),(56,450663373493063082004708409458),(62,71032915135891115821031538),(63,450663373493063084204268568690),(71,1630361895557357579),(75,8892371094353166794928),(79,124257364795506),(81,1080969475833340048),(82,1121523315976339570),(84,15838650429),(89,1499200),(90,75264635124391834344030322),(99,100617461899411),(102,6863013050369298194547),(107,115456573587507),(110,1540294299177394201),(112,57181517365286),(113,1080992566047318130),(114,1581239),(131,842269348122902642),(136,1085468127255666841),(137,128658296430691),(139,132502896615563),(146,100617462112370),(157,105563586494497),(158,105563586428961),(160,106113610752145),(168,9187577554022377619608),(169,12953321496),(170,222104838832168),(176,102816485367922),(184,134155586912370),(191,132506923581620),(192,8486322025257252274310),(193,129208120270962),(194,1666395641519497271),(203,8892371074009718390919),(208,11806208975238779568176),(217,102816619495563),(237,136903963025522),(242,16712114290),(243,3288653839),(247,134704335839346),(258,1657386792527921200),(259,102816619585650),(261,134155587002482),(264,13577920657409238900753),(273,1099007517198622834),(276,15436898419),(280,279253966913945622),(281,63779392438322),(282,1121511768218574962),(283,190223229730842),(284,3383358),(286,544999332492329016),(289,17833685210871661313736710),(295,6936818045460558168178),(297,3440702),(299,3407934),(301,3506238),(302,3473470),(303,9003006506854553919602),(305,58830046773310),(311,134155586928754),(314,1121515066753458290),(321,115461405974642),(328,63228831531070),(344,544971292731113504),(345,108203325476538535750590505),(348,124257498996850),(353,6899902034917157068915),(358,4243233078742872473638),(361,869290946692645017),(370,1116998273120706712),(376,1058473471284674674),(377,842274297670066290),(394,846779546565165170),(400,199018786078762),(402,6863017558368448749683),(404,136905036890226),(408,124256962101362),(409,32989308600346),(411,134702188298408),(414,1121511768487010418),(417,1117025214175879373),(418,8338874179505261527154),(419,32989308665882),(421,40686628356110),(440,136903694680178),(443,124256760512626),(447,1058472368484507787),(448,1121525515335155826),(452,113652751966364216383176756),(458,45634766307334),(462,15705284811),(465,1630361895557537869),(466,183624683593798),(467,517946946456313882),(470,7564079388915934544008),(472,129207784546474),(473,129207784546445),(481,544992735422562360),(485,136903694672053),(489,846779546564911218),(490,6936818041063652671602),(494,1058470169796780170),(497,1121525511442636914),(506,63228093120538),(508,102816418226315),(510,842273747041992818),(512,292768064398032928),(525,66495384587222947818045472),(533,1121523315305422962),(536,1121515067424546930),(539,14832697501),(549,124257364779122),(559,56630754918422),(570,846779546565034098),(571,59380809056298),(577,58830784954430),(586,508963386902585358),(600,120958427046002),(604,8671010145125203771506),(606,132502896590993),(607,35738087669789),(609,134155184070824),(611,292768064666533920),(612,1657386792527601681),(614,129754990026866),(621,8670811988390866919538),(622,1121515066619011186),(629,128649034973210),(630,136903963377778),(632,100616455217266),(633,1058472917166243954),(634,132506923163821),(635,1121525515335147634),(639,7084387479607266754616),(643,127005338443921),(646,792356585627846976845457637408),(678,70730536107033769406750889),(680,213856219643910),(681,8633913992245169733770),(685,224853617901608),(686,3449143),(687,31435871654542306642878486),(691,788217906056077447),(694,134156190752941),(697,218258695880776),(698,222659225526348),(700,1751915099662180358),(707,86321931640974),(710,13577348635934797389872),(720,57128423450335020332531856),(724,3547457),(726,3099395317538511470598),(727,8486322025807008301209),(728,1612355194636263522),(729,224306009833544),(732,188024206712854),(733,3481935),(734,3514703),(738,96721149956649935203401760),(739,3514711),(742,3416411),(745,3514715),(746,129758144512209),(747,36574175493948582075613232),(753,3449191),(758,98967926202513),(761,13208413755560453562471),(769,3481969),(772,1085470876840091821),(781,1666395091227172914),(783,12550815901),(791,1630433372470599754),(793,14564352151),(818,6899906538517992513686),(849,136354877808745),(850,6862977013326143496327),(851,3449209),(853,130304208887976),(855,13872496542763753201720),(862,1058448728514674830),(878,16375980203),(880,1103511113872875695),(892,1040432131049119914),(895,8633913992795529773222),(898,136352328237113),(899,1085463728873414798),(900,869293695874433184),(906,102814740201606),(916,1040432681274695833),(919,1085494517078286505),(921,75264192533143952200892568),(922,10469466139),(924,1044962120432017583),(927,455612715245090992391564951686),(935,116010826260627),(936,132505715417264),(938,1630366294208208938),(942,102816753819802),(943,10402971706),(947,3416435),(948,1058442131310518414),(950,455616342022563348727372857480),(963,103915594293390),(966,3416427),(972,9150670557827942711496),(989,378343605217148934),(995,105563317993505),(996,373840555345526790),(997,8633941003392606756911),(1002,693638465322098827),(1007,1040432130579177622),(1014,13758734493),(1015,13208413754460270772294),(1016,1040428282691068039),(1032,129758144512204),(1033,132506990280809),(1051,132506923581644),(1057,132506923532469),(1059,1085494517749383337),(1061,1540414696908734471),(1066,129205167079563),(1072,188023401283666),(1086,136903761952921),(1087,1121502421899804825),(1096,1121523865061089449),(1099,16376021075),(1103,14314966168713455632424),(1104,14832787611),(1108,1121528264315601077),(1111,11437787504121840328742),(1119,136355617005785),(1121,12953559208),(1129,851282596369686674),(1131,1058448728514699406),(1140,6863017558368784269427),(1151,68613440138143526198296711),(1153,1058448728716075162),(1154,96768768458795),(1162,1085463729074946190),(1163,14564352146),(1165,1085463728604979342),(1168,129207784259722),(1182,1117025214175502509),(1199,126456051392551),(1204,134154512908402),(1216,824256600088977543),(1218,11745247375),(1219,1085463729074913426),(1223,235850210787342),(1225,833266548525547670),(1229,14832787602),(1230,132506923630768),(1235,129207784399021),(1236,129207784300717),(1241,824254950418882710),(1246,101716906614955),(1258,1058470169796796554),(1264,130303873360038),(1276,134156593750204),(1286,16644243545),(1288,1630361895557357615),(1301,14027415690),(1316,16443154546),(1317,136905640812658),(1318,1058470169058599051),(1319,1121530463808970936),(1327,14027382918),(1341,1085469777194246313),(1353,132503232192657),(1354,15839207605),(1370,1121530462466408600),(1374,12685107368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1a2c13484c10711 0x7f425e86150bda 0xe8c030863d0aea 0xf400683c700be) (w 0x123c190819f038a 0x1a241cb868f03c2 0x94c35382570f1a 0xf6001825d0b76)) (q (w 0x12f4101858d0d15 0xfe0cf848b03fa 0x1abc2ad8271003d 0xf4415984a3098a) (w 0xeac2d985730b7e 0x18431e803f08ee 0xdb424183c700be 0xf421e80170d0e))) (q (q (w 0x1a9c2f186030b76 0x1a24129825d072e 0xc3478413082e 0x17741d08574802f) (w 0x122421e84431022 0xcdc19885ec807b 0xeb41378085005e 0x175440883650766)) (q (w 0x1cc3b481490932 0x1a1c02c868e805f 0x246c345403f8006 0x178c22b87ef02be) (w 0x60c343836d04a6 0x2834347803d005e 0x1a2a017c00300e6 0x12f41b682030bae)))) (q (q (q (w 0x60c24b868703fa 0x1284039868f087a 0x7bc4cd8540807b 0x161c1bb834511a6) (w 0x19dc50684bf0c9e 0x57c457837680b3 0x67c4908201000e 0x8c12980590aba)) (q (w 0x5c039802f007a 0x1a2a017c0030cd6 0x67c26483b1106e 0x18f412e80590c06) (w 0x19ac00b8023005e 0x4201ec4a10006 0x3c40b480c3004a 0x193c1e380ab0f76))) (q (q (w 0x97425f836d0b76 0x22c279868704a6 0x2484004819f03ee 0x1dc03a8133025a) (w 0x162008c00300c2 0x4401e849b033e 0x283420880230cee 0x5c3478413082e)) (q (w 0x2a540ae40118cd6 0x135406482210056 0x161c34584650012 0x193c3f784510286) (w 0x19dc12984bf0bc6 0x10440cf81b90362 0xc506868f0cfa 0xfc3cc868a804b))))) (q (q (q (q (w 0xae515839f06c2 0x178c345881308a1 0x1840f98253092a 0x18f4015849d004a) (w 0x96001868706da 0x129c34582150bad 0x1a1c1b680250942 0x4421e818306fe)) (q (w 0x1c1400b802f0c7a 0x19f4208800b0d1e 0xe942d640118cd6 0x10b42198039002f) (w 0x105c20987bb0696 0x172a012c00307be 0x10741e384330af2 0xa444f402b8f76))) (q (q (w 0x1af400f85510cee 0x58c0f3839900c2 0xf14089815f051a 0xde422884550782) (w 0x16ec12985e306fa 0x8406180c104ba 0xc1ef868706da 0x90448186768053)) (q (w 0x8cc0c280f90d12 0xfac1f683f504c6 0x30c01280290056 0x16ec01080bf0182) (w 0x9741b685cd0ece 0xf7c00a868704ae 0xc335867d0022 0x1ccc2dc80048023)))) (q (q (q (w 0x157c2c884650b8e 0x1a1c4af836d0526 0x192405f867d055e 0x17fa012c0030cd6) (w 0xca2014c0030472 0x814250801f0612 0x11cc345820f0052 0x54002873308ca)) (q (w 0x19f432482af004a 0x283432e84110cd6 0x460018011005a 0x1e1c028839d0241) (w 0x15403a81430206 0x96a00fc02d035e 0xc00740258006 0xa60018238801f))) (q (q (w 0x140d082030b5d 0xe9c2d2819f0516 0xc11c8333068e 0x275402682c28057) (w 0x22440c78030805f 0x1b40bf40398592 0xfe0018230807b 0x682028c17709e1)) (q (w 0xc11e40558006 0x186001825280b3 0xa42036c00304ad 0xc166406f8006) (w 0x1ee00183c280f3 0x1002040c0030835 0xc2e240838006 0x21e001845e810b)))))) (q (q (q (q (q (w 0x13aa044c003098d 0xc006408b8006 0x23600180e0801b 0x13fa010c0030041) (w 0xc02040918006 0xe001850c8083 0xfe02c80d7007d 0xe02049c1590a99)) (q (w 0x1d3c48b4095802a 0x26613a8235057e 0x81c179824f0541 0xdb44c780248137) (w 0x72c0e98304813b 0x29e4c982a28143 0x802056c5ed03fd 0xc52057c1ff137a))) (q (q (w 0xcf2058c2bf0d56 0x2c405a875d1142 0x5a058cabd0a7e 0x1eec11b842d01fe) (w 0xdb42dc80bb017a 0x105420c80150d0e 0x171c2de83df0c92 0x200bc0250ba6)) (q (w 0x22404e803b04d6 0x2f41cb87550c36 0x16e434480dd0176 0x1a1c11483dd06da) (w 0xa2432480150366 0x942e380e50cfa 0x19dc03687670f1a 0x10441e5815d002e)))) (q (q (q (w 0x543434001941a 0xf7c010c02106da 0x433580bf0077 0x2fc01040018c92) (w 0xf7c33b80390cd6 0x28340008649002e 0x36401d40018822 0x2c2000c0010c92)) (q (w 0x111a00bc37103ca 0x2141f180218086 0xa404485a50612 0xdc40f282a70416) (w 0x104413a815d03b6 0x4072867d000a 0x15b40234039941a 0x10c40ae837103ca))) (q (q (w 0x19dc01c803b8022 0x283400080050822 0x5e00b84ec8073 0x283420880050072) (w 0x8410540398002 0x13b40f283e3065a 0x39413a813b02ba 0x400280390822)) (q (w 0x104433b803b141a 0x5c5068001000a 0x45068411000a 0x5e03786868003) (w 0x1a8a010c001002a 0x2674105868b0306 0x119427d82030102 0x1a3c03d80590106))))) (q (q (q (q (w 0x1a3c15b80210002 0x19a01cc0e50cfa 0xfbc205842f017a 0xee138850107b6) (w 0x1d7c09888ff0381 0xf4c23a831505ca 0xec33b809f0136 0x9c42ad81550c2e)) (q (w 0x61c10181c70612 0x20c04485c70ba6 0xe4012807b00b2 0x1a3c15b80210002) (w 0x9ba01cc0e50cfa 0xee0c182f106c6 0x4941e48a9309b1 0x2f41ca88970782))) (q (q (w 0x21c23488610d16 0x1a3c34386a306da 0x119401285c70b7a 0x197421e8a10808f) (w 0x1f22033c73908b6 0x5c421e808f0746 0x102400683d906f6 0xe5c425806706d2)) (q (w 0x13ec023803b0d12 0x16f42e3878d08ca 0x94036807b00b2 0x1f1c00086770d1e) (w 0x394059868f056e 0x187a006c0210072 0xe409d800d040e 0xf2006c02101ca)))) (q (q (q (w 0x18c01f40398306 0xad405f8025804a 0x84000868f0cd6 0xc6c1ea400d801a) (w 0x3600686488077 0xabc020403f8132 0x84000867d0cd6 0xfe010803f001a)) (q (w 0x74c3e586f90cb9 0x60c33b8043065a 0x1b7421a8ab50162 0x140f281db014a) (w 0x7940a84041801a 0x572023c2db001a 0x11c00680050082 0x340108005007e))) (q (q (w 0x111c1f180908083 0x14c10580b1054e 0x3400281e503b6 0x34002803f02ba) (w 0x10a010c0410042 0x39401b83811186 0x840068015000a 0x1a1c05f8086801b)) (q (w 0x8407280010cd6 0xf2000c649001a 0x1992006c0150452 0xb401780218196) (w 0x1f5411f402f8002 0x32c4d98a4d009a 0x57406380090002 0x33400080cb1366))))))) (q (q (q (q (q (q (w 0xb400a82291352 0x4400b403d8002 0x54006803d002f 0x344d3802e801b) (w 0xc92006c0150452 0x29a017c001058e 0xf6000815d0196 0xf410d89e109a9)) (q (w 0x114403c846502be 0x1a24343811306da 0x3400a80610bc6 0xbe000802d005e) (w 0x8600080210059 0xb4010831d0c11 0x1ba010c02f0002 0x5434380210022))) (q (q (w 0x14bc13c88e88043 0x57c23282cb053e 0x17cc03c84510d1e 0x1842f1800106da) (w 0x57c1658030805f 0xdb42f980790d1e 0x1a1c3458113005e 0x1842f180010d12)) (q (w 0x3600680150042 0x360068015002d 0x406a814b02a5 0x49414f400d801a) (w 0x340008177057a 0xb445258a4e802b 0x200bc00d0002 0x88c07140218222)))) (q (q (q (w 0x34258832b1492 0x10dc43e842a805f 0x3400081db0fda 0x7941f180488063) (w 0x201ec00d00a6 0x261c0ae403f80ae 0x5dc00a802100a2 0x3401c4041801a)) (q (w 0xc01485a48073 0x10e000802d0082 0x1c1c0cf804f0cf9 0x10c09e867700e6) (w 0x112021c001005a 0x18bc105404589ea 0x34258832b099a 0x13ec01c8689072e))) (q (q (w 0x1a3c03680590f1a 0xb402080110e0a 0x6a01cc0430002 0x1cfa00dc2210126) (w 0x3142c380ab00e6 0xb740cb81170012 0xe4022801b02ba 0xb402080430286)) (q (w 0x82c2a0401b8002 0xe600682b91492 0x90a021c00d0306 0x30c23581a30352) (w 0x1ec18784bf068e 0x1a2c39a8689004a 0x1c1433b864f0d1e 0x44335800d0cfa))))) (q (q (q (q (w 0xb400a8043005e 0x2ba00ac01b0002 0x5dc3948051130a 0x13ca012c00d0002) (w 0x3425c807d02de 0x9c2f68904805f 0x193c345813d097e 0x16a433e80030cee)) (q (w 0x6c012802f001e 0x9e000802d002a 0x161c3f8801f0011 0x141c03985ed02ba) (w 0x15200fc001005a 0x85402c84a10152 0x1c14347868b0992 0x9c00f863d0cfa))) (q (q (w 0x3c01485a90bfe 0x540128011005e 0x56000802d0036 0xd0c21d83f30505) (w 0x34524884313f2 0xcac4fc401b802a 0x6e006801b1492 0x5400d84470071)) (q (w 0x57401080028037 0x67c25e893d027a 0x193c00784bf0b52 0x4016867d0cee) (w 0x1bfa001c01b002a 0x3bc079818d117e 0x1d409980090156 0x88453d807f00ee)))) (q (q (q (w 0x3449e815d0042 0xc0008143005a 0x1a2a001c0150036 0x178c343868f0b62) (w 0x10f401c400f80c2 0x3e0018015001e 0x3400085ed00e1 0x18f403980ac8037)) (q (w 0x2342ff815f0422 0x1a3c34584670052 0xc007867d0d0e 0xe000802d002a) (w 0xb4c3848001006a 0x4001814b005a 0xf9c14188a88007 0x28c0398553000e))) (q (q (w 0x14bc02e84590dfe 0xb4427b8017083e 0x340ad84dd1496 0x1e0018001005a) (w 0x22a007c2cb0e51 0x76c01884350e6a 0x3c33b8095001a 0x574000802d0006)) (q (w 0x340018005000e 0x264029815c800f 0x3400280010596 0xaa007c0070006) (w 0x43278735061e 0x21c33586770cfa 0x1a1c001800f0022 0x1940ae4011800e)))))) (q (q (q (q (w 0x440068005007a 0x1c007800b0842 0xc000802d001a 0xa04319873e800f) (w 0x85c0ae84dd0506 0xfc43f86a506b2 0x1c0a5814105ae 0xb40068003000a)) (q (w 0x97c26140038002 0x1e00683191492 0x3bc3a883fb012d 0xcc096813301ea) (w 0x6b410d84bd122a 0xc16e815d032e 0x2e000802d0082 0x1cbc423807714bd))) (q (q (w 0x2e005805b0442 0x12c004810b00d1 0xfe4006815d035a 0x406587de801f) (w 0x4005802c8023 0x140f280b48017 0x136c2234015801a 0x7200bc00d013e)) (q (w 0x242d08281122e 0x49c100830112d2 0x1b840858131025e 0x111c42a89030372) (w 0x34000844b02c2 0x260438a83fc8013 0x760068001040e 0x60410080130ed9)))) (q (q (q (w 0x42c098812f024e 0x7416e80190142 0xfe4000815d035a 0x1ac46b40138012) (w 0x5200cc00d088e 0xec0ae4015803a 0x159c000401d801a 0x7e0a18105020e)) (q (w 0xb400780070005 0xac2003c0030002 0x18f4335868b042a 0x44005868f027a) (w 0x1c0ac80050a0e 0x19f4000802d001a 0x4016800d003e 0x6b400a40078006))) (q (q (w 0x241fc801302ba 0x40168003000e 0x8c02f86888017 0x6c00c87050c7a) (w 0x19f40068005002e 0x241fc868706da 0x40168003000e 0x2c082801c800b)) (q (w 0xb40038009000a 0xc01b80030002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h48 h55 h59 h61 h79 h95 h97 h112 h119 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have good : Claims4 f s2076578 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3828⟩,⟨Z400,(R u82 Z1331 82),Z2693,Z4074⟩,⟨(R u79 Z645 79),(R (R Z1495 u95 95) u125 125),(R (R Z2990 u50 50) u62 62),(R u79 Z645 79)⟩,⟨(R Z967 u81 81),(R u98 Z1826 98),Z3540,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2269,Z3866⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),Z2753,(R u65 Z449 65)⟩,⟨Z721,Z1538,(R Z3093 u59 59),Z721⟩,⟨Z1025,Z1905,Z3596,Z1025⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3914⟩,⟨(R u43 Z528 43),Z1425,Z2871,(R u43 Z528 43)⟩,⟨(R (R Z799 u15 15) u48 48),Z1624,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R (R Z799 u15 15) u48 48)⟩,⟨(R Z1072 u81 81),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3718,(R Z1072 u81 81)⟩⟩,⟨⟨Z300,(R Z1282 u81 81),(R (R Z2645 u119 119) u123 123),Z4029⟩,⟨Z588,Z1444,(R (R Z2933 u59 59) u61 61),Z588⟩,⟨Z922,(R u98 Z1735 98),Z3337,Z922⟩,⟨Z1129,(R u45 (R u43 Z2077 43) 45),Z3786,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1187,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3835⟩,⟨Z405,Z1341,Z2700,(R (R Z4136 u48 48) u112 112)⟩,⟨Z652,Z1500,Z2995,Z652⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z3572,(R u82 Z997 82)⟩⟩,⟨⟨Z174,Z1222,(R (R Z2274 u107 107) u112 112),Z3881⟩,⟨Z460,Z1395,Z2782,Z460⟩,⟨(R u79 Z755 79),(R u126 Z1542 126),Z3112,(R u79 Z755 79)⟩,⟨Z1043,(R u34 Z1916 34),Z3619,Z1043⟩⟩,⟨⟨(R u65 Z233 65),Z1248,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u79 Z543 79),Z1429,(R Z2881 u55 55),(R u79 Z543 79)⟩,⟨(R u79 Z808 79),Z1630,(R u63 Z3269 63),(R u79 Z808 79)⟩,⟨(R u18 Z1094 18),Z2011,Z3724,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z319 39),Z1288,Z2655,Z4035⟩,⟨Z600,Z1452,Z2947,Z600⟩,⟨Z937,Z1746,Z3403,Z937⟩,⟨(R Z1151 u55 55),(R u34 Z2125 34),Z3792,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨Z113,Z1192,Z2223,Z3841⟩,⟨(R u1 Z423 1),(R Z1364 u59 59),(R (R Z2722 u55 55) u61 61),Z4153⟩,⟨Z677,Z1527,(R u126 Z3004 126),Z677⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),Z3578,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1226,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3885⟩,⟨(R Z507 u66 66),Z1401,Z2789,(R Z507 u66 66)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u63 Z1557 63),(R (R Z3120 u123 123) u128 128),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1053,(R u98 Z1937 98),Z3639,Z1053⟩⟩,⟨⟨Z244,Z1264,(R (R Z2615 u55 55) u59 59),Z3955⟩,⟨(R u79 Z555 79),Z1436,Z2898,(R u79 Z555 79)⟩,⟨Z820,Z1646,Z3317,Z820⟩,⟨(R u82 Z1109 82),(R Z2037 u48 48),Z3738,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,(R u18 Z1306 18),(R Z2673 u50 50),Z4046⟩,⟨Z613,(R Z1469 u61 61),(R (R Z2960 u123 123) u125 125),Z613⟩,⟨Z951,(R u43 Z1766 43),Z3489,Z951⟩,⟨Z1156,(R u98 Z2145 98),Z3803,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1211,(R u43 Z2232 43),Z3854⟩,⟨(R u65 Z440 65),Z1370,(R (R Z2747 u119 119) u125 125),Z4162⟩,⟨Z712,(R u126 Z1533 126),Z3084,Z712⟩,⟨(R u82 Z1011 82),(R u45 (R u39 Z1867 39) 45),Z3591,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1231,(R u126 Z2375 126),Z3901⟩,⟨Z515,Z1420,(R u126 Z2799 126),Z515⟩,⟨Z788,(R u63 Z1568 63),(R u126 Z3221 126),Z788⟩,⟨Z1064,(R u98 Z1944 98),Z3683,Z1064⟩⟩,⟨⟨Z288,Z1273,Z2624,Z4018⟩,⟨Z572,Z1440,(R (R Z2910 u119 119) u128 128),Z572⟩,⟨(R u82 Z907 82),(R (R Z1655 u95 95) u128 128),Z3327,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),Z2064,Z3763,(R u82 Z1119 82)⟩⟩,⟨⟨Z362,(R u82 Z1323 82),Z2681,Z4060⟩,⟨Z618,Z1478,(R (R Z2964 u123 123) u125 125),Z618⟩,⟨Z962,(R u34 Z1810 34),Z3524,Z962⟩,⟨(R Z1176 u95 95),(R u98 Z2157 98),Z3809,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,(R u43 Z2172 43),Z3829⟩,⟨Z401,(R u82 Z1332 82),(R Z2696 u114 114),Z4075⟩,⟨(R u79 Z646 79),(R (R Z1496 u95 95) u125 125),(R (R Z2991 u50 50) u62 62),(R u79 Z646 79)⟩,⟨Z970,(R u98 Z1827 98),Z3542,Z970⟩⟩,⟨⟨Z139,Z1216,(R (R Z2270 u107 107) u112 112),Z3868⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),Z2757,(R u65 Z450 65)⟩,⟨Z723,(R u126 Z1539 126),(R Z3094 u59 59),Z723⟩,⟨Z1032,(R u34 Z1906 34),Z3613,Z1032⟩⟩,⟨⟨(R u65 Z226 65),Z1236,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3923⟩,⟨(R u43 Z532 43),Z1426,Z2874,(R u43 Z532 43)⟩,⟨(R u79 Z804 79),Z1627,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u79 Z804 79)⟩,⟨(R Z1074 u81 81),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3719,(R Z1074 u81 81)⟩⟩,⟨⟨Z303,(R Z1283 u81 81),(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z594,Z1445,(R (R Z2934 u59 59) u61 61),Z594⟩,⟨Z926,(R u98 Z1736 98),Z3339,Z926⟩,⟨Z1130,(R u43 Z2080 43),Z3787,Z1130⟩⟩⟩,⟨⟨⟨Z88,Z1189,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3837⟩,⟨Z406,Z1344,Z2707,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u79 Z656 79),Z1501,(R u126 Z2997 126),(R u79 Z656 79)⟩,⟨(R u82 Z998 82),(R u98 Z1838 98),Z3574,(R u82 Z998 82)⟩⟩,⟨⟨Z175,Z1223,(R u45 Z2294 45),Z3882⟩,⟨Z486,Z1397,Z2783,Z486⟩,⟨(R u111 (R u79 Z757 79) 111),(R u126 Z1545 126),Z3117,(R u111 (R u79 Z757 79) 111)⟩,⟨(R Z1044 u17 17),(R u34 Z1917 34),Z3620,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),Z1251,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3936⟩,⟨(R u79 Z544 79),Z1430,(R Z2883 u55 55),(R u79 Z544 79)⟩,⟨(R u79 Z809 79),Z1631,(R u63 Z3271 63),(R u79 Z809 79)⟩,⟨(R u82 Z1103 82),(R u39 Z2014 39),Z3725,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1293 18),Z2665,(R (R Z4041 u48 48) u112 112)⟩,⟨Z610,Z1453,Z2948,Z610⟩,⟨Z948,(R u43 (R u39 Z1751 39) 43),Z3437,Z948⟩,⟨(R Z1153 u55 55),(R u34 Z2128 34),Z3799,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1199,(R u43 Z2226 43),Z3842⟩,⟨Z429,(R Z1366 u59 59),(R (R Z2724 u55 55) u61 61),Z4154⟩,⟨Z701,Z1528,(R u126 Z3010 126),Z701⟩,⟨(R u82 Z1008 82),Z1852,Z3579,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1227,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3886⟩,⟨(R Z509 u66 66),Z1403,(R u126 Z2793 126),(R Z509 u66 66)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u63 Z1560 63),(R (R Z3122 u123 123) u128 128),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1057,(R u98 Z1938 98),Z3641,Z1057⟩⟩,⟨⟨Z275,Z1265,(R (R Z2616 u55 55) u59 59),Z3956⟩,⟨(R Z562 u107 107),Z1437,(R (R Z2906 u119 119) u128 128),(R Z562 u107 107)⟩,⟨(R Z829 u112 112),Z1649,Z3318,(R Z829 u112 112)⟩,⟨(R u82 Z1113 82),Z2053,Z3739,(R u82 Z1113 82)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1316 82),Z2678,Z4048⟩,⟨Z614,(R Z1470 u61 61),(R (R Z2961 u123 123) u125 125),Z614⟩,⟨Z952,(R (R (R Z1793 u97 97) u103 103) u107 107),Z3493,Z952⟩,⟨Z1158,(R u98 Z2148 98),Z3805,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1212,(R u43 Z2233 43),Z3858⟩,⟨(R u65 Z443 65),Z1375,(R (R Z2748 u119 119) u125 125),(R u65 Z443 65)⟩,⟨Z718,Z1534,Z3089,Z718⟩,⟨(R u82 Z1012 82),(R u39 Z1868 39),Z3593,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1232,(R (R Z2377 u109 109) u112 112),Z3903⟩,⟨(R u43 Z516 43),Z1421,(R Z2802 u114 114),(R u43 Z516 43)⟩,⟨Z789,(R u63 Z1571 63),(R u126 Z3222 126),Z789⟩,⟨Z1065,(R u98 Z1948 98),Z3684,Z1065⟩⟩,⟨⟨(R Z295 u66 66),Z1274,(R (R Z2641 u119 119) u123 123),Z4019⟩,⟨Z573,Z1441,(R Z2911 u128 128),Z573⟩,⟨(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),Z3328,(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),(R u45 (R u43 Z2065 43) 45),Z3765,(R u82 Z1120 82)⟩⟩,⟨⟨Z363,(R u82 Z1325 82),Z2682,Z4061⟩,⟨(R u45 Z628 45),Z1481,Z2965,(R u45 Z628 45)⟩,⟨Z963,(R u34 Z1811 34),Z3536,Z963⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3817,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1184,(R u43 Z2174 43),Z3830⟩,⟨Z403,(R u82 Z1334 82),(R Z2697 u114 114),Z4077⟩,⟨(R u79 Z647 79),(R (R Z1497 u95 95) u125 125),(R u126 Z2992 126),(R u79 Z647 79)⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z3543,(R u18 Z971 18)⟩⟩,⟨⟨Z141,Z1217,(R (R Z2271 u107 107) u112 112),Z3875⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),(R (R Z2779 u50 50) u62 62),(R u65 Z452 65)⟩,⟨(R u79 Z752 79),Z1540,(R Z3096 u59 59),(R u79 Z752 79)⟩,⟨Z1037,(R u34 Z1910 34),Z3614,Z1037⟩⟩,⟨⟨(R u65 Z231 65),Z1242,Z2525,Z3924⟩,⟨(R u79 Z539 79),Z1427,Z2875,(R u79 Z539 79)⟩,⟨(R u79 Z805 79),Z1628,(R u63 Z3236 63),(R u79 Z805 79)⟩,⟨(R u18 Z1083 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3721,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1285 u81 81),Z2647,Z4031⟩,⟨Z598,Z1446,(R (R Z2935 u59 59) u61 61),Z598⟩,⟨Z934,(R u98 Z1739 98),Z3341,Z934⟩,⟨Z1132,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3789,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3839⟩,⟨(R u1 Z420 1),Z1349,Z2710,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u79 Z658 79),Z1502,(R u126 Z2998 126),(R u79 Z658 79)⟩,⟨(R u82 Z999 82),(R u98 Z1839 98),Z3575,(R u82 Z999 82)⟩⟩,⟨⟨Z176,Z1224,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3883⟩,⟨Z497,Z1399,(R u126 Z2787 126),Z497⟩,⟨(R u111 (R u79 Z759 79) 111),(R u126 Z1546 126),(R (R Z3118 u123 123) u128 128),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1051,(R u98 Z1932 98),Z3632,Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R Z1256 u17 17),Z2594,Z3938⟩,⟨Z546,Z1432,(R Z2884 u55 55),Z546⟩,⟨(R u79 Z811 79),Z1643,(R u63 Z3273 63),(R u79 Z811 79)⟩,⟨(R u82 Z1107 82),(R u39 Z2017 39),Z3735,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,(R u18 Z1297 18),(R Z2670 u50 50),Z4044⟩,⟨Z611,Z1455,Z2958,Z611⟩,⟨Z949,(R u43 (R u39 Z1763 39) 43),Z3473,Z949⟩,⟨(R Z1154 u55 55),(R u34 Z2131 34),Z3800,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1202,(R u43 Z2227 43),Z3848⟩,⟨(R u65 Z434 65),(R Z1367 u59 59),(R (R Z2726 u55 55) u61 61),Z4155⟩,⟨Z704,(R u126 Z1530 126),(R Z3015 u114 114),Z704⟩,⟨(R u82 Z1009 82),(R u45 (R u39 Z1854 39) 45),Z3582,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1228,Z2329,Z3890⟩,⟨(R Z510 u66 66),Z1404,(R u126 Z2794 126),(R Z510 u66 66)⟩,⟨(R (R u79 Z771 79) u95 95),(R u63 Z1562 63),(R Z3123 u128 128),(R (R u79 Z771 79) u95 95)⟩,⟨Z1058,(R u98 Z1942 98),Z3658,Z1058⟩⟩,⟨⟨Z281,Z1267,(R (R Z2619 u55 55) u59 59),Z3959⟩,⟨Z565,Z1438,(R (R Z2907 u119 119) u128 128),Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1653 u95 95),Z3323,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1114 82),Z2056,Z3741,(R u82 Z1114 82)⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1319 82),Z2679,Z4050⟩,⟨Z616,(R Z1471 u61 61),(R Z2962 u123 123),Z616⟩,⟨Z960,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3495,Z960⟩,⟨Z1161,(R u98 Z2151 98),Z3806,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1213,(R Z2249 u48 48),Z3860⟩,⟨(R u65 Z446 65),Z1381,(R (R Z2750 u119 119) u125 125),(R u65 Z446 65)⟩,⟨Z719,(R u126 Z1535 126),Z3090,Z719⟩,⟨Z1021,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3594,Z1021⟩⟩,⟨⟨(R u1 Z207 1),Z1233,Z2488,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u43 Z521 43),Z1423,Z2859,(R u43 Z521 43)⟩,⟨Z791,Z1606,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z791⟩,⟨Z1069,(R u98 Z1949 98),Z3686,Z1069⟩⟩,⟨⟨(R Z296 u66 66),Z1277,(R (R Z2642 u119 119) u123 123),(R (R Z4025 u48 48) u112 112)⟩,⟨Z575,Z1442,Z2912,Z575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1657 u95 95) u128 128),Z3333,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1121 82),(R u43 Z2067 43),Z3773,(R u82 Z1121 82)⟩⟩,⟨⟨Z381,(R u82 Z1328 82),Z2690,(R (R Z4070 u48 48) u112 112)⟩,⟨(R u45 Z637 45),Z1490,Z2968,(R u45 Z637 45)⟩,⟨(R Z964 u81 81),(R u34 Z1813 34),Z3538,(R Z964 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3823,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1185,(R u43 Z2179 43),Z3833⟩,⟨Z404,Z1337,(R Z2699 u114 114),(R (R Z4135 u48 48) u112 112)⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),Z2994,Z650⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),Z3559,(R u18 Z983 18)⟩⟩,⟨⟨Z172,Z1218,(R (R Z2272 u107 107) u112 112),Z3880⟩,⟨Z455,Z1394,(R u126 Z2781 126),Z455⟩,⟨(R u111 (R u79 Z754 79) 111),(R u126 Z1541 126),Z3111,(R u111 (R u79 Z754 79) 111)⟩,⟨Z1038,(R u34 Z1911 34),Z3617,Z1038⟩⟩,⟨⟨(R u65 Z232 65),Z1247,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3925⟩,⟨Z541,Z1428,(R Z2880 u55 55),Z541⟩,⟨(R u79 Z806 79),Z1629,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u79 Z806 79)⟩,⟨(R u18 Z1087 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3722,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 Z316 39),(R Z1286 u81 81),Z2652,Z4034⟩,⟨Z599,Z1447,(R (R Z2938 u59 59) u61 61),Z599⟩,⟨Z935,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3343,Z935⟩,⟨Z1135,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3791,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1191,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3840⟩,⟨(R u1 Z421 1),(R Z1363 u59 59),(R (R Z2721 u55 55) u61 61),(R (R Z4139 u48 48) u112 112)⟩,⟨(R Z669 u109 109),Z1503,(R u126 Z3003 126),(R Z669 u109 109)⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),Z3577,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,Z1225,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3884⟩,⟨Z501,Z1400,(R u126 Z2788 126),Z501⟩,⟨(R u111 (R u79 Z763 79) 111),Z1547,(R (R Z3119 u123 123) u128 128),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1052,(R u98 Z1936 98),Z3635,Z1052⟩⟩,⟨⟨(R u65 Z239 65),Z1262,Z2604,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u79 Z550 79),Z1433,Z2897,(R u79 Z550 79)⟩,⟨Z815,Z1644,(R (R Z3290 u48 48) u62 62),Z815⟩,⟨(R u82 Z1108 82),(R u39 Z2021 39),Z3737,(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1303 18),(R Z2671 u50 50),Z4045⟩,⟨Z612,Z1464,(R (R Z2959 u123 123) u125 125),Z612⟩,⟨Z950,(R u43 (R u39 Z1764 39) 43),Z3488,Z950⟩,⟨(R Z1155 u55 55),(R u34 Z2134 34),Z3801,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1210,(R u43 Z2231 43),Z3849⟩,⟨(R u65 Z437 65),Z1369,Z2733,Z4158⟩,⟨Z706,Z1532,Z3071,Z706⟩,⟨(R u82 Z1010 82),(R u45 (R u39 Z1866 39) 45),Z3589,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,Z1229,(R u126 Z2374 126),Z3900⟩,⟨Z512,Z1413,Z2795,Z512⟩,⟨Z777,(R u63 Z1566 63),(R u126 Z3220 126),Z777⟩,⟨Z1063,(R u98 Z1943 98),Z3682,Z1063⟩⟩,⟨⟨Z287,Z1268,(R (R Z2620 u55 55) u59 59),Z4017⟩,⟨Z571,Z1439,(R (R Z2909 u119 119) u128 128),Z571⟩,⟨(R u82 Z906 82),(R (R Z1654 u95 95) u128 128),Z3325,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R (R Z2059 u103 103) u112 112),Z3756,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1322 82),Z2680,(R (R Z4056 u48 48) u112 112)⟩,⟨Z617,(R Z1473 u61 61),(R Z2963 u125 125),Z617⟩,⟨Z961,(R u34 Z1802 34),Z3496,Z961⟩,⟨Z1167,(R u98 Z2154 98),Z3808,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1214,Z2265,Z3861⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R u65 Z447 65)⟩,⟨Z720,(R u126 Z1536 126),(R Z3092 u59 59),Z720⟩,⟨Z1023,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3595,Z1023⟩⟩,⟨⟨(R u1 Z211 1),Z1234,Z2499,Z3912⟩,⟨(R u43 Z522 43),Z1424,Z2870,(R u43 Z522 43)⟩,⟨Z794,Z1618,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z794⟩,⟨(R Z1070 u81 81),(R u98 Z1950 98),Z3691,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1280,(R Z2643 u119 119),Z4028⟩,⟨Z584,Z1443,Z2921,Z584⟩,⟨Z917,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,Z917⟩,⟨Z1126,(R u45 (R u43 Z2076 43) 45),Z3784,Z1126⟩⟩,⟨⟨Z391,(R u82 Z1329 82),Z2691,Z4073⟩,⟨(R u45 Z638 45),(R Z1494 u95 95),Z2969,(R u45 Z638 45)⟩,⟨(R Z966 u81 81),Z1824,Z3539,(R Z966 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3826,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
