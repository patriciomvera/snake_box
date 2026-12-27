import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 16644980850) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 3825639449) (lf 53332555767837) (lf 3260741)) (node (lf 48932092846101) (lf 1679561) (lf 127558852821158) (lf 3252619)) (node (lf 1417385) (lf 15906611405) (lf 16174948529) (lf 16644276252)) (node (lf 96218677297294) (lf 7852433429) (lf 2072817) (lf 16107044931))) (node (node (lf 24740957921293) (lf 11584834534455804051498) (lf 6510338139) (lf 3359063)) (node (lf 14698127515) (lf 127008023060679) (lf 1925227) (lf 3539327)) (node (lf 100067236446375) (lf 113813011087502) (lf 134156727763122) (lf 12483674170)) (node (lf 63225878454323) (lf 12617996333166656798742) (lf 3514795) (lf 123159664394326))) (node (node (lf 1466517) (lf 8389107771) (lf 123709622460577) (lf 3440993)) (node (lf 10805797007) (lf 14564335817) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 1400875) (lf 114912858316945) (lf 9298276040562678857908) (lf 113261912113206)) (node (lf 4094107701) (lf 12691792317210304249880) (lf 3260709) (lf 16644784218))) (node (node (lf 1237015) (lf 4094107697) (lf 958565) (lf 3457387)) (node (lf 53328528744465) (lf 119860593524939) (lf 8855504637150434525356) (lf 133051108442136)) (node (lf 4094042157) (lf 133605092925651) (lf 1711436585663037532) (lf 123157785346106)) (node (lf 30239992635415) (lf 12765570287955625000986) (lf 3522871) (lf 2031717)))) (node (node (node (lf 4764917767) (lf 136901614297269) (lf 123709890978005) (lf 3162443)) (node (lf 6789122479188201341064) (lf 1876173) (lf 62129454243913) (lf 3375485)) (node (lf 1876141) (lf 44535523139655) (lf 64329148555315) (lf 12482723875)) (node (lf 3288670225) (lf 14832836821) (lf 1974497) (lf 117661569302606))) (node (node (lf 1171471) (lf 103916399648939) (lf 6376087631) (lf 3490135)) (node (lf 1532059) (lf 126458200129735) (lf 1630362445917470794) (lf 11678122000)) (node (lf 3825606697) (lf 53331750412361) (lf 68727329415253) (lf 14631157850)) (node (lf 12282405043) (lf 118211661586583) (lf 3277077) (lf 128657222615126))) (node (node (lf 1728663) (lf 8389107765) (lf 1859683) (lf 3539297)) (node (lf 10738679958) (lf 1663051) (lf 68726792478797) (lf 11678187544)) (node (lf 10994736873683535806474) (lf 132505178595473) (lf 136905641238745) (lf 12214640694)) (node (lf 7852171285) (lf 123709622509769) (lf 3309863) (lf 126458870415456))) (node (node (lf 1252030384833748998) (lf 1441185969646010416) (lf 2007269) (lf 3408241)) (node (lf 10805813393) (lf 5436448843) (lf 62129722695761) (lf 100066027552796)) (node (lf 11879686315) (lf 16309199059) (lf 16980549869) (lf 128655343566906)) (node (lf 11437260579116744491030) (lf 120960977617098) (lf 3506491) (lf 128658296356966)))) (node (node (node (lf 109962438246537) (lf 136901614280857) (lf 139103053766869) (lf 3408207)) (node (lf 1269787) (lf 56630151028807) (lf 136905372803303) (lf 3506557)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 1876003)) (node (lf 97318524526737) (lf 14832803989) (lf 3227907) (lf 15369617486))) (node (node (lf 13892722831) (lf 103366643826858) (lf 53332555800609) (lf 3359067)) (node (lf 1286173) (lf 7047028807) (lf 130307900334283) (lf 113259361976336)) (node (lf 12416524455) (lf 53331750412305) (lf 139104933028083) (lf 15436464230)) (node (lf 12550856883) (lf 118211594469526) (lf 3293467) (lf 138552827412566))) (node (node (lf 945853788618670228) (lf 139100906021045) (lf 133606435250403) (lf 3424615)) (node (lf 1318945) (lf 58829174300683) (lf 110016824868412175078228012) (lf 113259898847256)) (node (lf 129205167055019) (lf 8855446076609772716176) (lf 16711884985) (lf 131953610063926)) (node (lf 12685090997) (lf 136903762043033) (lf 3326251) (lf 16644833376))) (node (node (lf 12282175639) (lf 1441184869865881632) (lf 1612345848116297766) (lf 3359091)) (node (lf 15100813457) (lf 5436448781) (lf 1657386792527921232) (lf 117658213859356)) (node (lf 12685025453) (lf 16309248211) (lf 16980484285) (lf 138550948364346)) (node (lf 101167352135846) (lf 120410617757850) (lf 3408193) (lf 138553901154406)))) (node (node (node (lf 2885902347) (lf 1116994424494424216) (lf 139103053766813) (lf 3539279)) (node (lf 1270046982634954762) (lf 56630151012359) (lf 136904835915945) (lf 3408255)) (node (lf 100617059377319) (lf 113813078204559) (lf 134706483585203) (lf 16241279011)) (node (lf 132503030849681) (lf 48934106488855) (lf 3350935) (lf 133054732320846))) (node (node (lf 1187857) (lf 1548349) (lf 12986944728738600452128) (lf 3539291)) (node (lf 121508719763613) (lf 14027399367) (lf 129758144512202) (lf 15369109520)) (node (lf 15637815465) (lf 62128917192777) (lf 139104664576181) (lf 2031790)) (node (lf 1089973376620331187) (lf 53332287348761) (lf 3522845) (lf 126458467762266))) (node (node (lf 14295441557) (lf 1135011022027194524) (lf 1876069) (lf 3309929)) (node (lf 2214830097) (lf 120410416455883) (lf 139104127639757) (lf 15369175064)) (node (lf 128655344124075) (lf 63228026216531) (lf 68727329366109) (lf 12482797626)) (node (lf 16443220149) (lf 9150593986187708924056) (lf 3408183) (lf 15705350250))) (node (node (lf 1761431) (lf 811075) (lf 128108608643239) (lf 3539315)) (node (lf 352291) (lf 14832738507) (lf 16175177937) (lf 126454307012636)) (node (lf 96218744414351) (lf 6241853525) (lf 1139544861982818492) (lf 15033172035)) (node (lf 1515577) (lf 68725987057755) (lf 3547567) (lf 138554169589866))))) (node (node (node (node (node (lf 1543626759) (lf 138554706460786) (lf 1543626759) (lf 1543626759)) (lf 3825541145) (lf 68725987057741) (lf 3293509)) (node (lf 119307817394327) (lf 1745097) (lf 127558852591782) (lf 3449251)) (node (lf 1482921) (lf 15906480269) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 1450033) (lf 14564368595) (lf 2072801) (lf 16241279043))) (node (node (lf 94568470151309) (lf 11584834534455804051482) (lf 6510338135) (lf 3408215)) (node (lf 12550643867) (lf 127008023109831) (lf 59930565173323) (lf 83572547584016)) (node (lf 126455515512999) (lf 1712209) (lf 1099011914909499570) (lf 1425475)) (node (lf 63225878470707) (lf 12617996332616565440534) (lf 3547567) (lf 14362124374))) (node (node (lf 1728661) (lf 68723570860085) (lf 15101272225) (lf 3473761)) (node (lf 10805764239) (lf 15638077641) (lf 129207784521898) (lf 16644177936)) (node (lf 58827831877675) (lf 123709085573321) (lf 16712114409) (lf 117659958689846)) (node (lf 3825639445) (lf 123709622509781) (lf 3309861) (lf 138553095848026))) (node (node (lf 47830433718279) (lf 4094107681) (lf 1876195) (lf 3244397)) (node (lf 6509830169) (lf 128656686547147) (lf 9298226494919463764140) (lf 16644243480)) (node (lf 3288702989) (lf 14430150867) (lf 1711436585663037500) (lf 12483076154)) (node (lf 11437260579666835947558) (lf 12765570287955624935450) (lf 3211577) (lf 2031845)))) (node (node (node (lf 4765048839) (lf 101717107875993) (lf 123709890977997) (lf 3244363)) (node (lf 7969714099905612644488) (lf 125358554317000) (lf 62129454243881) (lf 3391869)) (node (lf 1876149) (lf 12322848423588720623686) (lf 64329148424243) (lf 13825064995)) (node (lf 7583703081) (lf 16443449557) (lf 138555110064352) (lf 119860592590926))) (node (node (lf 43431850270727) (lf 103916399583387) (lf 6376054863) (lf 3539287)) (node (lf 1794203) (lf 1646665) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 7046832169) (lf 62127843434569) (lf 68727329415221) (lf 15033811040)) (node (lf 12550840499) (lf 118761685926086) (lf 3277079) (lf 131955757547606))) (node (node (lf 1466523) (lf 8389107757) (lf 63229100089443) (lf 3162467)) (node (lf 10738679950) (lf 50033081294923) (lf 68726792478765) (lf 100065759117336)) (node (lf 102816082665643) (lf 123709085556881) (lf 136905641107641) (lf 15369420854)) (node (lf 12416622771) (lf 136904298930391) (lf 3162411) (lf 128657893703776))) (node (node (lf 1253527) (lf 1441185969646010400) (lf 1892455) (lf 3457393)) (node (lf 15100813469) (lf 6241755211) (lf 62129722695729) (lf 102265050841116)) (node (lf 12684992683) (lf 133605361377491) (lf 16980549853) (lf 131953878499386)) (node (lf 101717107957927) (lf 120960977617050) (lf 3522875) (lf 131956831289446)))) (node (node (node (lf 109962438312073) (lf 136901614182553) (lf 121510733455517) (lf 3440975)) (node (lf 50029725442059) (lf 56629748359175) (lf 132506789404873) (lf 3539325)) (node (lf 56628540137479) (lf 114912858300615) (lf 1666395090623021106) (lf 15435874339)) (node (lf 132503030849709) (lf 9003002018649834406036) (lf 3260675) (lf 126457662455886))) (node (node (lf 113811198713999) (lf 103366643826842) (lf 53332555735073) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 5973352521) (lf 130307900334251) (lf 117657408552976)) (node (lf 11342766217) (lf 62127843434513) (lf 136905641320661) (lf 15704899690)) (node (lf 133603213631667) (lf 1777753) (lf 3326235) (lf 123159932829786))) (node (node (lf 29139004497941) (lf 103916399599773) (lf 128658297356515) (lf 3457383)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 139104396091627) (lf 117657945423896)) (node (lf 102266259734699) (lf 1728595) (lf 136904835801273) (lf 133053121708086)) (node (lf 12416622741) (lf 136903762026649) (lf 3211569) (lf 138553498501216))) (node (node (lf 14429659287) (lf 581699) (lf 1612345848116068390) (lf 3391859)) (node (lf 88521223381137) (lf 7315628109) (lf 1657386792527921200) (lf 119857237147676)) (node (lf 15906250925) (lf 5973385299) (lf 16980353213) (lf 13825065027)) (node (lf 101167352135830) (lf 1810525) (lf 3473729) (lf 131957099724906)))) (node (node (node (lf 5033385995) (lf 1531963) (lf 123709890928797) (lf 3162451)) (node (lf 1270064574820999178) (lf 98531217821732469624815622) (lf 8855486620552901755048) (lf 3441023)) (node (lf 127005338443943) (lf 114363102478534) (lf 133605898215603) (lf 2031651)) (node (lf 1080961228892078224) (lf 47834326425623) (lf 3416479) (lf 16644685902))) (node (node (lf 114910844690577) (lf 4094124085) (lf 12986944728738332016672) (lf 3318163)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 129758144512170) (lf 126453501706256)) (node (lf 12416524425) (lf 53331750363153) (lf 134706483601589) (lf 16912859260)) (node (lf 1482805) (lf 53332287332377) (lf 3178789) (lf 128657491050586))) (node (node (lf 12147990677) (lf 516155) (lf 827491) (lf 3342697)) (node (lf 53328528777233) (lf 129206509478091) (lf 139104127639725) (lf 126454038577176)) (node (lf 1417261) (lf 12470404365078758056002) (lf 68727329366077) (lf 113262180548666)) (node (lf 1499191) (lf 1794139) (lf 3424567) (lf 16107044965))) (node (node (lf 14429905047) (lf 630857) (lf 128108608413863) (lf 3277173)) (node (lf 417827) (lf 15906480331) (lf 16175177905) (lf 128653330300956)) (node (lf 96768768688294) (lf 7852466261) (lf 778303) (lf 1876035)) (node (lf 3825655861) (lf 53332555816989) (lf 3178821) (lf 133057014022256))))) (node (node (node (node (node (lf 2617368583) (lf 16913465468) (lf 2617368583) (lf 2617368583)) (lf 11511025036863824265240) (lf 53332555702301) (lf 3342661)) (node (lf 119307817394325) (lf 1876169) (lf 127008761233574) (lf 3187075)) (node (lf 1876137) (lf 8707854109071898132620) (lf 1990771) (lf 1425443)) (node (lf 3288702993) (lf 14832804051) (lf 2040049) (lf 2031683))) (node (node (lf 112161729937549) (lf 11584834534455803985946) (lf 6510338127) (lf 3424599)) (node (lf 14698127515) (lf 117661570236615) (lf 59930564976683) (lf 85771570872336)) (node (lf 126456052383911) (lf 53331750412365) (lf 133605831098546) (lf 13825851470)) (node (lf 11289920813158069854242) (lf 119311441748167) (lf 3383707) (lf 15369683030))) (node (node (lf 1269911) (lf 68723570860077) (lf 15101206689) (lf 3490145)) (node (lf 87971266216078) (lf 15638143177) (lf 1941613) (lf 138548129792016)) (node (lf 58827831861259) (lf 132505178595529) (lf 16712114393) (lf 119858981978166)) (node (lf 7852204085) (lf 136903762043093) (lf 3326245) (lf 15033213024))) (node (node (lf 47832447000599) (lf 4094042145) (lf 1908965) (lf 3285391)) (node (lf 6509830161) (lf 128657491853515) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 7315267629) (lf 133605361361107) (lf 1711436585662906428) (lf 15369453626)) (node (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 3359035) (lf 16912449637)))) (node (node (node (lf 92919001391241) (lf 136901614297257) (lf 139103322218715) (lf 3342667)) (node (lf 7969822190145161576596) (lf 1630279) (lf 13282128667113555558440) (lf 3416479)) (node (lf 125356406571176) (lf 12322848423588720623630) (lf 1666395641519816786) (lf 14362001443)) (node (lf 7583703057) (lf 14564368533) (lf 3162371) (lf 123159127523406))) (node (node (lf 1215980696489771014) (lf 102816351084699) (lf 1843297) (lf 3178841)) (node (lf 14698373275) (lf 5436416071) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 7046897705) (lf 44535523123217) (lf 13724904574675183108148) (lf 1425509)) (node (lf 133603213615283) (lf 118761685926038) (lf 3244315) (lf 133055269191766))) (node (node (lf 1728667) (lf 8389107741) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 10738647182) (lf 58829979639883) (lf 68727060930637) (lf 102264782405656)) (node (lf 129204361732267) (lf 123709085524113) (lf 16712016089) (lf 126456051843126)) (node (lf 12685058227) (lf 123709622509721) (lf 3244331) (lf 131956428636256))) (node (node (lf 12282175639) (lf 1441185969645944864) (lf 57731273482311) (lf 3482023)) (node (lf 10805780625) (lf 6241787981) (lf 62129722499121) (lf 10469531676)) (node (lf 11611234445) (lf 14698602707) (lf 16980549821) (lf 133053390143546)) (node (lf 101717107859607) (lf 120960977551514) (lf 3350935) (lf 133056342933606)))) (node (node (node (lf 1812062219) (lf 1116994424628740248) (lf 139103053766861) (lf 3457359)) (node (lf 50031738724379) (lf 56630687948871) (lf 132506789404841) (lf 3359103)) (node (lf 10846928731713944436742) (lf 114912858300559) (lf 134706483716307) (lf 15704342563)) (node (lf 97318524493969) (lf 1761367) (lf 3293443) (lf 128656685744206))) (node (node (lf 13892968591) (lf 103366643761306) (lf 12986944728738600517712) (lf 3473755)) (node (lf 85837127663781805736280076) (lf 7047094345) (lf 130307900137643) (lf 119856431841296)) (node (lf 15637749927) (lf 62128917192781) (lf 136905641320629) (lf 16107552880)) (node (lf 16308953267) (lf 53332287348821) (lf 3375389) (lf 14630559834))) (node (node (lf 1243039680132481045) (lf 139100906021037) (lf 133056343867619) (lf 3506535)) (node (lf 2214830105) (lf 99740291179273090748661770) (lf 132507057873101) (lf 119856968712216)) (node (lf 128654538801323) (lf 50033618231379) (lf 1121530463204868280) (lf 16644489270)) (node (lf 16443187381) (lf 136903761928345) (lf 3277107) (lf 15436914790))) (node (node (lf 118209782161559) (lf 614467) (lf 1612345298024710182) (lf 3424627)) (node (lf 1008894837687255184) (lf 7315496973) (lf 1657386792527724592) (lf 123155772080156)) (node (lf 15906349229) (lf 6241820755) (lf 139104664395965) (lf 14362001475)) (node (lf 101167352037526) (lf 53332555817045) (lf 3506497) (lf 133056611369066)))) (node (node (node (lf 5033517067) (lf 33539064422427) (lf 123709890863261) (lf 3277139)) (node (lf 1286299) (lf 118211393167559) (lf 9150634525732254580904) (lf 3473791)) (node (lf 127005875314855) (lf 114363102478478) (lf 134156727894226) (lf 16912449571)) (node (lf 1466419) (lf 12617996333166656897094) (lf 3449251) (lf 138552290541646))) (node (node (lf 7674638247921714299016) (lf 4094124077) (lf 15101305041) (lf 3375457)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 15637881001) (lf 62128917192721) (lf 9150688575524852891828) (lf 102266795671606)) (node (lf 3825639475) (lf 53332287234073) (lf 3195173) (lf 131956025983066))) (node (node (lf 117108525703317) (lf 516151) (lf 860261) (lf 3359083)) (node (lf 6509830173) (lf 129207314784459) (lf 130307900154029) (lf 128653061865496)) (node (lf 3288703019) (lf 12470512453668838203458) (lf 68727329235005) (lf 117660227125306)) (node (lf 31339772796967) (lf 51133398278219) (lf 3473719) (lf 16108003440))) (node (node (lf 14429905047) (lf 696393) (lf 127008828350631) (lf 3309941)) (node (lf 811043) (lf 14832771277) (lf 16175145169) (lf 131951865233436)) (node (lf 96768768688270) (lf 5973385237) (lf 25636356158) (lf 15435874371)) (node (lf 3825655849) (lf 68725718605853) (lf 3195205) (lf 16644964464))))) (node (node (node (node (lf 2617434119) (lf 101717107974297) (lf 68725987057693) (lf 3162439)) (node (lf 119309428072601) (lf 1745101) (lf 1908841) (lf 3219847)) (node (lf 1482925) (lf 1695823) (lf 64329148555347) (lf 12214255651)) (node (lf 7583703085) (lf 16443416787) (lf 2040033) (lf 16912449603))) (node (node (lf 112161730035853) (lf 11584834533905444192282) (lf 6376087639) (lf 3473751)) (node (lf 120409073885339) (lf 126457663258823) (lf 58830516477995) (lf 9663963152)) (node (lf 3288670247) (lf 62127843434573) (lf 2007157) (lf 14362722390)) (node (lf 102816619602099) (lf 119311441649815) (lf 3244303) (lf 126458199326806))) (node (node (lf 1466519) (lf 68723570860061) (lf 1013430876934635680) (lf 3514795)) (node (lf 87971266216078) (lf 14564270217) (lf 68727060930667) (lf 85772107743256)) (node (lf 10994520700901422022666) (lf 114912858284177) (lf 16712114361) (lf 123157516910646)) (node (lf 7852236853) (lf 119311441764505) (lf 3162407) (lf 15369764960))) (node (node (lf 47832446984199) (lf 3825606689) (lf 1941733) (lf 3375473)) (node (lf 10805813401) (lf 1679437) (lf 1974385) (lf 11678220316)) (node (lf 7315365933) (lf 14698586323) (lf 1711436585126035516) (lf 126456320278586)) (node (lf 11437260579666835849238) (lf 121510733373595) (lf 3391803) (lf 16913309820)))) (node (node (node (lf 110511187435657) (lf 136901614297241) (lf 123709890977949) (lf 3359055)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 13282160193960214593576) (lf 3473789)) (node (lf 1368103) (lf 12322848423588720590862) (lf 1666395641519816754) (lf 15033172003)) (node (lf 11216124826914660876304) (lf 16443482325) (lf 3187075) (lf 13825253454))) (node (node (lf 11745239183) (lf 846779546229620890) (lf 53332555800657) (lf 3211609)) (node (lf 14698373275) (lf 5973286983) (lf 1630361895557480490) (lf 9664225296)) (node (lf 11879653543) (lf 62128917192783) (lf 13724936101521842143284) (lf 1876142)) (node (lf 16308936883) (lf 118761685827734) (lf 3277083) (lf 16644751446))) (node (node (lf 1728691) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 10335993998) (lf 50033081278475) (lf 68727060930605) (lf 10201096216)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 16712016057) (lf 128655075131446)) (node (lf 16443154611) (lf 136903762043081) (lf 3309867) (lf 133055940280416))) (node (node (lf 14429659287) (lf 1441185969377509408) (lf 1612345848116297798) (lf 3506545)) (node (lf 15100813465) (lf 7315529805) (lf 62129454063665) (lf 113260167282716)) (node (lf 15906218155) (lf 16309215443) (lf 16980484317) (lf 16644522042)) (node (lf 828762948696850582) (lf 990912328639266970) (lf 3375425) (lf 16644882534)))) (node (node (node (lf 5033287691) (lf 1116994424628641944) (lf 121510733389981) (lf 3490127)) (node (lf 50031738707979) (lf 47834057990151) (lf 136904835915977) (lf 3383707)) (node (lf 10847144904496058220550) (lf 114912858267791) (lf 134706483716275) (lf 16107044899)) (node (lf 132503030849705) (lf 48934106587207) (lf 3326211) (lf 131955220676686))) (node (node (lf 113261375783055) (lf 102816283967642) (lf 12986944728738600517664) (lf 3490139)) (node (lf 103914654638229) (lf 7047159881) (lf 129207851638955) (lf 123154966773776)) (node (lf 12416589993) (lf 53331750395921) (lf 139104664576213) (lf 16241770610)) (node (lf 16308986035) (lf 53332287348809) (lf 3490077) (lf 15369715802))) (node (node (lf 10537345173) (lf 139100906021021) (lf 133056612303075) (lf 3211625)) (node (lf 53328528777241) (lf 99740291233316286277107722) (lf 132507057873069) (lf 123155503644696)) (node (lf 128655344107691) (lf 63227757764691) (lf 2072701) (lf 138550679928886)) (node (lf 12685058197) (lf 8265118743802991411352) (lf 3359031) (lf 15704342629))) (node (node (lf 1499287) (lf 680003) (lf 128108608643271) (lf 3506547)) (node (lf 319523) (lf 14027432139) (lf 1657386792259289136) (lf 15369207836)) (node (lf 97318524510375) (lf 7852433491) (lf 139104127525053) (lf 14630469699)) (node (lf 100617260679318) (lf 53332555817037) (lf 3522881) (lf 16644915306)))) (node (node (node (lf 15944059559947) (lf 32439015923739) (lf 9298167940976408625308) (lf 3342675)) (node (lf 12550643867) (lf 127007486189767) (lf 9150666052578913616040) (lf 3506559)) (node (lf 127005875364007) (lf 114363102445710) (lf 134156727894194) (lf 12215238710)) (node (lf 32439284441139) (lf 12617996333166656897046) (lf 3482023) (lf 119861129461846))) (node (node (lf 7674638256168252833928) (lf 4094124061) (lf 15101304993) (lf 3408225)) (node (lf 10805797015) (lf 13490512009) (lf 129758144315562) (lf 131951059927056)) (node (lf 15637749897) (lf 123709085573325) (lf 9298262528114529304756) (lf 12214362166)) (node (lf 7852171315) (lf 12691760790363645214744) (lf 3227941) (lf 133055537627226))) (node (node (lf 954862087519273109) (lf 4228341815) (lf 893029) (lf 3391851)) (node (lf 2214797329) (lf 129207314800843) (lf 9298240007368016167116) (lf 131951596797976)) (node (lf 4094009387) (lf 120410953392339) (lf 68726792364093) (lf 119859250413626)) (node (lf 31339772698647) (lf 12765570287955625001034) (lf 3506487) (lf 16241279077))) (node (node (lf 1253401) (lf 11953940565911115726914) (lf 127558852821190) (lf 3342709)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 16175145137) (lf 133051376877596)) (node (lf 96768768655502) (lf 7852499029) (lf 2072825) (lf 15704342595)) (node (lf 3825655833) (lf 68725987057749) (lf 3227973) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a403c18d0d51 0xa2a404c32f084a 0xae418e42c18582 0x634361480b8642) (w 0x203e1b783aa901b 0x17ba408c06f0759 0x15fc39c48138d2e 0xcc1a0831c902b)) (q (w 0x17de2d185f6902f 0x1e41d6481984de 0xb6c25c85151037 0x15a4234829d0516) (w 0x8ca40ec3b30a6e 0x2074407481f8122 0x114423f480f8766 0x20862bf87d0903b))) (q (q (w 0x96c39581510ec1 0x20961b783b09047 0x1c7a413c5830fa1 0x1a0c320482984ba) (w 0xec402385248c83 0x1a7c2be482b86de 0x20be34a857c905b 0x1e41d848318b4a)) (q (w 0x206a415c82b0a2a 0x1a5c31e483387b2 0x18f434b8694906b 0x20e621d88378afa) (w 0x1f043aa842104ba 0x179634b85e49077 0x1cc06680d11075 0x20ee2bf831d0646)))) (q (q (q (w 0xc140b6803502a5 0x170a18bc83b062e 0x20ee07f86030c76 0xc5c419483d84fe) (w 0x15a425f85830afe 0xa2c16d856b07d2 0x194a18bc469053a 0x20ce23a86538b3e)) (q (w 0xc5c41fc1510e71 0xa2c16d84bf0afe 0xc5e2b48469053a 0x48a420c13103e5) (w 0x7cc098810d029a 0xc5c03d884383ee 0xb6c2b484bf0546 0x1f44234829d0516))) (q (q (w 0xb6c25c85150a2e 0x203c415829d0516 0x15a42c1857f08d2 0xfa218bc5390a6e) (w 0xc5c3d7480f85be 0x7e40f943178afe 0x211609a849e9057 0xb02423c36f0a49)) (q (w 0x212618f82c185ee 0xc5c425c57f0fed 0x213634b8666862f 0xd1c145484f8d2a) (w 0x27406543478682 0x169412d882e90a3 0xc8440582a8905f 0x17fc340866290a7))))) (q (q (q (q (w 0x59c268c27f09a2 0x10e427a83b507ee 0x18f4333826d0876 0x1e1441884230bde) (w 0x108c072818d067a 0x5440c046638fc2 0xfa428a84b890ab 0x14562b5856905be)) (q (w 0x215e3de83fb0df9 0x4d4086814d0e71 0xa2c14f847f090a 0x11a422884b905b6) (w 0x15a429c85370afe 0x6d403b884290b3 0x216e01a87389087 0x274112823f0e01))) (q (q (w 0x179c42d80cf0122 0x108c2be86990b36 0x20fc3b7459b8afe 0xe841468320907f) (w 0x12dc31283b910b6 0x1ac292859d0dc6 0x18402380490d36 0x108c0a0859b0afa)) (q (w 0x166e2bf883f0afe 0x32a41fc23f0df9 0x8ca42ec0cd008a 0x21860db885f8152) (w 0x160c2bf859b0fa1 0x2184421873c8b37 0x21642cd825b04ba 0x166e29c856d08d2)))) (q (q (q (w 0x7ca421c57f0edd 0x644361485980d6 0x48c01a817d0cc6 0x7cc0fb8131021a) (w 0x60409781248cc7 0x219601a886382fa 0x1dc33148678e72 0xaac23487c110ce)) (q (w 0x210c3e887fd04b6 0x160c2c0857f0aae 0xb6c145856d0462 0x12ec25f84510a2e) (w 0x14e429b84690b36 0x212c28a8569062e 0x145601a817e862f 0x145e12d825d0e79))) (q (q (w 0x166e21084230f3d 0x1eca331c0ab07d5 0x166e2cd87a1084e 0x1c82424c8490641) (w 0x3c4066484b84b6 0x21a603e80ce90cf 0x127615e847b0939 0x1502435c24104d1)) (q (w 0x8e440f486d83aa 0x21be2f285ee903f 0x1bcc37782df0df5 0xb061c182c090e3) (w 0x1482439c11f0901 0x1cc06448758a62 0x32a43cc72710ef 0xd43a0487b806a)))))) (q (q (q (q (q (w 0x96c136487d8e3e 0x2206323864490ff 0x221621c88838bea 0x185a443c66d0c29) (w 0x16742ed46178c8e 0x1a2c34685f08b3b 0x222634b86308bb7 0x16842f4488b8c7a)) (q (w 0x17a634685e68b43 0x17022d0c5a10c6d 0x15407f85a90cca 0x9fc2cc860480ab) (w 0x1a6c2be45a98b8a 0x105416c83ec911b 0x1ca401a878a911f 0x109421587a09123))) (q (q (w 0x1e3401a872a9127 0x1e2401a8726912b 0xa2a44bc8950846 0x1a5c2eb4899867e) (w 0x189244dc5ef0baf 0x1a5c310489d8d06 0x228644e8612913f 0xa2a451c11f03ed)) (q (w 0x227c31e4415882a 0x229e346868a914b 0x3fc2f186870b79 0x22ae2c187569153) (w 0x432456c03502f9 0x17ec13f48af8f4a 0x22ce3f3810c9163 0x166607f85990b89)))) (q (q (q (w 0x171613f81c31075 0x20ee11a804b0461 0x1ac06448b58296 0x147a45cc0a9116f) (w 0x220c13648bb88d2 0x22f61b683ac9107 0x1d1a45fc25d10f9 0xd406748c184ba)) (q (w 0x17662f485d89187 0x322462c5310a3d 0x114425d48c780f2 0x232e05580c89193) (w 0x183a466c4230871 0x234631e88cf8d2e 0x235621c88d3861e 0x188c46bc68d0c65))) (q (q (w 0x149246cc3e10c47 0x125424148db88a2 0x47c0c048dd8236 0x90411f870291bf) (w 0x9b4409869491c3 0x239612688e38afa 0x239e373824d0e75 0x1f2a454c8a90409)) (q (w 0x11a428e48e98896 0x137425e48eb88c6 0xeb2476c2db029a 0x1a7a477c3c706c6) (w 0x6c40f948f18c8e 0x19aa47ac06d11e7 0xff43d948f78b3e 0x12fa47cc6f50fa6))))) (q (q (q (q (w 0xd4247dc16b02ea 0x197247ec283050e 0x40c10a465d8d2e 0x1a0c33a4215842e) (w 0x19d617b82e4842f 0x322338c6970ce1 0x240603988ff81ce 0xfac1f882f905c5)) (q (w 0x8ca482c0351207 0x176c13549078362 0x197434445db8aca 0x27406449098952) (w 0x138e23384e29217 0x24360e581d10465 0x243e3c684290f65 0x16ec488c6850b19))) (q (q (w 0x19ca489c0ff0002 0x224c44b46738d1a 0xb1e1638010912f 0x16362c7858d0001) (w 0x68c11085d903d1 0x5a40ab458f8f9e 0x24561c2841e8bb3 0x89248bc1ff0dc5)) (q (w 0x10943cd491990de 0x2b41f5491b8fa2 0x1084212878a923b 0x168c2f5490f921e) (w 0x247e0ff86d28b47 0x1152490c0490191 0x1794344445588c6 0x1e3421187889247)))) (q (q (q (w 0x224c2cd82df124b 0x2136426860e924f 0x5f22cfc59f0be5 0x167c335492982a2) (w 0x104620884148b3f 0x224c492441587d2 0x9ac44d81e48cd7 0x198633686609127)) (q (w 0x226e0b5817102f9 0x88a492c12f02f9 0x1084394492b8346 0x197e346865e925b) (w 0x882497c44b095d 0x10843b049318b46 0x24ce05580a90ebe 0x182230dc6850c35))) (q (q (w 0xb4c2fd86098d0a 0x2ac3e0493584fe 0x24e64038734926f 0xfb249dc4c70acd) (w 0x248249ec3e9009a 0x2ac1f683f1087e 0x74c1c6805e927f 0xf0c14541d380a2)) (q (w 0x25061d883ad053a 0xec41d682bb054d 0xf2414e83ae9287 0x251e26384f4928b) (w 0x48a4a4c6830ca1 0xa8c19048419082 0x2536205828a9297 0xc724a7c3890515))))))) (q (q (q (q (q (q (w 0x1141d64951806a 0x2ac067495387d6 0xfaa4abc07912ab 0x41c0cd495985f2) (w 0xb0616083ae92b7 0x25761e183c90515 0x8624afc4430191 0x25741d749618202)) (q (w 0x25961c2828a92c7 0x32a4b3c4091299 0x24242b34969887e 0x25ae33084ac9213) (w 0x22624b6c1210901 0xd419043438686 0x25be42081f69133 0x25c63c884290f6d))) (q (q (w 0x16962d286890acd 0x9fc00089110bf5 0x24460cf89128bf7 0x25ce2ba81d90a81) (w 0x25d63cd84290f81 0x25de36884290da9 0x8da4bcc1b303ed 0x109c394497b8366)) (q (w 0x109c36a497d8e4e 0x118c229497f8da6 0x1c94212872a88a7 0x260e15d82a49303) (w 0x10ea441c883086d 0x191c3374985867a 0x261e1b583ac8cdf 0xd941f5838f0a39)))) (q (q (q (w 0x262e07788b89313 0xfc24c6c2df0635 0x6cc292495992b2 0x264623e8454931f) (w 0x10da0d4c1a903e5 0x235c34c4993906e 0x265e2be83df132b 0x17ea4ccc42107f2)) (q (w 0x120a4cdc2cb059e 0xfa24cec2c30572 0x934135499f85c6 0x73c28c853c9343) (w 0x14f605682328a33 0x18c24d1c8290af9 0x12a22d2c3df0b4a 0xafc00949a5898e))) (q (q (w 0x229421d413b8276 0xd542fd49a78742 0x11bc24581149353 0x20843e9411588ea) (w 0x26ae074885c9043 0xec24d6c013007d 0xfe41f149af8546 0xc5e18b85209363)) (q (w 0x962492c9250301 0x222c21b49b38b06 0x136425c49b587c2 0x26e607680cc936f) (w 0x19bc32249bb8062 0x26ee03589ba8cdf 0x3fc245818b09e5 0x9fc301863b0b86))))) (q (q (q (q (w 0x159c1bd81c70496 0x26f633386890ac2 0x212c4dfc1b30a3d 0x14ac13587371052) (w 0x27061248527038a 0xc44e1c077019d 0x2716414884b015a 0x255a4e3c079019d)) (q (w 0x272621187270062 0x99621c82650acd 0x270612489c10ac5 0x272e244833909e1) (w 0x3a44e6c09f0195 0x239c4e8c031139f 0x9c439286a91096 0x4b4197833d04de))) (q (q (w 0x17bc0c584f309ea 0x273c47349d38cce 0xc439483f90ace 0x27162ab884b138a) (w 0x272621089c90e51 0x9fc1ff89bd086e 0x18ec32b8603091a 0x3fc2de85c30d0e)) (q (w 0x9bc13681c10496 0xce439286a9138a 0x13d41978335067a 0x1cb4382872309e6) (w 0x1a24333863d0bde 0x16a232bc55713a6 0x274c21b80ff06f6 0x18f439687050e46)))) (q (q (q (w 0x27322d4c339066a 0x15824e2c0d10062 0x2724344873b0b52 0xcbc392833d0d52) (w 0x28406545a9902a 0x239c4e6c0e91393 0x26042b387290062 0x260639d842d0842)) (q (w 0x10e42d482490acd 0x1cec32b88071302 0xc2a2d4c6890c7a 0x10da32bc43b11a2) (w 0x13c2312c6250c82 0x12542404641865e 0xcbc39a4981823a 0x1cec31e84d30876))) (q (q (w 0x264c34a83f90d2e 0x113c23744d38afa 0x23c431449cf8c9a 0x1a642be48f18afa) (w 0x2756203899293a7 0x1a624ebc3f91325 0x15f44ecc68b0d1a 0x9fa4eec56113b7)) (q (w 0x1a242b146058c0a 0x2786080849a93bf 0xeb24f1c07b0759 0xf1429089e5808e) (w 0x1a742be49e78a66 0x1ce24f5c66d13d3 0xc41a849e793ce 0xa1c216858513db)))))) (q (q (q (q (q (w 0xc6c19085870e56 0x279e4f387390552 0x10a441480e309a5 0xf1c395807d0d92) (w 0xec41d583b312ba 0x3221e3c2870e5e 0x99427a44d381a2 0x1a5c31e86670d12)) (q (w 0x1cec1fc857d0d2a 0x1cd419788290afe 0x9962c28429098a 0x20d634a88350869) (w 0x212c39d857d07f2 0x1cd419784290afe 0x13944f0855493df 0xee4364857f041e))) (q (q (w 0xa1c39789ef0766 0x14cc13281b30b0a 0x27862c3872a84cb 0x996299852104ca) (w 0x159a314c6470c51 0x9044ecc57d13b2 0x27be0d987211096 0xf1c39382650e71)) (q (w 0x1ca44f38725054e 0x89c2d186a084cb 0x248c2b342278afa 0xe3c0258520878f) (w 0x99613283f107d2 0x248e28e85330e71 0x32a132c2650962 0x17e42f044b181a2)))) (q (q (q (w 0x15f40f286a10bc3 0x27c6071899293cf 0x27ce364820f0aa9 0x3224fac2470445) (w 0x8c439049f781de 0x14941c589e493f3 0x114449149fb8a3a 0xeaa132c2651247)) (q (w 0xc435449fd854e 0x10d4500c33d13ff 0x15f434a86970c7a 0x28164e589bc9407) (w 0x280c34a86970cce 0x1c1439188290afa 0xc7439887350e5a 0x199c50284349407))) (q (q (w 0x15f434a86970c7a 0x1cb438287231052 0x1c9419787310e6a 0x280e39a8a03140b) (w 0x280a503c2a90635 0x27be1fc842113de 0x1ce2501c07b03e5 0x1ec1d68a030a96)) (q (w 0xfa2a5c521140e 0x8340f888070266 0x60c39c8535021a 0xcbc21c84f501a2) (w 0x19a44d1854b0e4a 0x1a2c34686990c7e 0x27bc29085270ac2 0xbfc17d82e7098a))))) (q (q (q (q (w 0x135439a830309ba 0x136439d83f90842 0xfe39782650516 0x1ce2181c1b702a5) (w 0xfc395854b8b0e 0xfc1f48728807f 0x994145830105f6 0xc0c261403f8e5e)) (q (w 0x137401f84510a4a 0x1cbc132828b05f6 0x9961b78a06807f 0x1cd401f84c5140a) (w 0x9041e382208607 0x130c390814104b6 0x13140ce851b0366 0x1240f943c7807e))) (q (q (w 0x27e2502c54713df 0x27ca4fcc2390482 0x13c41d980e3090e 0x18fc33484350872) (w 0x27e42b3868b0d1a 0xf1c502851f0966 0xc0c1328725065e 0x136417f873b07f2)) (q (w 0x108401f84c505ce 0x212c4ed42658e6a 0x146c4fc82310ace 0xfe40b781750986) (w 0x9942bf873b09ca 0x108401f84c50e5e 0x1ce2132c72b0e72 0x99613283038b0a)))) (q (q (q (w 0xa2a1e3c1b31095 0x99417d851b86d2 0x1ca2132c03f0e5e 0xfc132866986e2) (w 0x213c2be42658b0e 0x9961328738909f 0x4324f9c57f0e75 0xe1c29a828b09ba)) (q (w 0x13740a984c293f3 0x120226ec28b05f6 0x147a502c499023a 0x17fc13f4a09809e) (w 0x1a3434c89a28bff 0x27e42b08a050d16 0x99422884c50a4e 0x15fc39d83f90842))) (q (q (w 0xfa345c72f007e 0x1144345851f009e 0xfc33489e104ca 0x1a2e152847e8cd3) (w 0x211623f88450909 0x179e2f3868d13a5 0x76411949f9844a 0x134027851f0a82)) (q (w 0xfc14584dd09b2 0x19a4132872f08a2 0x88201fc03f06d2 0x15141d642658482) (w 0x13760da807b0a42 0xc8c19e89ff0639 0x1a5434b863d086a 0x108439a83f90afa)))))))) (q (q (q (q (q (q (q (w 0xb6c26e882913e6 0x19a607286a889bb 0x137626e83b31035 0x20a4153807d0761) (w 0x1914323869f0afa 0xcbc21083f9086a 0x27f41d987350e4a 0x1cbc14584dd13e6)) (q (w 0x1ca4055895889bb 0x1cbc14584dd1037 0x18f446644dd93c2 0x1a54354869701ca) (w 0x281c2be83230682 0x1c9c21182db1052 0x11d4089899a93fb 0x180c31d864d089e))) (q (q (w 0x20241db83b504fe 0x18f43288615086a 0x1a7434b86830cda 0xa5421186950d36) (w 0x1c944d1c9a3065e 0x1cb4382872313fa 0x1cbc14582e70942 0x108c38f87310e6a)) (q (w 0xa2c40d83f90e4e 0x137428289e10e5e 0x151c0f9481b93e6 0x212c0d9852100ee) (w 0x1914323869f0afa 0xd0435480e5119a 0x108c16d8a070646 0x1423a469f8e4e)))) (q (q (q (w 0x19342e4844f022a 0xed413f86030c76 0x185421a830f076e 0x1a0c336863d0ca2) (w 0x1a5434d869d0d2e 0x108c39687050e46 0x273a002c32f052a 0x26a42ca84890c76)) (q (w 0xe8416780030002 0x1884404830f073a 0x191c34b86550c1e 0x108c21a86450c7a) (w 0x7ca08ac32f052a 0x1b241078071078e 0x142be81150772 0x1c14391869f0e4a))) (q (q (w 0xb9c25085050e5a 0x108c0ed87310e6a 0x212a08ac3f90e4e 0x1cbc1458959015a) (w 0x1439384230afa 0xfcc17e8a070e4a 0x45439482dd07d2 0xa2c17384a10a0a)) (q (w 0x1cd426e87270e5e 0x278440d81db0e62 0x268c38f400593e6 0x45639687050e46) (w 0x150226ec60304fd 0x172628e8525039e 0x162c280050e71 0x1ce2301c0e513fd))))) (q (q (q (q (w 0x20d42be4005800a 0x21e404e86e68c1f 0x18861ca80d101ba 0x2792322c8d30875) (w 0x191c31b4655878a 0x1c844e286e68c6f 0x17ac21c826501ba 0x1a8434b85f90c7a)) (q (w 0x1cec1fc857d0d2a 0xf1c414469f8afe 0xc8c34f8350878f 0x1cac1ed897d140e) (w 0xb2c08a469f8b0a 0x1a7c39282951012 0x50413287210366 0xfc2508505097e))) (q (q (w 0x1cac1fc8735033a 0x185435085f90bd6 0xf1c2be869d0cda 0x15fc39d87310e4e) (w 0x4561ed897d0b0a 0xcd423784e91379 0x264c21c83b7072e 0x194434a86970c7a)) (q (w 0x9962be869b0d06 0x1aa436489bb05c1 0xf7c13280e501c6 0x1a3431981150592) (w 0xfe41e3857d0d32 0x15fc2c2873b0e6a 0x1cb438287230e56 0x1c9c1ed897d050e)))) (q (q (q (w 0x112432a85870e62 0x1429985210a3a 0x8b41138720822b 0x12fc1f881410122) (w 0x27ac30a422d833a 0xb7c39282951012 0x14841e3822d0592 0x195439384230a66)) (q (w 0x161c2c2872b0e6a 0x1cc401f81150e52 0x1600285330a42 0xe4a08ac8130c61) (w 0x1dc064405d80ba 0x322132c0eb045b 0xb8425c4393808e 0x17ae2f38222878f))) (q (q (w 0x1ce230ac6030639 0x26541f04005800a 0xa5418546318afa 0x194614a88088c67) (w 0x1a2a32ac9230009 0x1ce42a2854313ca 0xa2c16d85250a3a 0x114425c872f0caa)) (q (w 0xc3a002c03f000a 0x4cc0094543851a 0x4ce234853e8027 0x21b224ec4650939) (w 0x11a42a0453f88d2 0x138623384e08a83 0x127a24dc4650935 0x119c272449f88ca)))))) (q (q (q (q (q (w 0x137e23384de89cb 0x25ca28cc4690a31 0x3e40a44655871e 0xa6e139829a8293) (w 0xb5216bc27505ad 0x9d416942d584ea 0x123622e848c85a7 0x14ba247c45d091d)) (q (w 0x1184296452f88c2 0x69607d81a48a5b 0xd6a1aec27706b9 0x3e40a3435b84ee) (w 0x45e07b8116828f 0x113a226c0fd0899 0x1bc477444f81fa 0x1a0e21089b08cdb))) (q (q (w 0x269a346c25b10d5 0x9d44cd46958846 0x195e21286568d2f 0x26a234cc42113ad) (w 0x10844da469b84ee 0x16562ca80008d3b 0x22cbc5970001 0x164c00045918b22)) (q (w 0x164e2dd80fe8003 0x3fa2ddc5bd01fd 0x170407f45bd8b7e 0x3fe2e180fe8b7f) (w 0x9fa2e0c5fd04fd 0x1a842be427f8c02 0x16de32385b68afb 0x192a2dcc5f90b71)))) (q (q (q (w 0x1a1430345c38d0a 0x171e34285c68bf3 0x16ea2e5c6850b95 0x1a1c2e045bb8d0e) (w 0x164634085908b83 0x17fa2dec6810b79 0x199400045fd8d02 0x16fe33285be8003)) (q (w 0x16c213fc66504fd 0x18ec2ca45b18c76 0x137631d84dc8b2b 0x17422d9c5ed0b65) (w 0x17b42cb45d18bda 0x113613c844c8b2f 0x1132227c279089d 0x116c227444d88b6))) (q (q (w 0x115e2318456889f 0x146224ec1350939 0x11a432a4519870e 0x17fe146831a8bdb) (w 0x1842300c2cd0c65 0x2544fa460791ae 0x18ee11f826a8c67 0x25ba323c2b31079)) (q (w 0x5ac0aa464b8092 0x1340aac2370466 0x199641885ee8cab 0x235c2b2881f07c1) (w 0x1a0641889d30d12 0x281a342c84f09e9 0x2284188468785b2 0x147c1c385248d3f))))) (q (q (q (q (w 0x204e04880ca8d43 0x27a240dc2e50635 0x1ccc39a89a50cc2 0x20d604f8232903f) (w 0x17ea435c24b0b31 0x9ba2fdc297051e 0xd4c290486d8cca 0x234e03080c690f3)) (q (w 0x20f2477c0290199 0x131c4ec49238286 0x7ca4b9c7330e6a 0x26560da897d80ee) (w 0x1a12415c19d1055 0xa641874685898e 0x181c1ef402b8056 0x266e2fb826a8c0f))) (q (q (w 0x9c24d1c66504d5 0xf824d3c6930bee 0x18ce2b286330a16 0x1442285c50b0ac9) (w 0x274c3408673033a 0x1a060b784e48a23 0x26c625c89a98986 0x19624dac065073d)) (q (w 0xd9c1f549c589ba 0x275e16f83ec939f 0x20f24ecc04503e5 0x13c2266c4cf099a) (w 0x131c278484f909e 0xd4c16483e893c3 0x227430b83a30616 0x26c24f5c88d105a)))) (q (q (q (w 0x25431949b185be 0x13c325463387fa 0x27ce397810c8c97 0x265a4fac0dd1105) (w 0xc2421a4997859a 0x235c440839d07be 0x22344e9882d113a 0x183e197860e8613)) (q (w 0x9aa184c3590611 0x188436449fd81c6 0xebc02483aa8c43 0xcc407686a893ff) (w 0x1882502c0d10872 0xa8423f462181c6 0x283622885c89417 0xeba507c4510971))) (q (q (w 0xd8428e4a118542 0x14e428f45378a6e 0xbb4175830a9427 0x5c0018596942b) (w 0xe722cbc30f0616 0x165c30f4a1786ba 0xd761ce83a106ba 0x9fa50cc329051e)) (q (w 0xd4c30e80050556 0x1c8c396839d142e 0xd94002461d8e6e 0xfaa50dc72f0516) (w 0x2941f54a1d9242 0x287e1ad850c814b 0x288626a82dd0971 0xb5a511c36b0149))))))) (q (q (q (q (q (q (w 0xb5e187830b002e 0x101c37383f31445 0xbcc17584a89447 0x254e1b58952944b) (w 0x286a513c5990cb5 0xa042724a2985ba 0x283c261803f02de 0xaf42404a2b88a2)) (q (w 0x15d41194a2d890a 0x29c1194a2f8a42 0x27d611f89f49463 0x8da519c1d90a81) (w 0x6b428f4a35836e 0x17bc1374a378a72 0x28ee02581f29473 0x276c2b24a3d808a))) (q (q (w 0x904332887e93b7 0x290614a839c947f 0x1952521c3530739 0x20743984655809e) (w 0x291e15089fe948b 0xfb2524c36f0759 0x267e4cf804d05c6 0x2332525c25513e5)) (q (w 0x28437348cd9102 0x10e40148407018e 0x221c4408061061e 0xa544f4882d13d6) (w 0x13d4095848c93d7 0xd4c286855909e2 0x19644f583eb089a 0x137407380a10b86)))) (q (q (q (w 0x100c36486e71162 0xee41da83b7080e 0x23dc440843b0872 0x22344f4882d042e) (w 0x1cb41818735065e 0x1cec250872b0e46 0x12406346598e6e 0xfb4164830d0052)) (q (w 0x37437380a107d6 0xcbc4f4888701a2 0x1cac32c83030e6a 0xcbc466882c8cb3) (w 0xa2a466c3030e6a 0x22da20bc4170826 0x34406e86e70142 0x130c180868093d7))) (q (q (w 0x27ac36443018972 0x1cd430783b90d03 0x19641f988cd0606 0x17340a446598e56) (w 0xdb41f545bd8b7a 0x101c37380a10b9b 0x20b44408439119b 0x1cec1818735065e)) (q (w 0x2ac06888c693d7 0x20dc21c49eb93d6 0xc0c39a832f149b 0x1c9c4f583f3149f) (w 0x1a0232cc72b0cb2 0x231c393468181c6 0x1a0432c49eb81a2 0x182445846598e56))))) (q (q (q (q (w 0xa54175868185ae 0xde41978651076e 0x1ce42bf865894a3 0x271424646598e52) (w 0xadc1ff8403138b 0x13d421c843b0256 0x20b447b888109e2 0x213427a4a5393d2)) (q (w 0x3a40148807061a 0xfb406480cf0592 0x131c52948078142 0x161439a832f109b) (w 0x1ce4391872d08d6 0x12a252ac73b0e66 0x3a450e4a578ab2 0x295c2864a598142))) (q (q (w 0xfac1f683530592 0x295e20386e70142 0x296e19783030e69 0x197c4408a570872) (w 0x22344e9882d042e 0x1ca452a87310896 0x1b2252ac73b0e66 0x1e403587270772)) (q (w 0x295439b4a5d8192 0x1cd252ac6590e56 0x29861978a5f8b0a 0x284403804907d5) (w 0x201c06e86e6900f 0x16143998735098e 0x201e52d873b0e72 0x32a52dc029061d)))) (q (q (q (w 0xa3418780ab0052 0x131c278848708fe 0x221c47b85850e6a 0x201c52a4a6381a2) (w 0x15fc32c872b0e52 0x298c21c48078e72 0x1ccc4f4882d1102 0xfcc39c8a610e72)) (q (w 0xa5452d4a558e76 0x2ac06889eb0196 0x27a44438a4f14c2 0xfcc39c8a550e62) (w 0x196422b88070afe 0x1966394872b0e72 0x33c1d780290a85 0x201e26a84b88a87))) (q (q (w 0x27ae1e783c50515 0x282a527c49708fd 0xed421a4a0b892e 0xaec3454a5587fe) (w 0xf4c1454a5b88fe 0x61c2cc4a6187aa 0x13c427a86050916 0x1c8c39689cb1382)) (q (w 0x90413549c18e0a 0x271609589c494c7 0x299627884f5056e 0x26da533c24110fd) (w 0x9c01e49b785ba 0x29ae276856694d3 0x51e2c985cb028d 0x172e44682170a19)))))) (q (q (q (q (q (w 0x196639c85870cb1 0x28141f0809114b9 0x20c4416863d0c6e 0xd6418483b90d92) (w 0x196439d83f90e6e 0x6c40fb43098e56 0xcbc3108a4c940b 0xc2439385850e6a)) (q (w 0x196439d83f90e72 0x76409943098e56 0x1ce42bf83088cb3 0x2692184c7390b0e) (w 0x183c52f4a6d8cba 0x10dc44583e294df 0x29061ac8a4094e3 0x29ce39c83f914dd))) (q (q (w 0x290253ac0910191 0xe9400248f191e2 0x207422882bb14b6 0x125c5148a2a94b7) (w 0x29de1b885249453 0x9f6296827d0919 0x8ca53cc2fd0515 0x29cc3954a7b8366)) (q (w 0x288c5374a738766 0x1ca41d9872b0e72 0x12e2511c30914e6 0x189c329846f0892) (w 0x283c3988295073a 0xfc50d835305ba 0x278201fc729000a 0x290c28e49e1865e)))) (q (q (q (w 0x12443988453052a 0x199c31489e10e6a 0xfc3998831105a 0x1ce424382c50a92) (w 0xc2453983b30e56 0xd7201fca230e4e 0x183c30b862907fe 0xd761978295105a)) (q (w 0x1cac28287050e46 0x296c3988a730766 0x1c9c1838309007e 0x6b4290403f9446) (w 0xfc52f44918a6a 0x28644e2403f8e72 0x183c52a84f50806 0xcbc26389e106ba))) (q (q (w 0x185c41886670c7a 0x297c2a4c82d0c52 0x288c393803f0e66 0x1c8c396873b14e6) (w 0x1ce418485050e0a 0x1ce42bf83b30e56 0x1b9c04e8a5c807f 0x183c21c80d101ba)) (q (w 0x1ce42c28735065e 0xfe4418863d0e56 0x29724e2c73b0e56 0x34406e86e70142) (w 0xa3414a8a449433 0x183c50c84389437 0x2714394872b065e 0x1ce452f88310c7a))))) (q (q (q (q (w 0x1cc4528835c9433 0x139c4f087331452 0x141438287230e5a 0x20c4333873b0e56) (w 0x254c393882d0c2e 0x1ca439c8a1907e6 0x121c01f8309138a 0x17f21aec73914be)) (q (w 0xb5c30e860b076e 0x1c8c39684a11436 0x114c4e045fd8a0a 0x1524532843108d6) (w 0xcbc2fe8733098e 0x141438287230e5a 0x20c434486670bde 0xffc41686290c2e))) (q (q (w 0x1c9c395873b0806 0x1ca450c83f312a6 0xd7401f8309138a 0x32a01fc73914be) (w 0x34406e86e7014e 0xd760e88a4a8613 0xfe39c857f007d 0xfa2a4ca090a39)) (q (w 0x17fa01fc7390b0e 0xd644cc839d0592 0x182e12386328bfb 0x187601880e90195) (w 0x29d2180c3011279 0x18dc1cf83e100c2 0x17f2319c0d10c52 0x18f431484350646)))) (q (q (q (w 0x11fa2fec831105a 0xc406549c18546 0x38437386a90142 0x24d206bc0d101ae) (w 0x18cc4c949c5803a 0xb6449e4633905a 0x18ce1ac86329413 0x28661d986210d31)) (q (w 0xecc50c86330e4d 0x105c52c46338e6e 0x1b2437386a907aa 0x1cbc06b80dd01ca) (w 0x1cec31987291326 0xfc39283b30afe 0x5bc0a940d78e56 0x63c2dd85d287ab))) (q (q (w 0x22c430482d4831f 0xe8c03080c885ab 0x344048831b051a 0x182630180ca8ba7) (w 0x27fa319c3b91369 0x11c11949b58546 0xd4c04883ad1433 0x156c164851107c6)) (q (w 0x9b425c87210472 0x131c276873314ce 0xce419a89bd098a 0x235c2fb863d0872) (w 0x274c2be86991062 0x18844da873108aa 0x1c9438287230e5a 0x1cd406b872b007e))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc2bf873b0b0a 0xcd416a40d78e52 0xf842e9801b0872 0xedc1da863d0592) (w 0x20c44cc889d11ae 0x1cb444689d30bfa 0xd6401f87250e46 0x1b9c4d586a88037)) (q (w 0xb5630180dd01ca 0x144629381f90aa9 0x161439a84a10035 0x16a200dc57f0e76) (w 0x266412582c90c2a 0x1ccc4b984c71062 0x1cd401f87250036 0xd642bf873b0b0a))) (q (q (w 0x24406886088037 0x235c31e83e10872 0xfc39289d31062 0x1c9c1ac801b0646) (w 0x1cdc395872901ae 0x35e1918a4c8037 0x20c431e8a010871 0x156e01f8725063a)) (q (w 0x156a2e9c2df0601 0xfc39282df05aa 0xc222adc5850e6a 0x92c39085a90c06) (w 0x25cc26388310482 0x1cd401f87250e66 0x35c2ad43098e76 0x15fc00d830905aa)))) (q (q (q (w 0x1cac01f87250b0a 0x35e33784f48037 0x201a16ac29d13fd 0x6c39c430985b6) (w 0x61c0c585988037 0x16a614e80048ab7 0x1cbc14f851b0009 0x180c4d586e68a37)) (q (w 0xfc39280dd0bfb 0x10d419e86a9086e 0x180e39588370e6a 0x166432d867f04f9) (w 0x13c427a812b02c2 0x19f4296427d838e 0xb7c515460989ba 0x71c19a86088c2b))) (q (q (w 0x266213ec56104fa 0x207424b800506a6 0xb2416d87290a36 0x146e39d8a2b0c2a) (w 0x20c4333868904f9 0x146c39984c712e6 0x141438287230e5a 0xed41db846b0e6a)) (q (w 0x1ce439d89b50e4e 0x9f601f87250766 0x146e0e3837b0c11 0x147230ac36f13c5) (w 0x146c2b046218a66 0x16a41d5451b8ace 0xfc392872706de 0x16a630183b30036))))) (q (q (q (q (w 0xb2416f89990e51 0x11bc14683970636 0x1374274864d089e 0x1cb419183350a36) (w 0xed41db84a10e46 0x15c035808a872f 0x34400780dd0dce 0x281a007c0e50d52)) (q (w 0x266414582c90682 0x3c002835306d2 0x1c9407286a90e5e 0x3c002408b807e) (w 0x10e4045872906e2 0x22343448949072e 0xecc39a85051062 0xe5401f87250e62))) (q (q (w 0xfc2002c3b90d92 0x16a2007c371015e 0x1cec13e8837000a 0x16395801b0c06) (w 0x19ec24581610b7d 0xcd429684f109ea 0x158428d837b038e 0x25cc33386891396)) (q (w 0x1439984c71062 0x1cb439d827d0e62 0x141439587050e46 0x15fc30187350036) (w 0xe9418d40058e72 0x22e16d831a8037 0x1922002c3030009 0x9042b241c79032)))) (q (q (q (w 0xe5e17c896484fb 0x23dc25589cb1389 0x274c4f4881f0cbe 0xfc391872d0896) (w 0x15863998735098e 0x1584263833d14a5 0x1ccc391872d0e6a 0x16a60a284ae8ac3)) (q (w 0xfe439483f31199 0x180e39580050e76 0xc407488d3073d 0x158441686a90c52) (w 0x1ca4050803f0e4a 0xd4c30187270606 0x2841f682df07d6 0xfc392872907e6))) (q (q (w 0x100c20386e70e6e 0x1cec00283f907fe 0x19cc52b43038e56 0x1ccc22589d30cbe) (w 0x1b9c05083ed05be 0xfe439483f3080e 0xfc392872b000a 0x161442687348ac3)) (q (w 0x1584181842f0e72 0x2841f682df0e66 0xfcc391872d0e6e 0xfe439484070dce) (w 0x1c9439580050e76 0xdc40524303807e 0x101c37383030ac3 0x1cac39d83f90e52)))))) (q (q (q (q (q (w 0xc0e40a800507e6 0x180e0268045135d 0x19be23f82c51089 0xa2a33ec29f149d) (w 0xd641cf46a985fe 0x31e04e80c68e5b 0x17f2398c3590739 0x1cac181800507f6)) (q (w 0xc0c334803f0e4a 0x1b9a01fc72b0e52 0xc0c01f80dd14b2 0x19a4395800507e6) (w 0x8ca002c3030e56 0xc0e051803f836e 0xe8a002c54b0009 0x8922fec3df0c46))) (q (q (w 0x35c4c246238b42 0xb2432840d7867a 0x201e04a83e08cd3 0x139240ac3b90e4d) (w 0x15a62b48541020e 0x38c40cc06b0d95 0xdf40e18054903f 0x2cc09481630102)) (q (w 0x16e4135887f016a 0x15611f86490bee 0x1d5c0de81bf0bb5 0x17541ac857f034a) (w 0x204413f87430eaa 0xf84174835306e6 0x1794444822307c6 0xacc1d987490e7e)))) (q (q (q (w 0xbc41be85c48103 0x2d4059812902c6 0x16d4135887f02c7 0x1cfc04a80810bde) (w 0x20615987490e0e 0x374374881f1215 0x12fc3a741a581a2 0x22da0dfc4c5098e)) (q (w 0x9fe07381c3813a 0x13d418682c9037d 0x15f20dfc8f7110e 0x206406442f18856) (w 0x220a1bec0d101be 0x20e22e2c24d080e 0x17562158331034a 0x1d1c40cc5870ea9))) (q (q (w 0x1d522eac5d5103f 0x21363ab88378afe 0x9fc136824d0dd1 0xee417886cb0bee) (w 0x1d443a3818d034a 0x1d5c3aa85850b0e 0x1aac43e85d5106e 0x1d3a0d2c71f005e)) (q (w 0x6fc27a8151098e 0x101c21c864311ee 0xee4365827f0dd2 0x1d443a3833d031a) (w 0x10ac01485850b0e 0x145c054837d10fa 0x1c7c01786ab034a 0x5443a742f18eaa))))) (q (q (q (q (w 0x35c32184c7037e 0x1d1c19e818d130a 0x1d542c285870ea2 0x21f4215802905e2) (w 0x69428b80a906fa 0x213438f802f0d56 0x904119873c81af 0x27437441a58472)) (q (w 0x36e06880db0192 0xdb41d8831907e1 0xfec14688d4837f 0x13437487450762) (w 0x1094014809d0156 0x1e406d887d0662 0xbc35580d70e86 0xa3432242f18e3e))) (q (q (w 0x10941d683b10766 0x17560a8823686fb 0x1d3c2ea85171059 0x2204467830d059a) (w 0xdb43a284250c7a 0xcc406d837d009e 0xa443e802f0d56 0x1d0c38f807905e2)) (q (w 0xfe442642f181ae 0xdb43a282f10872 0x109419880db06fa 0xbc355887d0052) (w 0x35c3a1871f00f2 0x221453340d7903e 0x114426140db87f2 0xff4455874685e3)))) (q (q (q (w 0x5040be437d87f6 0x21f62d1871f044a 0x8fc28b81830122 0x33407486e90e7a) (w 0x221635580d7008a 0x213621c84071099 0x1d5c27684070acd 0x1d1c2c2857f0ea2)) (q (w 0x1ba439e823f10ce 0x35c02280cd01d2 0x1d5444286930d56 0x2a44428649109a) (w 0x34405587450842 0x3a437488670e8e 0x1aac06b8045019a 0xee41d68742909b))) (q (q (w 0x10841be89f50766 0x1343a2873d0a2e 0x219c3a380ab0152 0x3a437480ed0d96) (w 0x1aac06b8045019a 0x16143aa484d909a 0x10840558744910b 0x19240c1887c9157)) (q (w 0x21f611f843713ea 0x21f404080550871 0x1cf428b837d047e 0x2a437480f50e8a) (w 0x1d24383809d0156 0x213401c809101ae 0x35c42e88ab085a 0x3643744081903e))))))) (q (q (q (q (q (q (w 0x2064268081013a 0xdf621180790e85 0xfcc1fc86630e89 0x33c02488190e8e) (w 0x692383c0d70102 0x22143a841a58102 0x1b2c1dc87428e93 0x33a365c06b00f2)) (q (w 0x1d1c06b808106fa 0x175428b437d9032 0x18f402388311052 0x20dc3ab8707086e) (w 0x32c06880cf0d96 0x1d1c1be80d70102 0x24ec3a7481f9032 0x229c02381a5103e))) (q (q (w 0x1d5c38384370c7e 0x34406786cb106e 0xdf406b80810196 0x2063a488190e8e) (w 0x159206bc59f128d 0x696124826b038a 0xdf620e841b0515 0x106e11d820104d5)) (q (w 0x8da20ec2db102d 0x4322cfc235039a 0xe0c28e46cb8e96 0x6640be47078716) (w 0x205e0a882348e93 0x5f2383c4510e0d 0x1ac06748198326 0xd6446c481f8156)))) (q (q (q (w 0x17640c047318e62 0x6640bf45d982fe 0x213608d8480906f 0x27c43ec0eb0195) (w 0x22ae01a831e910b 0x222e21b888b07bd 0x1a7e14a869f1481 0x233625d82fb05c1)) (q (w 0x28c05d48d38986 0x4d4092405b80b6 0x283c22889a891ab 0x6b429a851e91b3) (w 0x25ce08d817a92cb 0x1b5a4d4c29f0515 0x26ae0ff87d107a2 0xfaa4dec10f0301))) (q (q (w 0x131427a44118822 0x278e1e287d0938b 0xfaa4fac5810fa5 0x16143e849ff8712) (w 0x281e4d287d29403 0x27fe4ac89ff0515 0x286e1d883ad0576 0x243c03c836d0156)) (q (w 0x225e3e38035112e 0x50411f891910fd 0x15ec0bf81810306 0x7fc449491981a2) (w 0x73412c48938af6 0x224a514c1711447 0x255c3354a2b847e 0x1f32520c897121e))))) (q (q (q (q (w 0x1f4c07a84c70332 0xb242b980b9095a 0x5fc02483f107d6 0x5043e581e7021e) (w 0x8cc2ea85d70cba 0x9ac0ce85ef046e 0x3442bd81ff1126 0x33c03586d700c2)) (q (w 0x290e44b8761015a 0x33c52180770101 0x290e3b08897015a 0x291603c8933019d) (w 0x290e44b8a430b36 0x33a522c8971489 0x166c0568a4b9432 0x225c5218239148a))) (q (q (w 0x24cc0654a438ec2 0x29e2499c8971486 0xae41f883ed070a 0xec28088fc8573) (w 0x91c2c74385863e 0x105c1c786f50a42 0xe140be814107d6 0x15ec14184110fa6)) (q (w 0x12402380610f8e 0x1dc3a380450196 0x1e449385d9021e 0x225c52089330436) (w 0x4940808156870b 0x2422280c5d910c6 0x15ac3e984c70482 0x115c1f583f30a42)))) (q (q (q (w 0xd143e6847f0892 0xc7c1c2828b0586 0x11402480470f8e 0x14043e582d90592) (w 0x86c03b8079124e 0xd1644b8a411266 0x5040be818314cd 0x28043e684c7095a)) (q (w 0x17742eb86610bde 0x1f4c3e781a303d2 0x11f4208828b1312 0x43c2808345053e) (w 0x249c16c87cb0bb2 0x1843e3857b0592 0x1dc3a3804900f2 0x86c02280cb01a2))) (q (q (w 0xfc444b8a411266 0x225c4aa80450092 0xe1610781f2868b 0x7cc1d685510fa1) (w 0x180c280804b009a 0x166c06789330436 0x104644b8a41068a 0x22642c7c675063d)) (q (w 0xb06160831e8bbb 0x107407a83d10fa1 0x104406689e30516 0xec414e83ad013a) (w 0x225c06787c7009a 0x10461a2859b1482 0x27d233ac4cb0ac5 0x104244bc7cd0482)))))) (q (q (q (q (q (w 0xd161a2859b00f2 0x243c208c0791195 0xdb44a1459b8cd6 0x232e1b585248cd7) (w 0x108c21289570f11 0x246a47ec90f068a 0x10943c480f507a2 0x105c1f549098846)) (q (w 0x10943c8890f1212 0xdb41d883ad0576 0x23f401780c10186 0xd1421184250f12) (w 0x7d22cdc59b121e 0xd44e148fd823e 0x1d72487c59b1213 0x246e11c82410466))) (q (q (w 0x15943d48509095d 0xfcc0a081510592 0x229c48e823707e2 0x17bc2f8875d0cba) (w 0x246c449826b0346 0x15fc3d748938af6 0x224c499c7b1124f 0x18406580d1123e)) (q (w 0x124023890f0e86 0xd4067806b0da6 0xd1421187ad0b36 0x247c48d85da9127) (w 0x149c2b583f30f62 0x1ac449852107d6 0x15ec3a180470092 0x34406783450846)))) (q (q (q (w 0x243c2cd80350196 0x2ac2cd803512ae 0x7cc2a889368bb7 0x180c02588631127) (w 0x108c3cf804d075a 0x33c1a284210bb6 0x29a2487c59b006a 0x86407a8287020e)) (q (w 0x1544043813b07b2 0x24da48dc1f30232 0x140416d891f93d6 0x246448781771236) (w 0x2a43af8091019a 0x27437986030096 0xeb41d8829d0626 0xd406787b7009a))) (q (q (w 0x10842ed879f0b36 0x247a189c3450846 0x1edc22a84b905fe 0xe2c2a28540921f) (w 0x40c4878521062e 0xd428081250942 0x226415189510152 0x2464449804d0096)) (q (w 0x12c02686f3075a 0x1d7c04880cd013a 0x1e7c01a80cf0152 0x10842ed84230626) (w 0x1e7c03c859b068a 0xd1421184210bb6 0x121409a81208627 0xc4c394412188fe))))) (q (q (q (q (w 0x166e4d58746868b 0xc4c1a284210e55 0x176e189872a868b 0xf5626183d50971) (w 0x176c21283130e49 0x224e03c86d28e4b 0x176c21183130e4d 0xc8415c831c8bb7)) (q (w 0xd1420885da8573 0xc4c055892c921f 0x12fa189c3130e56 0xd4248cc2c9098a) (w 0x68c0f142fd85fa 0xc4e18989c686a3 0x118c23289c10fa9 0x252c16089ae9237))) (q (q (w 0xe9442442c18546 0xaf41d743a58706 0x175c0f142bd858a 0x15d432c48498bde) (w 0x247e0ba84e48aeb 0xec41d682a113fd 0x3040df8344925b 0xc4c392890f0186)) (q (w 0xc4e1ec83ac837f 0x33a0dfc1bf0bb5 0xfb21a2c0ab0092 0x7c22edc0a10832) (w 0x1c960fa81f1808e 0x882487c0490a41 0x97e12f819f0486 0x1f0249bc1a31455)))) (q (q (q (w 0x252e21381bf0b0e 0x244a4d5c0a9019d 0x130a00fc01f0042 0xc3a010c4bb05f6) (w 0xccc27b42fb852a 0x270612686f49227 0xc324f1c4d70975 0x247c11a49f5865e)) (q (w 0x15f248fc0210976 0x8da498c2411262 0x2ac45b49ff815a 0xff44d3893a9403) (w 0x4324d3c24d01b2 0x1a8429f4a2b8296 0x2a411b4a418a3e 0x2916092817a9487))) (q (q (w 0x332528c06b1355 0x322529c811010e 0xd40914a55809a 0x8ca52bc0cd0247) (w 0xa9252cc23702d6 0x12c1164a5b945a 0x11442424a5d83ee 0x2996228848094bf)) (q (w 0x5ea534c1d10461 0x1212537c1370262 0x74442f4a73851a 0x95441d485f8396) (w 0x96c107876e94f3 0x29fe0fb81b114fb 0x195611b814f0ca9 0x81c4258a5913e5)))))))) (q (q (q (q (q (q (q (w 0x81e53f81eb0416 0x296611b817914a1 0x534540c4db0975 0x2a1612d876e9507) (w 0x7ac1038a5914f9 0x226c11a420794fe 0x9740404a598296 0x81e035820714fb)) (q (w 0x1e5a534c1cb14d1 0x1c0a53fc331067a 0x1d82543c3f907f6 0x3bc0664a898152) (w 0x96c054876e9517 0x81e53e820f040e 0x212a529c07114a5 0x1d940864a8d8152))) (q (q (w 0xf52548c0a9151f 0xdc4d683c705ee 0x5a40b7860308fa 0x54c0ac896f02da) (w 0x7dc05580c102f2 0xec41d682bb0096 0x8620acc07d009a 0x4c41eac0f50796)) (q (w 0x41c03e81f7019a 0x8641a089ea935b 0x4240b689ad007a 0x5dc09d8131020e) (w 0x1f40fb811f054e 0x8243b7413b8576 0x1d9409d810d02ef 0x81c0ac825b1096)))) (q (q (q (w 0x12c0fb8131013a 0x1f402683b1075a 0x96c0bb8a908277 0x1f402581f70262) (w 0x41c0c883d482b3 0x274103817d02b2 0xeb402581f70262 0x1f4066813b009a)) (q (w 0x47c01b413b9096 0x26bc09141599286 0x250c08f884a8247 0x7dc098813b0246) (w 0x4ee03e804b009a 0x3d40bbc5870edd 0xbc03e80c9040e 0x19121a0c13b10d2))) (q (q (w 0x1dba1eac57b0662 0xa341ea87610796 0x13c1d683b10766 0x344014811f03ee) (w 0xd43ad807d0192 0x1916434802f0d5a 0xfd42d780990d39 0xc3416786970002)) (q (w 0x18f414c8291119e 0xcc42bd843b07aa 0x1dc426d84bc8533 0x10e422583f90ed2) (w 0x18f408682e108ea 0x233c10482811292 0x1dbc14682a70c26 0xa641d983af0a86))))) (q (q (q (q (w 0x43c09881790662 0x11543b681f70ec2 0x13c05880eb0ebe 0xd041a9836d06de) (w 0x1ab432289430ece 0x1d943b187090eb6 0x344014857b0eb2 0x21a401a802f0192)) (q (w 0x212c12d807d0276 0xecc14683d48277 0xc2a14cc3ad0762 0x27446342a7859a) (w 0x12f61b789428683 0x32a09dc13b0a2d 0x2a446344db8152 0x231e0bc82368c8b))) (q (q (w 0xeb24d6c1b103ee 0x97435541d383a6 0x1e4067802f135a 0x255a355c13b0152) (w 0x544056836d120a 0xeb42a88214920b 0x1e410381d30362 0x26cc07a49af8276)) (q (w 0xe4103890d0466 0x26bc027814b0d56 0x26be09d80a90276 0x30c0bc8a0514f9) (w 0x4ec4d7809f138e 0x4ea061c13b0c8a 0x9743a249af8c8a 0x22fc14c88c0938f)))) (q (q (q (w 0x56450242998052 0x8541e58298917f 0x1aac01c83ad117e 0x33c01a89af01a2) (w 0x81c03c813b0152 0x8540278236842b 0x30e09d80c30152 0x56210ac3630515)) (q (w 0x33c098812301d2 0x19140d88a0503a6 0x27ca091c07d0152 0x20a40d88655121a) (w 0x1f40548a050262 0x4ec06188290246 0x181c18840c3840e 0x101c3e141238af6))) (q (q (w 0x1cb209dca870de6 0xb2c34d41d38c4a 0xa541ea4299859e 0x181e0a888d287ab) (w 0x1ba2312c25d0d95 0x544261465584ba 0x1aae29388788d37 0x118c14284650d15)) (q (w 0x1b2e12e87568d17 0x1d4a43cc9211205 0x4ec47c48bf84ba 0xfc4027823291a7) (w 0xd3414548f9815e 0x5344f1434b8696 0xd3e143834e869b 0xc2a490c32f0871)))))) (q (q (q (q (q (w 0xc32450c39d1142 0x10a4166882d0c2e 0x278e16683e2935f 0x2072427c4c7109d) (w 0x1202162c2c50576 0x127c4b64a878932 0x2a46080814d12db 0x124e26a84930515)) (q (w 0x21b226ac2df0639 0x27a2436c0e303fe 0x17f2419c44b1066 0x81c04645fd86b2) (w 0x2a56161849e9527 0x2a5e37183b90fa1 0x1eba52ec07714b9 0xb343fc4a97952e))) (q (q (w 0x1b441dc87889533 0x1f2c1dc86dc9537 0x2a7e2298524953b 0x2a8609c813502fd) (w 0x2a8e14082e51015 0x1a52552c07711e5 0x9743a14aa7852a 0xfcc1f588d29553)) (q (w 0xa0414383d69557 0x15d61c7857487af 0x1cb202dc24f00b5 0x53440c472d884e) (w 0x18062148600955b 0x124a20dc25b0835 0x23ac2e4449388ce 0x182623086088b93)))) (q (q (q (w 0x24da475c42911e1 0x3742e248f181aa 0x21e605588788b8b 0x1332343c2810d0d) (w 0x108406d44cd88be 0x24de12d8a3e81b7 0x2282498c25b1261 0x97443648a18856)) (q (w 0x15612d805490db 0xb52319c4230c65 0x10944fa42d5879e 0x24862128920879f) (w 0x265a212c4250c1d 0x109c398460f8852 0x1a7e215869e8e63 0x269a2eec0350bb9))) (q (q (w 0x109c2fe4997831a 0x15604a80548bfb 0x13824d3c23f11c5 0xf9c17249f582de) (w 0x1a842a0851e85cb 0x2abe1f983ea947f 0x1b12558c2df0571 0x1bba559c79d0662)) (q (w 0x6a255ac6a50662 0x13c4a141a980ee 0x7ca55bc0c303e6 0x27411641cd839a) (w 0x1dc0da81f69573 0x2ade03e8ab69577 0x1774154caa30551 0x1204516849e8bbb))))) (q (q (q (q (w 0xf561ea86c2945b 0x432551c32f154d 0x28ec11641a98352 0xcc18f4a3b80ee) (w 0x2afe03880c8957b 0x1232560c1530975 0xfec538448d944e 0x29c603b80cc944f)) (q (w 0x2b0e35b83330f19 0x1392433c02f10cd 0x432562c4bb0042 0x296c2424ac78fc6) (w 0x1dc51e88c294b7 0x271647b89c49593 0x12ba565c11f0e49 0xcc45534acd859a))) (q (q (w 0x289e2bd8a26954f 0x148a567c0c303e5 0xe0c04745238a4e 0x20ea02cc05900a2) (w 0x5340bd438382a2 0xf6019803c95a3 0x12760bf849d063d 0x290203ac07503e5)) (q (w 0xd642864a418366 0x2b4e231810c8a1b 0x4ca0d3c1a70219 0xccc3cc4387870e) (w 0xff43e04ad58d82 0x57c0a34ad78e02 0x14c00f415f803a 0xfb200fc0b50166)))) (q (q (q (w 0x28c1174053814e 0x8be2ad86048147 0xeb41d882bb129d 0x2b140b984ba929f) (w 0x2b6e16483f095b3 0x69a56ec353155d 0x2b7e0f981f5023a 0x1a241f086ab0ac9)) (q (w 0x1aae41688310c6e 0x792570c07d11f9 0x29bc5694ae38346 0x8345694a6994d2) (w 0x7c456f4a6f8412 0x7c608e8481027a 0x1b22572c2510465 0xd43644ae792a2))) (q (q (w 0x2b9c0df83e712d2 0xe5c449894e87cf 0x25121cbc6d905f2 0x252c57383971126) (w 0x10f40df83e712fe 0x10f40df4397837e 0x1b4c1b6897687cf 0x10f61cb86d10856)) (q (w 0x257421e88930759 0x25dc215840b0da6 0x1b640df83970da2 0x10f601a849c872f) (w 0x1eca24ec84b0009 0xeb2449c78d059a 0x96c1a8496980c2 0x25de3e3810c86a3))))))) (q (q (q (q (q (q (w 0x12b23eac7d50219 0xdac50d497f8592 0x2b9e12d89e89437 0x2a022f5c25b0bd5) (w 0x151c4df4a81829e 0xe2c29f45479482 0x12ec27d8ad88717 0x88c00c814889f7)) (q (w 0x7ca0a4c25b0442 0x243a29fc1b5121e 0xb343f4490f808e 0x2906187830d052a) (w 0x2792574c1b30a41 0xbc3a449e5809e 0x258608389608e93 0x1ea2311c62307c5))) (q (q (w 0x112426284a30972 0x1a1c4d844a38592 0x1eac191832f0f12 0x9041c1875c8d0f) (w 0xffc26e4aeb8472 0x2bbe16f879e95db 0x2172435c24910d5 0x3943598af1805e)) (q (w 0x28640644af381a2 0x20ea57bc09f15eb 0x54425d8ac502ea 0x12b257dc72715f3) (w 0x5044bf4afd8282 0x25fe019817d063a 0x1bc257fc55b0cfd 0x8e406880dd15ee)))) (q (q (q (w 0x1a343ae826904de 0x2c06579872695ef 0x1ebc2c381bf0af9 0x2bec3ae4b038bee) (w 0x2c065808a66960b 0x1a0c5774b078f62 0x2c0c5838b0495df 0x16142bf85870f42)) (q (w 0x2c1622487a90f5e 0x20c43448a6b1499 0x24c40d084cc94d7 0x12ec4048141055e) (w 0x1c343ba84c50946 0x2b9c44387a10892 0x16143d58587037e 0x6863d7857f0f62))) (q (q (w 0x13c44e5846d0d01 0x1eb42e987890342 0x221c47b87a30eea 0x1a1c3d581bf15ce) (w 0x161c3d087a90f3e 0x11ac3d785850afe 0x6f40a441a18892 0x113c32785d10ab6)) (q (w 0x1a1c41c81a10a0a 0xfe420183ff0f3e 0x1e8c2be85a314d6 0x61c0df846b0e1a) (w 0x9ac57c875d0316 0x161c3d08af31606 0x1eac582872715d6 0x1ebc2bf87b10b0a))))) (q (q (q (q (w 0x24ea0d0c4490f52 0x17bc1208a670866 0x11b633389470d12 0x25fc0c88195115d) (w 0x11b43ae89650e4e 0xcbc19e87890d66 0x199c33089470646 0x6fc224883113d2)) (q (w 0x1ec426385870f42 0x1ebc2c287ab0afe 0x128e0d0844b0f5a 0x100c1ff81c50c11) (w 0x131c49d856304d6 0x100c1ff86048d0f 0xcd41bd8608960b 0x2c1452689dd1326))) (q (q (w 0x272c34382490ab6 0x20c42f786670d12 0xc8c4bf4687898e 0x2bfc296497f8f12) (w 0x2bcc3434aff838a 0x68422584a30e4e 0x6fc38687a30eea 0x15fc3d885870f42)) (q (w 0x6863d785850f56 0x112c3d685471549 0x1d743938af90f52 0x15fc0d0825b1552) (w 0x68622487af0b0a 0x1eba251c1411589 0x100c57646878b0e 0x2c040df866495db)))) (q (q (q (w 0x1d0a332c6870f42 0x19943ae4b019572 0x2c262c287ae960f 0x1ea42ab844915f2) (w 0x1b4a583c727160e 0x2c2e06880e31172 0x80c3a188f50da5 0x924125859903fa)) (q (w 0x1e8c57b81f904da 0x522369cb0b0e1a 0x2bcc13581bd0bce 0x1eac0c3855b0e4e) (w 0x161c2c281bf0f42 0x9042e8870d0f46 0x2c1c58187af0bcf 0x23d60d0844d0c9e))) (q (q (w 0x23d43ae8b0915f5 0x23d63d485570892 0x20c257dcb010de1 0x1ebc580c587037e) (w 0x2c0423687a0960f 0x23d43d78b0d8b0e 0x213c15b8838961f 0x7142ad8b050672)) (q (w 0x2bcc49d856304d6 0x2c040df87a10d12 0x1c343d187750b0e 0x1ebc588c727098e) (w 0x2c0c47a87ab161e 0x2bea587c75d0482 0x2c3a57dc0d101ba 0x2c441364b0f9612)))))) (q (q (q (q (w 0x16143d087ab1616 0x4040f84b138b0e 0x1eba0f8c11f145a 0x2c3c58188f51626) (w 0xce4096848c962b 0x1e8c57b894709e6 0x10e258bc4c70e1a 0x1e7a4bfc92112fe)) (q (w 0x25fc1f983f900a6 0x20ec0a084ad0592 0x60c0c687270d66 0x131c4f48661162e) (w 0x1eac31e86671616 0x161458081bf0f42 0x93437887af0b0e 0x2c5411c82490496))) (q (q (w 0x68447a8b03161e 0x25fe24a884c91eb 0x45a47ac8f51265 0x2a845164007800e) (w 0x153c39241178902 0x1c9c2a7c873023e 0x6843d384491552 0x7c4393493391ea)) (q (w 0x1e9c22487a51552 0x23d412d875d0342 0x296a0f8c4e71266 0x47c27f84fd087a) (w 0x1eac554872710e6 0x1e9c47a893303e2 0x238a0d0c4490342 0x15fc3d881bf15d6)))) (q (w 0x7c62c387a115e6 0x100c1ff832f1269 0x251c4e5801d07f2 0x23dc4d284ab1276) (w 0x17c42f9865d114e 0x131c1208a6708da 0x87b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(2,11677712446),(3,1324114368224616471),(7,133605361270971),(9,109962371203209),(13,8006855317922267128010),(15,25942769225118331704186684376394212782683042488326),(16,129207784546474),(21,100949106390483070995275783),(30,62871780364736984255660168),(31,133603280773274),(41,990912328102273181),(42,7159938205905548295119050396401693),(44,64382089098023535004270728),(45,990894734506721437),(46,73752592536779443454320793),(58,968375087236792473),(64,1490998),(69,1058460275534569670),(81,846779546229620893),(82,120960977617053),(97,14429921343),(99,87971467542670),(107,11843372707404541722672),(109,37782510941179011878223904),(127,14905419600110310195234),(138,2842945),(139,74962256293718159898493070),(144,1040455772025569454),(145,227808473316528056540720521230),(153,1135041812513849524),(157,1135026963334570077),(163,247605539200120032794440384522),(164,94911671576630870917136428),(170,1053945129088696474),(172,532377693099126095157727985807),(175,247610677466957843637991702562),(177,212523165492200682788326650029407069528578917757329434),(187,15101018170),(199,277328793864097631546246447120),(208,14362107990),(210,114859759342597480827494432),(211,8412557571359201657000),(212,1026921882392559784),(223,1835103),(225,10738704537),(227,1589804757080735776),(230,851281496925184150),(233,2332717293200714834256562932154390),(248,75264303204591842911305776),(259,12416393279),(266,1026938926702100680),(267,3449203),(275,3468267141473241481242),(278,12282232986),(279,2292159898610742275262896285294626),(303,11585118260682304167978),(306,123707340333210),(318,1711436585662906427),(319,1286297),(332,2028466291749516073564784185065478),(333,12027736550504451858438),(339,100949253964441708053258310),(340,70730646931632093518160014),(348,8412701699742960402574),(350,128107534688406),(352,8523422700980246069390),(354,1094503917571219657),(355,119308287082633),(361,12175256455500821782538),(362,136903627759817),(363,6775141880085588885621298107613254),(370,1053963822531436699),(376,1094503917571096746),(381,100949106390486919353589774),(382,8855446083207178027152),(384,9298240006267967594698),(385,133603280773277),(388,1085496717980852429),(393,614085967264501865862002835606),(395,9335146991469098057834),(416,14429716637),(417,1026944424327389391),(418,14698569870),(419,1026937277300465809),(421,1026944424327389329),(422,1085496717980590253),(423,8265100726655300206736),(424,11437499272096421175334),(429,1522266157846528083),(430,9334903784443359903912),(446,1026944424931295389),(449,129205234262191),(450,1121496924475826326),(451,1135041812513841332),(453,1135043461982658745),(457,12013797530),(459,121506236194840),(466,8412692696942356586638),(483,8707921672962785788108),(487,12322934001327489499150),(490,41208988791360285691491872234981818382),(491,1008925627905581208),(499,14832771167),(520,14698602656),(522,9335079442422691348680),(523,1026942225773822109),(525,1441184319908610073),(526,1058459725644292241),(530,4169401060405654708286),(542,170159960976382567133975082779223811031072),(550,194620672491619),(551,194621209395299),(553,15705358563),(554,16242229475),(555,16242262243),(582,259998239548003133278107533346),(583,1621357445551554600),(584,1121529911972421813),(585,8892398125847945208020),(589,1080992019110232232),(590,12483674206),(591,1117024664621220008),(593,9298240006267967209515),(600,10335928353),(606,1094501167718318230),(614,2535581007851665260734022372622370),(616,2515288693821595292415957181939756),(617,10335993889),(618,1058466322915647630),(621,12550668430),(622,14942313105852063088706),(623,1135039063399416012),(624,1080994218401956012),(625,1135037413930401964),(626,1135039063399170220),(637,1135036313881682090),(640,8634112156677162000526),(645,114852565067372739238002739),(646,13651113095330339184727),(648,1121523865060548665),(650,113811266068646),(651,12483739711),(652,136355885244595),(653,63140865383266934065693321275441217602),(657,1094498968359288949),(662,1675403390463148084),(663,1675407238955171892),(667,1139544311555875029),(670,120409141239986),(671,134156727550135),(672,1135043461982617780),(673,827009236169686802115452338255),(675,9298253512116429856951),(676,16376553698),(677,1843374),(679,1121523315976364207),(685,15089945614031377539106),(688,133605428519069),(692,9150688574425945243852),(698,134706416558269),(702,28991799358),(710,1751936541212622854),(711,8634058125027915120782),(712,1787965338231586822),(713,14315123789751604543522),(714,1823994135250550790),(715,8296332500252484433236495423520791),(716,15089887040847405711394),(717,8265118744350733107257),(718,3449143),(719,102816485294234),(720,2842939),(721,3547451),(722,309517654286876930768894509116),(724,13355924648406880313355),(728,3318043),(729,3350811),(731,3514653),(732,3547421),(733,14499591230488700059682),(734,262473513392650549699564290058),(735,14794739135668052885538),(736,14499591248083033849922),(737,3187043),(738,37782510954694209008173085),(739,3186983),(740,9298276039463033012434),(741,4280162592940142247998),(742,120960977658010),(744,3350827),(745,9298240006267967594703),(746,1058448728716075162),(747,3383607),(748,1053944579131490446),(749,139102919409821),(750,70730646931632093517963406),(752,3547447),(754,3383611),(755,67963272272135814244375005908905189425),(756,3416379),(757,423371354281492506),(758,136355885326525),(763,3547457),(764,3187015),(765,2028456387322359838346025126608906),(766,34760011924705551143452694),(767,114363102478407),(768,100949254004974105169363023),(769,127008023109787),(770,15052993570294320398402),(771,8670987648019868377263),(772,35365286459720864111280180),(773,63145348290970495287153816260730904605),(775,3948017612972844769342),(778,133605160050871),(779,3514703),(781,3187027),(782,113809990828177),(784,1121529913046376658),(785,1906774311216278323433512003518490),(786,819754099772031039),(788,3514711),(792,3468402267056396288026),(793,12618009843415447429145),(795,3514715),(797,11806195462790361382941),(800,13577312604388730871887),(802,14429937824),(803,16617155289764583561958767352223170594),(805,126457998663854),(808,100949475365906288218857546),(809,3481959),(810,100066027626524),(811,29319698112943136233275424),(812,1135041812513849533),(814,3383659),(815,3416427),(816,3481963),(817,14765744338),(818,7895769460784270630960),(820,100952795824878851417890895),(821,1035948325248549014),(822,14430150809),(823,74962256293719262833090758),(824,3383667),(825,3416435),(826,14020088509751536091181),(830,1121523315976560841),(832,3724368744495445259213762556098501381221564482),(833,12765709902292852490266),(834,37783101309054662612598832),(835,15101247574),(837,127008962691278),(838,1441220604195176496),(842,29319698144468883111936022),(843,247615514018881117783834509318),(844,4612122917624927993888),(845,1058470170803527855),(846,29319845736440270149648410),(847,284757342233196325944452268046),(848,133605831123122),(852,1067478470241165512),(853,4929066278123741773621262914387994),(869,138550679928895),(873,8296297874203106841439874941698096),(899,1094503917571219669),(914,12349530278),(918,12618090910408166268950),(920,34760011924706101771681818),(932,132502896590993),(1002,1035926881885814886),(1027,104575551798932480008347677),(1028,12322934001327489499206),(1029,113813011112078),(1030,136349106446385),(1031,1058466873409683663),(1032,118761685926041),(1033,10738581531),(1034,963865984279191577),(1035,1058449279075868826),(1036,1085463729074946190),(1037,8634058125577939419334),(1038,1094503917638443206),(1039,14698094734),(1040,15033401440),(1041,1058469069210779711),(1042,133605092802710),(1043,16980574304),(1044,12215238719),(1045,100615380738099),(1046,28723363902),(1047,27716730939),(1048,27716730942),(1049,34760565381074805980643366),(1050,103366643826845),(1051,1085463728604979342),(1052,3579091737048506679328),(1053,12617998506),(1054,2028448957264014187371642338213922),(1055,1080949679992578107),(1056,8486326530506415726742),(1057,16980066362),(1058,74962256293719262832951494),(1059,133605831139506),(1060,11843088949288446083110),(1061,12483674175),(1062,1044962122311000233),(1063,37783101309060161110409278),(1064,10738704526),(1065,1035945575932575886),(1066,1058448728514674830),(1067,8855419025868775497821),(1068,101167352135833),(1069,16644694159),(1070,1310862),(1071,12550873269),(1072,16308994235),(1073,1035927981598785678),(1074,1035941725963935914),(1075,123706803404945),(1076,118209782169742),(1077,15089999657227509891106),(1078,436900844592824345),(1079,2629947),(1080,7490080713748104462364),(1081,1044962122311065775),(1082,1139547611231568050),(1083,118208238665881),(1084,128657558978720),(1085,113811198836890),(1086,123705595478158),(1087,1441184870067208224),(1088,3514721),(1089,240188780772721977534689181728),(1090,123707608768654),(1091,3481935),(1092,3383643),(1093,240188780772735502628699062304),(1094,28186492990),(1095,1139531116141191322),(1096,119856364732494),(1097,8265123242997524987979),(1098,123154899664974),(1099,1008867895625097275),(1100,113813011087535),(1101,103915594293390),(1102,3449175),(1103,3383639),(1104,26599578134329822517215302),(1105,1040432131183337622),(1106,2892119),(1107,3416445),(1108,247605237042488134778759692312),(1109,114363102445743),(1110,113811266068650),(1111,963869287847886934),(1112,14315123807345938333762),(1113,1135006073687965820),(1114,103366643802285),(1115,10738679961),(1116,12550668441),(1117,133606032556210),(1118,120411020517526),(1119,133053121708095),(1120,123157516910655),(1121,113811198787734),(1122,1139547611231699122),(1123,6899884020519520125071),(1124,1094504467595583658),(1125,1094498968963571890),(1126,8670987648019868508330),(1127,3383631),(1128,2892111),(1129,1135030266030686301),(1130,128108541165735),(1131,3416411),(1132,76171292834334579537576138),(1133,1094503917571162290),(1134,1085494517078286505),(1135,1040432130981970062),(1136,138548934582331),(1137,423372453860212768),(1138,4612109390880442679325),(1139,138550143320125),(1140,8634085096041432768608),(1141,34760417753075723381891134),(1142,8670987641972487217325),(1143,10738647055),(1144,34760122461037210118594582),(1145,102816686727318),(1147,3481969),(1148,120410080772283),(1149,129206173802669),(1150,1040432681274695830),(1151,86321998798998),(1152,118208037339289),(1153,1053962723422486682),(1154,986406528444915883),(1155,103366643867802),(1156,113811735830682),(1157,10738704534),(1158,102816753819802),(1159,16376553623),(1160,16616688732438838669006218255830958086),(1161,13577312602188029493265),(1162,9298167940976341516444),(1163,136349642858551),(1164,129204025663563),(1165,125908511481958),(1166,120960977617083),(1167,76171182131347188388020378),(1168,12987016787981905813536),(1169,145657470096019569166547312004427082432546),(1170,96218677321870),(1171,16980295766),(1172,1058448728581857422),(1173,94904919870141509616984090),(1174,69823878784448976383066262),(1175,13355960682153647882282),(1176,563001634427650090),(1179,563001634427633696),(1180,131953073455153),(1181,14020088508102268911676),(1182,14765744330),(1183,15101288650),(1184,68917073721256414755258518),(1185,1035946125889749142),(1186,1013428127551529110),(1187,13577366650333239574576),(1188,3449191),(1189,14630510679),(1190,8412728729038447345864),(1191,8412710711340798935190),(1192,114363102478511),(1193,1094495670428696791),(1194,14698070158),(1195,14698602638),(1196,120410617782426),(1197,1080963428250878096),(1198,1026944424662982860),(1199,123709622010006),(1200,136351858401432),(1201,8412728725738905714838),(1202,1121529913046163637),(1203,1026944424931451080),(1204,118761685925911),(1205,1914089222441615402),(1206,614090803558139179633424580776),(1207,1035928531555958934),(1208,125908712800351),(1209,1040428282691272873),(1210,136354073264223),(1211,1008905284121591904),(1212,1094477526070509718),(1213,1094477526070542490),(1214,12349530290),(1215,1085494518957334697),(1216,1085494518957400233),(1217,119311374598343),(1218,106389641527148872540094481),(1219,1094495120471548054),(1220,1094498968963555482),(1221,15101026457),(1222,1058466322915647686),(1223,1094498968359362743),(1224,133056142303399),(1225,3579091739248066805792),(1226,16308961463),(1227,37783101309053011734274065),(1228,4612122917624525439038),(1229,1950092727538876448),(1230,127007620407462),(1231,1053963273782280396),(1232,11806479191216153165853),(1233,423372453860278304),(1234,13356005721448725102666),(1235,3468267141473107181597),(1236,8523422699330979070151),(1237,12550586510),(1238,6899906538516784529551),(1239,3948013103325701980174),(1240,76171182131347190535807180),(1241,1013413832088191132),(1242,127008090284239),(1243,1139539913509396685),(1244,84122707042446),(1245,13892788369),(1246,96218677100583),(1247,1099011914909311159),(1248,1008892086827352125),(1249,12282183822),(1250,1914160141344309296),(1251,119858981978175),(1252,120407261945998),(1253,13577312604388663763017),(1254,120407060521102),(1255,120960977641626),(1256,113812004118673),(1257,27918057534),(1258,37782510954694209008042013),(1259,1058466873409659034),(1260,101167352135835),(1261,4612208487667383910460),(1262,4612208495364099768382),(1263,1855551773738893372),(1264,111225787599529900205940815),(1265,104576031423286146071388186),(1266,14497276083),(1267,3468267139824309649430),(1268,28454928446),(1269,1121521666105204940),(1270,72543814259588907627249807),(1271,116010826260658),(1272,3579091739248066805785),(1273,98967724851368),(1274,1080994218401956011),(1275,123705394143382),(1276,3468267142023601274906),(1277,1094498968695120082),(1278,11806353090426855424025),(1279,120409074057386),(1280,14698152089),(1281,118209849516210),(1282,102816619479190),(1283,896344759033901351275193958474),(1284,120960977592525),(1285,1121523315976626377),(1286,623996742166823858302160109778),(1287,1094504467595583690),(1288,1040450275608436886),(1289,1139544311555596466),(1290,12322848430735546228806),(1291,6937420966373282454330931436748870),(1292,103366643630231),(1293,8966144560948835467414),(1294,120960977207450),(1295,916177787583101432530488442964),(1296,1085496717980950733),(1297,1135011021960085660),(1298,1630361895557636173),(1299,240187873930720264126225162266),(1300,1135011021960126620),(1301,8412557569709665771688),(1302,9150666051479267508390),(1303,76473524203656097062863002),(1304,986391685037965469),(1305,1135043461982617789),(1306,133603213525146),(1307,1139544311555645621),(1308,1855517135095595040),(1309,12349530272),(1310,12349530267),(1311,9298276039463032750258),(1312,6774904233074746505169469876854798),(1313,12550815914),(1314,8486322025807343861928),(1315,127008090284233),(1316,133605160050838),(1317,103366643630222),(1318,3579091739247529934880),(1319,1121523315976511686),(1320,12550611086),(1321,7933045809333962743950),(1322,14161281174),(1323,8486434611399444660374),(1324,842269349196808334),(1325,1040455773099507878),(1326,12282282144),(1327,1094503917571063974),(1328,1121521666105114777),(1329,11806479191216354689056),(1330,1094503917638443174),(1331,1441220604195110944),(1332,8375664084311025746090),(1333,2535581004225256826841403100635168),(1334,15237573616967099367498),(1335,1121521114201645228),(1336,12282232974),(1337,127008760971335),(1338,10738647067),(1339,133605831172274),(1340,139100771688618),(1341,1094478076094898330),(1342,1491007),(1343,1080977166776803345),(1344,1139539913509134509),(1345,1139539913509036205),(1346,16644522047),(1347,1121523315976249510),(1348,123155704971322),(1349,123705327009934),(1350,11678212159),(1351,837768498281513018),(1352,5030631863957386563715866889134251),(1353,7969714099905612644415),(1354,1117024664621293736),(1355,1117015867252736089),(1356,9298212923638247186507),(1357,7896134288640320413774),(1358,8634085116382599127127),(1359,1094503367748239538),(1360,128104850071694),(1361,279805582297415733729370046486),(1362,12550865079),(1363,255044967790932804960025493521),(1364,117659958689855),(1365,9298167934925336166493),(1366,1085496714558021774),(1367,120410617364573),(1368,8670996655768945770638),(1369,9298086833846011830353),(1370,7600761199081552486428),(1371,1035946125621125183),(1372,12282232989),(1373,16308953254),(1374,936862535235526801),(1375,100616052621465),(1376,8707921672960638042284),(1377,8265069165717538734161),(1378,9298240006267967209642),(1379,136351522848936),(1380,113811803005103),(1381,127005942538415),(1382,13355924648408021327914),(1383,968374537145204799),(1384,1058442681200779430),(1385,124806650757288),(1386,8929151952371149840465),(1387,1117012564825317469),(1388,9298240006267967250602),(1389,120410617364555),(1390,120406858768467),(1391,69823878640316744065187990),(1392,1040449723772100783),(1393,93695994050526330485137430),(1394,1139513522210095258),(1395,28454928443),(1396,1099011913835569335),(1398,122408351372412926619615298),(1399,57493877713855375860888194889378512922),(1400,11745362065),(1401,963866534034980897),(1402,103366643679386),(1403,792346307286115673470690328624),(1404,9298240006267967332527),(1405,963823652343037985),(1406,1630397080600928330),(1407,289712427748052568062283882530),(1408,27718000702),(1410,123315045737123898500644930),(1411,227063513137214),(1412,16174989398),(1413,963873131104747553),(1414,5050849867429181387370785753489456),(1416,53174170681264064097539653196967280689),(1417,6490987631992529649715031459741756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c245801d028d 0x13cc4d284ab0492 0x17bc333866104da 0x10f4263883113d2) (w 0x7c43d4854f0f4e 0x6fc3d087b115e6 0x1e8c3ba85870afe 0x763d781a10e1a)) (q (w 0x139c57c89370eb9 0x2bcc2bf87b1037e 0x1ec20a3c5870f42 0x57a0f8c57f161a) (w 0x269425581fd03f6 0x17bc3308af704da 0x1c343d1883113d2 0x1ea40f884c70342))) (q (q (w 0x1e843d88af3028e 0x1d0c2c3857f037e 0x264a00ec01d0f5e 0x2bb426e82050776) (w 0x92c2dd80ff0bc6 0xad419a812d0492 0x13cc27a8af704da 0x27a441888f70bde)) (q (w 0x6fc38687a30eea 0x51e2c387a115f6 0x264a0f8c0a713ad 0x2bb426e89dd06f6) (w 0x92c19a833901fe 0x2c4c4a381fd03f6 0x17bc3338b0b15ee 0x2c040df87a10eba)))) (q (q (q (w 0x1e8c3ba8587161a 0xa2a102c4c70e1a 0x74393424b86ca 0x281402285d4803b) (w 0x7c4378443d8362 0xfcc1fc84070f3e 0x1acc01984d483e3 0xc8c197833d0f12)) (q (w 0x13f60a68a6e88db 0x2c143c482af05ad 0x10e41fc840303e2 0x1ea43d187750876) (w 0x244577454f8c1a 0x16ee16484b7046a 0x172a2f1c6650f61 0x2c14294899306e6))) (q (q (w 0x153c19a83390c0a 0x27a458586d3110e 0x1e8c3ba81bf0f42 0x11443d686870342) (w 0x2c1c31e85ef003a 0x1ea42f1875d0f62 0x13d42af84388a9f 0x16ec2ff846e8be3)) (q (w 0x146c32988d709d2 0x1e8c3ba89e913a6 0xce419a83230342 0x10dc197878903e2) (w 0x17c4197878903e2 0x1e84585826d0472 0x14143d78587037e 0x1d742a787a708aa))))) (q (q (q (q (w 0x17bc00e87b10bc6 0x2c1c34486670c7a 0x51a00ec9270f52 0x15fc3d884c7040a) (w 0x1eb200ec01d0f5e 0x287c20e880f0496 0x13c416b85590f12 0xaac41c82b7055e)) (q (w 0x1814306861f08da 0x100c1ff85e70f3e 0x17dc33983f307f2 0x274c53588f7110e) (w 0x1dd41208ae70afa 0x1acc0d087a50f46 0x15fc3d881bf031a 0x1c9c2c387a115e6))) (q (q (w 0x5f20a3c7a9003a 0x1d740a881f1805e 0x1acc3938183028e 0x51e3d4801d031a) (w 0x1342102c02f0195 0x51c3d7424b85e6 0x924120815e828f 0x198458889a50956)) (q (w 0x131c58089e90bde 0x161c2bf81bf0f62 0x62c0d0870d0f46 0x293200ec147003a) (w 0x743d7414787f6 0x57e33084aa803b 0x1eaa0d0c3f90871 0x281200ec01d1612)))) (q (q (q (w 0x11b608f82ab80ee 0x2162268c07712f1 0x6c411b454f840e 0x16ee0bc89aa8ab3) (w 0x1d74521807703ee 0x743938aa904b6 0x96c3ae8aa90362 0x46c543401d803a)) (q (w 0x2b9a2f3c4510bc7 0x230a2f8c4c702be 0xc8c4a845ff8122 0x1a1e04880ce8ccb) (w 0x12962b384a507c5 0x682205c40b1411 0xcd411741a1867a 0x1b4e1fd88068d67))) (q (q (w 0x164a297c3770a5d 0x96c49545c78b8e 0x1d0e2f785e50e1b 0xbf640582fd0639) (w 0x123a0a3c25b028d 0x123e23884750562 0x11d23d2c44f08e1 0x17bc1344807889e)) (q (w 0x143c297851284d3 0x170c33f844d0a5f 0xefa407c5930b32 0x12fa1dfc5c10c5e) (w 0x144a0b9c16902e6 0x197c25745c18896 0x29da317c44b13a6 0x4643924859836a)))))) (q (q (q (q (q (w 0x20a6414800491eb 0x249e40283f90f81 0x24ae21c83310f35 0x8cc11b816b04b1) (w 0x9cc13b83a29267 0x7f40c4826e926b 0x275e12686ee92f3 0xa3c1db83290d29)) (q (w 0x1a5649586c2851f 0x24ae38084071009 0xcbc35f4a098d2a 0x120a50fca7f0d62) (w 0xfe44ed4a438932 0x29ae0c8817c93b7 0x245c3aa4a778296 0x65408c817e94ff))) (q (q (w 0xed4202883c950f 0xfe435a4aa9876e 0x9343ff4aeb8d8a 0x10043024aef8dfa) (w 0x6742f54401880a 0x235c17483e2880b 0xba61fb89d3149a 0x1822579c86b1609)) (q (w 0x68c2f54af7856a 0x16442d6809895f7 0x37407286a48b5b 0x2c0e14a84749603) (w 0x2c1e3ca84c70f2d 0x2c261db83291071 0x144a585c0dd0ddd 0x269a586c1a306b2)))) (q (q (q (w 0x1e0441e49a781ba 0x1eea41ec7170fb6 0x79a587c7f907f2 0x25c2ca4b1180c2) (w 0xfbe1f983ee812f 0x1b7a0b4c1690219 0x1f740864b1381c6 0x2c5e14a87ea962b)) (q (w 0x1e7258cc6b90219 0x1bf258dc6ef080e 0x201258ec7ff080e 0x1ec234ac69507f2) (w 0x1ff258fc6e50772 0x2c8621c879b065e 0x20e2591c3b90db5 0x1a543e04b25865e))) (q (q (w 0x2c9e14383d88d2b 0x246c3378a471089 0xf62337c46b0546 0xf661d683b10576) (w 0x2772523c33d128d 0x1bdc08649dd898e 0x2acc2038ab49653 0x1b7c1dc87aa9567)) (q (w 0x1a9419e86fc956b 0x2a7654e87a89657 0x1d7636683b90eb9 0x1bc636383b90de1) (w 0x8b2596c603006d 0x2cb40664b2f8156 0xb92596c07d0192 0x1f456742e585f2))))) (q (q (q (q (w 0x88e12d822285f3 0x882112c25b0449 0x10ac17d422184b6 0xa9e21482a685f7) (w 0x682369c4210da5 0x9744bc41a18842 0x7360e881cc92f3 0x188a246c45d0919)) (q (w 0x117c125462384b6 0x89e12d82268497 0x2442213c4271481 0x96c4fc491181f6) (w 0x74e21081d293f3 0x2822305c25b0c15 0x34c00f44238846 0x2826228851c803f))) (q (q (w 0x278a520c25b15c5 0x10844ed44298852 0x276e198830c8843 0xd3a4f1c33105f5) (w 0x5bc086434f8506 0x2b8e26387ca959f 0x1e343d988930d3d 0x2cc604a87028d3f)) (q (w 0x2cce3af83fd0dd5 0x1cb459ac2950f71 0xccc17d4b378742 0x24d649a87749673) (w 0x2baa59dc1b105f1 0x5041124b3d867a 0xfec3e04b3f82fa 0x2d0e0618a3a9683)))) (q (q (q (w 0x22f25a2c0451431 0x3a41164b4780f6 0x2d2e1038aa49693 0x13325a6c0ed1171) (w 0x26e2266c7150efe 0x13c0fb49b9805e 0x6c44208a04969f 0x2d4601780f49083)) (q (w 0xfaa5a9c1510ab1 0xb1c0444b558832 0x234417d42c7811a 0x2cfe2d18b3e96af) (w 0x1e6c014802f07a9 0x81c46180cf152e 0x2cec55280770f5e 0x7e455243d5885a))) (q (q (w 0x17bc483823904d6 0x1fbc5acc3d51062 0x6f41174b5b8e72 0xba42f5833906e6) (w 0x51c369826b1326 0x8fc1fd89a7012a 0x20b431b88310bde 0x242439c422f84b6)) (q (w 0x1a5c00183a285d3 0x194449083b507ba 0x2c94584829505f6 0x1f04174879b065e) (w 0x18f43d787e10e36 0x20b431486171062 0x1fbc5ad876f04b6 0xa440f43738ffa))))))) (q (q (q (q (q (q (w 0xcbc59282fb152e 0x185c1b982e90f36 0x1fbc21687af105a 0x2d6c3b7825b0ffa) (w 0x2c941d9854286e7 0x185c484879b065e 0x96c1b9807b105a 0x1ff439c8b5b0ede)) (q (w 0x1c02584c0a906e7 0x1e1438d822f013a 0x1ff43e0876f0fc2 0xdcc0558b0906e6) (w 0x37455c870086e7 0x2afa1b9c37301a2 0xd642e04b0981ce 0x2d6e11c89068b83))) (q (q (w 0x2d760cb811902f5 0x722e6c3f30b99 0x13c4f74b5f968e 0xaec15f808e93df) (w 0x12c02685248577 0x39407186a2857f 0x8b6068822c96c3 0x20b4166861713b5)) (q (w 0xf565a983d50fee 0xac18782af0d2d 0x20e430b83f513b6 0x1dbc12d882d149a) (w 0x1fbc3f0871b07aa 0xbc3cd86c30662 0x33c01487391212 0xf5611687c100ee)))) (q (q (q (w 0x2d7a5acc22d16b1 0x20e430b83b305f6 0x2d643b7825b105a 0x1fbc01483d5045a) (w 0x33c01786c30662 0x1ce4484879b00ee 0x2d6607580cc87ab 0x6fa437c86f0449)) (q (w 0x4dc5154b5f8b06 0x725b1c17f0302 0x6d44234b659296 0x2d9e22281be908f) (w 0x8564a282151281 0x1e6a4a0c0ab139d 0x19aa215c7af0856 0x192c1f5466b80fa))) (q (q (w 0x2cba325c0ab1212 0x192e0df864b087e 0x161c325866b0856 0x25165b2864b837e) (w 0x24244af89e512dd 0x46452b49cf80fa 0xeb44b781f70886 0x6fc4e7804d0096)) (q (w 0x25d24a2c94500fa 0x273e0df896f8b0e 0xba2325c64b128a 0x2d940df85870156) (w 0x6fc2c3842a85d3 0x1ec41242e985d2 0x21124a2c457104b 0x257404589450b12))))) (q (q (q (q (w 0xa8c4da83cb0792 0x192c23581bf1236 0xdb448e408b85d2 0x211616e893c8797) (w 0x1f40df895f168d 0x25bc17489458156 0x2972045c1bf0116 0x11041a58b2d023e)) (q (w 0x192c04581bf0786 0x1114045434b92e2 0x25141a583ad14aa 0x258a1a5c1bf00fa) (w 0xd2c19f891b0546 0x192c23581bf00fa 0x2572045c2e90116 0x6c1f442e985b2))) (q (q (w 0x114c1b885c88037 0xf0e26384cc8697 0x8a1f4c0d90d45 0x8e25f830502da) (w 0x25d40df84430821 0x35e19980d682db 0x253205fc0bf07d5 0x3bc04684470722)) (q (w 0x6fc0fc8a7f00e6 0x35a046c7e30116 0x1c0436189a1031a 0x34407580f10ffa) (w 0x6fc2bd84470b12 0x2d7c402808d12ce 0x6fc3cd87e30fee 0xb7401140d782da)))) (q (q (q (w 0x2fe05f83ac8047 0xe46223830586da 0xa2c2f989c50045 0xd7c4d0818d0666) (w 0x2fc3fe87010d86 0x162406880eb01e2 0x1f8c0df857b088e 0x259c5af8805011a)) (q (w 0x6fc06b879b0fc6 0x2954408402382da 0x8c4ba408d80e6 0x250414540238856) (w 0x35406f86a4817f 0x3bc53f89a081af 0x22c0df857b01a2 0x230c054850082db))) (q (q (w 0x22c01a88ab074e 0x110603c8a48874f 0x1c0436189970ff9 0x11163e088050fee) (w 0x3ac07780f1122e 0x22c04085890b06 0x180c4af44cd837e 0x152a280c1bf00f2)) (q (w 0x8c2208501074e 0xb9418e4501837e 0xc422242e58196 0xdf404682e5122e) (w 0x22c0408583088e 0x6fc2c48023099a 0xdf61f486c685cb 0xfa635f80df0dbd)))))) (q (q (q (q (q (w 0x19bc17283a70e71 0x1624011850108ae 0x852172c7e3037e 0x254416d821580f2) (w 0x8540df43a7837e 0xe9e1d38738842b 0xb9601182e50fc6 0x6fc17289670721)) (q (w 0xe44174801a8723 0x6fc17287e312ce 0x30418e401b8046 0xdc433140c187da) (w 0x259c20580be85cb 0x744a58023037e 0x206a00dc7e30036 0xa0400e829d074e))) (q (q (w 0x25d44a5801b050a 0x8c21f83048047 0x10440df801b0792 0xa1621580bf8046) (w 0xb92174c24d1275 0xc1601181bf087e 0x22c14f88ab0241 0x17ba1c8c2850036)) (q (w 0x1ff40b6844b14da 0x200438087ef0fee 0xc1422b8391100a 0x10fc06082c905be) (w 0xa1401185830b12 0x1cca060c1bf01d6 0x112439a873b134a 0x17bc32e840d0592)))) (q (q (q (w 0x103c1cb80d704de 0xdc41f585891272 0x26341c8831b0156 0xc7c01888ab037e) (w 0x29fc142801b053e 0x5b6011857b0116 0xc160608a010045 0xa0c1a5416d82da)) (q (w 0x6e0b680230036 0x6fc00d82df127d 0x8a00dc2850046 0x103400d416d85ca) (w 0x6e01181bf02da 0x1dbc056885b0195 0x2004380806511e2 0xa1404587af0eaa))) (q (q (w 0x103c00d80c1017e 0x6e1cb8023037e 0x8c00d80ab1439 0x6fc2c383050182) (w 0x232011c3e70037 0x2d9c00d408b879a 0x6c19f8214811b 0x743f189cf037e)) (q (w 0x2fe0df85871296 0x236215808d0822 0x6fc00d89410685 0x23401180bf0fc6) (w 0x1200dc1bf0b0e 0x8e00d818302fa 0x1baa046c0d706f9 0x1f0a05fc6cd01aa))))) (q (q (q (q (w 0x39435a40c19662 0x5b612d8a6281af 0x1aaa0dfc0e30db9 0x85600d825b080a) (w 0x2d8436b80df0d6d 0x91c04a8214850b 0x1d61078074842b 0x204a182cae30f99)) (q (w 0xcbc3de433f805e 0x6fc3e543438f16 0xd2e06e86f2837f 0x2c2c21280dd0df9) (w 0x9ba1bec01b1326 0xcbc589439194fe 0xe9e00d8828872f 0xf2600d8a7f1345))) (q (q (w 0x12721f3c9d70f39 0x6b451544058036 0x102e2c2876e835b 0x6b611a81ad0465) (w 0x1fca206c1b702a9 0x2c1c2554411865e 0x290a215c79d0f2a 0xb3420844458236)) (q (w 0x104600d8311061e 0x12223c3050fa5 0x8e441d40058036 0x151429f449d84d6) (w 0x1b62266c6150aa2 0x3743e6450190ee 0x95c181454b8dfa 0x15ee00d86308aa3)))) (q (q (q (w 0x180e0648b51019d 0x10ea1cec01b0739 0x6c21b443b8036 0xf8e00d83e2886f) (w 0xf7a1f0c01b07c1 0x6c21c43df8036 0x10d600d84348873 0xe8a1d0c01b0741)) (q (w 0x6c1cf43a38036 0xf9600d83e4873f 0xc3a186c01b0619 0x6c185430f8036) (w 0xc4600d83108617 0x169230ac01b11c9 0x6c4c945a58036 0x192e00d88828c63))) (q (q (w 0x279a355c01b1309 0x6c41847338036 0x15f600d857c9027 0x274a40dc01b1119) (w 0x6c41648298036 0x20c600d89e8905b 0x165a16bc01b05ad 0x6c11345978036)) (q (w 0x216e00d8a16844f 0xaa305c01b0c15 0x6c50a402b8036 0x150e00d854290ef) (w 0x20ba340c01b0d01 0x6c49b482f8036 0x20e600d88389107 0x1712446c01b1261)))))))) (q (q (q (q (q (q (q (w 0x6c42745c58036 0x20ce00d8832909f 0x27c22e5c01b0b95 0x6c43648e58036) (w 0x23c600d8a4c90db 0x188a2f5c01b0bd5 0x6c57346238036 0x17c600d85f09263)) (q (w 0x1a12252c01b0949 0x6c47146858036 0x51e00d814691c7 0x27e2317c01b0c5d) (w 0x6c59049378036 0x250600d89a6927f 0x27724a2c01b15f5 0x6c59b494b8036))) (q (q (w 0x257600d89da929b 0x275234ac01b0d29 0x6c49a49638036 0xdce00d8372926b) (w 0x8ba4b3c01b1649 0x6c445422f8036 0x6e00d83d49117 0x121eac6371059)) (q (w 0xe824b7c02902fa 0x14d408649718c52 0x5fc00249758a92 0x188e04a8622930b) (w 0x1ea246ac8d502f5 0x26d2213c2cd084e 0x26e400247a993d6 0x264e2c287fa931b)))) (q (q (q (w 0xeee1dd83bd0c09 0x3321dec28d061d 0x2b2c002499780f2 0x13d24d1c26b03f2) (w 0x18f4333843905e6 0xfdc21c42f3866a 0x73c1c343f7864a 0x15542bf81f3075a)) (q (w 0xe1e1f9893a839f 0x1b0215ec2bd0935 0x220421b449b831a 0x6c405149a78bea) (w 0x271646884388147 0x273e04f80e90191 0x1bfa096c12d0919 0x1ac06880dd1216))) (q (q (w 0x12fa485c0e30dc2 0x11406642ff85fe 0x1f3c2c3880093a7 0x17ba485c90b13ab) (w 0x229c41449d79026 0x9a6409826893b7 0x24924eecaf10009 0x234418749e582a2)) (q (w 0x2b124f3c32f0876 0xfe41ef49e98b0a 0x163e2c7832093e3 0xe1a4fcc0491205) (w 0x94c05143878472 0x285620782588147 0x281250bc15110c5 0x5ac2ac411d823a))))) (q (q (q (q (w 0x7ca2acc0ad120e 0x23444ae4a2b841a 0x48a468c3310872 0x135c48f4a43859a) (w 0xd642bd44d78976 0x29361ac83e49493 0x1252ac1510009 0x2ab40864a57806a)) (q (w 0x84c108810c94c7 0x60c45689388423 0x29b60d1876a9273 0x12556c8c30009) (w 0x542c641998332 0x2b8e0c28598802b 0xf8251cc8131471 0x218c0024ae786b2))) (q (q (w 0x2bee1ac83a295e3 0x2c2e3b0863b0de9 0x1272590c2171035 0x23dc418449d82a2) (w 0x2cb60c684f4964b 0x29aa10ac3fd0429 0x109c1864a6b829a 0x266e4cd857c884f)) (q (w 0x20c2598c2df07e1 0x1984418496b92d6 0x131c40989de966f 0xa41de848293bf) (w 0x46c4b981810272 0xc7c16c89a8877b 0x10e216cc347063a 0xcbc21d49a9867a)))) (q (q (q (w 0x291e0c68a46968f 0x20b2247c1dd091d 0xb344b54b518c2e 0x2d7e1fc88f092d7) (w 0x2d86129824f0219 0x191a5b2c9db0acd 0x18c429484cb0992 0x1a242b2856711e2)) (q (w 0xedc30244c99026 0x2d443004647876a 0xcac193860496cf 0xcae1dc843a864f) (w 0x7a5b4c40711e1 0xff412682710406 0x36411f88e28407 0x25c64b8882c96d7))) (q (q (w 0x1f325b2c24116c9 0x47c2bf858306e6 0x2c540e881f296db 0x69e08c87dd034e) (w 0x14ac3e68aab0991 0x144c287858706a6 0x7e40f9819d0ffa 0x17dc238826b0256)) (q (w 0x15f430a8949042e 0x1e043f9844b1036 0x1fac08787db0e2e 0x1fec37e82390ffe) (w 0x36443386be8993 0x290a5b7c6fd0a96 0x1ef414a83fd06b2 0x1eac01485590f2e)))))) (q (q (q (q (q (w 0x132459d80cf1186 0x115425d87f316de 0x1bf4054897b0ff6 0x69c0ba816b04a6) (w 0x2db43ff811f0fd6 0x8c40258907034f 0x1ff20d3c1a70296 0x69c58a88f30412)) (q (w 0x69e03b8a050232 0xe74118c6291059 0x156659b84ae8993 0x12479c1f91471) (w 0x178c3e44a438baa 0x16c3e7810d0896 0xfcc5558449121e 0x277c49d84ab0a4e))) (q (q (w 0x55411c816b0282 0x11c3e38233046e 0x1f342bf8049008a 0x20a445388310cc2) (w 0x161441083050f96 0x7fc03586d680b7 0x243c3e78a41060b 0x18412089df0a4e)) (q (w 0x23042be85e10f9a 0x161441087cb03b6 0x1adc07986d6966f 0x9ac0c68aab03fe) (w 0x8e4068826d1276 0x2cdc3b0823300b6 0x12402280470f96 0x16143e688210afe)))) (q (q (q (w 0x20a4453857d0bee 0x1202dc1db1182 0x11c11b85d51046 0x81400240f3808a) (w 0x3440c686b71047 0x114182826b0d1a 0x208412085850f9a 0x1d8412d857d0bee)) (q (w 0x1dc3a340f381e6 0xc12079c0f3060b 0x16e3e880f300b6 0x3ce585823f10dd) (w 0x25ca113c1a3044d 0x12a43bf4305832e 0x14b2254c27504f2 0x9045b2856306fe))) (q (q (w 0x202a410c8130d12 0x27c11a486f85be 0x115430348c184ae 0x5440ca803312e6) (w 0x95c41a4b0b93ca 0x26160c18984906b 0x2cde3e983cf0f39 0x24561f6891507e1)) (q (w 0x1a125b6c1930219 0x17043c44b6f865e 0x1e2c3cc87950f26 0x23a647487c88f13) (w 0xe7a5b8c3b90d45 0x206c44e863115ba 0x2b7614a8afa873f 0xbfa25fc14f097d))))) (q (q (q (q (w 0x205439542ff85ee 0x2ad43e648158d92 0x2dce1fd88f095f7 0x2b0e50f8ac30f99) (w 0x2a6a5bac1510975 0x4325bbcafb065e 0x1d825bcc131121a 0x47c52d4b7b8b0e)) (q (w 0xd44e9887a96fb 0x2dfe515873893a7 0x4325c0c0770e3d 0x73411b816b16fe) (w 0x1c845c089070362 0x2a3438f872f04b6 0x26ac0bb41cd84ba 0x29f401a825b00ee))) (q (q (w 0x1dc53e471f839a 0x2a3604e88c28e43 0x2a3407a82071591 0x29f43908035019a) (w 0x1d7238fc71f039a 0x1d7c0258a2705f2 0x26ac0558a890dd6 0xb24390c09104b6)) (q (w 0xd446180cd01a2 0x26e4433803b12a2 0x1dc01a80cd01d2 0xb2417c8852944f) (w 0x5fc08f87210096 0x33406880e9144e 0x1dc46188671372 0x29f40e680350e3e)))) (q (q (q (w 0x96c054875a85f3 0x73238fc0cf05f2 0xbe412d875b118e 0x1c7c05481b103ee) (w 0x29f412d82f90eb6 0xc7a0e6ca7d00ee 0x1217bc32105ee 0xa8c41242f9839a)) (q (w 0x14fc5bc81f68e3f 0x25ec0b581b3121e 0x14fe574804d14f6 0x22ea390c6531061) (w 0x5ac5bc882595a6 0x74409881b312f6 0x147c2b6854683a3 0x2a40e845478366))) (q (q (w 0x22ee0d981f703e6 0x22ec45ac8b50009 0x118c29f81d515a6 0x6cc0fb81f30262) (w 0x151c15f8a7a8a7f 0x1dc0d981f30a7e 0x74453d453f839a 0x7460d981f303ee)) (q (w 0x13864fa8a7909c1 0x4322a3c467159d 0x95c5184825904a 0xd761ae84049177) (w 0x732463c09d1691 0x23440e641238246 0x18ee12d863a92f7 0x7324a0c25b1281))))))) (q (q (q (q (q (q (w 0x3e42de49f59546 0x289e12d8b6a8b7b 0x137a518c25b16c9 0xd42ee44df89c2) (w 0x8be06e822e89c3 0x135a101c0d50405 0x5d427144d782a2 0x29e605088fe8bbb)) (q (w 0x29ee12a825115a5 0xc72546c5830f8d 0x19d2354c80b0d52 0x2cd43cf4245848a) (w 0x1bd2213c427061e 0x1f4c3b087b3042a 0x2c7c5b486f0842b 0x2d4459c46759072))) (q (q (w 0x20e455986308f3f 0x2a8e1dc86569017 0xee458f83f90da9 0xe561ca843b0872) (w 0x25ca559c4e5078d 0x1492567c84d0272 0x1f0a574c36f036e 0x111c4b54a999532)) (q (w 0x2cd63d9878d0f96 0x1e743ff8a99166d 0x2ce64b387fc966f 0x238a5a4c8811059) (w 0xfe43ce4b65831a 0x1bac126877096d7 0x2dac3c54b7f91c2 0x2db60cb8b6c96d7)))) (q (q (q (w 0x130a5c0c2950739 0x228a2a3c4b90a8e 0x112422a8513033a 0x20c43d4b838a0a) (w 0x2c5c3cb40839186 0x10dc1cb8434962f 0x1bd406c86b6872f 0xcbc3b54b859602)) (q (w 0xbac13a8680970f 0x12c43a42eb8616 0x22945c04b89809a 0x39c4e448a5968e) (w 0x10ec1948b049717 0x5742de4b8d886e 0x57611182210032 0x58a501c1f91405))) (q (q (w 0x17842be41638566 0x24ee4ed893a971f 0x6d41b7871f153d 0x2a7e2d0870c8e3f) (w 0x17525c8cb750009 0xf542144b93836e 0x2e5e166830c972b 0x2cb25ccc1ff0da9)) (q (w 0x17043f54b9b8666 0x1eac3fd87bd0fe6 0xbe618382f8973b 0x2ce63cd8b390fa1) (w 0x1b0a413c0dd104d 0x20ca5cfc7d101ca 0x1ebc0878801052a 0x7e450181ef132a))))) (q (q (q (q (w 0x3a43614a0380ee 0x114415f4ba18e02 0xd861b089fa9747 0x27ee371891713f9) (w 0x2e9636380dd0dad 0x1d9a5d3c0d50de9 0x26e25d4c7690896 0x8c41d14bab80d6)) (q (w 0x43c5c781e8975b 0x2ebe0198004971f 0x9341018189003d 0xb14145401f87fa) (w 0x105c05241898e0e 0x38441c40a586ce 0x23a450340e18662 0x1e8a101c7cd0f96))) (q (q (w 0x116c3da87df0a1a 0x185437942c588c2 0x742286ca4d0f86 0x18564c7804d0092) (w 0x1c1e02480451661 0x2dfa17cc03305f1 0x1e8e1358239116a 0x2a449947b593ae)) (q (w 0x1ed412d86eb0362 0x8343638b2901c6 0x1ed60fc820f0412 0x96c32a8aa50dd5) (w 0x23c42768a30916b 0x161c37a898f9106 0x22d438185850dfa 0x8b42bf8aa50dd6)))) (q (q (q (w 0x27bc2bf85871556 0x220c38149d7947a 0xf4445e4a078afe 0x24458880ce917b) (w 0x17bc2eb85e5044a 0x3b436381ff04d6 0x5f4087814110ba 0x14352802f02fe)) (q (w 0x161437e8183031a 0x9044eb86e9116a 0x1796503857f0e06 0x277606889dd1709) (w 0x179645a85870bca 0x34407188b91749 0x9ac55589a69173 0x8e43788049134f))) (q (q (w 0x15fc57a86450192 0x161c37a88b90152 0x12411c89a6940f 0x180c00249a7968a) (w 0x15fc37889a7149b 0x7fc37a88b90152 0x22d44eb86e90d8e 0x1e452646c78b0e)) (q (w 0x161c05488b50d8e 0x13c55588f08d8f 0x63434286fb1486 0x1b1c5a686a51656) (w 0x161c37a80a91172 0x15fc38185850dfa 0x17962f286eb116a 0x1b1e2ea8a23102d)))))) (q (q (q (q (q (w 0x1bd42bf87b50ca9 0x1bba32ac5e50b0e 0x220449084390cca 0x1bd42bf87a30bea) (w 0x7e42c286fd0b0e 0x1bd445c86550bca 0x3d450346658b0e 0x84c0988b63005e)) (q (w 0x7e42c386f71652 0x217c109c6550bca 0x195400285e50cca 0x2cac5d7831c8ccb) (w 0x248421c86ef0646 0x1bd413585f51102 0x7e42c286fd0b0e 0x19945bf86550bca))) (q (q (w 0x161c32a89dd0afe 0x15fc49e813a8beb 0x17d41f985870dea 0x1bcc1ea86828beb) (w 0xc452386a48ccb 0xa41e786ef10e2 0x79437440318592 0xc406780610362)) (q (w 0x1bcc0568933033a 0x233c44488f70d06 0x1bd42f785f30bae 0x1c0c2c286fd0b0e) (w 0xb242f281f90afe 0x84c00240318bea 0x7e42bf80310f46 0x2b433240318bca)))) (q (q (q (w 0x161c37a8031121a 0xb242f2857f0e06 0x22e437a40318bea 0x234435242138b0e) (w 0x14461802f0dde 0x11c55580cf0052 0xb242c386f5009e 0x24342bf89330bea)) (q (w 0x195410980310122 0x7e44cd40318bca 0x96c2bf8b7f0bca 0x161c4ee80310dd6) (w 0xc601886eb04b6 0x1722109c10312b5 0x262428e83eb0ad6 0x1c021e7c2bf06e2))) (q (q (w 0x243449940318062 0x15ae04884d28a3b 0x1af22a2c5451411 0xbdc14545c9831a) (w 0x17ce1e888108bcb 0x17922fac18d0d89 0x1f22151c2a31236 0x2aec22b45e59646)) (q (w 0x10f43b64655823e 0x96c08f865508a2 0x2a4206443d94fa 0x10f4425873708a2) (w 0x212c30a8736881b 0x7341838a5a887b 0x2b82332c11f0cab 0x47c52d80c38186))))) (q (q (q (q (w 0x29f4206843d0dd3 0x1ba2206c1cd060e 0x147221ec1cd060e 0x195428ec1eb0152) (w 0x2a942ab843d1096 0x212c59d843d1096 0x14744254655887a 0x131425f8a6e8a3b)) (q (w 0xf7c2b382c90e72 0x19dc33886370d12 0x14740fb819d0a26 0xff44738449154a) (w 0x1c9c1ac84570dce 0x141432a884b1676 0x12fe03b840d0aae 0x60c3b784fd02f5))) (q (q (w 0x2e0c33c85f704e2 0x2dfc00e80bf06b2 0x1dc10381f904b6 0x28142ab850508ae) (w 0x47c061872500ee 0x2042068655097e 0x115c21e440d84ba 0x27c5a984d1097f)) (q (w 0x2aec25f44d1823e 0x114433244fd823e 0xa5c03183a28a3b 0xf7c1f082cf0b5a) (w 0x2e0c33b86290c6e 0x1db421e835900ee 0x1c9410386cd0a3a 0x1c243ac801d09fa)))) (q (q (q (w 0x96c08f80c309a2 0x16b2061c0b1039a 0x222c34e8063059e 0x2054031c35903a6) (w 0x1cdc06880eb0e56 0x73412d81d10192 0x1b2438287230162 0x1c9c425809f1612)) (q (w 0x30c4258b3b00ee 0x992061ca7d081a 0x74e425872b013e 0x13443b080eb14b9) (w 0x30c1fc81d3023e 0x30e12d840d14fa 0x10e20e9c09d1385 0xfe419880e516ae))) (q (q (w 0x3ac55c4265839a 0x741328761052f 0xa401786ad156e 0x1d9c0e6830703a6) (w 0x74e28b825b0186 0x8240bc80a30219 0x2a945028a971456 0x1f3c3e3869f0362)) (q (w 0xf8601487cb0f42 0x1abc031c3b900c5 0x99436086a30d4e 0x741fc81cd04b6) (w 0x273c5848b3b0162 0x32406880cf0052 0xf840e9809f03a2 0x32422a80eb0c0e))))))))) (q (q (q (q (q (q (q (q (w 0x73418381d1019e 0x2c241ed80c31676 0x99603b81d3013e 0x28141f0c5bb046d) (w 0x7443f6440d8362 0x1dc1fc80e300c6 0x1e9c0e6825b0f92 0xa5c06187130efa)) (q (w 0x2cec1328b090db6 0x2c40e9809f14fa 0x3c410240638186 0x74e0778abe83a3) (w 0x24340f78179019d 0x2a40d882371266 0x20403b855700c6 0x1dc28b41ef84ba))) (q (q (w 0xad4225860884cb 0x15941c081c905ea 0x180423a84730ace 0x194c34480b3016a) (w 0x18d444485b9110e 0x73414a84290c72 0x43c55b801d0d0e 0x1d643b383070bb2)) (q (w 0x2ce25081cd04b6 0x1db42b281b50a45 0x18441a98359114e 0x7414a83110246) (w 0x9940598029156e 0x1bac28b8767060e 0x2dfc1ed825b1666 0x344031855703de)))) (q (q (q (w 0x128422981cd059a 0x24c2ca40b38186 0x133c00f820101fe 0x2e6c01582710916) (w 0x1b34199818d1226 0x1d8407880ef0d5a 0x233c47b88811242 0x1a3c34885f70b72)) (q (w 0x1c240e686930d12 0x34412d87590ec6 0x24e12d8176803f 0x9c424581c51151) (w 0x3d40c6891300fe 0x1c2412e81cd0d5a 0x2d6068825b0ec6 0x2a3c3b782090351))) (q (q (w 0x2d40178a6b150e 0x192432185f711ee 0x133c04987611242 0x73400f85670aca) (w 0x1d9428b80c30ece 0x2dfc1ed8b330dd6 0x1da406880630aae 0x7e12d81ef0166)) (q (w 0x1dac059c25b0815 0x7e12d81ef003e 0x16143b588ef13cd 0x18f444f83a100c2) (w 0x18c59980bf086e 0x1d9c00e829507b6 0x96c3ae81cd0186 0x7bc28b801f1686))))) (q (q (q (q (w 0x2d612d81ef0ede 0x1d842c381ef1509 0x2d612d81ef016a 0x2fe28b82071329) (w 0xecc54980410a9d 0x1c45a1801d0e62 0x2fc53a825b0eda 0x7414a80b500e2)) (q (w 0x145c599801f1686 0xf6c03181ef0ece 0x7e06181cd04b6 0x1302031c029061d) (w 0x1dc1d340b5898a 0x30c1d38841003e 0x1e3200fc01f1096 0x208205fc7cb172a))) (q (q (w 0x156c28480c38cfe 0x131c12f84ab111a 0x15f42d189310cc2 0x48e12d824113be) (w 0x30e12d855b0185 0x48c2848af709e5 0x23dc12f84ab111a 0x15f42d189310cc2)) (q (w 0x96c12089df06fe 0x6a62638a3105da 0xbb40d482b51245 0x1a3434284f303fa) (w 0x15f42fb893111ee 0x96c12089df06fe 0x720d4c4c71462 0xc2c1ce879b0cde)))) (q (q (q (w 0x18a430b84a70a0e 0xc3c00183a08393 0xf74169835b0b2a 0x1fbc0e48513134a) (w 0x181415882b70912 0x185c3f087850e36 0x24c4330882d0c52 0xdfc27388290ce6)) (q (w 0x28c412d824113be 0x18343b78145098e 0x112c24641c98c3e 0x13bc0e4827b144a) (w 0x156c51889310cc2 0x3fc3b784c70186 0x1f840c5871b030e 0xc9c456879a8393))) (q (q (w 0x68c22b81c9109e 0x30c00281410a0a 0x6a40c181230ab6 0xdfc3f087850e36) (w 0x28c412d824113be 0x48e3b787f7098e 0x7942f580610ad5 0x48c0fd819f02da)) (q (w 0x96c2be85e10bee 0x72091c76f0482 0x20040ac8833052a 0x7e45018995009e) (w 0x47c3f780771336 0x7c40bd817d021e 0x1dbc10e87f704b6 0x5040c188ad0f36)))))) (q (q (q (q (q (w 0x27dc3e841c98e72 0x1654004830f0662 0x1c6c53f81fb01fe 0x1843aa87e10f0a) (w 0x43c0f181e90252 0x1e6c048817b12de 0x17843aa8183115a 0x96c41888870afa)) (q (w 0x5040f841ef8ede 0x96c06888e283e3 0x1b0c0f88183040a 0x1ce43b7821d0122) (w 0x37c03586e283e3 0x96c100c8e309a6 0x7bc11681c884bf 0x5140a081f104be))) (q (q (w 0x2443fb81430e72 0x5163b7821d043e 0x23e411c890b11c5 0x2e5c18687bf0592) (w 0xa43fa882d0c2e 0xd40178ad50f32 0x17dc5ad82708393 0xbec370861901be)) (q (w 0x1fb43d681f9040e 0x1d4c25f8b3b154a 0x2b5405481c904ba 0xd401787990d82) (w 0x33c017849b0052 0x9742ea875300ee 0x37e12d876d0e6e 0x1db412e81b10ea5)))) (q (q (q (w 0x1db206fc0df04b6 0x37e06f825b0152 0x1efc48180490819 0x7341838803003e) (w 0x1cdc2ea825d0ea6 0x1fec2c0825b0eda 0x96c3b680a901be 0x96c0d8876c81bf)) (q (w 0x2bd206fc8bf01be 0x18120e4c0a701d2 0x18c441c83f50652 0x20b444083f70776) (w 0xfcc4e2830c83df 0x7c61f883eb0592 0x2da44cd85b702c5 0x81e203882d12c6))) (q (q (w 0x238a10ec57f1001 0x7fc4cd421f8abe 0x97e02289f8845b 0x200a132c32f16d1) (w 0xf741854271843a 0xcbc1cc830e84f7 0x72c45142b192ce 0xb4e03888fc856b)) (q (w 0x9c2176c0dd16e5 0x242c06f88f107f2 0x277c0e2899a84e3 0x2c1417ac55b10d6) (w 0x1e0c4788839056e 0x199c4a3884f0256 0x1fd410e88031026 0x1c643ef80df1216))))) (q (q (q (q (w 0x3fc121876c861f 0x158c11c81610706 0x1f7c38c812b09d6 0x87c27a412b8e6e) (w 0x37c40986671216 0x71413541619006 0x584095855d0c12 0xde440986890bde)) (q (w 0x2bb4201830f1072 0x242c06f88f10f06 0x247a095c8030fbe 0x1db422a8151015e) (w 0x6f43a981491596 0x242c4cd81f903f6 0x128406f88290bd2 0x594057c55b0e6e))) (q (q (w 0x4ac27884f70abe 0x1c645768b050b9e 0x204c33387df0f06 0x139c48580df11e2) (w 0x200c18782710f7e 0x1e644da87ec8257 0x183422782d708de 0x174405741498c9e)) (q (w 0x13dc2af81650292 0xabc15b87ad09e2 0x200c201812b076e 0x206c4a487df0e32) (w 0x20c444388130cce 0x37c47888390766 0xc3c25084e71216 0x2be10e82710f7e)))) (q (q (q (w 0x37c24e816d0ed9 0x264a095c90b0e6e 0x1fd2057c801015e 0xbcc28d84c70706) (w 0x1cdc3ef87830ff6 0x1db447182390d12 0x204c2f7880314ce 0x10bc159890b01be)) (q (w 0x5264008585015e 0x205c11a8afd0fe9 0x157c02980a70592 0x1a6431887bf07e6) (w 0x299c37f876d0292 0x17bc39b8803049a 0x8e441886611026 0x87448580df11c6))) (q (q (w 0x1e6455e86c080a7 0xc8c39b832f067a 0x5862c288008293 0x1d4c0fd80c30ed9) (w 0x1fd408f812b15f2 0x50423984ad0fda 0x5f4164810f1322 0xa34019831d02fe)) (q (w 0x13bc0a487990d82 0x1fec197833d09da 0x60c10e880302c2 0x1cdc3ef871900a6) (w 0x204c2f7881b1292 0xc8c06f88310cc2 0x4543414053815e 0x4bc24140af94ce))))))) (q (q (q (q (q (q (w 0x26440bd40df8272 0x275208acaf902a2 0xd452d405380a6 0xfb41c382348257) (w 0x269425582c90282 0x2d44153412f898e 0x5862c386e28293 0x2620deca5f00a5)) (q (w 0xb2c16786470b66 0xd6406e843107be 0x87613d84348133 0xa145d2809d0409) (w 0x14a10fc6c901a2 0x1943a842439196 0xd643e042718dbe 0x1494029427b8746))) (q (q (w 0xbce4888220854f 0x230a187c87500a5 0xc9e0548237008e 0xd6e3fb89af0f81) (w 0x17043d783271285 0x14c3f7804f008e 0x67440d8217146a 0xe0448187c08703)) (q (w 0xe06193804f0fee 0xfcc2bb85671009 0xc4414a87af0796 0x5d456389e50052) (w 0x181c5ba82c9098a 0x185c34483810d36 0x1fbc3cd882d1026 0x6ac51a8455064e)))) (q (q (q (w 0x1d5412e883b0472 0x2b1a1c0c2370362 0x9562cf823504aa 0x8e41298ad70ac9) (w 0x20142cf8235158e 0xab426e438384aa 0x14a4188830d05ce 0x23ec02982c905c2)) (q (w 0xa6a173c1751192 0xc441cd82ad0012 0x1fdc1ad82cd0c1e 0x164c07f85f905ce) (w 0x78c1c181c503fa 0x185c2f0868903d2 0x1e14416857d1026 0xc9c3cd871b0fc2))) (q (q (w 0x1f0400f815b08d6 0x29640148237033a 0x1d54087825315ae 0x8d40b8817b023e) (w 0xef2004c381158e 0x1ff4199882d0c2e 0x2c2c18286c302b7 0x1e6c3e08009003e)) (q (w 0x5441c0859f064e 0xc140ad4009900a 0x5441c083270f36 0x107c1a7850282b7) (w 0x2474064843f0b16 0x5ec23c8047009e 0x5c40ba825305ba 0x8d41938ac711f6))))) (q (q (q (q (w 0x1144004859f046e 0x1d52004c1510702 0x56c511825d09a2 0x8d436180090202) (w 0x260a88381046e 0x2b1a0adc02f019d 0x5442cf89e514b2 0x135c017800882e3)) (q (w 0x5442cf8255158e 0x974471400982e2 0x2d4c023875509a6 0x60c11a8239046e) (w 0x544004838112e6 0x5e450240098152 0x6c403b88a30702 0x2a412e875502e3))) (q (q (w 0x5c6054817082eb 0x112c3fe897f0fdd 0x1f041ad8acd0666 0x13c0d5810d1206) (w 0x115c41886610466 0x1fdc3f1803f00a6 0xa6e0a581410f36 0x2da40358a790e01)) (q (w 0xcc407289fb06b6 0x16042c488050fa2 0x6343fe88130bde 0xa414d82390402) (w 0xd43cd80a902ea 0x1d5401786c30012 0x13c4ff417182e2 0x16243e842019206)))) (q (q (q (w 0xd6c19983310ffa 0x5d401481710402 0x2401a879b0152 0x14a0b8c02f0d86) (w 0x12f40294175946a 0xfc2b68a328537 0x6dc15f851f0d42 0x15ec344850a85cf)) (q (w 0x87a182c8130bd6 0x7c3b8432780ca 0xd6e59284f68667 0x28221c1c24f15a5) (w 0x5721c3ca0d0a76 0x4a609481a303f6 0x14a1cdc19315a1 0xdac02943bb9192))) (q (q (w 0x6be0d7805286d7 0x14a1dec53500a5 0x147c02943cb8a72 0xfb6290805287bb) (w 0x4ca1fac45100a5 0x6dc02941338a0a 0xfde2828456836f 0x14a206c53100a5)) (q (w 0xda4029436586ca 0xdc61b8805286d3 0x14a1b7c36f00a5 0x14140dc41b38366) (w 0x10be29980528373 0x14a0dac1b500a5 0x141422a443190c2 0xc5e18b8052886b)))))) (q (q (q (q (q (w 0x14a21eca0d00a5 0x2074029443f8a6e 0x11564ca805288a3 0x14a22bc6a100a5) (w 0x15240294483941e 0x3e00780528917 0x14a246ca2f00a5 0x2364029449b8ac2)) (q (w 0x129e4b28052893b 0x15d2256c5050cb1 0xfc02944bd8a0a 0x12fe4628052807f) (w 0x14a260ca3f00a5 0x284c02944cf937e 0x1246248805289a3 0x14a26ec98700a5))) (q (q (w 0x28dc02944e79436 0x13c6487805289df 0x14a178c2f100a5 0x282402944fd8bce) (w 0x142642380528a0f 0x14a285c85900a5 0xc0c02942bf857e 0x6b60d680528607)) (q (w 0x14a220c44100a5 0x14140e742e585ca 0x14764ba8052839f 0x14a28fc8db00a5) (w 0x14fc029452194ca 0x149628287888a47 0x14a294c82500a5 0x18840294215842a)))) (q (q (q (w 0x14ce2828b9c8a63 0x14a29acb8900a5 0x254c02945378aa2 0x14ee38f80528a73) (w 0x14a29fcae900a5 0x62402945499746 0xb1628282c48313 0x14a2a8cb9300a5)) (q (w 0x1334029436186c2 0x157630a8052899b 0x14a1e7c3cf00a5 0x2aec02945458a8a) (w 0x45628281148abf 0x14a173c2e700a5 0x20fc3b54053870e 0x1e7c2c287cc870f))) (q (q (w 0x1d840ac825b003a 0x2a940fa89ef0f92 0xd401486b711fa 0x1d820acc077112a) (w 0x7d603b825b1356 0x1dc0fb804b019d 0x3340688a388a0b 0x28f40fc81f500ee)) (q (w 0x1bd22b0c077019e 0x2740a081f901e6 0x2440548a3d1512 0x334067817d01a2) (w 0x7d403b85610306 0x52c051860281e7 0x28e03b87611512 0x28e44cd818d112d))))) (q (q (q (q (w 0x28c12d81f90d6e 0x8341048285021a 0x3cc0178159041e 0x2745c240a38f8e) (w 0x56601a82c081e7 0x1d84058860b0429 0x20a445388d70bd2 0x1bd43e987b3003e)) (q (w 0x271c00f86ca83eb 0x1ecc00f87d2842b 0x15ae5a087d08ac3 0xf922b6c8930405) (w 0x15fc08a43d587aa 0x60c00485850762 0x97440985ef04da 0x8e403c864501a2))) (q (q (w 0x2a411b804f1076 0x1fdc2f986dc8013 0x13c004899b03fe 0x97441d82370472) (w 0x2632280d10152 0x25fc14684110f95 0x250c1d883ad0886 0x20b430b87950052)) (q (w 0x33c32288c304ba 0x1eec1fb80a900f2 0x52c0d5810d120a 0x45600481510fb2) (w 0x26cc1d6808501e9 0x104602881d7016e 0xbc32281150466 0x2a403c80cf0296)))) (q (q (q (w 0x16143f941158012 0x97447185c90fee 0x45402782330472 0x1914068800902a2) (w 0x2a403c80cf005e 0xdbc0a584108013 0x240ba81b7007e 0x1e4067802f0c8a)) (q (w 0x75c02f40098152 0x144042838d016e 0x2e5c3de4051875a 0x2b0c59b884f0f2e) (w 0x25743e9405f8942 0x2163ce8a990d8a 0x20e405bc3b30aa9 0x161c5618b35095a))) (q (q (w 0x7e40b885850afe 0x8cc0a082391336 0xdbc1b1804f046e 0x456250825d06da) (w 0x2d82028c0510465 0x2b0c07a88390f8e 0xecc068858507a2 0x21340bc883b02e2)) (q (w 0x1440db83f70902 0x4544a183ad12be 0x191406888c304ba 0x33c00484a1005e) (w 0x17a028c0a900f2 0x15fc2c3882d0c2e 0x9741b681710b0a 0x33c01780291186)))))))) (q (q (q (q (q (q (q (w 0x17e24380a900f2 0x33c1d6854d02e1 0x24028805f0152 0x26b4040400980f2) (w 0x2a40048079019e 0x91c25282248013 0x24b2028c09507fa 0xd0202fc0ab06da)) (q (w 0x2cfc324411581a2 0x75e32584370306 0x1cca123c57f14fd 0x112c0af43638346) (w 0x7c394415f9062 0x1d7a1c6c73b000a 0x1aca199c25b0666 0x38c10f44118672))) (q (q (w 0x195a252c9770887 0x259c3ad44ad865e 0xd8a2a6c76b0ec2 0x15d636f875103fe) (w 0x2c9a2cac0951491 0x8c439645ad8502 0x654017817e8463 0xfd457c41958236)) (q (w 0x204c33384f28b67 0x13ce3ab874f098e 0x1c020a2c1450441 0x3743b045b9904e) (w 0x123c29745bb8dd6 0x16fc2cc867b0cb6 0x2912247c1fb03fa 0x78a297c1010296)))) (q (q (q (w 0x2e9a003c1e5000e 0x1c022e7c21f01c6 0x139a2e8c6c301b2 0x90e12182bf008e) (w 0xafe1ab837f0b95 0x78a1abcaa10219 0x89c1318141137a 0x17a440d859d0e1a)) (q (w 0x2cd22cec1a31052 0x2b0c10a8b8511e2 0x158459a45e791a6 0x23c45bb86308ac3) (w 0x292446b80988be7 0xcbc2128b5f1052 0x21541fb409987f2 0x17e611e880e884b))) (q (q (w 0xe1c300ca9f0da5 0x18563b586fd0ea2 0x1ada30cca9b0f19 0x1614561461f96e2) (w 0x234c2f98b348c43 0x18d61ac86328be7 0x1ce231cc9270fa1 0x27ca321c3a7041a)) (q (w 0x2b7a321c64310be 0xe9c397864300ee 0x45e09581168c87 0x180c1528a690575) (w 0x11c0208a7b01be 0x205c0bd88c1006a 0xfdc0a888550baa 0x160c2c080a9022e))))) (q (q (q (q (w 0x952095c6430afe 0x2b1a12ac0a90afe 0x9540bc8a4b04a2 0x4ac08d857f0152) (w 0x5e4525412b8c86 0x13ca12ac0a91076 0x234c51c85fd1732 0x238c11c8aef0a7a)) (q (w 0x187401d89510592 0xc1c0e6819b01e2 0x18427f80d10306 0x29444e981ab019e) (w 0xd5c09c828d0152 0x1204242848708ca 0xee1fb803502fe 0x9ec13582390a79))) (q (q (w 0x177c2eb86290bde 0x1840688a7f03ce 0x33c06581ab14a2 0xd43aa80a9158e) (w 0x25c2078c307039a 0x24340ec85550766 0x63458a41ab9266 0x3a41278b610d72)) (q (w 0x34411c88e30356 0x2a408d858504aa 0x274c0678061008e 0xc1c0e680350152) (w 0xa34078847b051a 0xee01d811b021e 0x33c068867500b5 0xd1448e8409014a)))) (q (q (q (w 0x163c0548a5113a6 0x119416183230516 0xec23f88ab05ee 0xc1c0e6803507ee) (w 0x16e054859e8077 0x24a44f284fb15a6 0x7401a803b02a2 0xfdc52d403b88da)) (q (w 0x1552078c151014b 0xa942c582830266 0x4e406f80eb1306 0x11c5698b6d0192) (w 0x29a42ea859f0d8e 0x1a2c52d83f70152 0x3c4095817b0076 0x43206fc12b0076))) (q (q (w 0x5e4345805b80b6 0x4ac01d80df0236 0x3c65288a7e81bf 0x240c06882151336) (w 0x26ac11580490196 0x4e611c892902fa 0x4e40c180f104d1 0x4e601d8a7d0472)) (q (w 0x3c405484b11335 0x95442a40f194fa 0x2a5c53989708357 0xfdc53e801d14a2) (w 0x29cc13d42158356 0x1d54399819d0a7a 0x7440d889d14fe 0x8ac07784da8457)))))) (q (q (q (q (q (w 0x6ac1fb8a7d042a 0xf9c16687c0842b 0x27c06887f70a1a 0x33c0668091015a) (w 0x852115c82911ae 0x29f400e822b00c2 0x9540bf81830356 0x37c01d813901e2)) (q (w 0xec52d40f18256 0x3b42f9413987ee 0x5042c3824f0bce 0x29f4054859f04aa) (w 0x32c481858501a2 0x4e44d580a90092 0x1a2c1fb85e3021a 0x279402d41398076))) (q (q (w 0x3c4345813902a2 0x16e06f812b0076 0x16c08f842516f9 0x16e095803b01be) (w 0x2b7c486811d13e5 0x2b41d3872f00ee 0x16e095805b071a 0x1f6208ec42d1519)) (q (w 0x24002412b9722 0x267c50a89068273 0x57e263815e8357 0x110c3ee83b91149) (w 0x7345a585810db2 0x1f1c23288730faa 0x118c23484cf06b2 0x96c3b28b3b115e)))) (q (q (q (w 0x1f9c082810b0212 0x4ba10ac7b7003e 0x22cc3ee865d114e 0x15fc2c2863d0c7e) (w 0x1f8c07183b9086e 0x267c5a583f30db2 0xa243e38215015a 0x2cec45781cd060e)) (q (w 0x119c5ba87d90896 0x96c3b28469099e 0x118c23288730faa 0x85608581050212) (w 0xa2408e80ad0355 0x118c5ba81cd060e 0x85412d876508ce 0x42c082862513e6))) (q (q (w 0x160c3f3411d8212 0x85408e87b7003e 0x42c082862513e6 0x118c245411d8212) (w 0x34455c41ab88d2 0x8ae2c387e2842b 0x1212ac06109a5 0xf3440841d183a2)) (q (w 0x9ee08e800484d3 0x42c0848585158d 0x15fc3f142bb820a 0x2c6405082048587) (w 0x34406e80e50dee 0x1f1c084810b020a 0x240425242f78456 0x8bc4c780910dee))))) (q (q (q (q (w 0x1c4422c83f9060a 0x8ac3e3811d0ef6 0x1d9416188b30482 0x1f7408581050212) (w 0x38c28043a78576 0xf3611587c701a2 0x4741e685cd131d 0x42408288b30f8e)) (q (w 0xb0c3ee87650216 0x27621e6c2bb0456 0x1d436c89fd03f2 0x25142f5874b033a) (w 0x4742c583cd0122 0x22cc120822b0f8e 0x42408581050586 0xaec3b2882f0bde))) (q (q (w 0x2c1203ac3a70f6e 0x116426382f51396 0x1f1c08e877b0e22 0xaec3ee818b0456) (w 0x151c3348790874f 0x1edc1d387d91362 0x118c4c78a6707f2 0x1d9411587c70512)) (q (w 0xaec3ee882d0c2e 0x42408282c31166 0xc121d3c11d0216 0x2e2c3db83f9067e) (w 0x22cc120811d005e 0x38c36c80d10586 0x39458c80dd0dee 0x199c03a88af074e)))) (q (q (q (w 0x1f543b2882f0bde 0x424082822b0f8e 0x1d608e80050216 0x1d9415d84a31119) (w 0x42408282c31166 0x1d2c0d184630216 0x1194231827b10e6 0x10ea13dc0750eca)) (q (w 0xbdc20881f9016e 0x43c0d181a903c6 0x118c43984810e96 0x1c44232845908d2) (w 0x20b444080750ef6 0x277c29583ff0fc6 0xfe43db857d0bc2 0x90413d87d91276))) (q (q (w 0xaec3ee811d0eca 0xb0c459822b0f8e 0x140858109020a 0x2403ac1ab023a) (w 0x20e205bc11d000a 0x714208855b0c8e 0x1c4422c899b11c6 0x22bc3ee811d0ef6)) (q (w 0x22cc20183ff016e 0x1f1c0858109020a 0xbdc16182bb0456 0x118c5ba87d913be) (w 0xaec3ee811d08ce 0x22cc1fc87b700ea 0x42c08481050586 0x474002822b0f8e))))))) (q (q (q (q (w 0x9402180bc8357 0xa2408481c9123a 0xcf45964025814e 0x6ac11c8024817b) (w 0xfe43db84070dee 0x8ac3e382c31166 0x424082807507e6 0x104447940258216)) (q (w 0x2b1c1da81a50aaa 0x23c42f786890766 0x116423488130c62 0x4743bd871108ca) (w 0xaec3ee822b0f8e 0x42c08480b7115e 0x1f9a0d2c025020a 0x1b620d2c1a50586))) (q (q (w 0x69406880e31402 0x122a0d2c22b0f8e 0x1e4416188b30132 0x1dec22c846908c6) (w 0x1f7411587c7023a 0x22bc03a821b0576 0x4140858109016e 0x4aa04cc1a50f6e)) (q (w 0xb0c459824d1276 0x41423384630dee 0x1f7408e81090216 0x2de01280750576) (w 0x1ae4072833d11e1 0x9404c80b713a2 0x1f1c15d87dd00ea 0x2452012c11d0456)))) (q (q (q (w 0xc8c27a407585c6 0x1adc57584388133 0xc1c0e68af0816f 0x73444c8004820b) (w 0x941454109860e 0x476012843c8217 0x27aa086c0250219 0x9420b412b804a)) (q (w 0x6ae0128a60834b 0xae20e2c0250581 0x9420a41c9804a 0x8ae012892c83c7) (w 0x253a13dc0250749 0x942734289804a 0x6b601281ac8517 0x84215cc02514c5))) (q (q (w 0x9428e4211804a 0xb060128b608577 0xd1a0b4c02502d1 0x945bc42c3804a) (w 0xbde01286a885c7 0xb62182c02516d9 0x9455842d9804a 0x6260128188867f)) (q (w 0x1ea2029c02500a5 0x940ac4347804a 0x17e012805e82b3 0xd5a121c0250485) (w 0xdfc57f4025804a 0x277c49d899b11c6 0x6af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(2,1425470),(3,767611684168092490685460398120),(4,14429937839),(7,120410080764018),(9,109962371203209),(10,14351864145614947344390),(13,1117019163707261025),(14,1753174),(15,8389353535),(16,129207784546474),(17,93468018327601),(18,1049437680969285774),(21,12322888955985366491143),(24,1277980),(29,623991603162053214870634332275),(30,62871780364736984255660168),(31,103366643630194),(40,940939013525403961419945697309),(41,76171477279255118063509618),(42,7159938205905548295119050396401693),(44,64382089098023535004270728),(45,1040449174217523315),(46,73752592536779443454320793),(47,127008291610774),(49,1504280895992488006),(58,623992510225406860959541330074),(64,1490998),(65,977394930338185369),(66,6774948800129883323955737816694798),(69,123709487841433),(70,85772108693537),(73,15101018175),(75,122407096840672632358789126),(76,1657439569421631536),(81,1121519464799920224),(82,8634116675671562698867),(87,309514329630111443708645998618),(89,16174759999),(90,1058470170803388525),(91,871585958248666644077842006032),(94,1657386792527863825),(95,579423645831947342402778808346),(96,9298140883638609731611),(97,2535583484941555220921680679804962),(99,87971467542670),(107,981863890114265121),(109,37782510941179011878223904),(111,69823362131477731656982643),(112,3579064710501731868689),(120,614088082847680097930114859123),(121,123155705364513),(127,14905419600110310195234),(130,1035941725963894926),(132,13893189830),(133,14228750536),(134,12081004712),(138,14429691937),(139,74962256293718162515812518),(142,76171477279255118197964914),(144,1040455772025569454),(145,9150639005135713214519),(148,6368961373795883989433495803322417),(149,136903762043084),(150,31738066224965565326655522),(151,7708211984171665776226566818062434),(153,1135041810500321395),(156,14429937726),(157,1135026963334570077),(162,777501306705948848661551530011),(163,3579078221850168524829),(164,3948013103325702045758),(170,1053945129088696474),(172,1040449725315539094),(173,96217603424401),(174,6368939089060312379133258705018920),(175,37783175123059703584112682),(176,15100739608),(177,25942769225122153660669548427196984680334556897306),(180,98967926169768),(182,1441220604195176480),(184,136351992635535),(185,129206173704365),(186,102815746965618),(187,15101018170),(196,1058472920589369458),(199,277328793864097631546246447120),(202,127005338443921),(204,132503030603838),(208,106390084321065885076029457),(210,121510733349021),(211,1080966727188471920),(212,20771479611373917140677596261791432738),(213,136903761952921),(214,6936818041063652671602),(215,12148170866),(217,102816619585650),(218,12282388594),(219,12550824050),(220,837769598330101875),(222,1058472919313989746),(223,1053965468308422689),(225,10738704537),(226,1040449725315334286),(227,1589804757080735776),(228,986402131404865678),(230,639039),(231,616564265231618840321659682931),(232,123705394077758),(233,123707340308633),(235,29079742750146929419092102893850066970),(241,1139531116342493384),(247,8275470735617547397922289581555737),(248,542281211494560396289652293646),(250,9298167939325395959904),(256,8634062628076712706202),(257,7342856270845887814182767992504394),(258,96218006110353),(259,170157800777973701560060336633980609863706),(264,136901614207129),(265,131953543487632),(266,12282208289),(267,3449203),(270,7140235153751439452691640003190854),(271,123155503128600),(272,1414163272303001642),(273,1414163272303001626),(274,1414163272302936090),(275,517946396431958042),(277,8523382168583801094294),(278,279256165937053721),(279,279804675603064522010156875805),(280,4243161012903638188054),(289,124259512541298),(290,14020088509751536082989),(291,139100435972153),(293,307042076882487431396084695084),(298,10335035415),(303,128657558978711),(306,37783101264010418793480221),(308,123709488251033),(312,8855256894083166822423),(317,977399330801049742),(318,1711436585662906427),(319,1286297),(322,123155504037921),(324,995413729243398294),(325,986406526230118514),(327,3579060206902842753046),(331,15100993693),(332,2028466291749516073564784185065478),(333,1035946125620854898),(337,69823399137573463825432678),(339,124258908258418),(340,70730646931632093518160014),(341,12550856870),(344,6774604611388197632482549650612238),(346,8523229028602338467990),(348,8892389088408227872910),(349,1121520563573293170),(350,8855486620552029077654),(351,4243192540849809039422),(352,103916399558813),(353,116562259992721),(354,1666451723256750181),(355,55616786528941771532173456),(361,1040432681274695833),(362,136903627759817),(363,827043686533867342118183862342),(364,8523382166934332252302),(369,842274846687944858),(370,14765744242),(371,136354609979506),(372,14020088508102268911645),(373,55497419007054343473973257905663180870),(374,436899197003218973),(376,1058472919582457970),(377,427411269541433626037819477481425268195334),(378,67959316865511071794808827680395640864),(379,1067469673812541582),(380,13892722831),(381,12322888959833724805134),(382,72543814313632103021019278),(383,129206643695786),(384,9298240006267967594698),(385,103366643654770),(386,132503232192687),(388,1085496717980852429),(389,1504246261309063238),(390,1504246261309063182),(391,1139547609016713330),(392,1504245711217672206),(393,614085967264501865862002835606),(395,9334998371030180708458),(403,8264825939997686505495),(405,12986944724889504055321),(409,138553096355903),(415,1058466322848104590),(416,14429716637),(417,8855419053355559501905),(418,14698569870),(419,1121523315238363340),(421,981870487184031777),(422,1085496717980590253),(423,1008923428546789520),(424,11437499272096421175334),(427,2535583484941518327435183064891424),(429,508963937866727472),(430,1139514621990125736),(432,124259244089458),(433,4243030392569445408790),(434,120410819158130),(436,14295916658),(437,120410953375858),(439,14430134386),(440,14698569842),(441,1117024664419754081),(446,72543149938050993176117310),(448,9150620991290315456666),(449,8375673092609590755485),(450,1121496924475826326),(451,1080966175620202557),(453,1135043461982658745),(454,16913219758),(456,96723215973969593140379680),(457,12013797530),(458,871585958027008451779867836448),(459,106394327247843223807918159),(461,1085496714558021798),(462,1540279456911474758),(463,542264284430116438528821035030),(464,1540279456911376406),(465,1540278906820018198),(477,1062978720179241074),(478,136905640812658),(479,247614909629780805311978291224),(481,579393721486876025016562384936),(483,8707921672962785788108),(484,9150404799259163983904),(485,139104664068210),(487,136354610241650),(490,409872651034017818),(491,1008925627905581208),(492,74961665925842512922214550),(494,134155586650226),(495,1558296054712647754),(496,6899884020519520125078),(497,1558296054712582170),(498,1558295504352788506),(500,1080947483117223969),(502,134154512908402),(503,986403780672307293),(506,129208120270962),(507,15705333875),(512,123314123386407213708361757),(514,1523886),(517,16174759994),(518,139104933027954),(520,2292159902540046377448017102250018),(525,1441184319908610073),(526,1058459725644292241),(528,4612208489316584243260),(529,7140032177226189398194071995605024),(531,827014676889565655717609332750),(532,12765628834750780792858),(533,896344759624742151614636867626),(535,136905641074802),(536,12617998450),(538,15436898419),(539,1585320401323098144),(540,1585320401323032608),(541,1585320401054597152),(543,1139534964968824946),(544,14497276018),(545,123155503652897),(546,1121523314097250473),(547,9298240005718076661856),(550,194620672491619),(551,194621209395299),(552,1058473471284658290),(553,15705358563),(554,12349530226),(555,124259109585010),(577,1062978720179503218),(581,16376414322),(582,76472712497364612953620594),(583,4126125166682962754164105734556009662746296354),(584,1121511768487010418),(585,8892398125847945208020),(589,120960977182834),(590,76171182131349938308202610),(591,1117024664621220008),(595,1121520564580032626),(596,199027308986435),(598,34155733468823776722993184),(606,134705007009907),(607,1139547610090455154),(608,9298276030114096889970),(612,396364601467912254),(614,136903627563122),(616,1139534962686836850),(617,10335993889),(618,1058466322915647630),(619,76170997623352613364146330),(622,986407080079573106),(623,1080994218401956027),(624,8634112174271495790767),(625,1135037413930401964),(626,1135039063399170220),(631,1139534963089514610),(632,16375799922),(638,9187537021625127215218),(642,12282282126),(643,1099007517198532722),(644,124259243843698),(645,124259512279154),(648,1121523865060548665),(650,113811266068646),(651,12483739711),(652,136355885244595),(653,63140865383266934065693321275441217602),(655,1058472920119394418),(656,1058473471284396146),(657,102816619053134),(658,7505070978810781986970028349177906),(660,810745801005662322),(662,1675403390463148084),(663,8486344547104082747565),(664,1121520566325100658),(665,7505085835300621971024521898885170),(666,139104932290674),(667,139100771557490),(668,990912329042026610),(669,1053960524197716082),(670,120409141239986),(671,124259243876466),(672,1135043461982617780),(673,100953275899619970961244239),(674,9187537021627946123378),(676,129208119681138),(677,1080987066341130273),(678,594278926303777227467062198304),(679,100617260572735),(680,1058448728514576498),(684,481939041164967978),(685,15089945614031377539106),(686,124257364795506),(687,12282282098),(688,623994323983093688972834766890),(692,9150688574425945243852),(693,1117015867520688157),(694,492770742851743850281249112283767907377248),(698,594266230590103171520692445206),(701,414381199000584218),(702,3539006),(710,1751936541212622854),(711,1053962173465280654),(712,1787965338231586822),(713,14315123789751604543522),(714,34760011924705550338056221),(715,1012735900393213761054998544407),(716,15089887040847405711394),(717,8265118744350733107257),(718,433321934859509808119773667354),(719,102816485294234),(720,2842939),(721,3547451),(722,37782916774058281973399612),(724,13355924648406880313355),(726,1117015867454496920),(728,3318043),(729,76171182131349937167130738),(731,3514653),(732,139104865189921),(733,1008908581581832225),(734,32040223802813787805122570),(735,14794739135668052885538),(736,111829881547431942942285874),(737,3187043),(738,4612122915973915607069),(739,10884029392041627942946),(740,1053921485226065969),(741,522480785270915134),(743,123155772538913),(744,136349912006689),(745,9298240006267967594703),(746,1058448728716075162),(747,3383607),(748,1053944579131490446),(749,139102919409821),(750,1135037413930401981),(752,3547447),(753,1121523315976298665),(754,8486511163792654278743),(756,3416379),(757,32989308665882),(758,136355885326525),(760,4612194984015730008106),(762,1134986279256989745),(763,3547457),(764,4125806660891960694058131874778857705832775714),(765,2028456387322359838346025126608906),(767,113811198754843),(768,2332717292293651395036583345496090),(770,15052993570294320398402),(771,8670987648019868377263),(772,35365286459720864111280180),(773,940939013525403965817992208413),(775,3948017612972844769342),(778,39880612852391082047912050042128187418),(779,3514703),(780,8265105228602035347534),(781,3187027),(782,113809990828177),(783,8264825971336050040848),(784,1121519466343170129),(785,27808651491857247890653213),(788,3514711),(791,4243233078743140909098),(792,436899747295903776),(793,12618009843415447429145),(794,103367400765086945107173401),(795,3514715),(796,1135043460573380701),(797,1441184320109936669),(800,13577312604388730871887),(803,123314123386405015691821122),(808,100949475365906288218857546),(809,3481959),(811,29319698112943136233275424),(815,3416427),(816,3481963),(817,14765744338),(821,1035948325248549047),(822,14430150809),(823,9150666051479267893455),(825,3416435),(826,623986463087249792682428973088),(830,1121523315976560841),(832,454634856505781752285016908601761049657410),(834,4612194984014522073136),(838,1441220604195176496),(842,871585959134110393705056444448),(843,247615514018881117783834509318),(844,4612122917624927993888),(845,1058470170803527855),(853,12987016787981636993041),(867,76170997447705630625464474),(873,12765583798204147130397),(899,129207314800791),(902,11585073225236054728730),(912,2940990),(921,279253966913945622),(929,11843327642267988451354),(932,132502896590993),(942,7896044216647773003834),(975,34155954825249060804501518),(978,108211921663782136115421222),(1027,108211921663782136048042022),(1028,12322934001327489499206),(1029,623984045235574534627597467680),(1030,136349106446385),(1033,3383358),(1035,1058449279075868826),(1036,1085463729074946190),(1037,3440702),(1039,14698094734),(1041,87971266175038),(1044,3407934),(1045,100615380738099),(1046,3506238),(1047,3383355),(1048,3473470),(1049,4243233078742872473638),(1050,139100771729565),(1051,1085463728604979342),(1052,436897547735777312),(1053,12617998506),(1054,594245071879327059109264850984),(1057,16980066362),(1058,129207382008013),(1060,11843088949288446083110),(1061,12483674175),(1062,1044962122311000233),(1063,4612194984016132833342),(1064,10738704526),(1065,1035945575932575886),(1066,1058448728514674830),(1067,8855419025868775497821),(1069,846853145309220565352855535686),(1070,1310862),(1073,1035927981598785678),(1074,1035941725963935914),(1075,123706803404945),(1076,118209782169742),(1077,15089999657227509891106),(1078,53330005327897),(1079,1058466322848489614),(1081,1044962122311065775),(1083,1504253408134668358),(1084,128657558978720),(1085,113811198836890),(1086,123705595478158),(1087,1441184870067208224),(1088,3514721),(1089,68723436552224),(1090,123707608768654),(1091,3481935),(1094,68723436568618),(1095,1139531116141191322),(1096,119856364732494),(1101,103915594293390),(1102,3449175),(1104,26599578134329822517215302),(1105,1040432131183337622),(1107,3416445),(1110,113811266068650),(1112,14315123807345938333762),(1115,10738679961),(1117,1139531114798792861),(1118,1121516718168154262),(1121,113811198787734),(1123,12282208401),(1126,8670987648019868508330),(1128,29319845682389374684241934),(1129,1135030266030686301),(1130,8597218666330316988586),(1131,3416411),(1134,1085494517078286505),(1135,1040432130981970062),(1136,138548934582331),(1137,34088887386144),(1138,436899747295903769),(1140,8634112177563386011744),(1141,34760417753075723381891134),(1142,8670987641972487217325),(1143,10738647055),(1144,436899746759032864),(1146,101167352111273),(1148,120410080772283),(1149,129206173802669),(1150,1040432681274695830),(1151,86321998798998),(1153,1053962723422486682),(1155,103366643867802),(1156,113811735830682),(1161,13577312602188029493265),(1163,136349642858551),(1164,129204025663563),(1166,120960977617083),(1168,12987016787981905813536),(1170,96218677321870),(1173,1135043456008986717),(1175,13355960682153647882282),(1177,9298001285247925452954),(1178,188030850195478),(1179,32989308600346),(1180,1080977721432080433),(1181,4612194984015327379516),(1182,14765744330),(1183,106394622792125094088638496),(1184,53330273763357),(1185,1035946125889749142),(1186,517946946456313882),(1188,3449191),(1189,4612208498113751253054),(1190,846820508149126327687409426454),(1192,114363102478511),(1194,14698070158),(1195,14698602638),(1196,120410617782426),(1200,136351858401432),(1201,4612122915973915475997),(1203,4169401058206027333664),(1204,118761685925911),(1205,3984978655114472964138),(1206,614090803558139179633424580776),(1212,1441182120080048145),(1213,29319845659865329233436686),(1214,12349530290),(1215,1085494518957334697),(1216,1085494518957400233),(1218,91268995072049),(1221,15101026457),(1222,84122707042366),(1223,37783101264017565619281952),(1227,14429716622),(1228,4612122917624525439038),(1229,34088887451680),(1230,127007620407462),(1232,11806479191216153165853),(1233,11806956639297510801440),(1234,13356005721448725102666),(1236,12987016787981905428497),(1241,1013413832088191132),(1242,127008090284239),(1243,1139539913509396685),(1244,96217536315537),(1245,13892788369),(1248,1008892086827352125),(1252,120407261945998),(1253,13577312604388663763017),(1254,120407060521102),(1257,13892968608),(1261,3121214),(1263,4612208498113751007292),(1264,111225787599529900205940815),(1265,100949106403997718168084494),(1266,1058448728514699406),(1267,34155733468823776454246414),(1268,9298280538664613544106),(1270,72543814259588907627249807),(1271,14161477815),(1272,12765709902292852555850),(1274,279805582297415733728296304662),(1275,123705394143382),(1277,96723215838831367749599287),(1279,120409074057386),(1280,14698152089),(1282,102816619479190),(1285,1121523315976626377),(1288,1040450275608436886),(1291,8671005645374336917646),(1292,103366643630231),(1294,120960977207450),(1295,1080977169931051089),(1296,1085496717980950733),(1298,1630361895557636173),(1299,32438814482449),(1300,1135011021960126620),(1302,9150666051479267508390),(1304,68726725247035),(1308,34088618950688),(1309,12349530272),(1312,11437499272096421175318),(1313,1058448728715903038),(1315,13577366650333239713809),(1319,1121523315976511686),(1321,7933045809333962743950),(1322,129205167022142),(1323,13892706366),(1324,842269349196808334),(1325,1040455773099507878),(1326,12282282144),(1331,1441220604195110944),(1333,1058442131310518414),(1334,8855274888140710928435),(1336,12282232974),(1339,842269349196734606),(1340,120407060586646),(1343,136351656902713),(1344,1139539913509134509),(1345,1139539913509036205),(1346,16644522047),(1347,824254950418817166),(1349,123705327009934),(1352,5030631863957386563715866889134251),(1354,1117024664621293736),(1355,1117015867252736089),(1356,9298212975317508284491),(1357,7896134288640320413774),(1358,8634085150470546735193),(1361,240186664709775268365698596889),(1362,12550865079),(1363,255044967790932804960025493521),(1364,136129065544308750253478729796626371854365),(1365,9298167934925336166493),(1366,113809789468734),(1367,120410617364573),(1369,623994324019996184319509495980),(1370,8855401009271242760281),(1371,1035946125621125183),(1372,12282232989),(1376,8707921672960638042284),(1377,1080987069696835665),(1378,9298240006267967209642),(1380,113811803005103),(1381,127005942538415),(1383,1040455770481967273),(1388,9298240006267967250602),(1389,120410617364555),(1390,103367400792108542871592982),(1392,1040449723772100783),(1393,123616354638624696366809105),(1394,1139513522210095258),(1395,12765664863547799822362),(1397,9298140877039728304144),(1398,122408351372412926619615298),(1401,2535548817784198423396314847182882),(1404,9298240006267967332527),(1405,8855446079355061403737),(1408,85771571437601),(1409,13208332681419566997542),(1410,123315045737123898500644930),(1411,8855491110951476633678),(1414,111829881506892948957519927),(1415,9298212975316300472413),(1417,1080947480969617441),(1419,8855473096552094556231),(1421,9298086840441269624910),(1422,9298239962829606887517),(1423,9298122867041077305433),(1424,3039294),(1431,14698340512),(1432,1058466323049865370),(1436,74962256262181961551298592),(1437,118210050842687),(1438,76170370064718250629636177),(1443,12987016787981637378080),(1444,2891838),(1445,102816619372607),(1447,116010759012502),(1448,2744382),(1449,1058448729051619482),(1450,1139531116342124698),(1452,123705595445390),(1454,1085468127255675049),(1455,4612122917624391122976),(1458,508940846780121105),(1459,32342566113845914806902846),(1460,4612122911575868964893),(1461,9298140911124588765262),(1463,37783101309056311812931632),(1466,1062978719843836079),(1469,136901680693306),(1470,8523413693231168676015),(1471,138550948626493),(1472,12618036865563303231567),(1474,123155772473377),(1475,8855274878243026100282),(1477,120407060586638),(1478,8276094665860160089353458796740640),(1479,752135226322731030),(1485,1657386792527716369),(1487,136354475409441),(1488,136350246600720),(1492,8634112156672665083962),(1493,11745304721),(1494,391858252256100374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de21bfc5850f09 0x2ac3bb43a59332 0x27c21d3c09107ca 0xf921e6c27704ea) (w 0xf9e13b82750bfe 0x78a204c5870ef1 0x1e41f341e390de 0x255c3bb882d0c6e)) (q (w 0xc1c0e68723006a 0x18dc03083e6882b 0x9dc139882d175a 0x1ddc1f3c307039a) (w 0x105e39184150eea 0x9cc46180611759 0x1dd418381cd04ee 0x18ea212c723082a))) (q (q (w 0x11d406681df01a2 0x2eb44a485f700c2 0x1bb43ac881b0afa 0x105c21280a1015a) (w 0x9dc13c8273006a 0xc1c0e687230efa 0x1e120efc4150eea 0x221c204c8090812)) (q (w 0x1dcc13a82731062 0xdfc3c0825b03be 0x215425444158eb2 0xc2c087802909d2) (w 0x198423784750622 0x206c4188949110e 0x1c8c13c827504e6 0x1dcc1bf87810efa)))) (q (q (q (w 0x77e12e841503be 0x43220ac57f0f0d 0x5442778a81159e 0x1e1220bc3f50b66) (w 0x11c28f44258afe 0x20b221ec8c30092 0x2c84289445984ba 0x230a232c19d08c7)) (q (w 0x9d449a8061074e 0x18dc314872304ee 0x1e40e243a788b2 0x1c8c01a81df074e) (w 0x77e2c38784838b 0x9cc0e284090ee5 0x185c1bf878104ea 0x21f437641c588b2))) (q (q (w 0x1e1a1bfc091012a 0xfd412143a7884a 0x1e1403083848813 0x22741dc89350d9e) (w 0x202419786131142 0x1cfc13b827504e6 0x6cc2918775038a 0x77c3bc81c50e7e)) (q (w 0x11660da83848367 0xe741dc87850d9e 0x206c5d6889d00c2 0x77c3bc827704e6) (w 0x1d6412d81c50e7e 0x10520d9c7750366 0x6cc3c04415934a 0x1cfc1fa850a8367))))) (q (q (q (q (w 0x19ac39f4467838a 0x11a618381b3038a 0x11a423384150efd 0x2024308865f04f2) (w 0x1e0413a81df0ef2 0x2cc220ac78504e6 0x1dcc0d9836b0156 0x10543b9853b082a)) (q (w 0x6ce0e2873f0366 0x6ca1b5c07114f1 0x5fa0d9c7850b0a 0x7c1d24415832e) (w 0x9d42c087870b12 0xe960d9877704ee 0x1de419784431545 0xe943c0827504e6))) (q (q (w 0x7c5a844678d9e 0x15fc3bc87871012 0x9d413985230b0e 0xe943c081b30eee) (w 0x7e3c281c50e7e 0x1ddc00f83e70809 0xf9e3b987750366 0xf9c0e284cd0e7d)) (q (w 0x1c406243e78f0a 0x21a43ba846701ce 0xf9436980910dda 0x1de4404861111ae) (w 0x1d6413b827504e6 0xf9c0d98777003e 0x71439f83a50f02 0x6cc1bf8776818b)))) (q (q (q (w 0xf54062801f0eb2 0x1d6412d827704ea 0x3160d98777003e 0xf9404a82970dd9) (w 0xc4430888d704ee 0x9cc1f380c50052 0x1d640d9877704ea 0x7e0e2873f003e)) (q (w 0x7c3bc83cd074d 0xa4188861111ae 0x6cc3bb83e7018a 0x1dda00fc27504e6) (w 0x10943c383f906da 0x234432b83b3075a 0x34407486af0662 0x9cc43480c90052))) (q (q (w 0x71439f807d04ea 0xd439140c5813a 0x27443480c50ee6 0x1cfa062c1c50e7e) (w 0xe720d9c1c51572 0x20b436786290772 0xc1c0d981cd01ce 0x3143ba827704e6)) (q (w 0x9dc13984c88367 0xe96062877506ff 0x1b3c03884650709 0x9e41d283b90f0a) (w 0x1dd40e2873f04ee 0x1b3a1d2c01f018a 0x96c3ac83b91696 0x8121d3c1c50e7e)))))) (q (q (q (q (q (w 0xcc435783cd81d2 0x1c8c04f83a71142 0x1dcc1d2825b0eb2 0x9cc06287750366) (w 0x3163bc827704ea 0x5040a884af0efd 0x1e0435786610e92 0xe7425683310c4e)) (q (w 0x2cec3ba83a71142 0x96c0e687590e46 0x9dc13c827504e6 0xdfc0d9c1c50e7e) (w 0x9e4231427581ba 0x7e0ce801f04ee 0x1e143678071070a 0x3740d982750772))) (q (q (w 0x7a13ac1c50e7e 0x31437680dd0366 0x228c391401f8ef2 0x9cc390847484ef) (w 0x9dc3be427384f2 0x7c0fb810f04e6 0x6cc13a877500fa 0x1cfc06286ed01ba)) (q (w 0x7e0ef8779038a 0x15a425d8179063d 0xa0c24e848b05c2 0x160c24f8a950502) (w 0x114409a85890b0e 0x3161fa8121037a 0x6d408385830981 0x47c1fa855d02a6)))) (q (q (q (w 0x4862c381bd018a 0x122a09ac1b508ad 0xeec01084930ad2 0x31409a85870242) (w 0xb82062c3f508a2 0x84178810b053e 0x25b2090c0c507ea 0x139456c817d0202)) (q (w 0x6d417083190b12 0x31401082f10776 0xfd409084570506 0x42a090c5830b0e) (w 0xa9209ac29f05b6 0x6ce2c3811d06de 0xfd409a83c70502 0x4d62418583018a))) (q (q (w 0x54c08680251099 0x161c0da81af1522 0xf1c2c48319036e 0x4d4141828708ae) (w 0x48406283f50906 0x4d62c4849c804b 0x9425a8583050e 0x6cc06241538242)) (q (w 0x4d2062c1530b06 0x9425a85830502 0x5e41c641358242 0x4d406282f70b06) (w 0x54c0908025096a 0x40c24c85408367 0x6f415d8a2c837b 0xc240d9848b0902))))) (q (q (q (q (w 0x54c09a810b018a 0x4842c1802502de 0x46c20a402587ea 0x4861c181ac818b) (w 0x43209ac1a70ed5 0x5444f28a590b3e 0x18c459e87fe82a7 0x204c31e843b0d32)) (q (w 0x2bec19e861e82df 0x204c31e816f072a 0x1b5c032873282df 0x3940e389a88367) (w 0x35606a863a837b 0xfd426e89b70311 0x42c0c48a10838b 0x71e1b783ac8313))) (q (q (w 0x2a44560811b0219 0x160454841df8b02 0x34459c42738502 0x4fc09e85170112) (w 0x1484139810d092a 0xa9c0d7804103be 0xecc1b7853f0a12 0xb6c2bf81c70b5a)) (q (w 0xa0401084d90906 0x10fc0e28189004a 0xd8408e408987ea 0x151208ec3f506de) (w 0x22408e81c706de 0x31e07480c68113 0x47612d81350e69 0x97412d8b2f0e79)))) (q (q (q (w 0xccc2bf8a84826b 0x15fc1994135826a 0x96c3b783db027b 0xe403f80f4827f) (w 0x16ac050802d00d2 0x164400080cf0b4e 0xa40308003002e 0x1d844f389f5095a)) (q (w 0x1d7c059811d0126 0x1cf40e68295027e 0x4d4068870904ba 0xe00f825b0ece) (w 0x1cf40e68307156d 0x7c200bc25d04b6 0x1d74198854f009e 0x1ab401480930ec2))) (q (q (w 0x734055815b019e 0x7400180d11096 0x96c39e8135002e 0x1d745bd402d84ba) (w 0xc542802d00e2 0x96c39e8017003a 0xe542813d04ba 0x1d841f982c912f5)) (q (w 0x198c1f886ad0052 0x2d3c0ad85050b0e 0x15fc19980770156 0xc08f813501a2) (w 0x212c12e825b0e7a 0x5e10688f48007 0x6c4001c0031509 0x2a4001402d92fa))))))) (q (q (q (q (q (q (w 0x1fe155800280d3 0xf82049c2370005 0xb403f81ed03d6 0x8ca059c0690006) (w 0x4c4034800306ba 0x2cc016807f03d6 0x14f40b582e2823b 0x2cc049811d071a)) (q (w 0xb4034807f03d6 0xe12e80810006 0xb602983cb0a0d 0xc441f280150c59) (w 0x5600f86970782 0x3dc07e8b030e25 0x1a62f287a680a7 0x187a03fc0030009))) (q (q (w 0xc33a880b0662 0x2ce00181988127 0x17ea08ec0031071 0x16042714135803e) (w 0x4f608081970a06 0xbec13880ef1585 0xc521413f8f2e 0x66600189988313)) (q (w 0x7164da83d10cdd 0x53e129814f1075 0x266a0e3c5830f99 0x5520e6c003070e) (w 0x1e414541df834e 0x9f43ff41eb8156 0x9c455a839e83db 0xc0f587ab0156)))) (q (q (q (w 0x8360018aac83d7 0x96e106898d143d 0xfac1f9806b11e2 0xdc405587cd03d6) (w 0x7b20f5c5870006 0xfac1f98527081a 0xfb20f6c3710156 0x20a445381ed0726)) (q (w 0x3443b580ab06e2 0x7ae3fe81eb0006 0x15920f6c98d0d7d 0xfb4120852713b6) (w 0xc3ff8371036a 0xc3c3fe425d8ed6 0x2ac1f583f304ba 0x7ae1b881eb036a))) (q (q (w 0x2ac0f581b71485 0x52c294425d8006 0x12440aa8175088a 0xfb41c7810b053e) (w 0x114c481895907d6 0x6dc1b882a704ba 0xc0a12ec0ab03d6 0xfb41f5825d0bda)) (q (w 0xdc40f581b70156 0x974246841e84bb 0x6dc1f6838f12b2 0xdc405583eb03d6) (w 0x9762c387fc83d7 0x2b0c0f841eb83d6 0x34407680290f9a 0x2ac59780cf03a6))))) (q (q (q (q (w 0x7c63cb804f008e 0x1ffa139c57f0ff9 0x1f34561827316d2 0xc37e80d101de) (w 0x1044dc82c701ce 0x6e40e58103008e 0xc0f8800503d6 0x1f3457d83968083)) (q (w 0x18f41f583f304ba 0x1e5c02780ab1026 0x19aa0dcc0030082 0x8ac4a141f18456) (w 0x13c02381b90156 0x256414483ea8373 0x8ae02780ab008e 0xc05580471559))) (q (q (w 0x9aa0dcc1b904e7 0xe242aa81f91092 0x43c23c8587083e 0x674514817b0ffa) (w 0xc21a82390ea2 0x9d40a780de84eb 0x54c40b8af9086a 0x7ac00284d312b2)) (q (w 0x8ac48181b1123a 0x11c02781b904e6 0x240c52a80030156 0x6e4055804f04e6) (w 0x15cc40b422b8006 0x240c48e822b00fe 0x6e4055804f04e6 0x20cc0f083a28373)))) (q (q (q (w 0xd40e441e18006 0x1fcc0aa862f0592 0x7ac3f584350ba6 0xc05582370282) (w 0x77e0d881de82ab 0xc05589090009 0x12405588c28457 0x176213ac003000a)) (q (w 0x230c01a8061171e 0x1fc05582751662 0xc0f5876b0346 0x9e6001882884ef) (w 0x9de13b822b0ea1 0xc4cd80d113a5 0x1be037828884fb 0x15cc037803b02a9))) (q (q (w 0x5ac13e81ff0dbe 0x7ac11982370472 0x77c3a8891d12b2 0x9dc05582751662) (w 0xee001800504e6 0x13c03f88171205 0x2ac11980ab0076 0x556001822c80df)) (q (w 0xec00285d51205 0x3820efc0030156 0x8b636f87cd15f6 0x1fac58b813f1759) (w 0x7ac01b81a701be 0x185c1b687ab06a6 0x2ac064803b105a 0x77c1a280290092)))))) (q (q (q (q (q (w 0xc03789ff02d6 0x37c0ad800481bf 0xc05581df0092 0x6e425e83ea81bf) (w 0x2ac03780df009e 0xd9c085406f83d6 0x37e0d283eb108a 0x4fe451838506e5)) (q (w 0xec055807b03e1 0x106405d407b86da 0x8e402b80e70ffe 0x17bc4cd81cd02da) (w 0x2ac037876b105e 0x2aa421c40578006 0x2b0c4a081851072 0x1afc3ed87170f9a))) (q (q (w 0x1bf40778003003e 0x7f406480e701da 0x22f43d540bb83f6 0x134c02b87fd0176) (w 0x1dac417863d0076 0x15e055806b00de 0x1f3401b8041027d 0x2cbc0e980ed103e)) (q (w 0x2ac03580570ea2 0x3d201bc06f0076 0x56c597803704ba 0x10603b80ab00fe) (w 0x3ac3e68ac30655 0x1eac03f815b0082 0x1dc59780d100f6 0x20bc31e803b0156)))) (q (q (q (w 0xdc36f806f0ed6 0x15e1d985428083 0x18413880e10f56 0x15d435f87cd1586) (w 0x185c3cb80e901d6 0x1ee00186df105a 0x1ec06480610ae9 0x10401b803b0156)) (q (w 0xc0f5806f0ed6 0xdc0ff86de8077 0x1bc0e680410ea2 0x81435f40418076) (w 0x1bf402080d101a6 0xdc36f80ab0076 0x58a01bc003000a 0x96c21c403b8b6a))) (q (q (w 0xc37e885701ba 0x1044fb87cc8083 0x1ac47f806b006e 0x732020c0031692) (w 0x7cc0fc80a9013a 0x3640f6406f8096 0x10404e86fd00de 0x1ffa037c00300d6)) (q (w 0x1ef41fe8857038e 0x10404e86fd006e 0x2ee001898c80f7 0xa642e18113100d) (w 0x23bc17d832d1162 0x15243f580bb0d7e 0xb3c16587f3026a 0x18dc32983e30852))))) (q (q (q (q (w 0x20b441883550c2e 0x9a43d585950af6 0x1ef43ed87170f2e 0x1dac026809100d6) (w 0x27437e80370152 0x1ec03787510082 0x34e001801f01de 0x34c06cc9d300fd)) (q (w 0x251422040d381de 0xc31840e18766 0x2441c380e101df 0x1f3403d80a90ed6) (w 0x10404e80d30a96 0x38603787510f56 0x24e209ac3590c29 0xb2431180af0282))) (q (q (w 0x15421c832312a2 0x1fc01a89b903ae 0x1ff409a85350ffe 0x1ef43ed8717070e) (w 0xdc054876b0122 0x2742a580e10dfa 0x1ec06987cd00d6 0x156001804100de)) (q (w 0x7344a0803b05d9 0xe1c2a5837d1026 0x1ec06987cd00aa 0x2a404e876b0dfa) (w 0x1f6c38b80410122 0xc00f80370f7a 0x10608f855e8077 0x74202ac0790111)))) (q (q (q (w 0xc52b406f8006 0x133418b838a80f7 0x6d429d83ed0942 0x2261b7844108aa) (w 0x25406a882b0bd5 0x17bc10d86fd070e 0x2ab2057c0031026 0x1b7c05780d3813a)) (q (w 0xc01b87bd0076 0x4d60ff80d481c3 0x1d4440985ef0dfa 0xc01d86df01c2) (w 0x1452069c00301a6 0xfa413780050306 0x79c37e810f0c3a 0xc36f81ff026a))) (q (q (w 0x17bc02280610076 0x1d442be85e11026 0x1600180d300ee 0x34e001809d1045) (w 0x974070c0030459 0xec1a080d30d7e 0x7ba09fc0050f2e 0x21b44bc841b15c6)) (q (w 0x3a407586bf0f9a 0x204c2f7813f01a2 0xec36f87db0e2e 0x143cb80370f7a) (w 0x1afa09fc003003e 0x32446380eb01c2 0x27400287970076 0x38609f875100ee)))))))) (q (q (q (q (q (q (q (w 0x2b0c3e680571071 0x3841a088c701d6 0x1dc4168617042a 0x1e5c04e813f0ea2) (w 0x1b7a002c003000a 0x1403b87bd015e 0x4d202bc0370076 0xec36f88130bde)) (q (w 0x15c3a880050dfa 0x4e43b540058006 0x215a02bc003000a 0x1a6431887ff106a) (w 0x1ef40d880af9626 0x1f34002876b006e 0xc01d805715f6 0x8c40db80ae81c3))) (q (q (w 0x1eac57d80e104e2 0xdc3de87cd00ae 0xc002876b0076 0x1b422c400584ba) (w 0x15e001826e8077 0x792036c00304d9 0xc0f340af8006 0x4d6001826a81c3)) (q (w 0x268209cc00303d1 0xc34c413f8006 0x696001873282d7 0x15f20d3c0031025) (w 0xc40d41b58006 0x71e001882c8373 0x183a0e6c0031061 0x7c00041d18006)))) (q (q (q (w 0x77e00f88b08003 0x16320f2c01f0c09 0x7c2cb41e7803e 0x7ae00f851a83d3) (w 0x1a020f6c01f0c11 0xc47541f1803e 0x85600185c483e7 0x172a10dc003109d)) (q (w 0xc472422d8006 0x97600188f084b7 0x2c12134c01f15d9 0xc342426b803e) (w 0x9be00188e284db 0x92a138c0030c5d 0xc210424b803e 0x9d600f840084e7))) (q (q (w 0x252a04bc01f012d 0xc4b142778006 0xa0e001896684fb 0xe42117c01f045d) (w 0xc4d142898006 0xa7e0018a388517 0x277a155c01f077d 0x7c32342c78006)) (q (w 0xb8e0018558859f 0x2da2181c00312d5 0xc5b343078006 0xc3e001839e8613) (w 0x1e7a188c0031015 0xc59c43178006 0xc7e0018b648633 0x1042191c0031335))))) (q (q (q (q (w 0x7c0b1432d803e 0xcce00f8b8c82c7 0x263a05fc003017d 0x7c0d443558006) (w 0x7c00181ee8353 0xd7600189fa83df 0x81a011c0030045 0x2612103c01f0006)) (q (w 0xc13243618006 0xbb600182ec84cb 0xd6a1b3c00316dd 0xc17a435b8006) (w 0xdb600f8af285eb 0xf2200fc01f05e5 0xc0a442f38006 0xac600182b08293))) (q (q (w 0x2eb20afc00302bd 0xc1b1436f8006 0xdf6001859c86c7 0x2d7a1bfc0030a99) (w 0xc49d43838006 0x75e00181d6870b 0xafa003c003000d 0xc1ab42bf8006)) (q (w 0x5be001816e86af 0x6f20d9c0030365 0xc11841bd8006 0x8c6004807e8007) (w 0x135a1c3c42d0885 0x2407843899506 0x3c646f807e8013 0x9ba092c1010249)))) (q (q (q (w 0x185c0e3438b901a 0xe3e44d807e871b 0x1fa1c8c5d900fd 0x207c58f415182a2) (w 0xb3a1c9ca99023a 0xb2c08e839583d2 0xc2c01489550f86 0x1f94030838d05f6)) (q (w 0x1ec414a83310e3a 0x7c42508392872f 0xc2c43b82990052 0x9741b782fb0056) (w 0xa3c55383b5071a 0x1c743f28295072e 0xb3a0f8c3310f62 0x7a61cc81e910ee))) (q (q (w 0xa3e03b80890535 0x16a214cc18100fd 0x79c2c9429b85a2 0x6411142d18476) (w 0x1d0c03640198442 0x194c10b848e8447 0x6e414f844b047a 0x1fcc441826f039a)) (q (w 0x1ac21c6c7170fb6 0x1fa1c9c02f006a 0x1ac06343979756 0x8942d08ae6818f) (w 0xe660308138844b 0x1762181c4c70605 0x9ba092c157024a 0x17a0abc24d040e)))))) (q (q (q (q (q (w 0x29b43a8405f80f2 0x4b615b812c840f 0x1b402b8b470382 0x23f20e0c5ef0c7a) (w 0x59c0e0424d856a 0x1fa15ac4f709ea 0xbc03f439d9596 0x6bc1de83ec805f)) (q (w 0x7540e583ec873f 0x75608781388397 0x3fa150c2a10215 0x1cc05d426984d2) (w 0x5ee0bd807e8747 0xe9636280e50fa5 0x5fc0c0813702d1 0xe9e5bf89448303))) (q (q (w 0x4542e783a31709 0x344045808c877f 0x1fa045c3bf022a 0x3444cb411590ce) (w 0x2012045c08b005e 0x98c1b141238246 0x3a41a04263928a 0xebc13d83b086c7)) (q (w 0x3740e186fa84f7 0x6fe068842d037e 0xefe01a80490199 0xb3c1d082ad0875) (w 0x2ba156c40304d6 0x65c03f43a18bc2 0x1f0c10a87b2832f 0x296403f42158de6)))) (q (q (q (w 0x52e0a5807e8783 0x1fa1e4c1ad00fd 0x9040aa43cb888a 0x1d140f9874c87a3) (w 0x205c03f43d58e82 0xf9611e887e87c3 0x1fa1f3c11f00fd 0x94c0d6415382a6)) (q (w 0x46403f41218242 0x6b620b807e8233 0xa2a0bec17d00fd 0x46c03f428b8482) (w 0xfa608780e08237 0xe721fec24d00fd 0x2df403f440183f2 0x216c30d81de880b))) (q (q (w 0x221c43b83ff0652 0x734077811d113a 0x25343c541df8372 0x6e4032889d0006) (w 0x206403f400387aa 0xf5634d807e8653 0x10360d183590ebd 0x1b2094c2610251)) (q (w 0x64c29742618bf2 0x1e4c14187ea8327 0x19cc10385328823 0x4a40b6420784f2) (w 0x17a40d385ef1106 0x60447e441584f2 0x105e12083568303 0x1f143e687d30f96))))) (q (q (q (q (w 0xcbc184441f8e1e 0x1f043fe87ef0fee 0xa5410e43098f36 0x1ff43f7832f1702) (w 0xb4a10ec79b0f82 0x30c0d442d3841e 0x1086490879a8353 0x602003c5c7000d)) (q (w 0xc8a08fc11f049a 0xbc20c0c1f916fe 0x904386424d919a 0x1fa178c755100a) (w 0x904191411f823e 0xcbc0e084f6884b 0xc9420184388383 0x10a620a879c864b))) (q (q (w 0x20120e0c6670381 0x10b63f08755082a 0x7062f783e50381 0xf965bf84010645) (w 0x1f42200c87300fd 0xea45a74439927e 0x117422f86408753 0x159417781ec887f)) (q (w 0x1a24120825d1462 0x9142cc42ef834e 0xcc16c41ed83da 0x48e09187fc8067) (w 0x6a05fc0bf0f65 0x6f2122c943009a 0x132c25541bd831a 0x59425542d98286)))) (q (q (q (w 0x2a1c08641438286 0x8a0b2c07f14d6 0xfcc29c40238282 0x110e5a389210766) (w 0x1116230845f0ac5 0x1f02228c1cb0219 0x159a22bc7ef15ba 0x15a1f1c3e31232)) (q (w 0xe0c3b840578316 0x2e1c3ad44598ebe 0x15e0fe805688bb 0xb1c0b684870a21) (w 0x1f0a22fc2410436 0x15fc22c4463882a 0xea4242446588ba 0x1f5c20a87f888cf))) (q (q (w 0x199c15a826e88d3 0x17c438e42b5834e 0x3e607c80fd0e2a 0xeb41d7835f0541) (w 0x26d41e282a281fb 0x11c15342a188d6 0x6fc3e542a38092 0xd7e1a983ee837f)) (q (w 0x78a0f5c33503d5 0x78e16f83bf006a 0x1daa19ac3590331 0x1d7c35687710342) (w 0xa5421f82ea8343 0xedc1da832f1242 0xefe22e845885d7 0xf1622182eb0039))))))) (q (q (q (q (q (q (w 0x185c25081470ad6 0xcbc3b781a70cce 0x51e0e388811242 0xd0c3ff80510df9) (w 0x4ec12e892108ba 0x168c0e388810c6e 0x1460d38689036a 0x24f209dc16b03bd)) (q (w 0x1fc16f803505fa 0x77e16a82a0806b 0xc1a16ac95100fd 0x1dc435686eb067a) (w 0x18d43e142fd8ed6 0xae403f433d8dca 0xc4404986188573 0xd4c56d82e28127))) (q (q (w 0xb8e0dc82170a26 0x1bac3ad8331060d 0x1f021a1c7710d5a 0xfbe3b788050c16) (w 0x1fa0a6c14d00fd 0x5e403f417f82fe 0x6460c8807e82f3 0x1fa221c8ed00fd)) (q (w 0x237403f4459924a 0x107620e807e88db 0x1fa237c60700fd 0x2b2403f434d869a) (w 0xf601e807e88eb 0x1fa23cc4e100fd 0x25fc03f447b95c2 0x120627e807e88ff)))) (q (q (q (w 0x1fa241ca7700fd 0x2d4c03f448796ba 0x12362f1807e8917 0x1fa247c8d500fd) (w 0xe2403f4205840a 0x1246456807e8713 0x1fa249c87b00fd 0x2a0c03f449996ea)) (q (w 0x20e041807e893b 0x1fa182c30500fd 0x20dc03f449f90ca 0x1296431807e8947) (w 0x1fa254c55100fd 0xe0403f44ab8d8e 0x5c60b8807e8703 0x1fa0adc15b00fd))) (q (q (w 0x45c03f439b8736 0xdf61be807e822f 0x1fa0ebc1d700fd 0x65403f415982b2) (w 0x64e0c9807e832b 0x1fa051c0a300fd 0x10f403f40098012 0x316062807e887b)) (q (w 0x1fa090c12100fd 0x4f403f44ad942e 0x106020807e827b 0x1fa1e6c3cd00fd) (w 0x49403f42d385a6 0xe4e1c9807e824b 0x1fa0f1c1e300fd 0xcc03f4017802e))))) (q (q (q (q (w 0x1fe045801c8067 0x34417d802910b9 0x28450e42fb80fe 0x112458683f4895f) (w 0x12e42b7893c8963 0x124225ac43505be 0x43c1b044bd8306 0x17841a8829f06c3)) (q (w 0x39c06c44c1836a 0x1ec26089170993 0x132c26483868997 0x1f043fe822f0e02) (w 0x1dbc3e8871b0fc2 0xbc36144b5896a 0x133614f84c1031a 0x13d411e84890495))) (q (q (w 0xd6e094826f06b6 0xc6412e8379099a 0xcbc3f787e10942 0x199c3fe87d10f36) (w 0x133e0da85a3105e 0x87422b82cb0729 0xa5416485db0f82 0x133c03f85b90ca2)) (q (w 0x71c31e86170c52 0x1ff43f7882f065e 0x1f4438d87e10f36 0x16042ab84b50ede) (w 0xb2e06880d8843b 0x3621cac4410039 0xa7c31d818d1742 0x78a25ac1a70bde)))) (q (q (q (w 0x8bc1c587c101da 0x245c2648701047e 0xb2c3f0871b096a 0x78e3fe87d10ede) (w 0xbea25ac23f0061 0x3ca17dc1c70c2e 0x3ce03580c90176 0x1c043618ba101a5)) (q (w 0x59e0b3824a899f 0x244c5cd838b0912 0xde42678039031a 0xc6412e8667028e) (w 0x1e6c19784a1034e 0x8742ab87fd0fa2 0xcbc17d81e30fde 0x1f443cd87fd0fde))) (q (q (w 0x70c580403983c6 0x344071821f072e 0x78e0a084bc828f 0x280201cc5810071) (w 0x274106421d81da 0x234c1d981d68497 0x274055844111c2 0x1ec03c820d0122)) (q (w 0x70e0e18b8483af 0x173a079c0d101e5 0x344079828501a6 0x3ce212880481a7) (w 0x12841d984150729 0x1f440a388050fc2 0x9a217dc0390ede 0x47407781850676)))))) (q (q (q (q (q (w 0x1b0c17d833b9106 0x245c0fe81fb0746 0x1f8438d801d01e6 0x51c01c88050ede) (w 0x126c49542fb8fa2 0x105417783f30c72 0x20143f087d10942 0xb7c27c84b885df)) (q (w 0xbba1cac07b09aa 0xbbe3e883b5076e 0x1f04361802f1715 0x9f40b5833b0e02) (w 0xbbc19dc7e10e36 0x3cc48b81fd03f6 0x1dbc3e8814705f6 0x160c01cc039100a))) (q (q (w 0xbcc035811481e7 0x9043fe81db0716 0x454022806e85df 0x1742022c18d0d86) (w 0x1ac08a80c9013a 0x344022868d122e 0x69c2f787fd05de 0x1dbc01c80f3100a)) (q (w 0x3cc2c4803881e7 0x19405d86cc8073 0x1ab408780e100c2 0xa7c0c1818d02fe) (w 0x702079c1b50bc2 0x116c28742ef8252 0xbc35642f388c2 0x3ce14f80f3031a)))) (q (q (q (w 0x1ab217dc57f0071 0x1bac00e818d06c6 0x17bc09f80f3053e 0x26ec17e413f834e) (w 0x39c37542fd8992 0x1d6c1df82651402 0x4fc0ff86cd05fa 0xbf63b087710ed6)) (q (w 0x13245bf442585f6 0x7fc372826f0883 0x1ec26084150252 0x168c17d84a108b7) (w 0x6e410b82f3036a 0x1b12230c4250346 0xa7c260818d005e 0xa0c490837906b6))) (q (q (w 0x1fc43ff879d065e 0xbcc23084150fa6 0x18f433385a3042e 0x12840d381b50372) (w 0xd6e21281a305f6 0xf3205ac2c90169 0x16ec07286ad013a 0x2441be40e58ec2)) (q (w 0x34403d849306f3 0x1c0c01780c686fb 0x24445b40c7874a 0x87c0638241128a) (w 0xe9606880dd01c6 0x814064806b0509 0x9044a28091084b 0xbec07283a50fa6))))) (q (q (q (q (w 0xe42c3835b01a2 0xe961e2828286b7 0x1f4c3f887ff0f3a 0x69c333863d0942) (w 0xf161ed81c70c2e 0xcfa156c55b0559 0x1d6a19fc07b0156 0x1d843b3876b074a)) (q (w 0x69c333863d0942 0xe961ed81c70c2e 0x11c435d821d0db5 0x156c275864f089e) (w 0x2524250818d0186 0x1a2412084450372 0x2440ab43db834e 0x7741ed803682af))) (q (q (w 0x7f40fd815d01f6 0xf44441816d088a 0xcfc1e283a50482 0x17bc1ad82fb0942) (w 0x6d42d181a70d12 0x7fc4dd86cc874b 0x1dc43b5813f0342 0x69c31e82fb0ec2)) (q (w 0x3a40b743c5874a 0x7401880d90992 0x1ffc3e181d7045e 0x3a638e87e50fa6) (w 0x1e415184b710a5 0x50449b8091041a 0x90444181830922 0xbec03d83c501d2)))) (q (q (q (w 0x1d82074c3a506b6 0x634575416f88ca 0x2c7c372836310da 0x248414188d304fe) (w 0x18f43e987ff0f3a 0xe0c3dc43c5834e 0x193c22784710f92 0x30c2ad84ed09d6)) (q (w 0x111444181b91292 0x140d386890482 0x7ec0ae80fb03ba 0x220c0b6844503fa) (w 0x3a40b783c50482 0x17bc34485a3074a 0xbec25081a7036a 0xe42c3835b0072))) (q (q (w 0x173c01789c881d3 0x5be0688a01050a 0x1f0c11780c7070d 0x1c743f287d30ffe) (w 0x1a341b080e0818f 0xc9c14281ff005e 0x51c0fa827f043e 0xbec072816f018e)) (q (w 0x69c2f780e900fe 0xe42c381b50bc2 0x6d42d1845a81d3 0x6e410b81a305e6) (w 0xb2426285a483eb 0xe8217dc4c30976 0x1b9431581ff00ca 0x3043004327867a))))))))) (q (q (q (q (q (q (q (q (w 0xc9c2648b7f0e06 0x68c3e987c306b2 0x161407440c18ee2 0x2ec1a140398072) (w 0xbcc21440e994f2 0xc9e0d181b9042e 0xd4411e81110b31 0x7bc0ff81550836)) (q (w 0x6d42f081a70bde 0x68c0dc821705e6 0x220c43686e48223 0x26c00085ae83df) (w 0x6942f5801900ce 0x552000c1b50b46 0x1e40ac434396fe 0x4a44a0870082b3))) (q (q (w 0xb1426584c10fa2 0x6d40dc85a3042e 0x1dbc19f807b0942 0xd020acc03902b2) (w 0xbbc26642c581ce 0x12843cd871b0ffa 0x6d42d1882f08d6 0x68c0dc821705e6)) (q (w 0x1f4401c81590ede 0x1dbc0ed842c82b3 0x5660ac84a10b06 0x3ae075840f095d) (w 0x8ec09380f7000d 0xc8c14f8351047a 0x85c17981b50bc2 0x982003c1a30372)))) (q (q (q (w 0x7f40fd81290e36 0x85c1798415000e 0x6d40dc85ef0b46 0x812093c1a3105e) (w 0x3445cf802f06f2 0x95211dc15901ca 0x2c04b423d813a 0x8f4131813906de)) (q (w 0xd64586844d0c9a 0x1284075871b0f82 0x6d42f0807f08d6 0x2e0d181b9042e) (w 0x1744178809100dd 0x6d42d1800b0b72 0x8ec0ac803903b6 0x49c3b7400b8ede))) (q (q (w 0x25e01c846b0942 0x49e5c283970b9d 0x2a04bc0d3012d 0x1342005c0970b12) (w 0x46c086802d009e 0xfd42c0849d022e 0x25e005803900aa 0x12406781790499)) (q (w 0x43421e802d14b6 0x11fc02a8549079e 0x92016c3f5069a 0xfd4016858b079e) (w 0x2c01c8097004b 0x143c206822c8017 0x2a016c1b9042e 0x1e407e40978afe))))) (q (q (q (q (w 0x156c16740fd8256 0x1d6c22e82b5064a 0x1dac3b0877106fe 0x69c31e87090ec6) (w 0xa3452780de822f 0x2dfc1e68ac30616 0x89c19382210122 0x11ac25081170346)) (q (w 0x4340dd81410ba6 0xe42c28ac5091a 0x6d42d1801d012e 0x5bc00581c70c2e) (w 0x139407e84b90592 0xe400580970b0a 0x288416e830081bf 0xeaa06fc09701be))) (q (q (w 0x149c1a9855508ee 0x2904287851303f2 0x6d42f084490346 0xe207ec1b9042e) (w 0x56c01a415980be 0x3ca01ac7070156 0x11ac3b5811703f6 0x1f4a079c0970072)) (q (w 0xdc1f98921082a 0x144c17983530cc6 0x5bc07981a3064e 0x112404b84a1006a) (w 0x6e410b81a70c7a 0x16140ac801d01be 0xcd43af40358016 0x7d201bc7610ee2)))) (q (q (q (w 0x37e16580970942 0x11dc18d89ed0641 0xb42938555092e 0x1b3422481ab0422) (w 0xd6416486330972 0x37c3b0875f006e 0x139401a81c70c52 0xe41a3801d012e)) (q (w 0xefc3b0402d8016 0x4ac4b480fc806f 0x68c224851306a6 0x118a06fc1b9042e) (w 0x144c06f801d06b2 0x25c01c84a10892 0x68c0dc821705e6 0xdc04b8ab30016))) (q (q (w 0x37e0168097006a 0xf1c25881470f65 0x6e410b807f0072 0x39404b84e5006a) (w 0x1b2016c02d01be 0x7fc2fb86cd0882 0x6840de818d0c92 0x1dc43af86ad07f2)) (q (w 0x85206fc76b0ec2 0x2445bf88d3044a 0xecc1eb80830992 0x84c09b81330aaa) (w 0x11f40bf81830336 0xbfc25c814108ee 0x77c16a8109083a 0xb6c143807b05ee)))))) (q (q (q (q (q (w 0x37c03d81df003a 0x107401a80970016 0x2e12041c039005a 0x107404182850992) (w 0x7043ff4083805a 0x1054094871d0fa6 0x1c2d1821705e6 0x69c0da81b9064e)) (q (w 0x128401b80f38346 0xde04b803908d6 0x35c1e680910bd5 0x1f0c3d9834b0482) (w 0x22340a0802081af 0x85c06b84b1018e 0x860d1807f0372 0xb4041803701ca))) (q (q (w 0x161401a80970072 0x5cc248402d8016 0xd6016814d05be 0x25c06f81910921) (w 0x20e01a802d029a 0x2c01c807b03bd 0x175c1cc820c81bf 0x299c11185ef0122)) (q (w 0xa641208183021e 0x7403d80c10922 0xd404181a301be 0x16140168097029a) (w 0xf3435640358016 0xad4375818d0142 0x1dc43ad845d04ca 0x20e384876b0ec2)))) (q (q (q (w 0x18340f282af05ad 0x20c25080f281bf 0xe404b803508d6 0x2c2c28035006e) (w 0x39201bc16f006b 0x2d2041c03506fa 0xd642b383df0962 0x18dc10b824107f2)) (q (w 0x6e406380d70d12 0x68c03f81a7038e 0xb8425884c2816b 0x1ecc0dc8021042e) (w 0xe40a680e5016a 0xd403f802d012e 0x2c2c28083006e 0x14c2010c00b0b0e))) (q (q (w 0x110c085402d86d2 0x19f4240802d0576 0xe4010800b07ea 0x18a40f482ac805b) (w 0x9740fd863d0c2e 0x69c0e38283056a 0x1d8c384846b027e 0x2c2bf87710ec2)) (q (w 0x15400e40358072 0x1d843ad845d006a 0xe4010802d0ed6 0x2c7c10e86c4806b) (w 0x1e740e08b47031a 0x18f438e87d30ffe 0x6741b882a6806f 0x5b40fd81fd02ba))))) (q (q (q (q (w 0xdc1208883088a 0xfd423584a10812 0x69c34485ef0afe 0xeea01bc1b50b46) (w 0x30c15d84c5029a 0x7f40ae80fb000a 0x220c222816d03f6 0x168c01b83c50482)) (q (w 0x69c0da85ef0d12 0x15fc1fa84810942 0x8401c800b006a 0xb60058587005a) (w 0x8401c85490849 0x2c2c3802d01a2 0x9a2005c00b0b0a 0xbc25240219396))) (q (q (w 0x291c0af86ad0282 0x1dac3b088430ee2 0x199c0ed87670ed2 0x2512016c00b034e) (w 0xd604880a1096a 0x43c09c8061041a 0x2c0da85e10722 0x91a01bc07b0346)) (q (w 0x18452082a900e6 0x163c1138091041a 0x1ec01b849f0282 0x2c0da85e103b6) (w 0xd4c01a83ea806f 0x68c0dc82170a26 0xd41f98438806b 0x18f43fb87ef0896)))) (q (q (q (w 0x2c0168037034e 0x61c16840358afe 0xa7c19180f70226 0xbcc0da85e106a2) (w 0x15c0dc82170346 0x52201cc1a70bde 0x7fc3e082ab0522 0x2d1c197829b0072)) (q (w 0xbcc0d3863d0f36 0x85c287851306ee 0x197c51281a30372 0xc243f7844b04f2) (w 0x69c31e893f0ffa 0x2b0a01cc7f70fa2 0x15fc01c405586c6 0xb40058037006a))) (q (q (w 0x24405083a6806b 0xe4403081d4806f 0xe6005807b041a 0x1ce28982c906bd) (w 0x2482041c00b0245 0xd4c0d3863d155e 0x6e410b844b0a26 0x14ac01040978346)) (q (w 0x1e7416c84c706aa 0x199c225850f012e 0x68c17982790cbe 0x17bc02b81b9042e) (w 0x61c0964021834e 0x1fc40e081fb13c2 0x8400384110f26 0x11a40d3866701f2))))))) (q (q (q (q (q (q (w 0xccc159802a8043 0xddc41e818f03ce 0x7ec0fe85930b32 0xc94289850f0536) (w 0x1e5c225816d0286 0x1c5c3f587ff071a 0x69c31e85ef0042 0x9e432f81c70c2e)) (q (w 0x11a40dc821705e6 0xdc0da85e10072 0xb400580350346 0x80c0398a308043) (w 0x8422387d311d2 0x197c0dc8217006e 0xb40d1800b04f2 0x49424f4021806a))) (q (q (w 0xae00581db00f6 0x144088827f0dc9 0x11a43f8879d0f86 0x2441e640738016) (w 0xd54575894511a6 0x3e40398a470482 0xac23481a70cce 0xb400580350042)) (q (w 0x14402a838280e7 0x81c3ff87970f7a 0xac23481db00e6 0xb400580350042) (w 0x8401584690ada 0x9e432f802d006a 0x34443c40218016 0x18404882628057)))) (q (q (q (w 0xb606880cd0196 0xa40178ac3084d 0x71c30b8525005a 0x68c04581b9042e) (w 0x34407280d90056 0x160c010c00b0042 0xd601b80388057 0x6d42d181451289)) (q (w 0x20a01bc1a30016 0x8601580210b0e 0x1c02015c28d0291 0xdc48b823f04fe) (w 0x1a8a01cc46b000e 0x166c36f82f90d56 0x26d40e282a10766 0xac1d740559416))) (q (q (w 0x2d1c0e083b30252 0x1ada015c63d065e 0x15fc01c40738176 0x392045c0211086) (w 0x70c14240978b06 0x160c05ac02f01a2 0x22e0458097005a 0x17d204bc17705fa)) (q (w 0x1e7437281c10746 0xac04d40c78fa6 0xbc1c986b704ca 0x50407f817d0b62) (w 0x640c18187031a 0x904441888d128a 0x168c0d380f9018e 0x85c0d182f3036a))))) (q (q (q (q (w 0x7f40ff81fb0372 0x15403c8005000e 0x7fc0d3863d03b6 0xae1fb846b000e) (w 0x68c0da85e10069 0x220c011888c806b 0x68c03d80350182 0x156c13a87028047)) (q (w 0x24840e0827f076e 0x1f4c3ce86e5168e 0xac435b40358c7a 0xa401783930272) (w 0x5040bd817d021e 0x220c4468183031a 0x69c07c8023006a 0x71c30b81b50bc2))) (q (q (w 0x6e410b81a305e6 0x1c0ff81fb0016 0xe4015801d000a 0x2c045802108d6) (w 0x161c01c4007812e 0x1e0108097000e 0x8607280b50059 0x842c3808b0105)) (q (w 0xdec2964007800e 0x8e13b80ef0043 0xce408e82b70435 0x21ac33f802306da) (w 0x1c243b083570492 0x17bc02b81770ec6 0x1da43b58771034e 0x8e42180070016)))) (q (q (q (w 0xae03083e90721 0x8e011817701c9 0x13245d0818d0511 0x2034144402d8162) (w 0xd7202ac2c506c6 0x1c0411f838b0746 0x69c2f781db00aa 0xb442840558fa2)) (q (w 0x9fc54b402d80f6 0x1f02016c02d0632 0x8bc1c5835d043a 0x1540168701047e) (w 0x17bc3f0871b0fa2 0x1401181db034e 0x1562bf802d81a6 0x2c05a802b0199))) (q (q (w 0xd9402e402b81a2 0xcc217841307a6 0x44c14984728067 0x7c1e184eb0fd2) (w 0x30c20b83ff0b7a 0x168c07c8355030e 0x220c0dc8949036a 0x7ec3448241088a)) (q (w 0x69c2f7816d03fa 0x8c00381d6803f 0x634036405780aa 0x39c0768b7f0d8a) (w 0xcac1ba832c80bb 0x2c7c12d841b0c66 0x7402e81ef0dca 0x17bc01180d900ae)))))) (q (q (q (q (q (w 0x71c31481a70c7a 0x1543ff87e50e3a 0xd8c2fa81ee80af 0x1c121805104fe) (w 0x2c3fc84530046 0x15402b879d0ffe 0x17443c8a9880a3 0x14400e8b1f0ca2)) (q (w 0x1ffc02b879d0506 0x185c0d385ef0fe2 0x1460058055038e 0x193c3f481dd0f49) (w 0x156c20b801909d6 0x168c07c801f0186 0x220c0dc8949036a 0x7ec3448241088a))) (q (q (w 0x660d385ef02da 0xacc19b837b1079 0x9f41838565030a 0x3b437e8b1d0d7e) (w 0x90434480d90992 0x5b40fe81fb1106 0xf4436f81a70bde 0x8c02a80510032)) (q (w 0xe0a00fc00b000e 0x90c1d187bd1586 0xedc1da81ec80bb 0xa5409d806d859e) (w 0x1e5c192805d003a 0x1fac3f986df003e 0x7ec0fe80190e2e 0x9041e8816d088a)))) (q (q (q (w 0x17bc31e868900a2 0x8c0038453034e 0xd0a00cc00b00aa 0x69c38e80c706c6) (w 0x7a40fd80e0803f 0x7c00e83b9006a 0x1b14017817f021e 0x7044908183031a)) (q (w 0x15c3ce8283065e 0x71c31e85e10c2e 0x1f943ff81a7036a 0x11ac02a80230e3a) (w 0x37c583401f8032 0x1b7435e811d0066 0x100c2768b0f0df6 0x105c20383ff07f2))) (q (q (w 0xd5418f80c30ab6 0x71c30b888301f2 0x9040d38689088a 0x90419181fb000a) (w 0xf44003802d0032 0x2c02a8023003e 0x1540118007083e 0x9fc38140198016)) (q (w 0x30c0cf8000803f 0x10cc1fc826d04ce 0x37407c84c7070a 0x69c3448241088a) (w 0x87c00f800500fe 0x60df80e301ba 0x6cc0c6806100e5 0x7ec0cf868d034a))))) (q (q (q (q (w 0x1f3422387d30352 0x17bc000870f0f8a 0x6403f81bf034e 0x8c003800b00aa) (w 0x2012003c5830003 0x1c04140198482 0x1604000c0010b0e 0x1dbc00c8036800f)) (q (w 0x660008585000e 0x200fc5890001 0x1c40240238816 0x90c036801c800f) (w 0x9cc2b287c10806 0x6142df867b0042 0x7f41cb833b0d86 0x1c6c3e8835d03f6))) (q (q (w 0x904222888302da 0x6422987f7000e 0x2c0d386890bde 0x162400085850046) (w 0x1614000400b8002 0x245c1cb8b9e8033 0x6d42f080238056 0x2e00f80190016)) (q (w 0x15943e083f305c9 0x660d3868904e6 0x1b0c33d81850b7d 0xcec00c83970042) (w 0x1c6c1ae81fb03fa 0x1114441816d0fa2 0x1a242f780070482 0x2c3b78039034e)))) (q (q (q (w 0x8a003c0010b12 0x6d400385e10b12 0x600085850002 0x1d8404e84b50645) (w 0x83423a837303f2 0x1e000808100ee 0x1d5c3a283f906a9 0x439e87510e8e)) (q (w 0x6600080808017 0x1ec00c8077023d 0x174a003c007003f 0x15fc00540218afe) (w 0x2e21a80070042 0x86104816501e9 0x3341258475041e 0x1c03d800b00ee))) (q (q (w 0xc740c180988017 0xb2435682f902fa 0x57c4d28a470282 0x1dc43b08ba9098e) (w 0x199c3b4876b0ece 0x8e13c865f034e 0x1fcc3fc8b0f06a9 0x9bc0f189368057)) (q (w 0x21a4125809116fe 0x8c23c807b00fa 0x1c115800b0afe 0x272c0f5400b8032) (w 0x131c1fc838302d6 0x1d9c3b887610ebe 0x199c3b187690ed6 0x82011c1a70d12)))))))) (q (q (q (q (q (q (w 0xec23a80d90496 0x11e2010c07b00ee 0x6411580210112 0xe72005c0070016) (w 0x3c40bf81690412 0x64010c3e7002e 0x1e003800b00f6 0x20406880b514e1)) (q (w 0x163a003c001000e 0xfbc018400b8552 0x168c31b86890b06 0x8ac0da81c7034e) (w 0x1ec003807716b2 0xb600385870032 0x1344b0813108a1 0xb42c384750abe))) (q (q (w 0x1ec03b820d1516 0x29c2003c0070032 0x50417d402d80f6 0xce2c080068063) (w 0xf201ac395000d 0x3d401380b30692 0x2740fb801312c2 0xb423a804b0cda)) (q (w 0x9ec14e810b041a 0x892009c07b00ee 0x20143e083590062 0x24404e8b7f11a6) (w 0x1dbc00e8077041a 0x640198435006a 0xa1c5298312805b 0x4c23a829d009a)))) (q (q (q (w 0x1ec003802d04f6 0x162400c8077041a 0x2740c04013800e 0x8ac005886908ea) (w 0x1ec00c80330026 0x2a009c0070b0a 0x46415c402d8a76 0x11d4026855f0396)) (q (w 0xc603d8077041a 0x1c018822b0059 0x7c00c801300f6 0x58c21b40078596) (w 0x18ec1fd809505da 0x22042db823f1282 0x1c040d385ef038e 0x1f8438d87c1013a))) (q (q (w 0x43aa40138036 0xa344f3879a803f 0xeb41d880050766 0xf9c08f8b4f0052) (w 0xb6003837300fa 0x9ba018c0070f35 0x63405e888302ce 0xedc03880bb0d86)) (q (w 0xa0c54b876f076a 0x18f433384210062 0xb400e8007034e 0xdca018c4a1003e) (w 0xce00383f7080a 0xb401980310009 0x19ac05b402d803e 0xa7c5bf818d118e))))) (q (q (q (q (w 0xecc0e781f90646 0x1c0d3811d0c7a 0x5c15e803180fa 0x6403e802d0afe) (w 0x1e7406d88908067 0x5ec4f381830eb6 0xec40a683b3051a 0xa4086805f075a)) (q (w 0xf9c01083fd169e 0x15fc00b80070066 0x8600c807d005a 0x231c43481570ddd) (w 0x1c2c3c7879d005e 0x1c010832f1586 0x8600c802d0afe 0x2a6c5b5836b1635))) (q (q (w 0x1c405d86c48067 0xd63f886e503e2 0xbac37c827f0bc9 0xcc01a8383060e) (w 0x18f408e825d0656 0x71c30b81a70cce 0x2dac4e68b1a806f 0x2b0c3ce8355005e)) (q (w 0xe6003832f08ba 0xb4c58f828b0eb9 0x17bc01c811d006e 0xee00e8007034e) (w 0xb4250857f0042 0x15fc01840218032 0x134434802f1586 0xb400b8943057a)))) (q (q (q (w 0x5e00c807d000e 0x100423385530759 0x1f400b83e708f6 0x841fb802d0032) (w 0x9742bf8032802f 0xe2018c007023a 0x5c00c80310afe 0x62c17a4031805a)) (q (w 0xdc01a836704d6 0x10fc19583b70afe 0xcbc02982831242 0x18f433389490062) (w 0x7420281a70372 0x1c01083f7002e 0x5e0028019005a 0x43a380a30fa1))) (q (q (w 0x28c00b87d08043 0x5e00080170e8e 0x10400b828f0031 0x62016c0170032) (w 0x10400c403186e6 0xea018c0170062 0x64018857f0942 0x3a4366403b805a)) (q (w 0xecc019803508be 0x47412e80370656 0x69c01c85ef0c7a 0xc42bf8007003a) (w 0xd2025c02d0032 0xcac1d9803308be 0x17bc31e811d04ba 0x69c01c80230056)))))) (q (q (q (q (w 0xc42bf8007003a 0xec00b802d0032 0x117c58f40238096 0x47401b83b30eba) (w 0x740d380390bde 0xb4018857f000e 0x10400c802300e2 0x8400280170032)) (q (w 0x86003866a802f 0x1143618a270e01 0x8e3b7801701d6 0x8c015c0770229) (w 0x1a92011c01f002e 0x1dbc14f80d5031a 0xa5c0fc81d302c2 0x250c08a89ef009a))) (q (q (w 0x17dc00f801700fa 0x1c0200fc007036a 0xc5c513802916b2 0x1c3cd86c3031a) (w 0xb63b787ef022a 0xb403084570f35 0x71c314801f003a 0x1400380170046)) (q (w 0x115200fc0170b0e 0xa5c5bf832303f2 0x6400f80170b06 0xa5c2c183e4803f) (w 0x5e00b8019003e 0x404083730fa1 0x4040802b003f 0x7c14b85d08047)))) (q (q (q (w 0x400b80810046 0x8e55c8b84803f 0x7c06883e714b9 0x7e00080170102) (w 0x173a015c20f1475 0x8c068802b118e 0x4040802381a2 0x5e00b801f0b0e)) (q (w 0x160400b401f8b0a 0x2ac03b815a8057 0x1f44009876e805b 0x1f42009c019005a) (w 0x1c0d3863d0846 0xc60738ab8805b 0xb43e882450039 0x640388031000e))) (q (w 0x1e6c1988ba0805b 0x10ec18780610192 0x69c31e80a10162 0x7454b87d10126) (w 0xb400c80070042 0x43 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,569518312129322200471960215577),(2,1966192),(3,1695930),(4,9150625494890412605555),(5,8634112174271495790734),(7,120410080764018),(9,9150621011632018563104),(10,258938448018291339841239269359849318492178955393761286),(11,1966266),(12,1523894),(13,1117019163707261025),(14,1753174),(15,2039994),(16,623996741687158966189921796128),(17,136904231542817),(18,1135043461311684722),(21,2072762),(23,1187983),(30,7674777876552794341512),(31,103366643630194),(32,15503646834),(44,64382089098023535004270728),(45,1040449174217523315),(49,1504280895992488006),(52,8486511197880870289497),(55,15100756113),(58,623992510225406860959541330074),(61,1695887),(64,1490998),(66,6774948800129883323955737816694798),(70,85772108693537),(82,8634116675671562698867),(87,1396146674501828630),(90,15033557025),(95,70730425570698803507068954),(98,132506654679182),(120,127005875323022),(130,1035941725963894926),(134,12081004712),(141,15503532199),(144,8375664074963968802930),(147,15033663521),(151,7708211984171665776226566818062434),(154,175925887434784),(158,8892384613398117712041),(164,481935193277063238),(165,12550774955),(167,129205167038621),(168,15772115115),(169,129205166882958),(170,32989040082969),(173,10335994001),(184,16644530319),(186,102815746965618),(188,11476983951),(191,11812520078),(196,129205167079578),(201,1085493966584332461),(202,15503532177),(203,16174686377),(204,563003285842837578),(211,413),(214,1080993118688862322),(215,12148170866),(218,432),(219,12550824050),(220,420),(227,428),(228,986402131404865678),(230,424),(232,481935743771099215),(240,6936868843000473018281953585455155),(249,4243215057748501389391),(256,8634062628076712706202),(258,10738679953),(262,13892796566),(264,136901614207129),(267,3449203),(280,1761467),(302,53332488618016),(303,128657558978711),(311,4026925088),(312,517972787932512298),(319,1286297),(322,123155504037921),(337,15167840370),(339,124258908258418),(351,517967839459205205),(352,103916399558813),(353,116562259992721),(355,563013732679901244),(369,66194370739048437453832234),(371,136354609979506),(372,14020088508102268911645),(385,4612194984015260409898),(386,16174710961),(388,614090803668837668371406004311),(390,1504246261309063182),(391,66194370657973198062354454),(392,76169927396920719559032864),(401,4026990624),(404,132502762373262),(414,6937208072120736654353789046415415),(418,14698569870),(423,1008923428546789520),(427,309519468376650186454355689504),(439,47834259308566),(448,1117019163975827610),(452,1058470169796780186),(453,1116971880008876064),(455,12684992654),(459,1253521),(461,132506923147430),(462,15503655095),(463,136903292002418),(468,968389931717550246),(478,136905640812658),(480,102815948292238),(484,846779545558401138),(485,136904701427881),(490,129207784521915),(492,74961665925842512922214550),(494,134155586650226),(496,129205234262170),(497,7708172374925484602595248007774234),(499,15503646887),(502,134154512908402),(507,15705333875),(510,127005875413142),(514,1040455773099507895),(529,7140032177226189398194071995605024),(530,123156040990753),(533,896344759624742151614636867626),(536,12617998450),(538,15436898419),(553,15705358563),(556,11409891470),(566,132506654916777),(567,1058470171877425339),(572,1053968771273375951),(573,127008022921399),(577,102815948218510),(579,132503433461929),(581,129205167120538),(582,136904701657257),(583,1049465169229775018),(585,13892845722),(588,129758144512187),(593,132502292406414),(595,1121520564580032626),(596,129205166882930),(597,9298217461877927280794),(598,1058472368820109454),(607,1139547610090455154),(623,1080994218401956027),(632,16375799922),(652,136355885244595),(667,139100771557490),(688,623994323983093688972834766890),(719,102816485294234),(736,111829881547431942942285874),(740,1053921485226065969),(750,1135037413930401981),(752,3547447),(763,3547457),(779,3514703),(784,1121519466343170129),(788,3514711),(793,12618009843415447429145),(795,3514715),(816,3481963),(817,14765744338),(842,871585959134110393705056444448),(1039,14698094734),(1053,12617998506),(1084,128657558978720),(1088,3514721),(1090,123707608768654),(1095,1139531116141191322),(1102,3449175),(1117,1139531114798792861),(1129,1135030266030686301),(1140,8634112177563386011744),(1148,120410080772283),(1149,129206173802669),(1153,1053962723422486682),(1155,103366643867802),(1168,12987016787981905813536),(1175,13355960682153647882282),(1177,9298001285247925452954),(1196,120410617782426),(1216,1085494518957400233),(1221,15101026457),(1230,127007620407462),(1241,1013413832088191132),(1248,1008892086827352125),(1265,100949106403997718168084494),(1268,9298280538664613544106),(1282,102816619479190),(1292,103366643630231),(1326,12282282144),(1340,120407060586646),(1343,136351656902713),(1358,8634085150470546735193),(1362,12550865079),(1365,9298167934925336166493),(1372,12282232989),(1377,1080987069696835665),(1390,103367400792108542871592982),(1394,1139513522210095258),(1415,9298212975316300472413),(1447,116010759012502),(1450,1139531116342124698),(1474,123155772473377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1c31e86950fa1 0x4c0158021034e 0x8604382188027 0xbc25183e70ea9) (w 0xa92015c0170002 0x140c1a7899d07b2 0x125410589810966 0x434182848708da)) (q (w 0xe7403b83fd169e 0xf9c00b80070736 0xff40108a5c805b 0x1f423d83a9075a) (w 0xfdc4c08485080a 0xac00c83e7005a 0x162400b8013000e 0x2ae40404007802e))) (q (q (w 0x609380d10002 0x1e00380170b12 0x1b4435189e30db5 0x1b5456e86da8043) (w 0x7c003402b8da2 0x5c2c48012800f 0x400c80070082 0x5c2c280170b12)) (q (w 0x416f800e8003 0x416f83d5086a 0x3e2548000800f 0x223c28c84df0af1) (w 0x95c45d841916aa 0xf2009c001014e 0x3402480590586 0xfac0c181f914fe)))) (q (q (q (w 0x9bc191838b021a 0x8e412882290ae6 0x1fda006c0010296 0x23e4164801784e2) (w 0x9c00687ef0002 0x4c0a58141111e 0x804000400d8002 0x6612780008027)) (q (w 0x200fc1510001 0x2b40004027836e 0xc604f8000805b 0x2019c0a90001) (w 0x8cc0004035846a 0xe611b8000806f 0x201dc14b0001 0x94c000403d8362))) (q (q (w 0x12e4c58000808b 0x2026c8850001 0x20ec000405182ea 0x156253800080a7) (w 0x202bca050001 0xf04000405988de 0x17e50c800080bb 0x2036cae50001)) (q (w 0x241c00040718906 0x1e6245800080e7 0x203ecaa50001 0x24cc000407f8792) (w 0x21e1f080008107 0x2044c1890001 0xb04000408b8712 0x25624c80008127))))) (q (q (q (q (w 0x204bc4ab0001 0xb9c0004099825e 0x2761c080008137 0x204fc59f0001) (w 0x14dc00040a182e2 0x29e0c980008147 0x201fc03f0001 0x2400040a98462)) (q (w 0x16e02d80008013 0x2055c1ad0001 0x12b400040ad8242 0x2ce0a980008163) (w 0x205bc14f0001 0x116408640018862 0x17604f805d0177 0x256424783150279))) (q (q (w 0xc1408680bb07e2 0x4c04f8039009e 0x7c2b0409f814e 0x10d402c40a78282) (w 0x1e54587892080b3 0x32405c80968177 0x13c02385710cc6 0x22c0448095010e)) (q (w 0x3404e4097805a 0x25c2c0802d0ffa 0x2841a2400d886a 0xb4006809d9206) (w 0x1fba006c435012e 0x162c04f8141002e 0xb403d81c90592 0x2740068435012e)))) (q (q (q (w 0x3621a8097005a 0x34068849310f1 0x3621a802d012e 0x5e02c807b0161) (w 0x25e054800d08f2 0x5c00e85810611 0x9fc19e409d8152 0xb340e8819911a6)) (q (w 0x1f041ac87550fee 0x227400e809d0f36 0x27605480170372 0xa542e0835903c1) (w 0x1f243d987cb0f1a 0x227410b809d0e8e 0x5c00e80970372 0x3a006c0a9001a))) (q (q (w 0x26a00bc00d0066 0x3600b8453001a 0x6a00bc0d10849 0x3600687d10066) (w 0x198454e892f00d1 0xa9c00e81cd061e 0x4140238141103e 0x18400384530152)) (q (w 0x12403d81c90592 0x27a2003c02d041a 0x22c04a83eb0aee 0x2240438435009e) (w 0xb4006801f001e 0x7e2bf800c8037 0x23c008828100e9 0x20c18881030766)))))) (q (q (q (q (q (w 0x8453c8211003e 0x56c01480810c66 0xd4c0278043068a 0x4c01d890304be) (w 0x185c016801d001a 0x6c05481c70c52 0x55436b4007800e 0x83402f806b0472)) (q (w 0xd4c0f04011805a 0x23a40a082e31206 0x1f2c3a3802d0026 0x1f2400e878d052a) (w 0x10e05481c70c52 0x8e42bf83570fa5 0x10c2c2803f0f9a 0x1c3c3e2802d001a))) (q (q (w 0x1d1c008801b0f96 0x2cc0054007800e 0x3a005c0a900f6 0xa007c00b00b2) (w 0x188412e40038772 0xbc01080e711a6 0x3406480cf0052 0x2c00181c70c2e)) (q (w 0x7c054801d000e 0x184035802a8023 0x18a400e80030022 0x1c00580a9038e) (w 0x149c16380ba8007 0x12fc1ee8085000a 0x33c0138029005e 0xa8c01f82390b0a)))) (q (q (q (w 0x71c31e86170006 0x3c229800d034e 0xe01980070016 0x2e00380330015) (w 0x19415982bf0029 0x74430b863700ce 0x71c474836f0292 0x1641ac81f30f96)) (q (w 0x1ecc38787c50e8e 0x463e4878d052a 0xd43e5823906ad 0x1f3438787c5001e) (w 0x740088585014e 0x1f4c005800d0152 0x3e0038003003e 0x234c05f89c107c5))) (q (q (w 0x1a2400780910062 0x29c0e381a70c6e 0x2c2c2801f0fa6 0x3400380030f66) (w 0x1f2001c033002e 0x1ca003c32303f2 0xcc00180070472 0xe00680030046)) (q (w 0x9ba003c1af00d9 0x194371400b8472 0x4d2006c01d0eaa 0x2bc0ce80370472) (w 0x12c53f800d0eaa 0x2a40da85f70bc2 0x32a006c0330006 0xcc00680d10142))))) (q (q (q (q (w 0x15a001c0030b0e 0xc03b80cf02f2 0xcc001803d0072 0x1ac418186b48007) (w 0x1af404c86c50b92 0x28402e400d8d8a 0x462ee8502801f 0x13200ac0930069)) (q (w 0x24051858b0142 0xe2a00bc0030076 0x8e400b89b3170a 0x4340ca803f000a) (w 0x5e001803b0012 0x6e03d838f0069 0x232007c017001d 0x12410640178096))) (q (q (w 0x861c587fc803f 0x8406884f10191 0x162c11c81d900de 0x41c004800700fe) (w 0xcc001800f0206 0x185c186878c800f 0x2b0c55581c704ba 0x13c1648029005e)) (q (w 0x2dc47d80b30b0e 0x6c2bf80530112 0x26054805b0076 0x1bd2007c02f00e1) (w 0x1f2c3e987cd05d2 0x5456188d304ba 0x161c0d386890026 0x404003857f0012)))) (q (q (q (w 0x3c01d80330036 0x2600180a900b6 0xd405a8045002d 0x3c00480d10196) (w 0xc02d803b0066 0x60c00540098152 0x1ec106817f00be 0x5fa005c0030236)) (q (w 0x19840c1842b00c6 0x71c0e6826f0c2e 0x2c56181410472 0xfc12c827f050a) (w 0x65408d8449051a 0x15fc086848d0796 0x2405580070b0e 0x33a005c03b0006))) (q (q (w 0x32007c02f09e2 0x19840d38689031a 0x160078005039a 0x3606882051709) (w 0x7c11c800504de 0xef403f8449015a 0x2c0818055073e 0x1c2c3857f0282)) (q (w 0x14400180090156 0xca2002c0330012 0x2a402d803b0142 0x1e00280030b0a) (w 0xa044ce80110001 0x65c236807b054a 0x43408d80c5092a 0x161401280a90076))))))) (q (q (w 0x1400180070b02 0x401980508003 0xe5c2114001800e 0x8e41918a7f0fa2) (w 0xfb400f81c71102 0x642c481af03b2 0x2a400e810300fe 0x1c2c085850002)) (q (w 0x1fc00c800d000a 0x40c00280070b12 0x292000c0330002 0xcc078807900f6) (w 0xf9c054805b0076 0x402080030002 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h60 h61 h67 h73 h79 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z4165 u60 60),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u32 Z1406 32),Z2342,Z3637⟩,⟨Z581,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u128 Z2905 128),(R Z3959 u60 60)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),(R u128 (R u127 Z3292 127) 128),Z4095⟩⟩,⟨⟨Z261,(R Z1469 u61 61),(R u63 Z2385 63),Z3716⟩,⟨(R u79 Z648 79),Z1780,Z2700,Z3886⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),(R Z4018 u23 23)⟩,⟨Z1242,(R Z2195 u59 59),Z3337,Z4115⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u32 Z1504 32),Z2479,Z3760⟩,⟨(R u79 Z752 79),(R u98 Z1836 98),(R Z2751 u125 125),Z3915⟩,⟨Z1023,Z2041,Z3017,Z4038⟩,⟨(R u18 Z1299 18),(R Z2249 u60 60),Z3493,(R Z4131 u60 60)⟩⟩,⟨⟨Z512,(R u32 Z1617 32),(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨Z795,(R (R Z1900 u69 69) u97 97),Z2802,Z3937⟩,⟨(R u18 Z1087 18),Z2093,(R (R Z3198 u61 61) u64 64),Z4056⟩,⟨Z1355,(R Z2299 u61 61),Z3579,(R Z4149 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1424,Z2356,Z3661⟩,⟨Z612,(R u98 Z1740 98),Z2653,Z3873⟩,⟨(R u82 Z912 82),Z1959,Z2921,Z3985⟩,⟨(R u32 Z1199 32),(R u98 Z2154 98),(R u128 (R u127 Z3298 127) 128),Z4103⟩⟩,⟨⟨Z300,Z1478,(R u63 Z2396 63),Z3722⟩,⟨(R u79 (R u73 Z656 73) 79),(R (R Z1796 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨(R u18 Z981 18),Z2016,Z2971,(R Z4024 u23 23)⟩,⟨(R u73 Z1264 73),Z2211,Z3417,Z4119⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1513 32),Z2488,Z3764⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1852,Z2761,(R Z3922 u23 23)⟩,⟨(R Z1046 u23 23),Z2047,Z3111,Z4042⟩,⟨(R u18 Z1308 18),Z2254,Z3505,Z4135⟩⟩,⟨⟨(R (R Z533 u9 9) u15 15),(R (R u32 Z1628 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R u79 Z805 79),(R u34 Z1906 34),Z2871,Z3944⟩,⟨(R u82 Z1103 82),(R u73 Z2100 73),(R u128 Z3214 128),Z4060⟩,⟨(R Z1367 u59 59),(R (R Z2323 u111 111) u125 125),Z3595,Z4153⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1436,Z2361,Z3682⟩,⟨Z618,Z1752,Z2678,Z3878⟩,⟨Z926,(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z4002⟩,⟨Z1211,(R u98 Z2161 98),Z3321,Z4107⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1495 u95 95) u125 125),Z2448,Z3733⟩,⟨Z671,(R u34 Z1802 34),Z2732,Z3906⟩,⟨(R u82 Z998 82),Z2020,Z2992,(R Z4028 u23 23)⟩,⟨(R u73 Z1273 73),(R (R Z2222 u111 111) u123 123),Z3447,Z4123⟩⟩,⟨⟨(R u73 Z455 73),Z1533,Z2525,Z3787⟩,⟨Z777,Z1868,Z2778,Z3928⟩,⟨Z1064,Z2063,(R u128 Z3116 128),Z4046⟩,⟨(R u82 Z1325 82),Z2259,Z3525,(R Z4139 u60 60)⟩⟩,⟨⟨(R u79 Z544 79),(R (R u32 Z1632 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨(R u79 Z812 79),(R u34 Z1918 34),(R (R Z2880 u55 55) u64 64),Z3950⟩,⟨(R u82 Z1113 82),(R u73 Z2109 73),(R u128 Z3218 128),Z4064⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3615,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1446 u96 96),Z2365,Z3688⟩,⟨(R (R Z639 u9 9) u15 15),Z1765,Z2682,Z3882⟩,⟨Z948,Z1997,Z2948,Z4011⟩,⟨Z1218,Z2179,Z3328,Z4111⟩⟩,⟨⟨Z353,Z1500,(R Z2459 u64 64),Z3741⟩,⟨Z713,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3911⟩,⟨(R u82 Z1009 82),Z2028,Z2998,(R (R Z4032 u23 23) u60 60)⟩,⟨(R Z1283 u81 81),Z2230,Z3458,Z4127⟩⟩,⟨⟨(R u73 Z489 73),(R Z1552 u96 96),Z2541,Z3799⟩,⟨(R u32 Z791 32),Z1880,Z2787,Z3933⟩,⟨(R (R Z1075 u69 69) u81 81),Z2076,Z3194,Z4051⟩,⟨(R u82 Z1332 82),Z2275,Z3574,Z4144⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),(R u34 (R u1 Z1669 1) 34),Z2624,Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u128 Z2899 128),Z3955⟩,⟨Z1167,(R u34 Z2128 34),(R Z3228 u125 125),Z4085⟩,⟨Z1394,Z2332,Z3620,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1411 32),Z2343,Z3639⟩,⟨Z598,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R Z2908 u119 119),Z3960⟩,⟨Z1182,(R u98 Z2145 98),(R u128 (R u127 Z3293 127) 128),Z4097⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1470 u61 61),(R u63 Z2388 63),Z3718⟩,⟨(R u73 Z650 73),Z1789,Z2706,Z3895⟩,⟨(R (R Z966 u67 67) u81 81),Z2011,(R Z2962 u123 123),(R Z4020 u23 23)⟩,⟨Z1248,(R Z2196 u59 59),Z3339,Z4116⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1507,(R u128 Z2480 128),Z3761⟩,⟨(R u79 Z755 79),(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),(R Z3916 u60 60)⟩,⟨Z1032,Z2042,(R u128 Z3108 128),Z4039⟩,⟨(R u18 Z1302 18),Z2250,Z3495,Z4132⟩⟩,⟨⟨Z521,(R u32 Z1618 32),(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨(R u32 Z796 32),(R (R Z1901 u69 69) u97 97),Z2804,(R Z3938 u60 60)⟩,⟨(R u18 Z1088 18),(R u73 Z2094 73),(R (R Z3199 u61 61) u64 64),Z4057⟩,⟨(R Z1363 u59 59),(R Z2300 u61 61),Z3582,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1428,Z2357,Z3665⟩,⟨Z613,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2654,Z3874⟩,⟨(R u82 Z914 82),(R Z1979 u55 55),Z2922,Z3993⟩,⟨(R u32 Z1200 32),(R u98 Z2157 98),(R u128 (R Z3316 u96 96) 128),Z4104⟩⟩,⟨⟨Z307,Z1481,(R u63 Z2399 63),Z3724⟩,⟨(R u79 (R u73 Z657 73) 79),Z1799,(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R u18 Z983 18),Z2017,Z2972,(R Z4025 u23 23)⟩,⟨(R u73 Z1267 73),(R (R Z2217 u111 111) u123 123),Z3427,Z4120⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1515 32),Z2499,Z3765⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1854,Z2762,Z3923⟩,⟨Z1051,Z2052,Z3113,Z4043⟩,⟨(R u82 Z1316 82),Z2255,Z3517,Z4136⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),(R (R u32 Z1629 32) u64 64),Z2594,Z3829⟩,⟨(R u79 Z807 79),(R u34 Z1910 34),Z2872,Z3945⟩,⟨(R u82 Z1107 82),Z2102,(R u128 Z3215 128),Z4061⟩,⟨Z1369,(R (R Z2325 u111 111) u125 125),Z3596,Z4154⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1440,Z2362,Z3683⟩,⟨Z627,Z1756,Z2679,Z3879⟩,⟨Z937,Z1985,(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨Z1212,Z2166,Z3323,Z4108⟩⟩,⟨⟨Z336,(R (R Z1496 u95 95) u125 125),Z2450,Z3735⟩,⟨Z694,(R u34 Z1810 34),Z2733,Z3907⟩,⟨(R u82 Z999 82),Z2021,Z2994,(R Z4029 u23 23)⟩,⟨Z1274,Z2223,Z3449,Z4124⟩⟩,⟨⟨Z471,Z1534,(R (R Z2537 u81 81) u97 97),Z3789⟩,⟨Z788,Z1874,Z2781,Z3929⟩,⟨(R (R Z1070 u69 69) u81 81),Z2064,Z3117,Z4047⟩,⟨(R u82 Z1328 82),Z2265,Z3546,Z4140⟩⟩,⟨⟨(R u79 Z545 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z814,(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3951⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),(R u128 Z3219 128),Z4079⟩,⟨(R (R Z1390 u95 95) u123 123),Z2329,Z3617,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1447,Z2368,Z3697⟩,⟨(R (R Z640 u9 9) u15 15),Z1770,Z2696,Z3883⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z2958,(R Z4013 u60 60)⟩,⟨(R Z1234 u96 96),Z2185,Z3331,(R Z4112 u60 60)⟩⟩,⟨⟨Z399,(R u32 Z1501 32),(R Z2460 u64 64),Z3756⟩,⟨Z720,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u82 Z1010 82),Z2029,Z3001,(R Z4033 u23 23)⟩,⟨Z1288,Z2236,Z3488,Z4128⟩⟩,⟨⟨(R u73 Z491 73),(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z792,Z1881,Z2788,Z3934⟩,⟨Z1076,(R Z2086 u9 9),Z3195,Z4053⟩,⟨Z1341,Z2276,Z3575,Z4145⟩⟩,⟨⟨(R u73 Z554 73),(R u34 Z1719 34),Z2630,Z3847⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u128 Z2900 128),Z3956⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),(R u63 Z3246 63),Z4088⟩,⟨(R u32 Z1395 32),Z2333,Z3632,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R Z4167 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1418 u60 60),Z2344,Z3641⟩,⟨Z604,(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u82 Z909 82),Z1955,Z2912,(R Z3981 u23 23)⟩,⟨(R u32 Z1196 32),(R u98 Z2148 98),(R u128 (R u127 Z3295 127) 128),(R Z4099 u60 60)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1471 u61 61),(R u63 Z2390 63),Z3719⟩,⟨(R u73 Z651 73),(R (R Z1794 u67 67) u97 97),Z2710,Z3896⟩,⟨(R (R Z967 u67 67) u81 81),Z2013,(R (R Z2964 u123 123) u125 125),(R Z4022 u23 23)⟩,⟨(R Z1259 u9 9),Z2198,Z3341,Z4117⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1509,(R u128 Z2481 128),Z3762⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1839 98),Z2753,Z3917⟩,⟨Z1043,Z2043,(R u128 Z3109 128),Z4040⟩,⟨(R u18 Z1303 18),Z2252,Z3496,Z4133⟩⟩,⟨⟨Z522,(R u32 Z1620 32),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u32 Z797 32),(R (R Z1903 u69 69) u97 97),Z2805,Z3939⟩,⟨(R u18 Z1089 18),Z2096,(R (R Z3200 u61 61) u64 64),Z4058⟩,⟨(R Z1364 u59 59),(R Z2302 u61 61),Z3589,Z4151⟩⟩⟩,⟨⟨⟨Z184,Z1429,Z2358,Z3670⟩,⟨Z614,Z1746,(R Z2671 u60 60),Z3875⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨(R u32 Z1202 32),(R u98 Z2158 98),Z3317,Z4105⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1490,Z2435,Z3725⟩,⟨(R u79 Z660 79),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨(R u18 Z985 18),Z2018,(R Z2989 u60 60),(R Z4026 u23 23)⟩,⟨Z1268,(R (R Z2219 u111 111) u123 123),Z3445,Z4121⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1516 32),Z2511,Z3773⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1866,Z2767,Z3924⟩,⟨Z1053,Z2055,(R u128 Z3114 128),Z4044⟩,⟨(R u82 Z1319 82),Z2256,Z3521,Z4137⟩⟩,⟨⟨(R u73 Z541 73),(R (R u32 Z1630 32) u64 64),Z2597,Z3830⟩,⟨(R u79 Z808 79),(R u34 Z1916 34),Z2875,Z3947⟩,⟨(R u82 Z1108 82),(R u73 Z2103 73),(R u128 Z3216 128),Z4062⟩,⟨Z1375,(R (R Z2326 u111 111) u125 125),Z3613,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1443 u96 96),Z2363,Z3684⟩,⟨Z628,Z1763,Z2680,Z3880⟩,⟨(R Z938 u23 23),Z1988,Z2946,Z4007⟩,⟨Z1214,Z2170,Z3325,Z4109⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3738⟩,⟨Z695,(R u34 Z1811 34),Z2736,Z3908⟩,⟨(R u82 Z1000 82),Z2025,Z2995,(R Z4030 u23 23)⟩,⟨(R u73 Z1277 73),Z2224,Z3451,Z4125⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1535,(R (R Z2538 u81 81) u97 97),Z3791⟩,⟨(R u32 Z789 32),Z1875,Z2782,Z3930⟩,⟨(R (R Z1072 u69 69) u81 81),Z2065,(R Z3121 u123 123),(R Z4048 u60 60)⟩,⟨(R u82 Z1329 82),Z2269,Z3559,Z4142⟩⟩,⟨⟨Z548,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R Z829 u96 96),(R u34 Z1924 34),(R (R Z2883 u55 55) u64 64),Z3952⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3222,Z4081⟩,⟨(R (R Z1392 u95 95) u123 123),Z2330,Z3618,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1455,Z2370,Z3703⟩,⟨(R u79 (R u73 Z645 73) 79),Z1777,Z2697,Z3884⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z4015⟩,⟨Z1235,(R Z2191 u59 59),Z3333,Z4113⟩⟩,⟨⟨Z402,(R u32 Z1502 32),(R u128 Z2475 128),Z3758⟩,⟨Z722,(R u98 Z1828 98),(R Z2749 u119 119),Z3913⟩,⟨(R u82 Z1011 82),Z2031,Z3015,Z4034⟩,⟨(R u18 Z1290 18),Z2241,Z3489,Z4129⟩⟩,⟨⟨Z498,(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R u32 Z793 32),Z1886,Z2789,Z3935⟩,⟨(R u18 Z1077 18),(R Z2089 u9 9),Z3196,Z4054⟩,⟨Z1343,Z2281,Z3577,Z4146⟩⟩,⟨⟨(R u79 Z557 79),(R u34 Z1720 34),Z2636,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R u128 Z2902 128),Z3957⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4091⟩,⟨(R u32 Z1399 32),Z2339,Z3633,(R Z4163 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1423,Z2345,Z3642⟩,⟨Z610,(R u98 Z1739 98),Z2647,Z3868⟩,⟨(R u82 Z910 82),Z1958,Z2920,Z3983⟩,⟨(R u32 Z1197 32),(R u98 Z2151 98),(R u128 (R u127 Z3296 127) 128),Z4101⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1473 u61 61),(R u63 Z2394 63),Z3721⟩,⟨Z654,(R (R Z1795 u67 67) u97 97),Z2719,Z3898⟩,⟨(R u18 Z971 18),Z2014,Z2965,(R Z4023 u23 23)⟩,⟨Z1262,Z2205,Z3385,Z4118⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1510,(R Z2483 u111 111),Z3763⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1840 98),Z2755,Z3918⟩,⟨(R Z1044 u23 23),Z2044,(R u128 Z3110 128),Z4041⟩,⟨(R u18 Z1306 18),Z2253,Z3498,Z4134⟩⟩,⟨⟨Z532,(R u32 Z1623 32),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u79 Z804 79),Z1905,Z2859,(R Z3943 u23 23)⟩,⟨(R u18 Z1094 18),(R u73 Z2097 73),(R (R Z3201 u61 61) u64 64),Z4059⟩,⟨(R Z1366 u59 59),Z2311,Z3591,Z4152⟩⟩⟩,⟨⟨⟨Z185,Z1430,Z2359,Z3680⟩,⟨Z615,Z1751,(R Z2673 u60 60),Z3877⟩,⟨Z917,(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61),Z3999⟩,⟨(R Z1205 u23 23),(R u98 Z2160 98),Z3318,Z4106⟩⟩,⟨⟨(R u79 Z334 79),(R Z1494 u95 95),Z2446,Z3726⟩,⟨(R u73 Z663 73),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨(R u82 Z997 82),Z2019,(R Z2991 u60 60),(R Z4027 u23 23)⟩,⟨(R u73 Z1271 73),(R (R Z2221 u111 111) u123 123),Z3446,(R Z4122 u60 60)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1532,Z2513,Z3774⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1867,Z2768,Z3926⟩,⟨Z1058,Z2059,(R u128 Z3115 128),Z4045⟩,⟨(R u82 Z1323 82),Z2257,Z3524,Z4138⟩⟩,⟨⟨(R u73 Z542 73),(R (R u32 Z1631 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨(R u79 Z810 79),(R u34 Z1917 34),Z2878,Z3949⟩,⟨(R u82 Z1109 82),(R u73 Z2106 73),(R u128 Z3217 128),(R Z4063 u60 60)⟩,⟨(R Z1388 u95 95),(R Z2327 u125 125),Z3614,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1445 u96 96),Z2364,Z3686⟩,⟨Z638,Z1764,Z2681,Z3881⟩,⟨(R Z940 u23 23),Z1991,Z2947,Z4009⟩,⟨Z1215,Z2172,Z3327,Z4110⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1499 u95 95) u125 125),(R Z2458 u64 64),Z3739⟩,⟨Z709,(R u34 Z1813 34),Z2745,Z3909⟩,⟨(R u82 Z1007 82),Z2026,Z2997,(R Z4031 u23 23)⟩,⟨(R u73 Z1280 73),Z2228,Z3456,Z4126⟩⟩,⟨⟨(R u73 Z486 73),Z1536,(R (R Z2539 u81 81) u97 97),Z3794⟩,⟨Z790,Z1877,Z2783,Z3931⟩,⟨(R (R Z1074 u69 69) u81 81),Z2067,Z3177,Z4049⟩,⟨(R u82 Z1331 82),Z2271,Z3572,Z4143⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),(R u34 (R u1 Z1668 1) 34),Z2623,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64),Z3954⟩,⟨Z1156,(R u34 Z2125 34),Z3223,Z4083⟩,⟨(R (R Z1393 u95 95) u123 123),Z2331,Z3619,(R Z4160 u60 60)⟩⟩⟩,⟨⟨⟨Z249,Z1464,Z2381,Z3706⟩,⟨(R u79 Z647 79),Z1778,Z2699,Z3885⟩,⟨Z961,(R (R Z2009 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R Z4017 u23 23)⟩,⟨Z1236,(R Z2193 u59 59),Z3335,Z4114⟩⟩,⟨⟨Z405,(R u32 Z1503 32),(R u128 Z2477 128),Z3759⟩,⟨(R u79 Z751 79),(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u82 Z1012 82),Z2039,Z3016,Z4036⟩,⟨(R u18 Z1297 18),(R Z2247 u60 60),Z3491,Z4130⟩⟩,⟨⟨(R Z511 u66 66),(R u63 Z1566 63),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u32 Z794 32),Z1892,Z2800,Z3936⟩,⟨(R u18 Z1081 18),Z2091,Z3197,Z4055⟩,⟨Z1349,(R Z2297 u61 61),Z3578,Z4147⟩⟩,⟨⟨Z565,(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R u128 Z2903 128),Z3958⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),(R u128 (R u127 Z3291 127) 128),Z4093⟩,⟨(R u32 Z1400 32),Z2341,Z3635,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
